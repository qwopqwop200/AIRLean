import AIRLean.Prove.Exec
import AIRLean.Prove.Codec
import AIRLean.Prove.Simd
import Std.Data.HashSet

/-!
# Symbolic evaluation of a threadgroup

The threads run as `Phases.SeqRun` describes the interpreter's run: in each barrier interval
thread 0 runs alone on shared memory until it waits at the barrier or returns, then thread 1 on
the memory thread 0 left, and so on (`Seq`); the footprints of the interval must pass the race
check (`SeqDRF`: no byte one thread wrote is read or written by another); then the barrier fires.
`Phases.phased_seq_det` makes this one run decide the result of every schedule.

A thread whose branch condition is not a constant forks into paths (`explore`), each with its
path condition (the branch literals taken). At the end of the interval the paths are merged
(`merge`): every path must stop at the same place (the same barrier, or return), registers and
written bytes become `ite` chains over the path conditions, obligations hold under their path's
condition, footprints are the union over paths (an over-approximation, which only makes the race
check stricter). A path that faults contributes the obligation that its condition is false.

Memory is bytes (`Group.Loc`): a byte nobody wrote in the run is the byte before the launch
(`init`: a constant for fixed contents, an input node (`Dag.inputByte`) otherwise, an error for
threadgroup memory, which starts uninitialised). A load at a non-constant offset (a gather) must
be in bounds, and aligned unless the offset is an extended index times the size (obligations);
its value is an `ite` chain over the elements of the allocation, 0 when none matches, and its
footprint the whole allocation. Stores need constant offsets.
-/

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval
open AIRLean.Sem.Group (Loc)

/-- The allocations of a launch: sizes in bytes by (address space, allocation id), and the step
budget of a thread (`GroupEval.next`'s `cap`). -/
structure Launch where
  sizes : Std.HashMap (Nat × Nat) Nat
  cap : Nat
  maxPaths : Nat := 512
  maxIntervals : Nat := 4096
  /-- Maximum symbolic forks at the same `(fn, pc)` before emitting a loop-unroll exit fault
  obligation (`V39-unroll`). -/
  maxVisits : Nat := 32

/-- One path of a thread in one barrier interval. -/
structure Path where
  th : STh
  conds : Array Arg := #[]
  obls : Array (Arg × String) := #[]
  writes : Std.HashMap Loc Arg := {}
  worder : Array Loc := #[]
  /-- Condition under which this path actually wrote each byte in `worder` (`.imm 1` for constant
  stores, disjunction of hit guards for symbolic scatter stores). -/
  wcond : Std.HashMap Loc Arg := {}
  reads : Std.HashSet Loc := {}
  /-- Condition under which this path actually read each byte in `reads` (`.imm 1` for constant
  loads, disjunction of hit guards for symbolic gather loads). -/
  rcond : Std.HashMap Loc Arg := {}
  /-- Allocations read at a non-constant offset: (address space, allocation). -/
  regions : Array (Nat × Nat) := #[]
  /-- Per-`(fn, pc)` symbolic branch fork counter along this path (`V39-unroll`). -/
  visits : Std.HashMap (Nat × Nat) Nat := {}
  /-- `mem_flags` of the barrier that terminated this path (`3` = device|threadgroup by default). -/
  barFlags : Nat := 3
  deriving Inhabited

inductive PEnd where
  | barrier (prio line pc : Nat)
  | coll (site prio : Nat) (coll : Group.Coll) (args : Array SV) (dst : Option Nat) (pc : Nat)
  | done
  | fault (why : String)
  /-- Local stop at an acyclic diamond join point during `exploreUntil` (`V39-ipdom`); never
  returned by top-level `explore` (`stop = none`). -/
  | join (fn pc depth : Nat)
  deriving Inhabited, BEq

/-- Two non-fault stops match at the same synchronisation site (ignoring collective operands, which
are merged across paths). -/
def PEnd.sameStop : PEnd → PEnd → Bool
  | .barrier p1 l1 pc1, .barrier p2 l2 pc2 => p1 == p2 && l1 == l2 && pc1 == pc2
  | .coll s1 p1 c1 a1 d1 pc1, .coll s2 p2 c2 a2 d2 pc2 =>
    s1 == s2 && p1 == p2 && c1 == c2 && a1.size == a2.size && d1 == d2 && pc1 == pc2
  | .done, .done => true
  | _, _ => false

def runSM {α : Type} (m : SM α) (obls : Array (Arg × String)) : DM (α × Array (Arg × String)) := do
  -- take the DAG out of the state, so that it is not shared (and copied) while `m` extends it
  let d ← modifyGet fun d => (d, default)
  match m.run { dag := d, obls } with
  | .ok (a, s) => set s.dag; pure (a, s.obls)
  | .error e => throw e

/-- The byte at `l` as path `p` sees it. -/
def Path.byte (p : Path) (shared : Std.HashMap Loc Arg) (init : Loc → DM Arg) (l : Loc) :
    DM Arg := do
  match p.writes.get? l <|> shared.get? l with
  | some a => pure a
  | none => init l

/-- Gather `n` bytes at the selected element `hitOf j` (`0 ≤ j < cnt`) via byte-wise `ite` chains. -/
def gatherBytes (getByte : Nat → DM Arg) (n cnt : Nat) (hitOf : Nat → DM Arg) :
    DM (Array Arg) := do
  let hits ← (List.range cnt).mapM hitOf
  let hitsA := hits.toArray
  let bs ← (List.range n).mapM fun i =>
    (List.range cnt).foldlM (fun acc jj => do
      let j := cnt - 1 - jj
      dm (·.ite 8 hitsA[j]! (← getByte (j * n + i)) acc)) (Arg.imm 0)
  pure bs.toArray

def pathFault (p : Path) (why : String) : Path × PEnd := (p, .fault why)

/-- An offset `ext(y) * n` (`zext` or `sext` to 64 bits; `n` a power of two, possibly as a
shift, of 64 bits): the width of `y`, whether it is sign-extended, and `y`. -/
def scaledOf (d : Dag) (n : Nat) (x : Arg) : Option (Nat × Bool × Arg) :=
  let ext (a : Arg) : Option (Nat × Bool × Arg) := match a with
    | .node i => match d.nodes[i]? with
      | some e => if e.w ≠ 64 then none else match e.op with
        | .zext => some (e.aw, false, e.a)
        | .sext => some (e.aw, true, e.a)
        | _ => none
      | none => none
    | _ => none
  if n == 1 then ext x else
  match x with
  | .node i => match d.nodes[i]? with
    | some m => if m.w ≠ 64 then none else match m.op, m.b with
      | .mul, .imm k => if k == n then ext m.a else none
      | .shl, .imm k => if k < 64 && 2 ^ k == n then ext m.a else none
      | _, _ => none
    | none => none
  | _ => none

/-- An access at a 64-bit offset `x` into an allocation of `cnt` elements of `n` bytes: in bounds
and aligned. -/
def genericOf (kind : String) (n : Nat) (x : Arg) (cnt : Nat) :
    DM ((Nat → DM Arg) × Array (Arg × String)) := do
  -- the alignment test `x &&& (n - 1) = 0` needs a power of two
  unless n == 2 ^ Nat.log2 n do throw s!"{kind} of a type whose size is not a power of two"
  let inb ← dm (·.cmp .ult 64 x (.imm (cnt * n)))
  let al0 ← dm (·.bin .and 64 x (.imm (n - 1)))
  let alg ← dm (·.eq 64 al0 (.imm 0))
  pure ((fun j => dm (·.eq 64 x (.imm (j * n)))),
    #[(inb, s!"{kind} out of bounds"), (alg, s!"misaligned {kind}")])

def generic (n : Nat) (x : Arg) (cnt : Nat) : DM ((Nat → DM Arg) × Array (Arg × String)) :=
  genericOf "load" n x cnt

/-- An offset `k * n + ext(y) * n` (`scaledOf`; the constant, if any, added first or second, as
`getelementptr` from a base pointer moved by a constant adds it): `k` and `scaledOf`'s answer. -/
def indexOf (d : Dag) (n : Nat) (x : Arg) : Option (Nat × Nat × Bool × Arg) :=
  match scaledOf d n x with
  | some (aw, sx, y) => some (0, aw, sx, y)
  | none =>
    match x with
    | .node i =>
      match d.nodes[i]? with
      | some m =>
        if m.w = 64 ∧ m.op = .add then
          let withK (c : Nat) (b : Arg) : Option (Nat × Nat × Bool × Arg) :=
            if c % n = 0 then (scaledOf d n b).map fun (aw, sx, y) => (c / n, aw, sx, y) else none
          match m.a, m.b with
          | .imm c, b => withK c b
          | b, .imm c => withK c b
          | _, _ => none
        else none
      | none => none
    | _ => none

/-- `y < m` for the `aw`-bit `y`. -/
def belowN (aw : Nat) (y : Arg) (m : Nat) : DM Arg :=
  if m < 2 ^ aw then dm (·.cmp .ult aw y (.imm m)) else pure (.imm 1)

/-- The element tests of an access at the non-constant offset `x` into an allocation of `cnt`
elements of `n` bytes (`hitOf j`: it hits element `j`, unique across `0 ..< cnt`) and the
obligations that it hits one. When the offset is `(k + ext(y)) * n` (`indexOf`) the tests compare
`y` at its own width with `j - k`, so they are the nodes a spec's `b[e]` builds for an index `e` of
that width; otherwise they compare the 64-bit offset (`genericOf`). -/
def selOf (kind : String) (n cnt : Nat) (x : Arg) :
    DM ((Nat → DM Arg) × Array (Arg × String)) := do
  match indexOf (← get) n x with
  | some (k, aw, sx, y) =>
    if aw + Nat.log2 n ≤ 63 ∧ k < cnt ∧ (sx = true → cnt - k ≤ 2 ^ (aw - 1)) then
      let inb ← belowN aw y (cnt - k)
      pure ((fun j => if j < k || j - k ≥ 2 ^ aw then pure (.imm 0) else dm (·.eq aw y (.imm (j - k)))),
        #[(inb, s!"{kind} out of bounds")])
    else genericOf kind n x cnt
  | none => genericOf kind n x cnt

def gatherSel (n cnt : Nat) (x : Arg) : DM ((Nat → DM Arg) × Array (Arg × String)) :=
  selOf "load" n cnt x

/-- Update byte `i` of element `j` (`l = ⟨as, al, j * n + i⟩`) conditionally on `hj`. -/
def scatterByte (shared : Std.HashMap Loc Arg) (init : Loc → DM Arg) (p : Path)
    (bs : Array Arg) (as al j n : Nat) (hj : Arg)
    (st : Std.HashMap Loc Arg × Array Loc × Std.HashMap Loc Arg) (i : Nat) :
    DM (Std.HashMap Loc Arg × Array Loc × Std.HashMap Loc Arg) := do
  let l : Loc := { space := as, alloc := al, off := j * n + i }
  let old ← p.byte shared init l
  let nv ← dm (·.ite 8 hj bs[i]! old)
  let nc ← match st.2.2.get? l with
    | some prev => dm (·.or1 prev hj)
    | none => pure hj
  let (w, wo, wc) := st
  pure (w.insert l nv, if w.contains l then wo else wo.push l, wc.insert l nc)

/-- Symbolic store of `bs` (`n` bytes) across `cnt` elements of `(as, al)` gated by `hitOf`. -/
def scatterStore (shared : Std.HashMap Loc Arg) (init : Loc → DM Arg) (p : Path)
    (bs : Array Arg) (as al n cnt : Nat) (hitOf : Nat → DM Arg) :
    DM (Std.HashMap Loc Arg × Array Loc × Std.HashMap Loc Arg) :=
  (List.range cnt).foldlM (fun st j => do
    let hj ← hitOf j
    (List.range n).foldlM (scatterByte shared init p bs as al j n hj) st)
    (p.writes, p.worder, p.wcond)

/-- Record unconditional reads of `ls` into `(reads, rcond)`. -/
def addConstReads (ls : Array Loc) (r : Std.HashSet Loc) (rc : Std.HashMap Loc Arg) :
    Std.HashSet Loc × Std.HashMap Loc Arg :=
  ls.foldl (fun (r, rc) l => (r.insert l, rc.insert l (.imm 1))) (r, rc)

/-- Record a conditional read of byte `i` of element `j` (`l = ⟨as, al, j * n + i⟩`) gated by `hj`. -/
def gatherReadByte (as al j n : Nat) (hj : Arg)
    (st : Std.HashSet Loc × Std.HashMap Loc Arg) (i : Nat) :
    DM (Std.HashSet Loc × Std.HashMap Loc Arg) := do
  let l : Loc := { space := as, alloc := al, off := j * n + i }
  let nc ← match st.2.get? l with
    | some prev => if prev == .imm 1 then pure (.imm 1) else dm (·.or1 prev hj)
    | none => pure hj
  pure (st.1.insert l, st.2.insert l nc)

/-- Record conditional reads across `cnt` elements of `n` bytes of `(as, al)` gated by `hitOf`. -/
def gatherReads (p : Path) (as al n cnt : Nat) (hitOf : Nat → DM Arg) :
    DM (Std.HashSet Loc × Std.HashMap Loc Arg) :=
  (List.range cnt).foldlM (fun st j => do
    let hj ← hitOf j
    (List.range n).foldlM (gatherReadByte as al j n hj) st)
    (p.reads, p.rcond)

/-- Extract the `n` byte nodes of a scalar value `v` of type `ty`. -/
def storeBytes (ty : Ty) (v : SV) (n : Nat) : DM (Array Arg) :=
  match ty, v with
  | .int w, .int w' x => if w == w' then bytesOf w n x else throw "store width"
  | .float k, .flt k' x => if k == k' then bytesOf k.bits n x else throw "store format"
  | _, _ => throw "store of a value of another type"

/-- Symbolic scatter store of `bs` (`n` bytes) across `cnt` elements of private allocation `bytes`. -/
def privScatterStore (bytes : Std.HashMap Nat Arg) (bs : Array Arg) (n cnt : Nat)
    (hitOf : Nat → DM Arg) : DM (Std.HashMap Nat Arg) :=
  (List.range cnt).foldlM (fun m j => do
    let hj ← hitOf j
    (List.range n).foldlM (fun m i => do
      let old := m.getD (j * n + i) (.imm 0)
      let nv ← dm (·.ite 8 hj bs[i]! old)
      pure (m.insert (j * n + i) nv)) m) bytes

/-- Explore an ordered list of symbolic `switch` arms followed by the default target, pruning
arms whose condition or its negation is already implied by `p.conds`. -/
def exploreSwitch (maxPaths : Nat) (run : Path → DM (Array (Path × PEnd)))
    (dflt : STh) : List (Arg × STh) → Path → DM (Array (Path × PEnd))
  | [], p => run { p with th := dflt }
  | (x, th) :: rest, p => do
    let nx ← dm (·.not1 x)
    if p.conds.contains x then
      run { p with th }
    else if p.conds.contains nx then
      exploreSwitch maxPaths run dflt rest p
    else
      let a ← run { p with th, conds := p.conds.push x }
      let b ← exploreSwitch maxPaths run dflt rest { p with conds := p.conds.push nx }
      if a.size + b.size > maxPaths then throw "too many paths"
      pure (a ++ b)

/-- `p` with `f` applied to its obligations, reads and writes: the fields are taken out of `p`
first, so that they are not shared (and copied) while they grow. -/
@[inline] def Path.grow (p : Path) (f : Array (Arg × String) × Std.HashSet Loc ×
    Std.HashMap Loc Arg × Array Loc → Array (Arg × String) × Std.HashSet Loc ×
    Std.HashMap Loc Arg × Array Loc) : Path :=
  let parts := (p.obls, p.reads, p.writes, p.worder)
  let p := { p with obls := #[], reads := {}, writes := {}, worder := #[] }
  let (obls, reads, writes, worder) := f parts
  { p with obls, reads, writes, worder }

/-- Obligations requiring that a symbolic private load selects an element whose `n` bytes are
all initialised (`init`). Emits `¬(hitOf j)` for every element `j < cnt` with any uninitialised
byte. -/
def privInitObls (init : Std.HashSet Nat) (n cnt : Nat) (hitOf : Nat → DM Arg) :
    DM (Array (Arg × String)) :=
  (List.range cnt).foldlM (fun obls j => do
    if (List.range n).all (fun i => init.contains (j * n + i)) then
      pure obls
    else
      let h ← hitOf j
      let nh ← dm (·.not1 h)
      pure (obls.push (nh, "load of uninitialised private memory"))) #[]

/-- Read `n` source bytes for `llvm.memcpy`/`memmove`, returning `.error why` on fault. -/
def memcpyRead (L : Launch) (shared : Std.HashMap Loc Arg) (init : Loc → DM Arg)
    (p : Path) (th : STh) (asS alS oS n : Nat) : DM (Except String (Array Arg × Path)) := do
  if asS == 0 then
    if alS == 0 then return .error "memcpy read through null"
    unless th.priv.base ≤ alS && alS < th.priv.base + th.priv.allocs.size do
      throw "private memcpy read from an unknown allocation"
    let a := th.priv.allocs[alS - th.priv.base]!
    if !a.live then return .error "memcpy read of a dead allocation"
    if oS + n > a.size then return .error "memcpy read out of bounds"
    if !(List.range n).all (fun i => a.init.contains (oS + i)) then
      return .error "memcpy read of uninitialised private memory"
    return .ok ((Array.range n).map (fun i => a.bytes.getD (oS + i) (.imm 0)), p)
  else
    unless 0 < asS && asS ≤ 3 do throw "memcpy src address space"
    let some S := L.sizes.get? (asS, alS) | throw "memcpy read from an unknown allocation"
    if oS + n > S then return .error "memcpy read out of bounds"
    let ls := (Array.range n).map fun i => ({ space := asS, alloc := alS, off := oS + i } : Loc)
    let bs := (← ls.toList.mapM (p.byte shared init)).toArray
    let (r, rc) := addConstReads ls p.reads p.rcond
    return .ok (bs, { p with reads := r, rcond := rc })

/-- `ite (c₁, v₁, ite (c₂, v₂, ... vₙ))` over the live paths (the last one's condition is the
negation of the others'). -/
def chain (w : Nat) (cs : Array Arg) (vs : Array Arg) : DM Arg :=
  let n := vs.size
  (List.range (n - 1)).foldlM (fun acc j =>
    let i := n - 2 - j
    dm (·.ite w cs[i]! vs[i]! acc)) vs[n - 1]!

def intOf (w : Nat) : SV → Option Arg
  | .int w' x => if w' == w then some x else none
  | _ => none
def fltOf (k : FKind) : SV → Option Arg
  | .flt k' x => if k' == k then some x else none
  | _ => none
def ptrOf (as al : Nat) : SV → Option Arg
  | .ptr as' al' x => if as' == as && al' == al then some x else none
  | _ => none
def vecOf (n : Nat) : SV → Option (List SV)
  | .vec es => if es.length == n then some es else none
  | _ => none
def aggOf (n : Nat) : SV → Option (List SV)
  | .agg fs => if fs.length == n then some fs else none
  | _ => none

mutual
def mergeSVAux (cs : Array Arg) : SV → Array SV → DM SV
  | .int w _, vs => do
    let xs := vs.filterMap (intOf w)
    if xs.size == vs.size then return .int w (← chain w cs xs) else return .unset
  | .flt k _, vs => do
    let xs := vs.filterMap (fltOf k)
    if xs.size == vs.size then return .flt k (← chain k.bits cs xs) else return .unset
  | .ptr as al _, vs => do
    let xs := vs.filterMap (ptrOf as al)
    if xs.size == vs.size then return .ptr as al (← chain 64 cs xs) else return .unset
  | .vec es0, vs => do
    let ess := vs.filterMap (vecOf es0.length)
    if ess.size == vs.size then return .vec (← mergeSVList cs es0 0 ess) else return .unset
  | .agg fs0, vs => do
    let fss := vs.filterMap (aggOf fs0.length)
    if fss.size == vs.size then return .agg (← mergeSVList cs fs0 0 fss) else return .unset
  | .unset, _ => return .unset

def mergeSVList (cs : Array Arg) : List SV → Nat → Array (List SV) → DM (List SV)
  | [], _, _ => pure []
  | e :: rest, idx, ess => do
    let col := ess.map fun es => es.getD idx .unset
    let v ← if col.all (· == e) then pure e else mergeSVAux cs e col
    let vs ← mergeSVList cs rest (idx + 1) ess
    pure (v :: vs)
end

def mergeSV (cs : Array Arg) (vs : Array SV) : DM SV := do
  let v0 := vs[0]!
  if vs.all (· == v0) then return v0
  mergeSVAux cs v0 vs

/-- The locations the live paths write, each once, in order of first write. -/
def writeOrder (live : Array (Path × Arg)) : Array Loc :=
  (live.toList.foldl (fun (order, seen) (p, _) =>
    p.worder.toList.foldl (fun (order, seen) l =>
      if (seen : Std.HashSet Loc).contains l then (order, seen) else (order.push l, seen.insert l))
      (order, seen)) ((#[] : Array Loc), ({} : Std.HashSet Loc))).1

/-- Merge one private allocation `i` across live paths at a barrier or diamond join. -/
def mergeAlloc (cs : Array Arg) (live : Array (Path × Arg)) (i : Nat) : DM SAlloc := do
  let a0 := live[0]!.1.th.priv.allocs[i]!
  unless live.all fun (p, _) =>
      let ai := p.th.priv.allocs[i]!
      ai.size == a0.size && ai.live == a0.live do
    throw "paths of a thread reach a barrier with different alloca sizes or lifetimes"
  let init := a0.init.filter fun k =>
    live.all fun (p, _) => p.th.priv.allocs[i]!.init.contains k
  let bytes ← init.toList.foldlM (fun (m : Std.HashMap Nat Arg) k => do
    let vs := live.map fun (p, _) => p.th.priv.allocs[i]!.bytes.getD k (.imm 0)
    let v ← chain 8 cs vs
    pure (m.insert k v)) {}
  pure ({ size := a0.size, live := a0.live, bytes, init } : SAlloc)

/-- Merge `SPriv` across live paths at a barrier or diamond join (requires identical allocation
shapes and liveness). -/
def mergePriv (cs : Array Arg) (live : Array (Path × Arg)) : DM SPriv := do
  let p0 := live[0]!.1.th.priv
  if live.size == 1 then return p0
  unless live.all fun (p, _) => p.th.priv.base == p0.base && p.th.priv.allocs.size == p0.allocs.size do
    throw "paths of a thread reach a barrier with different allocas"
  let allocs ← (List.range p0.allocs.size).mapM (mergeAlloc cs live)
  pure { base := p0.base, allocs := allocs.toArray }

/-- Merge one call-stack frame `fi` across live paths at a barrier or diamond join. -/
def mergeFrame (cs : Array Arg) (live : Array (Path × Arg)) (fi : Nat) : DM SFrame := do
  let f0 := live[0]!.1.th.stack[fi]!
  unless live.all fun (p, _) =>
      let fk := p.th.stack[fi]!
      fk.fn == f0.fn && fk.pc == f0.pc && fk.rdst == f0.rdst &&
        fk.allocs == f0.allocs && fk.regs.size == f0.regs.size do
    throw "paths of a thread reach a barrier from different call sites"
  let regs ← (List.range f0.regs.size).mapM fun r =>
    mergeSV cs (live.map fun (p, _) => p.th.stack[fi]!.regs.getD r .unset)
  pure { f0 with regs := regs.toArray }

/-- Merge call stacks across live paths at a barrier or diamond join. -/
def mergeStack (cs : Array Arg) (live : Array (Path × Arg)) : DM (List SFrame) := do
  let s0 := live[0]!.1.th.stack
  if live.size == 1 then return s0
  unless live.all fun (p, _) => p.th.stack.length == s0.length do
    throw "paths of a thread reach a barrier at different call depths"
  (List.range s0.length).mapM (mergeFrame cs live)

/-- Merge the thread state across live paths (only needed when stopping at a barrier or join). -/
def mergeTh (endAt : PEnd) (cs : Array Arg) (live : Array (Path × Arg)) : DM STh :=
  let p0 := live[0]!.1
  let steps := live.foldl (fun m (p, _) => max m p.th.steps) 0
  match endAt with
  | .done => pure { p0.th with steps }
  | _ => do
    unless live.all fun (p, _) =>
        p.th.fn == p0.th.fn && p.th.pc == p0.th.pc && p.th.rdst == p0.th.rdst &&
          p.th.allocs == p0.th.allocs && p.th.depth == p0.th.depth &&
          p.th.regs.size == p0.th.regs.size && p.th.lane == p0.th.lane do
      throw "paths of a thread reach a barrier in different states"
    let regs ← (List.range p0.th.regs.size).mapM fun r =>
      mergeSV cs (live.map fun (p, _) => p.th.regs.getD r .unset)
    let stack ← mergeStack cs live
    let priv ← mergePriv cs live
    pure { p0.th with regs := regs.toArray, stack, priv, steps }

/-! ## Acyclic diamond IPDOM detection and local path merging (`V39-ipdom`) -/

/-- Forward-only CFG reachability from `start` within `budget` steps, stopping at backedges,
returns, calls, allocas, syncs, and atomics. Pure heuristic (not part of the TCB). -/
def forwardReach (code : Array PI) (start : Nat) (budget : Nat := 48) : Std.HashSet Nat :=
  go budget [start] {}
where
  go : Nat → List Nat → Std.HashSet Nat → Std.HashSet Nat
    | 0, _, seen => seen
    | _, [], seen => seen
    | fuel + 1, pc :: rest, seen =>
      if pc ≥ code.size || seen.contains pc then go fuel rest seen
      else
        let seen := seen.insert pc
        let succs : List Nat := match (code[pc]!).op with
          | .br e => if e.pc > pc then [e.pc] else []
          | .condbr _ t f =>
            (if t.pc > pc then [t.pc] else []) ++ (if f.pc > pc then [f.pc] else [])
          | .switch _ d cs =>
            (if d.pc > pc then [d.pc] else []) ++
              cs.toList.filterMap fun (_, e) => if e.pc > pc then some e.pc else none
          | .ret _ | .sync .. | .alloca .. | .call .. | .fault _
          | .atomicrmw .. | .cmpxchg .. | .fence _ => []
          | _ => [pc + 1]
        go fuel (rest ++ succs) seen

/-- Find the earliest forward post-dominator join PC `jpc > brPc` reachable from both arms
`(tPc, fPc)` of a conditional branch (and `≤ maxPc` when nested inside an outer diamond). -/
def diamondJoin (code : Array PI) (brPc tPc fPc : Nat) (maxPc : Option Nat := none) : Option Nat :=
  if tPc ≤ brPc || fPc ≤ brPc || tPc ≥ code.size || fPc ≥ code.size then none
  else if tPc == fPc then
    match maxPc with
    | some m => if tPc ≤ m then some tPc else none
    | none => some tPc
  else
    let rT := forwardReach code tPc
    let rF := forwardReach code fPc
    rT.fold (fun best pc =>
      if pc > brPc && rF.contains pc && (match maxPc with | some m => pc ≤ m | none => true) then
        match best with
        | none => some pc
        | some b => some (min b pc)
      else best) none

/-- Accumulator for local diamond join merging (`tryMergeJoin`). -/
structure JAcc where
  obls : Array (Arg × String) := #[]
  reads : Std.HashSet Loc := {}
  regions : Array (Nat × Nat) := #[]
  live : Array (Path × Arg) := #[]

/-- Fold one diamond arm path `(q, e)` into `JAcc`, using only the path conditions added after
`nCond` (the base path's condition prefix) so sequential diamonds stay O(N). -/
def mergeJoinOne (nCond : Nat) (acc : JAcc) (pe : Path × PEnd) : DM JAcc := do
  let (q, e) := pe
  let relConds := q.conds.extract nCond q.conds.size
  let pc ← dm (·.all relConds.toList)
  let obls ← q.obls.toList.foldlM (fun obls (o, why) => do
    pure (obls.push (← dm (·.imp pc o), why))) acc.obls
  let reads := q.reads.fold (·.insert ·) acc.reads
  let regions := acc.regions ++ q.regions
  match e with
  | .fault why =>
    pure { acc with obls := obls.push (← dm (·.not1 pc), why), reads, regions }
  | _ =>
    pure { obls, reads, regions, live := acc.live.push (q, pc) }

inductive JoinMerge where
  | merged (p : Path)
  | allFault (p : Path)
  | fallback

/-- Build the merged `Path` from `live` paths stopped at `want = .join fn jpc depth`. -/
def mergeJoinBuild (shared : Std.HashMap Loc Arg) (init : Loc → DM Arg)
    (base : Path) (want : PEnd) (a : JAcc) : DM Path := do
  let live := a.live
  let cs := live.map (·.2)
  let th ← mergeTh want cs live
  let worder := writeOrder live
  let writes ← worder.toList.mapM fun l => do
    let vs ← live.toList.mapM fun (p, _) => p.byte shared init l
    pure (l, ← chain 8 cs vs.toArray)
  let wmap := writes.foldl (fun (m : Std.HashMap Loc Arg) (l, v) => m.insert l v) {}
  let wcond ← worder.toList.foldlM (fun (wc : Std.HashMap Loc Arg) l => do
    let wcs := live.map fun (p, _) => p.wcond.getD l (.imm 0)
    let g ← if wcs.all (· == .imm 1) then pure (.imm 1) else chain 1 cs wcs
    pure (wc.insert l g)) base.wcond
  let rcond ← a.reads.toList.foldlM (fun (rc : Std.HashMap Loc Arg) l => do
    let rcs := live.map fun (p, _) => p.rcond.getD l (.imm 0)
    let g ← if rcs.all (· == .imm 1) then pure (.imm 1) else chain 1 cs rcs
    pure (rc.insert l g)) base.rcond
  let visits := live.foldl (fun (acc : Std.HashMap (Nat × Nat) Nat) (q, _) =>
    q.visits.fold (fun m k v => m.insert k (max (m.getD k 0) v)) acc) base.visits
  pure { th, conds := base.conds, obls := a.obls, writes := wmap, worder, wcond,
         reads := a.reads, rcond, regions := a.regions, visits }

/-- Try to merge the paths `ps` explored from `base` up to join point `(fn, jpc, depth)` into a
single `Path` at `jpc`. Returns `.fallback` without failing if any non-fault path stopped elsewhere
or if merging thread states/writes fails (e.g. different allocas or uninitialised TG write). -/
def tryMergeJoin (shared : Std.HashMap Loc Arg) (init : Loc → DM Arg)
    (base : Path) (ps : Array (Path × PEnd)) (fn jpc depth : Nat) : DM JoinMerge := do
  let want := PEnd.join fn jpc depth
  unless ps.all fun (_, e) => e == want || (e matches .fault _) do
    return .fallback
  let initAcc : JAcc := { obls := base.obls, reads := base.reads, regions := base.regions, live := #[] }
  let a ← ps.toList.foldlM (mergeJoinOne base.conds.size) initAcc
  if a.live.isEmpty then
    return .allFault { base with obls := a.obls, reads := a.reads, regions := a.regions }
  let d0 ← get
  match (mergeJoinBuild shared init base want a).run d0 with
  | .ok (pm, d1) => set d1; pure (.merged pm)
  | .error _ => pure .fallback

/-- Check whether thread state `th` has reached the local diamond join target `stop`. -/
def hitStop (stop : Option (Nat × Nat × Nat)) (th : STh) : Option PEnd :=
  match stop with
  | some (sfn, spc, sdp) =>
    if th.fn == sfn && th.pc == spc && th.stack.length == sdp then some (.join sfn spc sdp) else none
  | none => none

/-- Load one scalar element of `simdgroup_matrix_8x8_load` from shared memory. -/
def matLoadElem (shared : Std.HashMap Loc Arg) (init : Loc → DM Arg) (as al S n : Nat)
    (mk : Arg → DM SV) (off : Arg) (p : Path) : DM (Except String (SV × Path)) := do
  match off with
  | .imm o =>
    if o ≥ 2 ^ 63 then return .error "load at a negative offset"
    if o + n > S then return .error "load out of bounds"
    let ls := (Array.range n).map fun i => ({ space := as, alloc := al, off := o + i } : Loc)
    let bs := (← ls.toList.mapM (p.byte shared init)).toArray
    let v ← mk (← concatBytes bs)
    let (r, rc) := addConstReads ls p.reads p.rcond
    pure (.ok (v, { p with reads := r, rcond := rc }))
  | x =>
    if S < n then return .error "load out of bounds"
    let cnt := S / n
    let word (j : Nat) : DM Arg := do
      let bs := (← (List.range n).mapM fun i =>
        p.byte shared init { space := as, alloc := al, off := j * n + i }).toArray
      concatBytes bs
    let (hitOf, more) ← gatherSel n cnt x
    let acc ← (List.range cnt).foldlM (fun acc jj => do
      let j := cnt - 1 - jj
      dm (·.ite (8 * n) (← hitOf j) (← word j) acc)) (Arg.imm 0)
    let v ← mk acc
    let (r, rc) ← gatherReads p as al n cnt hitOf
    pure (.ok (v, { p with obls := p.obls ++ more, reads := r, rcond := rc }))

/-- Store one scalar element of `simdgroup_matrix_8x8_store` to shared memory. -/
def matStoreElem (shared : Std.HashMap Loc Arg) (init : Loc → DM Arg) (as al S n : Nat)
    (ty : Ty) (v : SV) (off : Arg) (p : Path) : DM (Except String Path) := do
  match off with
  | .imm o =>
    if o ≥ 2 ^ 63 then return .error "store at a negative offset"
    if o + n > S then return .error "store out of bounds"
    let bs ← storeBytes ty v n
    let (w, wo, wc) := (List.range n).foldl (fun (w, wo, wc) i =>
      let l : Loc := { space := as, alloc := al, off := o + i }
      (w.insert l bs[i]!, if w.contains l then wo else wo.push l, wc.insert l (.imm 1)))
      (p.writes, p.worder, p.wcond)
    pure (.ok { p with writes := w, worder := wo, wcond := wc })
  | x =>
    if S < n then return .error "store out of bounds"
    let bs ← storeBytes ty v n
    let cnt := S / n
    let (hitOf, more) ← selOf "store" n cnt x
    let (w, wo, wc) ← scatterStore shared init p bs as al n cnt hitOf
    pure (.ok { p with obls := p.obls ++ more, writes := w, worder := wo, wcond := wc })

/-- Explore thread state `p` until the end of the interval (or until `stop = some (fn, pc, depth)`
for local acyclic diamond merging). -/
def exploreUntil (c : Code) (L : Launch) (shared : Std.HashMap Loc Arg)
    (init : Loc → DM Arg) (stop : Option (Nat × Nat × Nat)) :
    Nat → Path → DM (Array (Path × PEnd))
  | 0, _ => throw "step budget"
  | fuel + 1, p =>
    match hitStop stop p.th with
    | some e => pure #[(p, e)]
    | none =>
    do
    -- half the budget: a margin for steps `Eval.step` counts and `step` does not
    if 2 * p.th.steps > L.cap then throw "step budget of a thread"
    let obls := p.obls
    let p := { p with obls := #[] }
    let (o, obls) ← runSM (step c p.th) obls
    let p := { p with obls }
    match o with
    | .next th => exploreUntil c L shared init stop fuel { p with th }
    | .branch x t f =>
      let nx ← dm (·.not1 x)
      if p.conds.contains x then
        exploreUntil c L shared init stop fuel { p with th := t }
      else if p.conds.contains nx then
        exploreUntil c L shared init stop fuel { p with th := f }
      else
        let k := (p.th.fn, p.th.pc)
        let cnt := p.visits.getD k 0
        if cnt ≥ L.maxVisits then
          pure #[pathFault p "symbolic loop unroll bound exceeded"]
        else
          let visits' := p.visits.insert k (cnt + 1)
          let maxPc : Option Nat := stop.bind fun (sfn, spc, sdp) =>
            if p.th.fn == sfn && p.th.stack.length == sdp then some spc else none
          let code := (c.fns.getD p.th.fn default).code
          let merged? ← (show DM JoinMerge from do
            match diamondJoin code p.th.pc t.pc f.pc maxPc with
            | some jpc =>
              if t.fn == p.th.fn && f.fn == p.th.fn &&
                 t.stack.length == p.th.stack.length && f.stack.length == p.th.stack.length then
                let stopJ := some (p.th.fn, jpc, p.th.stack.length)
                let pT : Path := { p with th := t, conds := p.conds.push x, obls := #[], regions := #[], visits := visits' }
                let pF : Path := { p with th := f, conds := p.conds.push nx, obls := #[], regions := #[], visits := visits' }
                let a ← exploreUntil c L shared init stopJ fuel pT
                let b ← exploreUntil c L shared init stopJ fuel pF
                if a.size + b.size > L.maxPaths then throw "too many paths"
                tryMergeJoin shared init { p with visits := visits' } (a ++ b) p.th.fn jpc p.th.stack.length
              else pure .fallback
            | none => pure .fallback)
          match merged? with
          | .merged pm => exploreUntil c L shared init stop fuel pm
          | .allFault pm => pure #[pathFault pm "every path in diamond faults"]
          | .fallback =>
            let a ← exploreUntil c L shared init stop fuel { p with th := t, conds := p.conds.push x, visits := visits' }
            let b ← exploreUntil c L shared init stop fuel { p with th := f, conds := p.conds.push nx, visits := visits' }
            if a.size + b.size > L.maxPaths then throw "too many paths"
            pure (a ++ b)
    | .switch cases dflt =>
      exploreSwitch L.maxPaths (exploreUntil c L shared init stop fuel) dflt cases.toList p
    | .done => pure #[(p, .done)]
    | .fault why => pure #[pathFault p why]
    | .barrier prio line th memFlags => pure #[({ p with th, barFlags := memFlags }, .barrier prio line th.pc)]
    | .coll site prio coll args dst th =>
      pure #[({ p with th }, .coll site prio coll args dst th.pc)]
    | .matLoad ety vn p0 p1 dst th =>
      let .ptr as al off0 := p0 | throw "simdgroup_matrix load address"
      let .ptr as1 al1 off1 := p1 | throw "simdgroup_matrix load address"
      unless as == as1 && al == al1 && 0 < as && as ≤ 3 && 2 ≤ vn do
        throw "simdgroup_matrix load address"
      let some S := L.sizes.get? (as, al) | throw "simdgroup_matrix load from an unknown allocation"
      let some (n, mk) := scalarOf ety | throw "simdgroup_matrix load element type"
      match ← matLoadElem shared init as al S n mk off0 p with
      | .error why => pure #[pathFault p why]
      | .ok (v0, p') =>
        match ← matLoadElem shared init as al S n mk off1 p' with
        | .error why => pure #[pathFault p' why]
        | .ok (v1, p'') =>
          let rv := SV.vec (v0 :: v1 :: List.replicate (vn - 2) .unset)
          exploreUntil c L shared init stop fuel
            { p'' with th := { th with regs := th.regs.setIfInBounds dst rv } }
    | .matStore ety v0 v1 p0 p1 th =>
      let .ptr as al off0 := p0 | throw "simdgroup_matrix store address"
      let .ptr as1 al1 off1 := p1 | throw "simdgroup_matrix store address"
      unless as == as1 && al == al1 && 0 < as && as ≤ 3 do
        throw "simdgroup_matrix store address"
      if as == 2 then return #[pathFault p "write to read-only constant memory"]
      let some S := L.sizes.get? (as, al) | throw "simdgroup_matrix store to an unknown allocation"
      let some (n, _) := scalarOf ety | throw "simdgroup_matrix store element type"
      match ← matStoreElem shared init as al S n ety v0 off0 p with
      | .error why => pure #[pathFault p why]
      | .ok p' =>
        match ← matStoreElem shared init as al S n ety v1 off1 p' with
        | .error why => pure #[pathFault p' why]
        | .ok p'' => exploreUntil c L shared init stop fuel { p'' with th }
    | .pload ty ptr dst th =>
      let .ptr 0 al off := ptr | throw "private load address"
      if al == 0 then return #[pathFault p "load through null"]
      unless th.priv.base ≤ al && al < th.priv.base + th.priv.allocs.size do
        throw "private load from an unknown allocation"
      let idx := al - th.priv.base
      let a := th.priv.allocs[idx]!
      if !a.live then return #[pathFault p "load of a dead allocation"]
      match scalarOf ty with
      | some (n, mk) =>
        match off with
        | .imm o =>
          if o ≥ 2 ^ 63 then return #[pathFault p "load at a negative offset"]
          if o + n > a.size then return #[pathFault p "load out of bounds"]
          if !(List.range n).all (fun i => a.init.contains (o + i)) then
            return #[pathFault p "load of uninitialised private memory"]
          let bs := (Array.range n).map fun i => a.bytes.getD (o + i) (.imm 0)
          let v ← mk (← concatBytes bs)
          exploreUntil c L shared init stop fuel { p with th := { th with regs := th.regs.setIfInBounds dst v } }
        | x =>
          if a.size < n then return #[pathFault p "load out of bounds"]
          if a.size > 2 ^ 63 then throw "private allocation too large"
          let cnt := a.size / n
          let (hitOf, more) ← gatherSel n cnt x
          let uobls ← privInitObls a.init n cnt hitOf
          let acc ← (List.range cnt).foldlM (fun acc jj => do
            let j := cnt - 1 - jj
            let bs := (Array.range n).map fun i => a.bytes.getD (j * n + i) (.imm 0)
            dm (·.ite (8 * n) (← hitOf j) (← concatBytes bs) acc)) (Arg.imm 0)
          let v ← mk acc
          exploreUntil c L shared init stop fuel
            { p with obls := p.obls ++ more ++ uobls, th := { th with regs := th.regs.setIfInBounds dst v } }
      | none =>
        let some n := codecSize c.L ty | throw "load of an unsupported type"
        match off with
        | .imm o =>
          if o ≥ 2 ^ 63 then return #[pathFault p "load at a negative offset"]
          if o + n > a.size then return #[pathFault p "load out of bounds"]
          if !(List.range n).all (fun i => a.init.contains (o + i)) then
            return #[pathFault p "load of uninitialised private memory"]
          let bs := (Array.range n).map fun i => a.bytes.getD (o + i) (.imm 0)
          let v ← decodeBytes c.L ty bs
          exploreUntil c L shared init stop fuel { p with th := { th with regs := th.regs.setIfInBounds dst v } }
        | x =>
          if a.size < n then return #[pathFault p "load out of bounds"]
          if a.size > 2 ^ 63 then throw "private allocation too large"
          let cnt := a.size / n
          let (hitOf, more) ← gatherSel n cnt x
          let uobls ← privInitObls a.init n cnt hitOf
          let bs ← gatherBytes (fun off => pure (a.bytes.getD off (.imm 0))) n cnt hitOf
          let v ← decodeBytes c.L ty bs
          exploreUntil c L shared init stop fuel
            { p with obls := p.obls ++ more ++ uobls, th := { th with regs := th.regs.setIfInBounds dst v } }
    | .pstore ty v ptr th =>
      let .ptr 0 al off := ptr | throw "private store address"
      if al == 0 then return #[pathFault p "store through null"]
      unless th.priv.base ≤ al && al < th.priv.base + th.priv.allocs.size do
        throw "private store to an unknown allocation"
      let idx := al - th.priv.base
      let a := th.priv.allocs[idx]!
      if !a.live then return #[pathFault p "store of a dead allocation"]
      match scalarOf ty with
      | some (n, _) =>
        match off with
        | .imm o =>
          if o ≥ 2 ^ 63 then return #[pathFault p "store at a negative offset"]
          if o + n > a.size then return #[pathFault p "store out of bounds"]
          let bs ← storeBytes ty v n
          let bytes' := (List.range n).foldl (fun m i => m.insert (o + i) bs[i]!) a.bytes
          let init' := (List.range n).foldl (fun s i => s.insert (o + i)) a.init
          let priv' := { th.priv with allocs := th.priv.allocs.set! idx { a with bytes := bytes', init := init' } }
          exploreUntil c L shared init stop fuel { p with th := { th with priv := priv' } }
        | x =>
          if a.size < n then return #[pathFault p "store out of bounds"]
          if a.size > 2 ^ 63 then throw "private allocation too large"
          let bs ← storeBytes ty v n
          let cnt := a.size / n
          let (hitOf, more) ← selOf "store" n cnt x
          let bytes' ← privScatterStore a.bytes bs n cnt hitOf
          let priv' := { th.priv with allocs := th.priv.allocs.set! idx { a with bytes := bytes' } }
          exploreUntil c L shared init stop fuel
            { p with obls := p.obls ++ more, th := { th with priv := priv' } }
      | none =>
        let some n := codecSize c.L ty | throw "store of an unsupported type"
        unless isDense c.L ty do throw "private store of a padded composite type"
        match off with
        | .imm o =>
          if o ≥ 2 ^ 63 then return #[pathFault p "store at a negative offset"]
          if o + n > a.size then return #[pathFault p "store out of bounds"]
          let bs ← encodeBytes c.L ty v n
          let bytes' := (List.range n).foldl (fun m i => m.insert (o + i) bs[i]!) a.bytes
          let init' := (List.range n).foldl (fun s i => s.insert (o + i)) a.init
          let priv' := { th.priv with allocs := th.priv.allocs.set! idx { a with bytes := bytes', init := init' } }
          exploreUntil c L shared init stop fuel { p with th := { th with priv := priv' } }
        | x =>
          if a.size < n then return #[pathFault p "store out of bounds"]
          if a.size > 2 ^ 63 then throw "private allocation too large"
          let bs ← encodeBytes c.L ty v n
          let cnt := a.size / n
          let (hitOf, more) ← selOf "store" n cnt x
          let bytes' ← privScatterStore a.bytes bs n cnt hitOf
          let priv' := { th.priv with allocs := th.priv.allocs.set! idx { a with bytes := bytes' } }
          exploreUntil c L shared init stop fuel
            { p with obls := p.obls ++ more, th := { th with priv := priv' } }
    | .memset v ptr n th =>
      let .ptr as al off := ptr | throw "memset address"
      let .imm o := off | throw "memset at a non-constant offset"
      if o ≥ 2 ^ 63 then return #[pathFault p "memset at a negative offset"]
      if as == 0 then
        if al == 0 then return #[pathFault p "memset through null"]
        unless th.priv.base ≤ al && al < th.priv.base + th.priv.allocs.size do
          throw "private memset to an unknown allocation"
        let idx := al - th.priv.base
        let a := th.priv.allocs[idx]!
        if !a.live then return #[pathFault p "memset of a dead allocation"]
        if o + n > a.size then return #[pathFault p "memset out of bounds"]
        let bytes' := (List.range n).foldl (fun m i => m.insert (o + i) v) a.bytes
        let init' := (List.range n).foldl (fun s i => s.insert (o + i)) a.init
        let priv' := { th.priv with allocs := th.priv.allocs.set! idx { a with bytes := bytes', init := init' } }
        exploreUntil c L shared init stop fuel { p with th := { th with priv := priv' } }
      else
        unless 0 < as && as ≤ 3 do throw "memset address space"
        if as == 2 then return #[pathFault p "write to read-only constant memory"]
        let some S := L.sizes.get? (as, al) | throw "memset to an unknown allocation"
        if o + n > S then return #[pathFault p "memset out of bounds"]
        let (w, wo, wc) := (List.range n).foldl (fun (w, wo, wc) i =>
          let l : Loc := { space := as, alloc := al, off := o + i }
          (w.insert l v, if w.contains l then wo else wo.push l, wc.insert l (.imm 1)))
          (p.writes, p.worder, p.wcond)
        exploreUntil c L shared init stop fuel { p with th, writes := w, worder := wo, wcond := wc }
    | .memcpy dst src n th =>
      let .ptr asD alD offD := dst | throw "memcpy dst address"
      let .ptr asS alS offS := src | throw "memcpy src address"
      let .imm oD := offD | throw "memcpy dst at a non-constant offset"
      let .imm oS := offS | throw "memcpy src at a non-constant offset"
      if oS ≥ 2 ^ 63 || oD ≥ 2 ^ 63 then return #[pathFault p "memcpy at a negative offset"]
      match ← memcpyRead L shared init p th asS alS oS n with
      | .error why => return #[pathFault p why]
      | .ok (bs, p) =>
        if asD == 0 then
          if alD == 0 then return #[pathFault p "memcpy write through null"]
          unless th.priv.base ≤ alD && alD < th.priv.base + th.priv.allocs.size do
            throw "private memcpy write to an unknown allocation"
          let idx := alD - th.priv.base
          let a := th.priv.allocs[idx]!
          if !a.live then return #[pathFault p "memcpy write of a dead allocation"]
          if oD + n > a.size then return #[pathFault p "memcpy write out of bounds"]
          let bytes' := (List.range n).foldl (fun m i => m.insert (oD + i) bs[i]!) a.bytes
          let init' := (List.range n).foldl (fun s i => s.insert (oD + i)) a.init
          let priv' := { th.priv with allocs := th.priv.allocs.set! idx { a with bytes := bytes', init := init' } }
          exploreUntil c L shared init stop fuel { p with th := { th with priv := priv' } }
        else
          unless 0 < asD && asD ≤ 3 do throw "memcpy dst address space"
          if asD == 2 then return #[pathFault p "write to read-only constant memory"]
          let some S := L.sizes.get? (asD, alD) | throw "memcpy write to an unknown allocation"
          if oD + n > S then return #[pathFault p "memcpy write out of bounds"]
          let (w, wo, wc) := (List.range n).foldl (fun (w, wo, wc) i =>
            let l : Loc := { space := asD, alloc := alD, off := oD + i }
            (w.insert l bs[i]!, if w.contains l then wo else wo.push l, wc.insert l (.imm 1)))
            (p.writes, p.worder, p.wcond)
          exploreUntil c L shared init stop fuel { p with th, writes := w, worder := wo, wcond := wc }
    | .load ty ptr dst th =>
      let .ptr as al off := ptr | throw "load address"
      unless 0 < as && as ≤ 3 do throw "load address space"
      let some S := L.sizes.get? (as, al) | throw "load from an unknown allocation"
      match scalarOf ty with
      | some (n, mk) =>
        match off with
        | .imm o =>
          if o ≥ 2 ^ 63 then return #[pathFault p "load at a negative offset"]
          if o + n > S then return #[pathFault p "load out of bounds"]
          let ls := (Array.range n).map fun i => ({ space := as, alloc := al, off := o + i } : Loc)
          let bs := (← ls.toList.mapM (p.byte shared init)).toArray
          let v ← mk (← concatBytes bs)
          let (r, rc) := addConstReads ls p.reads p.rcond
          exploreUntil c L shared init stop fuel
            { p with reads := r, rcond := rc, th := { th with regs := th.regs.setIfInBounds dst v } }
        | x =>
          if S < n then return #[pathFault p "load out of bounds"]
          let cnt := S / n
          let word (j : Nat) : DM Arg := do
            concatBytes (← (List.range n).mapM fun i =>
              p.byte shared init { space := as, alloc := al, off := j * n + i }).toArray
          -- the element at each index (an `ite` chain, 0 when none matches: the obligation
          -- excludes it)
          let (hitOf, more) ← gatherSel n cnt x
          let acc ← (List.range cnt).foldlM (fun acc jj => do
            let j := cnt - 1 - jj
            dm (·.ite (8 * n) (← hitOf j) (← word j) acc)) (Arg.imm 0)
          let v ← mk acc
          let (r, rc) ← gatherReads p as al n cnt hitOf
          exploreUntil c L shared init stop fuel
            { p with obls := p.obls ++ more, reads := r, rcond := rc,
                     th := { th with regs := th.regs.setIfInBounds dst v } }
      | none =>
        let some n := codecSize c.L ty | throw "load of an unsupported type"
        match off with
        | .imm o =>
          if o ≥ 2 ^ 63 then return #[pathFault p "load at a negative offset"]
          if o + n > S then return #[pathFault p "load out of bounds"]
          let ls := (Array.range n).map fun i => ({ space := as, alloc := al, off := o + i } : Loc)
          let bs := (← ls.toList.mapM (p.byte shared init)).toArray
          let v ← decodeBytes c.L ty bs
          let (r, rc) := addConstReads ls p.reads p.rcond
          exploreUntil c L shared init stop fuel
            { p with reads := r, rcond := rc, th := { th with regs := th.regs.setIfInBounds dst v } }
        | x =>
          if S < n then return #[pathFault p "load out of bounds"]
          let cnt := S / n
          let (hitOf, more) ← gatherSel n cnt x
          let bs ← gatherBytes (fun off => p.byte shared init { space := as, alloc := al, off }) n cnt hitOf
          let v ← decodeBytes c.L ty bs
          let (r, rc) ← gatherReads p as al n cnt hitOf
          exploreUntil c L shared init stop fuel
            { p with obls := p.obls ++ more, reads := r, rcond := rc,
                     th := { th with regs := th.regs.setIfInBounds dst v } }
    | .store ty v ptr th =>
      let .ptr as al off := ptr | throw "store address"
      unless 0 < as && as ≤ 3 do throw "store address space"
      if as == 2 then return #[pathFault p "write to read-only constant memory"]
      let some S := L.sizes.get? (as, al) | throw "store to an unknown allocation"
      match scalarOf ty with
      | some (n, _) =>
        match off with
        | .imm o =>
          if o ≥ 2 ^ 63 then return #[pathFault p "store at a negative offset"]
          if o + n > S then return #[pathFault p "store out of bounds"]
          let bs ← storeBytes ty v n
          let (w, wo, wc) := (List.range n).foldl (fun (w, wo, wc) i =>
            let l : Loc := { space := as, alloc := al, off := o + i }
            (w.insert l bs[i]!, if w.contains l then wo else wo.push l, wc.insert l (.imm 1)))
            (p.writes, p.worder, p.wcond)
          exploreUntil c L shared init stop fuel { p with th, writes := w, worder := wo, wcond := wc }
        | x =>
          if S < n then return #[pathFault p "store out of bounds"]
          let bs ← storeBytes ty v n
          let cnt := S / n
          let (hitOf, more) ← selOf "store" n cnt x
          let (w, wo, wc) ← scatterStore shared init p bs as al n cnt hitOf
          exploreUntil c L shared init stop fuel
            { p with th, obls := p.obls ++ more, writes := w, worder := wo, wcond := wc }
      | none =>
        let some n := codecSize c.L ty | throw "store of an unsupported type"
        match off with
        | .imm o =>
          if o ≥ 2 ^ 63 then return #[pathFault p "store at a negative offset"]
          if o + n > S then return #[pathFault p "store out of bounds"]
          let bs ← encodeBytes c.L ty v n
          let (w, wo, wc) := (List.range n).foldl (fun (w, wo, wc) i =>
            let l : Loc := { space := as, alloc := al, off := o + i }
            (w.insert l bs[i]!, if w.contains l then wo else wo.push l, wc.insert l (.imm 1)))
            (p.writes, p.worder, p.wcond)
          exploreUntil c L shared init stop fuel { p with th, writes := w, worder := wo, wcond := wc }
        | x =>
          if S < n then return #[pathFault p "store out of bounds"]
          let bs ← encodeBytes c.L ty v n
          let cnt := S / n
          let (hitOf, more) ← selOf "store" n cnt x
          let (w, wo, wc) ← scatterStore shared init p bs as al n cnt hitOf
          exploreUntil c L shared init stop fuel
            { p with th, obls := p.obls ++ more, writes := w, worder := wo, wcond := wc }

/-- Explore thread state `p` to the end of the interval. -/
def explore (c : Code) (L : Launch) (shared : Std.HashMap Loc Arg)
    (init : Loc → DM Arg) (fuel : Nat) (p : Path) : DM (Array (Path × PEnd)) :=
  exploreUntil c L shared init none fuel p

/-- One thread's interval, its paths merged. -/
structure TSum where
  /-- Where the thread stopped (`fault` if every path faulted). -/
  endAt : PEnd
  /-- The thread after the barrier (registers merged). -/
  th : STh
  writes : Array (Loc × Arg)
  reads : Std.HashSet Loc
  wset : Std.HashSet Loc
  /-- Condition under which this thread actually wrote each byte in `wset`. -/
  wcond : Std.HashMap Loc Arg := {}
  /-- Condition under which this thread actually read each byte in `reads`. -/
  rcond : Std.HashMap Loc Arg := {}
  regions : Array (Nat × Nat)
  /-- Obligations, each under its path's condition. -/
  obls : Array (Arg × String)
  /-- Effective `mem_flags` of the barrier that terminated this interval (bitwise AND across paths). -/
  barFlags : Nat := 3
  deriving Inhabited

/-- What `merge` gathers from the paths: obligations (under their path conditions), footprints,
the live paths with their conditions, collective operands (parallel to `live`), and where they stop. -/
structure MAcc where
  obls : Array (Arg × String) := #[]
  reads : Std.HashSet Loc := {}
  wset : Std.HashSet Loc := {}
  regions : Array (Nat × Nat) := #[]
  live : Array (Path × Arg) := #[]
  collArgs : Array (Array SV) := #[]
  stop : Option PEnd := none

def mergeOne (acc : MAcc) (pe : Path × PEnd) : DM MAcc := do
  let (p, e) := pe
  let pc ← dm (·.all p.conds.toList)
  let obls ← p.obls.toList.foldlM (fun obls (o, why) => do
    pure (obls.push (← dm (·.imp pc o), why))) acc.obls
  let reads := p.reads.fold (·.insert ·) acc.reads
  let wset := p.worder.foldl (·.insert ·) acc.wset
  let regions := acc.regions ++ p.regions
  match e with
  | .fault why =>
    pure { acc with obls := obls.push (← dm (·.not1 pc), why), reads, wset, regions }
  | e =>
    let stop ← match acc.stop with
      | none => pure (some e)
      | some e0 => if e0.sameStop e then pure (some e0) else throw "paths of a thread stop at different places"
    let ca := match e with | .coll _ _ _ args _ _ => args | _ => #[]
    pure { obls, reads, wset, regions, live := acc.live.push (p, pc),
           collArgs := acc.collArgs.push ca, stop }

def merge (shared : Std.HashMap Loc Arg) (init : Loc → DM Arg) (ps : Array (Path × PEnd)) : DM TSum := do
  let a ← ps.toList.foldlM mergeOne {}
  let stuck : TSum :=
    { endAt := .fault "every path faults", th := default, writes := #[]
      reads := a.reads, wset := a.wset, regions := a.regions, obls := a.obls }
  let some endAt := a.stop | return stuck
  let live := a.live
  let cs := live.map (·.2)
  let th ← mergeTh endAt cs live
  let endAt ← match endAt with
    | .coll site prio coll args0 dst pc => do
      let margs ← (List.range args0.size).mapM fun k =>
        mergeSV cs (a.collArgs.map fun xs => xs.getD k .unset)
      pure (.coll site prio coll margs.toArray dst pc)
    | e => pure e
  -- written bytes: each live path's value, or the byte as it was
  let worder := writeOrder live
  let writes ← worder.toList.mapM fun l => do
    let vs ← live.toList.mapM fun (p, _) => p.byte shared init l
    pure (l, ← chain 8 cs vs.toArray)
  let wcond ← worder.toList.foldlM (fun (wc : Std.HashMap Loc Arg) l => do
    let wcs := live.map fun (p, _) => p.wcond.getD l (.imm 0)
    let g ← if wcs.all (· == .imm 1) then pure (.imm 1) else chain 1 cs wcs
    pure (wc.insert l g)) {}
  let rcond ← a.reads.toList.foldlM (fun (rc : Std.HashMap Loc Arg) l => do
    let rcs := live.map fun (p, _) => p.rcond.getD l (.imm 0)
    let g ← if rcs.all (· == .imm 1) then pure (.imm 1) else chain 1 cs rcs
    pure (rc.insert l g)) {}
  let barFlags := live.foldl (fun acc (p, _) => acc &&& p.barFlags) 3
  pure { endAt, th, writes := writes.toArray
         reads := a.reads, wset := a.wset, wcond, rcond, regions := a.regions, obls := a.obls,
         barFlags }

/-- Accumulator for write-write conflict checking across threads `0 .. k-1`. -/
structure WWAcc where
  seen : Std.HashMap Loc (Arg × Nat) := {}
  writers : Std.HashMap Loc (Array (Nat × Arg)) := {}
  regWriters : Std.HashMap (Nat × Nat) (Array (Loc × Nat × Arg)) := {}
  obls : Array (Arg × String) := #[]

/-- Register thread `j`'s writes into `acc`, emitting symbolic non-overlap obligations when a byte
may be written by another thread (or throwing immediately when both writes are unconditional).
`seen0` is frozen before thread `j` so every entry in it belongs to a thread `< j`. -/
def raceWWThread (sums : Array TSum) (acc : WWAcc) (j : Nat) : DM WWAcc := do
  let seen0 := acc.seen
  sums[j]!.wset.toList.foldlM (fun acc l => do
    let g := sums[j]!.wcond.getD l (.imm 0)
    if g == .imm 0 then pure acc
    else
      let (seen', obls') ← match seen0.get? l with
        | none => pure (acc.seen.insert l (g, j), acc.obls)
        | some (prev, i) =>
          if prev == .imm 1 && g == .imm 1 then
            throw s!"possible race on byte {l.off} of allocation {l.alloc} (threads {i} and {j})"
          else
            let both ← dm (·.and1 prev g)
            let ok ← dm (·.not1 both)
            let u ← dm (·.or1 prev g)
            pure (acc.seen.insert l (u, i),
              acc.obls.push (ok, s!"possible race on byte {l.off} of allocation {l.alloc} (threads {i} and {j})"))
      let ws := (acc.writers.getD l #[]).push (j, g)
      let rws := (acc.regWriters.getD (l.space, l.alloc) #[]).push (l, j, g)
      pure { seen := seen', writers := acc.writers.insert l ws,
             regWriters := acc.regWriters.insert (l.space, l.alloc) rws, obls := obls' }) acc

/-- Check one writer `(i, gi)` of `l` against a reader in thread `j` with read guard `rj`. -/
def raceWRCheck (l : Loc) (j : Nat) (rj : Arg) (obls : Array (Arg × String)) (w : Nat × Arg) :
    DM (Array (Arg × String)) := do
  let (i, gi) := w
  if i == j || gi == .imm 0 || rj == .imm 0 then pure obls
  else if gi == .imm 1 && rj == .imm 1 then
    throw s!"possible race on byte {l.off} of allocation {l.alloc} (threads {i} and {j})"
  else if rj == .imm 1 then
    let ok ← dm (·.not1 gi)
    pure (obls.push (ok, s!"possible race on byte {l.off} of allocation {l.alloc} (threads {i} and {j})"))
  else if gi == .imm 1 then
    let ok ← dm (·.not1 rj)
    pure (obls.push (ok, s!"possible race on byte {l.off} of allocation {l.alloc} (threads {i} and {j})"))
  else
    let both ← dm (·.and1 gi rj)
    let ok ← dm (·.not1 both)
    pure (obls.push (ok, s!"possible race on byte {l.off} of allocation {l.alloc} (threads {i} and {j})"))

/-- The race check of one interval (`SeqDRF` on the footprints): unconditional conflicts fail
immediately; conditional (symbolic-scatter / symbolic-gather) conflicts become non-overlap
obligations. -/
def raceCheck (sums : Array TSum) : DM (Array (Arg × String)) := do
  let ww ← (List.range sums.size).foldlM (raceWWThread sums) {}
  (List.range sums.size).foldlM (fun obls j => do
    let obls ← sums[j]!.reads.toList.foldlM (fun obls l =>
      (ww.writers.getD l #[]).toList.foldlM (raceWRCheck l j (sums[j]!.rcond.getD l (.imm 0))) obls) obls
    sums[j]!.regions.toList.foldlM (fun obls (as, al) =>
      (ww.regWriters.getD (as, al) #[]).toList.foldlM (fun obls (l, i, gi) =>
        raceWRCheck l j (.imm 1) obls (i, gi)) obls) obls) ww.obls

/-- Disjunctively merge per-byte guards from `src` into `dst` across `ls`. -/
def mergeCondMap (ls : List Loc) (src dst : Std.HashMap Loc Arg) : DM (Std.HashMap Loc Arg) :=
  ls.foldlM (fun (acc : Std.HashMap Loc Arg) l => do
    let g := src.getD l (.imm 0)
    match acc.get? l with
    | some g0 =>
      if g0 == .imm 1 || g == .imm 1 then pure (acc.insert l (.imm 1))
      else if g == .imm 0 then pure acc
      else if g0 == .imm 0 then pure (acc.insert l g)
      else pure (acc.insert l (← dm (·.or1 g0 g)))
    | none => pure (acc.insert l g)) dst

/-- The bytes a run reads and writes, over all its intervals, with per-byte symbolic guards. -/
structure Fp where
  reads : Std.HashSet Loc := {}
  writes : Std.HashSet Loc := {}
  wcond : Std.HashMap Loc Arg := {}
  rcond : Std.HashMap Loc Arg := {}
  regions : Array (Nat × Nat) := #[]
  deriving Inhabited

/-- `fp` with the footprints and per-byte guards of an interval's threads added. -/
def Fp.addM (fp : Fp) (sums : Array TSum) : DM Fp :=
  sums.toList.foldlM (fun fp s => do
    let wcond ← mergeCondMap s.wset.toList s.wcond fp.wcond
    let rcond ← mergeCondMap s.reads.toList s.rcond fp.rcond
    pure { reads := s.reads.fold (fun r l => r.insert l) fp.reads
           writes := s.wset.fold (fun w l => w.insert l) fp.writes
           wcond, rcond
           regions := fp.regions ++ s.regions }) fp

/-- The result of a symbolic run of a threadgroup. -/
structure GRes where
  /-- Shared memory at the end: the bytes written (the others are their input nodes). -/
  mem : Std.HashMap Loc Arg
  obls : Array (Arg × String)
  intervals : Nat
  /-- Threads whose every path faults in the last interval (the run stopped there). -/
  stuck : Bool := false
  /-- Whether any SIMD-group collective fired during the run. -/
  usedColl : Bool := false
  /-- The bytes the run read and wrote. -/
  fp : Fp := {}

/-- One interval: every thread explored and merged in order, each on the bytes the earlier
ones wrote. -/
def runInterval (c : Code) (L : Launch) (initByte : Loc → DM Arg) (ths : Array STh)
    (shared : Std.HashMap Loc Arg) (obls : Array (Arg × String)) :
    DM (Array TSum × Std.HashMap Loc Arg × Array (Arg × String)) :=
  ths.toList.foldlM (fun (sums, shared, obls) th => do
    let ps ← explore c L shared initByte (L.cap + 2) { th }
    let s ← merge shared initByte ps
    let shared := s.writes.foldl (fun sh (l, a) => sh.insert l a) shared
    pure (sums.push s, shared, obls ++ s.obls)) (#[], shared, obls)

/-- Accumulate a thread's footprints from sub-round `cur` on top of earlier sub-rounds `prev`
within the same barrier interval. -/
def combineTSum (prev cur : TSum) : DM TSum := do
  let reads := cur.reads.fold (·.insert ·) prev.reads
  let wset := cur.wset.fold (·.insert ·) prev.wset
  let wcond ← mergeCondMap cur.wset.toList cur.wcond prev.wcond
  let rcond ← mergeCondMap cur.reads.toList cur.rcond prev.rcond
  pure { cur with reads, wset, wcond, rcond, regions := prev.regions ++ cur.regions }

/-- Find the collective `(site, coll)` waiting in SIMD group `g` (`base = g * SIMD`, `lim` lanes),
verifying that every lane is either `.done` or waiting at the same `(site, coll)`. Returns `none`
when no lane in `g` is waiting at a collective. -/
def groupCollSpec (sums : Array TSum) (base lim : Nat) :
    DM (Option (Nat × Group.Coll)) := do
  let spec ← (List.range lim).foldlM (fun spec l =>
    match sums[base + l]!.endAt with
    | .coll site _ coll _ _ _ =>
      match spec with
      | none => pure (some (site, coll))
      | some (s0, c0) =>
        if site == s0 && coll == c0 then pure (some (s0, c0))
        else throw "lanes of a SIMD group wait at different collectives"
    | _ => pure spec) none
  match spec with
  | none => pure none
  | some (s0, c0) =>
    let ok := (List.range lim).all fun l =>
      match sums[base + l]!.endAt with
      | .coll site _ coll _ _ _ => site == s0 && coll == c0
      | .done => true
      | _ => false
    if ok then pure (some (s0, c0))
    else throw "lanes of a SIMD group diverge at a collective"

/-- Fire SIMD group `g` if any of its lanes is waiting at a collective: every lane of `g` must
either be `.done` or waiting at the same `(site, coll)`. Returns the resumed `(thread, state)`
pairs and updated obligations. -/
def fireCollGroup (sums : Array TSum) (g : Nat) (obls : Array (Arg × String)) :
    DM (Array (Nat × STh) × Array (Arg × String)) := do
  let base := g * Group.SIMD
  let lim := min Group.SIMD (sums.size - base)
  let some (_, coll0) ← groupCollSpec sums base lim | return (#[], obls)
  let act : Array (Option (Array SV)) :=
    (Array.range Group.SIMD).map fun l =>
      if l < lim then
        match sums[base + l]!.endAt with
        | .coll _ _ _ args _ _ => some args
        | _ => none
      else none
  let (outs, obls) ← runSM (symCombine coll0 act) obls
  let resumed : Array (Nat × STh) :=
    (List.range lim).foldl (fun acc l =>
      let j := base + l
      match sums[j]!.endAt with
      | .coll _ _ _ _ dst _ =>
        let th := sums[j]!.th
        let th' := match dst with
          | some r => { th with regs := th.regs.setIfInBounds r outs[l]! }
          | none => th
        acc.push (j, th')
      | _ => acc) #[]
  pure (resumed, obls)

/-- Fire every SIMD group with a lane waiting at a collective. -/
def fireCollGroups (sums : Array TSum) (obls : Array (Arg × String)) :
    DM (Array (Nat × STh) × Array (Arg × String)) :=
  let ng := (sums.size + Group.SIMD - 1) / Group.SIMD
  (List.range ng).foldlM (fun (acc, obls) g => do
    let (r, obls) ← fireCollGroup sums g obls
    pure (acc ++ r, obls)) (#[], obls)

/-- Re-run the threads resumed by a collective round, accumulating their footprints into `sums`. -/
def runSubRound (c : Code) (L : Launch) (initByte : Loc → DM Arg) (active : Array (Nat × STh))
    (sums : Array TSum) (shared : Std.HashMap Loc Arg) (obls : Array (Arg × String)) :
    DM (Array TSum × Std.HashMap Loc Arg × Array (Arg × String)) :=
  active.toList.foldlM (fun (sums, shared, obls) (j, th) => do
    let ps ← explore c L shared initByte (L.cap + 2) { th }
    let s ← merge shared initByte ps
    let shared := s.writes.foldl (fun sh (l, a) => sh.insert l a) shared
    let s' ← combineTSum sums[j]! s
    pure (sums.set! j s', shared, obls ++ s.obls)) (sums, shared, obls)

/-- Resolve all SIMD-group collective rounds inside one barrier interval, keeping per-thread
footprints accumulated across rounds for the interval's `raceCheck`. -/
def runEpochLoop (c : Code) (L : Launch) (initByte : Loc → DM Arg) :
    Nat → Array TSum → Std.HashMap Loc Arg → Array (Arg × String) → Bool →
    DM (Array TSum × Std.HashMap Loc Arg × Array (Arg × String) × Bool)
  | 0, _, _, _, _ => throw "too many collective rounds"
  | fuel + 1, sums, shared, obls, usedColl => do
    if sums.any (·.endAt matches .fault _) then
      return (sums, shared, obls, usedColl)
    if !sums.any (·.endAt matches .coll ..) then
      return (sums, shared, obls, usedColl)
    let (active, obls) ← fireCollGroups sums obls
    let (sums, shared, obls) ← runSubRound c L initByte active sums shared obls
    runEpochLoop c L initByte fuel sums shared obls true

/-- Run threads `ths` (one threadgroup, or the whole grid when there is no barrier or collective)
interval by interval, at most `fuel` intervals; `iv` intervals are done, with footprints `fp`. -/
def runFrom (c : Code) (L : Launch) (initByte : Loc → DM Arg) :
    Nat → Nat → Array STh → Std.HashMap Loc Arg → Array (Arg × String) → Fp → Bool → DM GRes
  | 0, _, _, _, _, _, _ => throw "too many barrier intervals"
  | fuel + 1, iv, ths, shared, obls, fp, usedColl => do
    let (sums, shared, obls) ← runInterval c L initByte ths shared obls
    let (sums, shared, obls, usedColl) ←
      runEpochLoop c L initByte (L.cap + 1) sums shared obls usedColl
    if sums.any (·.endAt matches .fault _) then
      let fp ← fp.addM sums
      return { mem := shared, obls, intervals := iv + 1, stuck := true, usedColl, fp }
    let robs ← raceCheck sums
    let obls := obls ++ robs
    let fp ← fp.addM sums
    if sums.all (·.endAt == .done) then
      return { mem := shared, obls, intervals := iv + 1, usedColl, fp }
    match sums[0]?.map (·.endAt) with
    | some (e@(PEnd.barrier ..)) =>
      unless sums.all (·.endAt == e) do throw "threads wait at different barriers or returned"
      runFrom c L initByte fuel (iv + 1) (sums.map (·.th)) shared obls fp usedColl
    | _ => throw "threads wait at different barriers or returned"

def runGroup (c : Code) (L : Launch) (initByte : Loc → DM Arg) (init : Array STh) : DM GRes :=
  runFrom c L initByte L.maxIntervals 0 init {} #[] {} false

/-- Whether an access at `l` remains unsynchronised across a barrier with `mem_flags = flags`:
addrspace 1 (`device`) is synchronised iff `(flags &&& 1) != 0`;
addrspace 3 (`threadgroup`) is synchronised iff `(flags &&& 2) != 0`. -/
def keepUnsyncLoc (flags : Nat) (l : Loc) : Bool :=
  (l.space == 1 && (flags &&& 1) == 0) || (l.space == 3 && (flags &&& 2) == 0)

/-- Whether an access in address space `sp` remains unsynchronised across a barrier with
`mem_flags = flags`. -/
def keepUnsyncSpace (flags sp : Nat) : Bool :=
  (sp == 1 && (flags &&& 1) == 0) || (sp == 3 && (flags &&& 2) == 0)

/-- Retain only the accesses of `s` that a barrier with `mem_flags = flags` does NOT
synchronise (`space == 1` when bit 0 is clear, `space == 3` when bit 1 is clear). -/
def TSum.retainUnsync (flags : Nat) (s : TSum) : TSum :=
  { endAt := .done
    th := default
    writes := #[]
    reads := s.reads.filter (keepUnsyncLoc flags)
    wset := s.wset.filter (keepUnsyncLoc flags)
    wcond := s.wcond.filter fun l _ => keepUnsyncLoc flags l
    rcond := s.rcond.filter fun l _ => keepUnsyncLoc flags l
    regions := s.regions.filter fun (sp, _) => keepUnsyncSpace flags sp
    obls := #[]
    barFlags := 3 }

/-- Combine carried unsynchronised accesses from prior intervals (if any) with the current
interval's per-thread summaries `sums`. When `carried` is empty (interval 0 or after a full
`mem_device | mem_threadgroup` barrier), returns `sums` unchanged. -/
def carrySums (carried sums : Array TSum) : DM (Array TSum) :=
  if carried.isEmpty then pure sums
  else
    (List.range sums.size).foldlM (fun acc j => do
      if j < carried.size then
        let s' ← combineTSum carried[j]! sums[j]!
        pure (acc.push s')
      else
        pure (acc.push sums[j]!)) (Array.mkEmpty sums.size)

/-- Run threads `ths` interval by interval while enforcing Metal barrier `mem_flags`:
a barrier clears `addrspace 1` (`device`) accesses only when `(flags &&& 1) != 0` and
clears `addrspace 3` (`threadgroup`) accesses only when `(flags &&& 2) != 0`. Any prior
unsynchronised accesses stay live in `carried` and are included in subsequent `raceCheck` calls. -/
def runFromFlags (c : Code) (L : Launch) (initByte : Loc → DM Arg) :
    Nat → Nat → Array STh → Std.HashMap Loc Arg → Array (Arg × String) → Fp → Bool →
    Array TSum → DM GRes
  | 0, _, _, _, _, _, _, _ => throw "too many barrier intervals"
  | fuel + 1, iv, ths, shared, obls, fp, usedColl, carried => do
    let (sums, shared, obls) ← runInterval c L initByte ths shared obls
    let (sums, shared, obls, usedColl) ←
      runEpochLoop c L initByte (L.cap + 1) sums shared obls usedColl
    if sums.any (·.endAt matches .fault _) then
      let fp ← fp.addM sums
      return { mem := shared, obls, intervals := iv + 1, stuck := true, usedColl, fp }
    let checked ← carrySums carried sums
    let robs ← raceCheck checked
    let obls := obls ++ robs
    let fp ← fp.addM sums
    if sums.all (·.endAt == .done) then
      return { mem := shared, obls, intervals := iv + 1, usedColl, fp }
    match sums[0]?.map (·.endAt) with
    | some (e@(PEnd.barrier ..)) =>
      unless sums.all (·.endAt == e) do throw "threads wait at different barriers or returned"
      let effFlags := sums.foldl (fun acc s => acc &&& s.barFlags) 3
      let nextCarry : Array TSum :=
        if (effFlags &&& 3) == 3 then #[] else checked.map (·.retainUnsync effFlags)
      runFromFlags c L initByte fuel (iv + 1) (sums.map (·.th)) shared obls fp usedColl nextCarry
    | _ => throw "threads wait at different barriers or returned"

def runGroupFlags (c : Code) (L : Launch) (initByte : Loc → DM Arg) (init : Array STh) : DM GRes :=
  runFromFlags c L initByte L.maxIntervals 0 init {} #[] {} false #[]

end AIRLean.Prove
