import AIRLean.Prove.FloatBV
import AIRLean.Sem.Concrete
import AIRLean.Sem.GroupEval
import Std.Data.HashSet

/-!
# Symbolic evaluation of one thread

`step` runs one instruction of the program `Sem.Eval.prepare` made, as `Sem.Eval.step` does with
`Sem.Concrete.ops`, on symbolic values (`SV`, nodes of a `Dag`): the same prepared code, the same
register numbering and phi moves, the same step count. Where the concrete step would make
poison or fault (signed overflow under `nsw`, a shift by the width or more, division by zero,
an access out of bounds), the symbolic step records an **obligation**, a 1-bit node that must be
1 for the step to have the value given (`Path.obls`). A program a symbolic step does not model
gives `unsupported` (the prove run answers UNKNOWN), never a guess:
* integer operations, comparisons, casts, `select`, `freeze` of non-poison, `getelementptr`,
  vector and aggregate values (`extractelement`, `insertelement`, `shufflevector`, `extractvalue`,
  `insertvalue`, lane-wise ops/casts/intrinsics, vector/scalar `bitcast`);
* float arithmetic, comparisons and conversions of `Sem.Float` as opaque nodes (`Opq`), unless
  the evaluator marks the instruction approximate (`PI.note`);
* loads and stores of scalars, vectors, and aggregates in shared and private (`alloca`) memory,
  `llvm.lifetime.{start,end}`, `llvm.memset`/`memcpy`/`memmove`, helper calls, pointer `icmp`,
  symbolic `switch`, threadgroup barriers, deterministic SIMD-group collectives, branches, `ret`;
* not: atomics, generic pointers, pointer-integer casts, approximate float ops, `double`,
  undef and poison constants.
-/

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval

/-- A symbolic value: an integer (a `w`-bit node), a float (a `k.bits`-bit node holding the
exact low-bit pattern of `Val.flt k`), a pointer (address space, allocation, a 64-bit offset node
read signed), a vector of symbolic values, an aggregate (struct/array) of symbolic values, or a
register not yet written. -/
inductive SV where
  | int (w : Nat) (a : Arg)
  | flt (k : FKind) (a : Arg)
  | ptr (as alloc : Nat) (off : Arg)
  | vec (es : List SV)
  | agg (fs : List SV)
  | unset
  deriving Inhabited, Repr

/-- Structural equality on `SV` (total, unlike derived `BEq` on a nested inductive). -/
def SV.beq : SV → SV → Bool
  | .int w1 a1, .int w2 a2 => w1 == w2 && a1 == a2
  | .flt k1 a1, .flt k2 a2 => k1 == k2 && a1 == a2
  | .ptr s1 l1 o1, .ptr s2 l2 o2 => s1 == s2 && l1 == l2 && o1 == o2
  | .vec xs, .vec ys => beqList xs ys
  | .agg xs, .agg ys => beqList xs ys
  | .unset, .unset => true
  | _, _ => false
where
  beqList : List SV → List SV → Bool
    | [], [] => true
    | x :: xs, y :: ys => SV.beq x y && beqList xs ys
    | _, _ => false

instance : BEq SV := ⟨SV.beq⟩

/-- A 64-bit two's complement offset as a natural number (`none` outside the signed range). -/
def offImm (o : Int) : Option Nat :=
  if -(2 ^ 63 : Int) ≤ o ∧ o < 2 ^ 63 then some (o % (2 ^ 64 : Int)).toNat else none

/-- A constant operand of the prepared program. -/
def SV.ofVal : Val → Option SV
  | .int w b => if 0 < w ∧ w ≤ 64 ∧ b.toNat < 2 ^ w then some (.int w (.imm b.toNat)) else none
  | .flt k b => if b.toNat < 2 ^ k.bits then some (.flt k (.imm b.toNat)) else none
  | .ptr as p => (offImm p.off).map (.ptr as p.alloc <| .imm ·)
  | .vec es => (ofValList es.toList).map .vec
  | .agg fs => (ofValList fs.toList).map .agg
  | .poison _ | .undef _ => some .unset
  | _ => none
where
  ofValList : List Val → Option (List SV)
    | [] => some []
    | v :: vs => do
      let s ← SV.ofVal v
      let ss ← ofValList vs
      pure (s :: ss)

/-- Does `v` contain any pointer value (directly or nested inside a vector/aggregate)? -/
def SV.hasPtr : SV → Bool
  | .ptr .. => true
  | .vec es => hasPtrList es
  | .agg fs => hasPtrList fs
  | _ => false
where
  hasPtrList : List SV → Bool
    | [] => false
    | v :: vs => v.hasPtr || hasPtrList vs

/-- Does `v` contain `.unset` anywhere? -/
def SV.hasUnset : SV → Bool
  | .unset => true
  | .vec es => hasUnsetList es
  | .agg fs => hasUnsetList fs
  | _ => false
where
  hasUnsetList : List SV → Bool
    | [] => false
    | v :: vs => v.hasUnset || hasUnsetList vs

/-- One thread-private `alloca` allocation in the symbolic state. -/
structure SAlloc where
  size : Nat
  live : Bool := true
  bytes : Std.HashMap Nat Arg := {}
  /-- Byte offsets guaranteed to be initialised (`stInit`). -/
  init : Std.HashSet Nat := {}
  deriving Inhabited

/-- Symbolic thread-private memory (`Concrete.Priv`): allocation `i` has id `base + i`. -/
structure SPriv where
  base : Nat := 0
  allocs : Array SAlloc := #[]
  deriving Inhabited

def SPriv.alloc (sp : SPriv) (sz : Nat) : SPriv × Nat :=
  ({ sp with allocs := sp.allocs.push { size := sz, live := true, bytes := {}, init := {} } },
    sp.base + sp.allocs.size)

def SPriv.setLive (sp : SPriv) (al : Nat) (lv : Bool) : SPriv :=
  if sp.base ≤ al ∧ al < sp.base + sp.allocs.size then
    let k := al - sp.base
    { sp with allocs := sp.allocs.modify k fun a => { a with live := lv } }
  else sp

/-- `llvm.lifetime.start` on `[off, off + n)` of private allocation `al`: mark live and clear
cached bytes and initialisation bits in the restarted range (`Concrete.lifetime`). -/
def SPriv.startLife (sp : SPriv) (al off n : Nat) : SPriv :=
  if sp.base ≤ al ∧ al < sp.base + sp.allocs.size then
    let k := al - sp.base
    { sp with allocs := sp.allocs.modify k fun a =>
        let bytes := (List.range n).foldl (fun (m : Std.HashMap Nat Arg) i => m.erase (off + i)) a.bytes
        let init := (List.range n).foldl (fun (s : Std.HashSet Nat) i => s.erase (off + i)) a.init
        { a with live := true, bytes, init } }
  else sp

def SPriv.setBytes (sp : SPriv) (al : Nat) (bytes : Std.HashMap Nat Arg)
    (init : Std.HashSet Nat) : SPriv :=
  let k := al - sp.base
  { sp with allocs := sp.allocs.set! k { sp.allocs[k]! with bytes, init } }

/-- A saved caller frame on the symbolic call stack (`Eval.Frame`). -/
structure SFrame where
  fn : Nat
  pc : Nat
  regs : Array SV
  allocs : List Nat := []
  rdst : Nat := 0
  deriving Inhabited

/-- A symbolic thread between steps. -/
structure STh where
  fn : Nat := 0
  pc : Nat
  regs : Array SV
  allocs : List Nat := []
  rdst : Nat := 0
  stack : List SFrame := []
  depth : Nat := 0
  steps : Nat
  priv : SPriv := {}
  /-- Thread's SIMD lane (`tidx % 32`), used by `simdgroup_matrix_8x8` intrinsics. -/
  lane : Nat := 0
  deriving Inhabited

/-- What one step did. -/
inductive SOut where
  | next (th : STh)
  /-- A conditional branch on a non-constant 1-bit node: the thread after each edge. -/
  | branch (c : Arg) (t f : STh)
  /-- A symbolic `switch`: ordered `(matchCondition, targetThread)` arms and default target. -/
  | switch (cases : Array (Arg × STh)) (dflt : STh)
  /-- A shared-memory request (`load`: the loaded value goes to register `dst`). -/
  | load (ty : Ty) (p : SV) (dst : Nat) (th : STh)
  | store (ty : Ty) (v p : SV) (th : STh)
  /-- A thread-private memory access (resolved in `explore` with `selOf` for symbolic offsets). -/
  | pload (ty : Ty) (p : SV) (dst : Nat) (th : STh)
  | pstore (ty : Ty) (v p : SV) (th : STh)
  /-- `llvm.memset` of `n > 0` bytes (private or shared). -/
  | memset (v : Arg) (p : SV) (n : Nat) (th : STh)
  /-- `llvm.memcpy` / `llvm.memmove` of `n > 0` bytes (private and/or shared). -/
  | memcpy (dst src : SV) (n : Nat) (th : STh)
  /-- A SIMD-group collective (`air.simd_*`, `air.quad_*`, `simdgroup_barrier`). -/
  | coll (site prio : Nat) (c : Group.Coll) (args : Array SV) (dst : Option Nat) (th : STh)
  /-- `air.simdgroup_matrix_8x8_load` of a lane's two elements from shared memory. -/
  | matLoad (ety : Ty) (n : Nat) (p0 p1 : SV) (dst : Nat) (th : STh)
  /-- `air.simdgroup_matrix_8x8_store` of a lane's two elements to shared memory. -/
  | matStore (ety : Ty) (v0 v1 p0 p1 : SV) (th : STh)
  | barrier (prio line : Nat) (th : STh) (memFlags : Nat := 3)
  | done
  /-- The concrete step faults on every input that reaches it. -/
  | fault (why : String)
  deriving Inhabited

/-- The state of a symbolic run: the DAG and the obligations of the current path. -/
structure SS where
  dag : Dag
  obls : Array (Arg × String) := #[]
  deriving Inhabited

abbrev SM := StateT SS (Except String)

def unsup {α : Type} (why : String) : SM α := throw why

def liftD (f : Dag → Dag × Arg) : SM Arg :=
  modifyGet fun s =>
    -- the DAG taken out of the state first, so that `f` extends it in place
    let dag := s.dag
    let s := { s with dag := default }
    let (d, a) := f dag
    (a, { s with dag := d })

/-- Record an obligation (dropped when it is the constant 1). -/
def oblige (a : Arg) (why : String) : SM Unit :=
  match a with
  | .imm 1 => pure ()
  | _ => modify fun s => { s with obls := s.obls.push (a, why) }

def node (n : Node) : SM Arg := liftD (·.node n)
def bin (op : Symb.Op) (w : Nat) (a b : Arg) : SM Arg := liftD (·.bin op w a b)
def cmp (op : Symb.Op) (aw : Nat) (a b : Arg) : SM Arg := liftD (·.cmp op aw a b)
def not1 (a : Arg) : SM Arg := liftD (·.not1 a)
def and1 (a b : Arg) : SM Arg := liftD (·.and1 a b)
def eqN (w : Nat) (a b : Arg) : SM Arg := liftD (·.eq w a b)
def zext (aw w : Nat) (a : Arg) : SM Arg := liftD (·.zext aw w a)
def sext (aw w : Nat) (a : Arg) : SM Arg := liftD (·.sext aw w a)
def extract (aw lo w : Nat) (a : Arg) : SM Arg := liftD (·.extract aw lo w a)
def ite (w : Nat) (c a b : Arg) : SM Arg := liftD (·.ite w c a b)
def opq (o : Opq) (a : Arg) (b : Arg := .imm 0) (c : Arg := .imm 0) : SM Arg :=
  liftD (FloatBV.opq · o a b c)

/-! ## Integer operations -/

/-- `op` with the result widened to `v` bits on both sides equals the widened result: no
overflow (`ext` is `sext` or `zext`). -/
def noOvf (ext : Nat → Nat → Arg → SM Arg) (op : Symb.Op) (w v : Nat) (x y r : Arg) : SM Arg := do
  let xe ← ext w v x
  let ye ← ext w v y
  let re ← ext w v r
  let we ← bin op v xe ye
  eqN v we re

/-- An integer binary operation of `Sem.Int` (`IntSpec`) on `w`-bit nodes, with obligations
for poison and faults. -/
def intBin (op : BinOp) (fl : Flags) (w : Nat) (x y : Arg) : SM Arg := do
  let nsw := fl.contains "nsw"
  let nuw := fl.contains "nuw"
  let exact := fl.contains "exact"
  let shiftOk : SM Unit := do oblige (← cmp .ult w y (.imm w)) "shift by the width or more"
  let nonzero : SM Unit := do oblige (← not1 (← eqN w y (.imm 0))) "division by zero"
  let noSOvf : SM Unit := do
    let a ← eqN w x (.imm (2 ^ (w - 1)))
    let b ← eqN w y (.imm (2 ^ w - 1))
    oblige (← not1 (← and1 a b)) "signed division overflow"
  match op with
  | .add | .sub | .mul =>
    let o : Symb.Op := match op with | .add => .add | .sub => .sub | _ => .mul
    let r ← bin o w x y
    let v := if op == .mul then 2 * w else w + 1
    if nsw then oblige (← noOvf sext o w v x y r) "signed overflow (nsw)"
    if nuw then oblige (← noOvf zext o w v x y r) "unsigned overflow (nuw)"
    pure r
  | .and => bin .and w x y
  | .or => bin .or w x y
  | .xor => bin .xor w x y
  | .shl =>
    shiftOk
    let r ← bin .shl w x y
    if nsw then oblige (← eqN w (← bin .ashr w r y) x) "shl nsw shifts out a bit"
    if nuw then oblige (← eqN w (← bin .lshr w r y) x) "shl nuw shifts out a bit"
    pure r
  | .lshr | .ashr =>
    shiftOk
    let r ← bin (if op == .lshr then .lshr else .ashr) w x y
    if exact then oblige (← eqN w (← bin .shl w r y) x) "exact shift drops a bit"
    pure r
  | .udiv | .urem =>
    nonzero
    if op == .udiv then
      if exact then oblige (← eqN w (← bin .urem w x y) (.imm 0)) "udiv exact with a remainder"
      bin .udiv w x y
    else bin .urem w x y
  | .sdiv | .srem =>
    nonzero
    noSOvf
    if op == .sdiv then
      if exact then oblige (← eqN w (← bin .srem w x y) (.imm 0)) "sdiv exact with a remainder"
      bin .sdiv w x y
    else bin .srem w x y
  | _ => unsup "integer operation"

def icmpN (p : ICmp) (w : Nat) (x y : Arg) : SM Arg := do
  match p with
  | .eq => eqN w x y
  | .ne => not1 (← eqN w x y)
  | .ult => cmp .ult w x y
  | .ule => cmp .ule w x y
  | .ugt => cmp .ult w y x
  | .uge => cmp .ule w y x
  | .slt => cmp .slt w x y
  | .sle => cmp .sle w x y
  | .sgt => cmp .slt w y x
  | .sge => cmp .sle w y x

def okW (w : Nat) : Bool := 0 < w && w ≤ 64

/-! ## One step -/

/-- The prepared program's functions and layout. -/
structure Code where
  fns : Array PFn
  maxDepth : Nat := 256
  sharedAlloc : Nat → Bool := fun _ => false
  /-- The module's layout (GEP offsets, value sizes). -/
  L : Layout
  ftz : Bool

def fetchS (regs : Array SV) : Opnd → SM SV
  | .reg i => pure (regs.getD i .unset)
  | .const v => match SV.ofVal v with
    | some s => pure s
    | none => unsup "a poison, undef, vector or aggregate constant"

def defined (v : SV) : SM SV :=
  if v.hasUnset then unsup "use of a local before its definition" else pure v

def SV.isUnset : SV → Bool
  | .unset => true
  | _ => false

/-- Conditional selection over arbitrary symbolic values (scalars, pointers, vectors, aggregates). -/
def iteSV (c : Arg) : SV → SV → SM SV
  | .int w y, .int w' z => do
    unless w == w' do unsup "select of different widths"
    pure (.int w (← ite w c y z))
  | .flt k y, .flt k' z => do
    unless k == k' do unsup "select of different formats"
    pure (.flt k (← ite k.bits c y z))
  | .ptr as al y, .ptr as' al' z =>
    if as == as' && al == al' then do
      pure (.ptr as al (← ite 64 c y z))
    else match c with
      | .imm v => pure (if v % 2 = 1 then .ptr as al y else .ptr as' al' z)
      | _ => unsup "select of pointers into different allocations"
  | .vec xs, .vec ys => do
    unless xs.length == ys.length do unsup "select of vectors of different lengths"
    pure (.vec (← iteSVList c xs ys))
  | .agg xs, .agg ys => do
    unless xs.length == ys.length do unsup "select of aggregates of different arities"
    pure (.agg (← iteSVList c xs ys))
  | _, _ => unsup "select operands"
where
  iteSVList (c : Arg) : List SV → List SV → SM (List SV)
    | [], [] => pure []
    | x :: xs, y :: ys => do
      let h ← iteSV c x y
      let t ← iteSVList c xs ys
      pure (h :: t)
    | _, _ => unsup "select length mismatch"

/-- Zip two lists of equal length with a monadic binary operation. -/
def zipWithM2 {α β γ : Type} (f : α → β → SM γ) : List α → List β → SM (List γ)
  | [], [] => pure []
  | x :: xs, y :: ys => do
    let h ← f x y
    let t ← zipWithM2 f xs ys
    pure (h :: t)
  | _, _ => unsup "vector operands of different lengths"

/-- Zip three lists of equal length with a monadic ternary operation. -/
def zipWithM3 {α β γ δ : Type} (f : α → β → γ → SM δ) : List α → List β → List γ → SM (List δ)
  | [], [], [] => pure []
  | x :: xs, y :: ys, z :: zs => do
    let h ← f x y z
    let t ← zipWithM3 f xs ys zs
    pure (h :: t)
  | _, _, _ => unsup "vector operands of different lengths"

/-- Extract a nested aggregate field (`Eval.extractVal`). -/
def extractSV : SV → List Nat → SM SV
  | v, [] => pure v
  | .agg fs, i :: is =>
    match fs[i]? with
    | some f => extractSV f is
    | none => unsup "extractvalue index out of range"
  | _, _ :: _ => unsup "extractvalue of a non-aggregate"

/-- Update a nested aggregate field (`Eval.insertVal`). -/
def insertSV : SV → List Nat → SV → SM SV
  | _, [], e => pure e
  | .agg fs, i :: is, e =>
    if h : i < fs.length then do
      let x ← insertSV fs[i] is e
      pure (.agg (fs.set i x))
    else unsup "insertvalue index out of range"
  | _, _ :: _, _ => unsup "insertvalue of a non-aggregate"

/-- Symbolic `shufflevector` mirroring `Eval.shuffleVal` (`sh.sets` fast path and `shuffleValGen`). -/
def shuffleSV (as bs : List SV) (sh : Shuf) : SM (List SV) :=
  if sh.inRange && as.length == sh.n1 && bs.length == sh.n2 then do
    unless sh.sets.all (fun (_, m) => match m with | some k => k < sh.n1 + sh.n2 | none => true) do
      unsup "shufflevector mask out of range"
    let base : Array SV :=
      if sh.keep == 1 then bs.toArray
      else if sh.keep == 2 then as.toArray
      else Array.replicate sh.mask.size .unset
    let out := sh.sets.foldl (fun out (i, m) => out.set! i (match m with
      | some k => if k < sh.n1 then as[k]! else bs[k - sh.n1]!
      | none => .unset)) base
    pure out.toList
  else
    sh.mask.toList.mapM fun
      | some k =>
        if _ : k < as.length then pure as[k]!
        else if _ : k < as.length + bs.length then pure bs[k - as.length]!
        else unsup "shufflevector mask out of range"
      | none => pure .unset

/-- Extract `n` little-endian byte `Arg`s from a `w`-bit `Arg`. -/
def bytesOfSM (aw n : Nat) (x : Arg) : SM (List Arg) :=
  (List.range n).mapM fun i => do
    let lo := 8 * i
    if lo + 8 ≤ aw then extract aw lo 8 x
    else if lo < aw then do
      let k := aw - lo
      zext k 8 (← extract aw lo k x)
    else pure (.imm 0)

/-- Concatenate little-endian byte `Arg`s into a single `(8 * bs.length)`-bit `Arg`. -/
def concatBytesSM : List Arg → SM Arg
  | [] => pure (.imm 0)
  | [b] => pure b
  | b :: rest => do
    let hi ← concatBytesSM rest
    liftD (·.concat (8 * rest.length) (8 * (rest.length + 1)) hi b)

/-- Encode a scalar or vector of scalars into its little-endian bytes for `bitcast`. -/
def encodeFlatSM (L : Layout) (ty : Ty) (x : SV) : SM (List Arg) :=
  match L.resolve ty, x with
  | .int w, .int w' a => do
    unless w == w' && okW w && w % 8 == 0 do unsup "bitcast integer width"
    bytesOfSM w (w / 8) a
  | .float k, .flt k' a => do
    unless k == k' && k != .double do unsup "bitcast float format"
    bytesOfSM k.bits (k.bits / 8) a
  | .vec n e, .vec es => do
    unless es.length == n && n > 0 do unsup "bitcast vector length"
    match L.resolve e with
    | .int w => do
      unless okW w && w % 8 == 0 do unsup "bitcast vector int element width"
      let chunks ← es.mapM fun
        | .int w' a => do
          unless w == w' do unsup "bitcast vector element width"
          bytesOfSM w (w / 8) a
        | _ => unsup "bitcast vector element"
      pure chunks.flatten
    | .float k => do
      unless k != .double do unsup "bitcast vector double element"
      let chunks ← es.mapM fun
        | .flt k' a => do
          unless k == k' do unsup "bitcast vector element format"
          bytesOfSM k.bits (k.bits / 8) a
        | _ => unsup "bitcast vector element"
      pure chunks.flatten
    | _ => unsup "bitcast vector element type"
  | _, _ => unsup "bitcast operand"

/-- Decode little-endian bytes into a scalar or vector of scalars for `bitcast`. -/
def decodeFlatSM (L : Layout) (ty : Ty) (bs : List Arg) : SM SV :=
  match L.resolve ty with
  | .int w => do
    unless okW w && w % 8 == 0 && bs.length == w / 8 do unsup "bitcast target int width"
    pure (.int w (← concatBytesSM bs))
  | .float k => do
    unless k != .double && bs.length == k.bits / 8 do unsup "bitcast target float format"
    pure (.flt k (← concatBytesSM bs))
  | .vec n e => do
    unless n > 0 do unsup "bitcast target vector length"
    match L.resolve e with
    | .int w => do
      unless okW w && w % 8 == 0 && bs.length == n * (w / 8) do unsup "bitcast target vector int width"
      let es ← (List.range n).mapM fun i => do
        let slice := (bs.drop (i * (w / 8))).take (w / 8)
        pure (.int w (← concatBytesSM slice))
      pure (.vec es)
    | .float k => do
      unless k != .double && bs.length == n * (k.bits / 8) do unsup "bitcast target vector float format"
      let es ← (List.range n).mapM fun i => do
        let slice := (bs.drop (i * (k.bits / 8))).take (k.bits / 8)
        pure (.flt k (← concatBytesSM slice))
      pure (.vec es)
    | _ => unsup "bitcast target vector element type"
  | _ => unsup "bitcast target type"

/-- Phi moves in parallel (`Eval.applyMoves`). -/
def movesS (regs : Array SV) (ms : List (Nat × Opnd)) : SM (Array SV) := do
  let vs ← ms.mapM fun (d, s) => do pure (d, ← fetchS regs s)
  pure (vs.foldl (fun r dv => r.setIfInBounds dv.1 dv.2) regs)

/-- The signed 64-bit offset `getelementptr src, _, idx` adds (`Layout.gepOffset`): each index
sign-extended to 64 bits and scaled; struct indices must be constants. -/
def gepRest (L : Layout) (t : Ty) : List SV → SM Arg
  | [] => pure (.imm 0)
  | .int w x :: rest => do
    unless okW w do unsup "GEP: index width"
    match L.resolve t with
    | .struct fs packed =>
      let .imm k := x | unsup "GEP: non-constant struct index"
      unless k < 2 ^ w do unsup "GEP: struct index out of range"
      let some f := fs[k]? | unsup "GEP: struct index out of range"
      let .ok offs := L.fieldOffsets fs packed | unsup "GEP: struct layout"
      let r ← gepRest L f rest
      bin .add 64 (.imm (offs.getD k 0)) r
    | .arr _ e =>
      let s ← match L.info e with
        | .ok i => pure i.alloc
        | .error _ => unsup "GEP: layout"
      let xi ← sext w 64 x
      let d ← bin .mul 64 xi (.imm s)
      let r ← gepRest L e rest
      bin .add 64 d r
    | .vec _ e =>
      if (match L.resolve e with | .int 1 => true | _ => false) then unsup "GEP: i1 vector" else
      let s ← match L.info e with
        | .ok i => pure i.size
        | .error _ => unsup "GEP: layout"
      let xi ← sext w 64 x
      let d ← bin .mul 64 xi (.imm s)
      let r ← gepRest L e rest
      bin .add 64 d r
    | _ => unsup "GEP into a non-aggregate"
  | _ :: _ => unsup "GEP: non-integer index"

def gepOff (L : Layout) (src : Ty) : List SV → SM Arg
  | [] => pure (.imm 0)
  | .int w x :: rest => do
    unless okW w do unsup "GEP: index width"
    let s ← match L.info src with
      | .ok i => pure i.alloc
      | .error _ => unsup "GEP: layout"
    let xi ← sext w 64 x
    let d ← bin .mul 64 xi (.imm s)
    let r ← gepRest L src rest
    bin .add 64 d r
  | _ :: _ => unsup "GEP: non-integer index"

/-- `t` is `float k` (`Ty`'s derived `==` is opaque to proofs). -/
def isFloatTy (t : Ty) (k : FKind) : Bool :=
  match t with
  | .float k' => k' == k
  | _ => false

/-- `t` is `int w`. -/
def isIntTy (t : Ty) (w : Nat) : Bool :=
  match t with
  | .int w' => w' == w
  | _ => false

/-- The names of the integer min/max intrinsics: `(signed, max)`. -/
def minmaxOf (name : String) : Option (Bool × Bool) :=
  match name.splitOn "." with
  | ["llvm", "smax", _] => some (true, true)
  | ["llvm", "smin", _] => some (true, false)
  | ["llvm", "umax", _] => some (false, true)
  | ["llvm", "umin", _] => some (false, false)
  | ["air", "max", s, _] => some (s == "s", true)
  | ["air", "min", s, _] => some (s == "s", false)
  | _ => none

/-- `air.clamp.{s,u}.*`: `some signed`. -/
def clampOf (name : String) : Option Bool :=
  match name.splitOn "." with
  | ["air", "clamp", s, _] => some (s == "s")
  | _ => none

/-- `air.max3.{s,u}.*` and `air.min3.{s,u}.*`: `some (signed, max)`. -/
def minmax3Of (name : String) : Option (Bool × Bool) :=
  match name.splitOn "." with
  | ["air", "max3", s, _] => some (s == "s", true)
  | ["air", "min3", s, _] => some (s == "s", false)
  | _ => none

/-- `air.abs.{s,u}.*`: `some signed`. -/
def airAbsOf (name : String) : Option Bool :=
  match name.splitOn "." with
  | ["air", "abs", s, _] => some (s == "s")
  | _ => none

/-- `air.abs_diff.{s,u}.*`: `some signed`. -/
def absDiffOf (name : String) : Option Bool :=
  match name.splitOn "." with
  | ["air", "abs_diff", s, _] => some (s == "s")
  | _ => none

/-- `llvm.expect.*`: returns its first operand unchanged. -/
def isExpect (name : String) : Bool :=
  match name.splitOn "." with
  | "llvm" :: "expect" :: _ => true
  | _ => false

def isFma (name : String) : Bool :=
  match name.splitOn "." with
  | ["llvm", "fma", _] | ["llvm", "fmuladd", _] | ["air", "fma", _] => true
  | _ => false

/-- `llvm.fshl` (`true`) and `llvm.fshr` (`Int.V.fshl`, `Int.V.fshr`). -/
def funnelOf (name : String) : Option Bool :=
  match name.splitOn "." with
  | ["llvm", "fshl", _] => some true
  | ["llvm", "fshr", _] => some false
  | _ => none

/-- `air.median3.{s,u}.*`: `some signed`. -/
def median3Of (name : String) : Option Bool :=
  match name.splitOn "." with
  | ["air", "median3", s, _] => some (s == "s")
  | _ => none

/-- `air.rotate.*`: left rotation (`fshl x x y`). -/
def isRotate (name : String) : Bool :=
  match name.splitOn "." with
  | ["air", "rotate", _] => true
  | _ => false

/-- `llvm.abs.*`: integer absolute value with optional `INT_MIN` poison flag. -/
def isLlvmAbs (name : String) : Bool :=
  match name.splitOn "." with
  | ["llvm", "abs", _] => true
  | _ => false

/-- Saturating integer add/sub: `some (signed, isAdd)`. -/
def satArithOf (name : String) : Option (Bool × Bool) :=
  match name.splitOn "." with
  | ["llvm", "sadd", "sat", _] => some (true, true)
  | ["llvm", "uadd", "sat", _] => some (false, true)
  | ["llvm", "ssub", "sat", _] => some (true, false)
  | ["llvm", "usub", "sat", _] => some (false, false)
  | ["air", "add_sat", s, _] => some (s == "s", true)
  | ["air", "sub_sat", s, _] => some (s == "s", false)
  | _ => none

/-- `air.hadd.{s,u}.*` and `air.rhadd.{s,u}.*`: `some (signed, roundUp)`. -/
def haddOf (name : String) : Option (Bool × Bool) :=
  match name.splitOn "." with
  | ["air", "hadd", s, _] => some (s == "s", false)
  | ["air", "rhadd", s, _] => some (s == "s", true)
  | _ => none

/-- `air.mul_hi.{s,u}.*` and `air.mad_hi.{s,u}.*`: `some (signed, isMad)`. -/
def mulHiOf (name : String) : Option (Bool × Bool) :=
  match name.splitOn "." with
  | ["air", "mul_hi", s, _] => some (s == "s", false)
  | ["air", "mad_hi", s, _] => some (s == "s", true)
  | _ => none

/-- `air.normalize_function_constant_predicate.*`. -/
def isNormFC (name : String) : Bool :=
  match name.splitOn "." with
  | "air" :: "normalize_function_constant_predicate" :: _ => true
  | _ => false

/-- `air.convert[.sat].<dk>.<dt>.<sk>.<st>`: `some (sat, dk, dt, sk)`. -/
def convertOf (name : String) : Option (Bool × String × String × String) :=
  match name.splitOn "." with
  | "air" :: "convert" :: rest =>
    let (sat, p) := match rest with
      | "sat" :: r => (true, r)
      | r => (false, r)
    match p with
    | [dk, dt, sk, _] => some (sat, dk, dt, sk)
    | _ => none
  | _ => none

def convFKind (t : String) : Option FKind :=
  match (t.dropWhile fun c => c == 'v' || c.isDigit).toString with
  | "f32" => some .float | "f16" => some .half | "bf16" => some .bfloat | "f64" => some .double
  | _ => none

/-- Total width parser for `air.convert` integer target suffixes (avoids panicking on malformed names). -/
def convWidth? (t : String) : Option Nat :=
  let s := (t.dropWhile fun c => c == 'v' || c.isDigit).toString
  if s.startsWith "i" then (s.drop 1).toString.toNat? else none

def convWidth (t : String) : Nat := (convWidth? t).getD 0

/-- Exact 1-operand scalar float intrinsics (`llvm.*` and `air.*`, `exactOnly` already gated). -/
def fltIntr1 (name : String) (k : FKind) (ftz : Bool) : Option Opq :=
  match name.splitOn "." with
  | ["llvm", b, _] =>
    if b == "fabs" then some (.fabs k)
    else if b == "floor" || b == "ceil" || b == "trunc" || b == "rint" || b == "round" then
      some (.fround (Float.rmodeOf b) false k ftz)
    else if b == "nearbyint" || b == "roundeven" then some (.fround .rint false k ftz)
    else none
  | ["air", fam, _] =>
    let nm := Float.stripPrec fam
    if nm == "fabs" then some (.fabs k)
    else if nm == "round" then some (.fround .away true k ftz)
    else if nm == "floor" || nm == "ceil" || nm == "trunc" || nm == "rint" then
      some (.fround (Float.rmodeOf nm) false k ftz)
    else if nm == "saturate" then some (.fsat k ftz)
    else if nm == "sqrt" then some (.fsqrt k ftz)
    else none
  | _ => none

/-- Exact 2-operand scalar float intrinsics (`llvm.*` and `air.*`). -/
def fltIntr2 (name : String) (k : FKind) (ftz : Bool) : Option Opq :=
  match name.splitOn "." with
  | ["llvm", b, _] =>
    if b == "minnum" then some (.fminmax false k ftz)
    else if b == "maxnum" then some (.fminmax true k ftz)
    else none
  | ["air", fam, _] =>
    let nm := Float.stripPrec fam
    if nm == "fmin" then some (.fminmax false k ftz)
    else if nm == "fmax" then some (.fminmax true k ftz)
    else if nm == "fdim" then some (.fdim k ftz)
    else if nm == "fmod" then some (.fmod k ftz)
    else if nm == "step" then some (.fstep k ftz)
    else if nm == "divide" then some (.fdivide k ftz)
    else none
  | _ => none

/-- Exact 3-operand scalar float intrinsics (`air.*`). -/
def fltIntr3 (name : String) (k : FKind) (ftz : Bool) : Option Opq :=
  match name.splitOn "." with
  | ["air", fam, _] =>
    let nm := Float.stripPrec fam
    if nm == "fmax3" then some (.fmax3 true k ftz)
    else if nm == "fmin3" then some (.fmax3 false k ftz)
    else if nm == "fmedian3" then some (.fmedian3 k ftz)
    else if nm == "clamp" then some (.fclamp k ftz)
    else none
  | _ => none

/-- `llvm.lifetime.start.*` / `llvm.lifetime.end.*`. -/
def isLifetime (name : String) : Bool :=
  name.startsWith "llvm.lifetime" &&
  match name.splitOn "." with
  | "llvm" :: "lifetime" :: _ :: _ => true
  | _ => false

def isLifetimeStart (name : String) : Bool :=
  match name.splitOn "." with
  | "llvm" :: "lifetime" :: "start" :: _ => true
  | _ => false

def notOtherCallY (name : String) : Bool :=
  !name.startsWith "llvm.lifetime" && !name.startsWith "air.simdgroup_matrix_8x8_load" &&
  !name.startsWith "air.simdgroup_matrix_8x8_store" && !name.startsWith "air.frexp" &&
  !name.startsWith "___metal_frexp_" && !name.startsWith "air.sincos." &&
  !name.startsWith "air.fast_sincos." && !name.startsWith "air.precise_sincos."

/-- `llvm.memset.*`. -/
def isMemset (name : String) : Bool :=
  name.startsWith "llvm.memset" && notOtherCallY name &&
  match name.splitOn "." with
  | "llvm" :: "memset" :: _ => true
  | _ => false

/-- `llvm.memcpy.*` or `llvm.memmove.*`. -/
def isMemcpy (name : String) : Bool :=
  (name.startsWith "llvm.memcpy" || name.startsWith "llvm.memmove") &&
  !name.startsWith "llvm.memset" && notOtherCallY name &&
  match name.splitOn "." with
  | "llvm" :: "memcpy" :: _ => true
  | "llvm" :: "memmove" :: _ => true
  | _ => false

/-- Strict `llvm.memcpy.*` (not `llvm.memmove.*`), which forbids overlapping source and destination. -/
def isMemcpyStrict (name : String) : Bool :=
  match name.splitOn "." with
  | "llvm" :: "memcpy" :: _ => true
  | _ => false

/-- Check that private-to-private `llvm.memcpy` destination and source byte ranges are provably
disjoint (distinct allocations, or same allocation with non-overlapping non-negative constant
offsets). -/
def privMemcpyDisjoint (alD : Nat) (offD : Arg) (alS : Nat) (offS : Arg) (n : Nat) : Bool :=
  alD != alS || match offD, offS with
    | .imm oD, .imm oS => oD < 2 ^ 63 && oS < 2 ^ 63 && (oD + n ≤ oS || oS + n ≤ oD)
    | _, _ => false

def isMatLoad (name : String) : Bool :=
  name.startsWith "air.simdgroup_matrix_8x8_load" && !name.startsWith "llvm.lifetime"

def isMatStore (name : String) : Bool :=
  name.startsWith "air.simdgroup_matrix_8x8_store" && !name.startsWith "llvm.lifetime" &&
  !name.startsWith "air.simdgroup_matrix_8x8_load"

def matInitOf (name : String) : Option Bool :=
  match name.splitOn "." with
  | "air" :: fam :: _ =>
    if fam.startsWith "simdgroup_matrix_8x8_" then
      let op := (fam.drop 21).toString
      if fam == "simdgroup_matrix_8x8_init_filled" && op == "init_filled" then some true
      else if (fam == "simdgroup_matrix_8x8_init_diag" && op == "init_diag") ||
              (fam == "simdgroup_matrix_8x8_init_diagonal" && op == "init_diagonal") then some false
      else none
    else none
  | _ => none

/-- Constant 2-element signed 64-bit integer vector for `simdgroup_matrix` stride/origin. -/
def matPairS : SV → SM (Int × Int)
  | .vec [.int w1 (.imm a), .int w2 (.imm b)] =>
    let s64 (x : Nat) : Int := if x ≥ 0x8000000000000000 then (x : Int) - 2 ^ 64 else x
    if okW w1 && a < 2 ^ w1 && okW w2 && b < 2 ^ w2 then pure (s64 a, s64 b)
    else unsup "simdgroup_matrix address operand"
  | _ => unsup "simdgroup_matrix address operand"

/-- Constant `(stride, origin)` pair for `simdgroup_matrix` address operands. -/
def matStOrgS (rest : List SV) : SM ((Int × Int) × (Int × Int)) := do
  let s64 (x : Nat) : Int := if x ≥ 0x8000000000000000 then (x : Int) - 2 ^ 64 else x
  match rest with
  | .int w (.imm e) :: o :: .int wt (.imm t) :: _ =>
    if okW w && e < 2 ^ w && okW wt && t < 2 ^ wt then
      let org ← matPairS o
      if t == 0 then pure ((1, s64 e), org) else pure ((s64 e, 1), (org.2, org.1))
    else unsup "simdgroup_matrix address operands"
  | .vec _ :: s :: o :: _ => pure (← matPairS s, ← matPairS o)
  | _ => unsup "simdgroup_matrix address operands"

/-- Constant `Group.matOffsets` on symbolic operands (`stride`/`origin`/`transpose` constants). -/
def matOffsetsS (lane esz : Nat) (rest : List SV) : SM (Int × Int) := do
  let (st, org) ← matStOrgS rest
  let (r, col) := Group.fragCoords lane
  let off (k : Nat) : Int := (((col + k : Nat) : Int) + org.1) * st.1 + ((r : Int) + org.2) * st.2
  pure (off 0 * esz, off 1 * esz)

/-- Add a constant byte offset `d` to a 64-bit signed pointer offset `off`, with a signed
no-overflow obligation so `(res.val V 64).toInt = (off.val V 64).toInt + d`. -/
def shiftOffS (off : Arg) (d : Int) : SM Arg := do
  let some di := offImm d | unsup "simdgroup_matrix offset out of 64-bit range"
  let r ← bin .add 64 off (.imm di)
  oblige (← noOvf sext .add 64 65 off (.imm di) r) "simdgroup_matrix pointer offset overflow"
  pure r

/-- The 64-bit address encoding of pointer `(al, off)` (`Ptr.toAddr?`), with an obligation that
the offset stays inside the allocation's address window. -/
def ptrAddr (al : Nat) (off : Arg) : SM Arg := do
  if al == 0 then
    oblige (← cmp .ult 64 off (.imm (2 ^ 48))) "null or raw pointer outside address window"
    pure off
  else if firstId ≤ al && al < 2 ^ 24 then
    let sh ← bin .add 64 off (.imm (2 ^ 39))
    oblige (← cmp .ult 64 sh (.imm (2 ^ 40))) "pointer outside its allocation's address window"
    bin .add 64 (.imm (al * 2 ^ 40)) sh
  else
    unsup "pointer allocation id outside address window"

/-- Calls the concrete semantics treats as doing nothing (`llvm.dbg.*`, `llvm.assume`). -/
def isNop (name : String) : Bool :=
  match name.splitOn "." with
  | "llvm" :: b :: _ => b == "dbg" || b == "assume"
  | _ => false

/-- Clamp a signed `vw`-bit value `v` to `[loVal, hiVal]` (represented in `vw`-bit two's
complement) and extract the low `w2` bits (`vw > w2`). -/
def clampToWidth (vw w2 : Nat) (dSigned : Bool) (v : Arg) : SM Arg := do
  let loVal : Nat := if dSigned then 2 ^ vw - 2 ^ (w2 - 1) else 0
  let hiVal : Nat := if dSigned then 2 ^ (w2 - 1) - 1 else 2 ^ w2 - 1
  let ltLo ← cmp .slt vw v (.imm loVal)
  let c1 ← ite vw ltLo (.imm loVal) v
  let gtHi ← cmp .slt vw (.imm hiVal) c1
  let c2 ← ite vw gtHi (.imm hiVal) c1
  extract vw 0 w2 c2

/-- A scalar cast (non-bitcast) on one lane (`Eval.castVal`). -/
def castScalar (c : Code) (op : CastOp) (src dst : Ty) (x : SV) : SM SV := do
  match op with
  | .zext | .sext | .trunc =>
    let .int w y := x | unsup "integer cast operand"
    let .int w0 := src | unsup "integer cast types"
    let .int v := dst | unsup "integer cast types"
    unless w0 == w && okW w && okW v do unsup "integer cast widths"
    match op with
    | .zext =>
      unless w < v do unsup "zext widths"
      return .int v (← zext w v y)
    | .sext =>
      unless w < v do unsup "sext widths"
      return .int v (← sext w v y)
    | _ =>
      unless v < w do unsup "trunc widths"
      return .int v (← extract w 0 v y)
  | .fpext | .fptrunc =>
    let .flt k1 y := x | unsup "float cast operand"
    let .float k := src | unsup "float cast types"
    let .float ko := dst | unsup "float cast types"
    unless k1 == k do unsup "float cast format"
    let o := if op == .fpext then Opq.fpext k ko c.ftz else .fptrunc k ko c.ftz
    return .flt ko (← opq o y)
  | .sitofp | .uitofp =>
    let .int w y := x | unsup "int to float operand"
    let .int w0 := src | unsup "int to float type"
    let .float ko := dst | unsup "int to float type"
    unless w0 == w && okW w do unsup "int to float width"
    return .flt ko (← opq (.itof (op == .sitofp) w ko) y)
  | .fptosi | .fptoui =>
    let .flt k1 y := x | unsup "float to int operand"
    let .float k := src | unsup "float to int type"
    let .int w := dst | unsup "float to int type"
    unless k1 == k && okW w do unsup "float to int width"
    let s := op == .fptosi
    oblige (← opq (.ftoiOk s w k) y) "float-to-int out of range or NaN"
    return .int w (← opq (.ftoi s w k) y)
  | .addrspacecast =>
    let .ptr as0 al o := x | unsup "addrspacecast operand"
    let .ptr _ as := dst | unsup "addrspacecast type"
    return .ptr (if al == 0 then as else as0) al o
  | _ => unsup s!"cast {reprStr op}"

/-- A cast (`Eval.castVal` with `Concrete.ops`), supporting both scalars and vectors. -/
def castS (c : Code) (op : CastOp) (src dst : Ty) (x : SV) (put : SV → SOut) : SM SOut := do
  match op with
  | .bitcast =>
    if isPtrTy src && isPtrTy dst then return put x
    match x, src, dst with
    | .flt k y, .float k0, .int w =>
      unless k0 == k && w == k.bits do unsup "bitcast sizes"
      return put (.int w y)
    | .int w y, .int w0, .float k =>
      unless w0 == w && w == k.bits do unsup "bitcast sizes"
      return put (.flt k y)
    | _, _, _ =>
      let bs ← encodeFlatSM c.L src x
      return put (← decodeFlatSM c.L dst bs)
  | _ =>
    match x with
    | .vec es =>
      let s := laneOf src
      let d := laneOf dst
      return put (.vec (← es.mapM (castScalar c op s d)))
    | _ => return put (← castScalar c op (laneOf src) (laneOf dst) x)

/-- `air.convert[.sat].<dk>.<dt>.<sk>.<st>` on one scalar lane. -/
def extConvertVal (c : Code) (rty : Ty) (name : String) (sat : Bool) (dk dt sk : String)
    (vs : List SV) : SM SV := do
  match dk, sk, vs with
  | "f", "f", [.flt k y] =>
    let some ko := convFKind dt | unsup s!"{name} type"
    unless isFloatTy (c.L.resolve rty) ko do unsup s!"{name} return type"
    pure (.flt ko (← opq (.fconvert k ko c.ftz) y))
  | "f", s, [.int w y] =>
    let some ko := convFKind dt | unsup s!"{name} type"
    unless (s == "s" || s == "u") && okW w && isFloatTy (c.L.resolve rty) ko do
      unsup s!"{name} types"
    pure (.flt ko (← opq (.airItof (s == "s") w ko c.ftz) y))
  | d, "f", [.flt k y] =>
    let some w := convWidth? dt | unsup s!"{name} type"
    unless (d == "s" || d == "u") && okW w && isIntTy (c.L.resolve rty) w do
      unsup s!"{name} types"
    pure (.int w (← opq (.fsatI (d == "s") w k c.ftz) y))
  | d, s, [.int w1 y] =>
    let some w2 := convWidth? dt | unsup s!"{name} type"
    unless (d == "s" || d == "u") && (s == "s" || s == "u") && okW w1 && okW w2 &&
        isIntTy (c.L.resolve rty) w2 do unsup s!"{name} types"
    if sat then
      let vw := max w1 w2 + 1
      let yv ← if s == "s" then sext w1 vw y else zext w1 vw y
      pure (.int w2 (← clampToWidth vw w2 (d == "s") yv))
    else if w1 == w2 then pure (.int w2 y)
    else if w1 < w2 then
      pure (.int w2 (← if s == "s" then sext w1 w2 y else zext w1 w2 y))
    else pure (.int w2 (← extract w1 0 w2 y))
  | _, _, _ => unsup s!"{name} operands"

/-- Min/max integer intrinsics and exact scalar float intrinsics on one lane. -/
def extTailVal (c : Code) (rty : Ty) (name : String) (vs : List SV) : SM SV := do
  match minmaxOf name, vs with
  | some (s, mx), [.int w x, .int w' y] =>
    unless w == w' && okW w && isIntTy (c.L.resolve rty) w do unsup s!"{name} widths"
    let lt ← cmp (if s then .slt else .ult) w x y
    pure (.int w (← if mx then ite w lt y x else ite w lt x y))
  | _, [.flt k x] =>
    let some o := fltIntr1 name k c.ftz | unsup s!"call of {name}"
    unless isFloatTy (c.L.resolve rty) k do unsup s!"{name} return type"
    pure (.flt k (← opq o x))
  | _, [.flt k x, .flt k' y] =>
    let some o := fltIntr2 name k c.ftz | unsup s!"call of {name}"
    unless k == k' && isFloatTy (c.L.resolve rty) k do unsup s!"{name} formats"
    pure (.flt k (← opq o x y))
  | _, [.flt k x, .flt k1 y, .flt k2 z] =>
    let some o := fltIntr3 name k c.ftz | unsup s!"call of {name}"
    unless k == k1 && k == k2 && isFloatTy (c.L.resolve rty) k do unsup s!"{name} formats"
    pure (.flt k (← opq o x y z))
  | _, _ => unsup s!"call of {name}"

/-- Additional exact integer intrinsics on one lane plus `extTailVal`. -/
def extMoreVal (c : Code) (rty : Ty) (name : String) (vs : List SV) : SM SV := do
  if let some s := median3Of name then
    match vs with
    | [.int w x, .int w1 y, .int w2 z] =>
      unless w == w1 && w == w2 && okW w && isIntTy (c.L.resolve rty) w do unsup s!"{name} widths"
      let c1 ← cmp (if s then .slt else .ult) w x y
      let mn ← ite w c1 x y
      let mx ← ite w c1 y x
      let c2 ← cmp (if s then .slt else .ult) w mx z
      let m2 ← ite w c2 mx z
      let c3 ← cmp (if s then .slt else .ult) w mn m2
      pure (.int w (← ite w c3 m2 mn))
    | _ => unsup s!"{name} operands"
  else if isRotate name then
    match vs with
    | [.int w x, .int w' y] =>
      unless w == w' && okW w && isIntTy (c.L.resolve rty) w do unsup s!"{name} widths"
      let s ← bin .urem w y (.imm w)
      let t ← bin .sub w (.imm w) s
      let hi ← bin .shl w x s
      let lo ← bin .lshr w x t
      pure (.int w (← bin .or w hi lo))
    | _ => unsup s!"{name} operands"
  else if isLlvmAbs name then
    match vs with
    | [.int w x, .int 1 (.imm p)] =>
      unless okW w && isIntTy (c.L.resolve rty) w do unsup s!"{name} widths"
      if p % 2 == 1 then
        oblige (← not1 (← eqN w x (.imm (2 ^ (w - 1))))) "llvm.abs of INT_MIN"
      let neg ← cmp .slt w x (.imm 0)
      let nx ← bin .sub w (.imm 0) x
      pure (.int w (← ite w neg nx x))
    | _ => unsup s!"{name} operands"
  else if let some (s, isAdd) := satArithOf name then
    match vs with
    | [.int w x, .int w' y] =>
      unless w == w' && okW w && isIntTy (c.L.resolve rty) w do unsup s!"{name} widths"
      if s then
        let vw := w + 1
        let xv ← sext w vw x
        let yv ← sext w vw y
        let r ← bin (if isAdd then .add else .sub) vw xv yv
        pure (.int w (← clampToWidth vw w true r))
      else if isAdd then
        let r ← bin .add w x y
        let ov ← cmp .ult w r x
        pure (.int w (← ite w ov (.imm (2 ^ w - 1)) r))
      else
        let uf ← cmp .ult w x y
        let r ← bin .sub w x y
        pure (.int w (← ite w uf (.imm 0) r))
    | _ => unsup s!"{name} operands"
  else if let some (s, rnd) := haddOf name then
    match vs with
    | [.int w x, .int w' y] =>
      unless w == w' && okW w && isIntTy (c.L.resolve rty) w do unsup s!"{name} widths"
      let vw := w + 1
      let xv ← if s then sext w vw x else zext w vw x
      let yv ← if s then sext w vw y else zext w vw y
      let s1 ← bin .add vw xv yv
      let s2 ← if rnd then bin .add vw s1 (.imm 1) else pure s1
      let sh ← bin (if s then .ashr else .lshr) vw s2 (.imm 1)
      pure (.int w (← extract vw 0 w sh))
    | _ => unsup s!"{name} operands"
  else if let some (s, isMad) := mulHiOf name then
    match isMad, vs with
    | false, [.int w x, .int w' y] =>
      unless w == w' && okW w && isIntTy (c.L.resolve rty) w do unsup s!"{name} widths"
      let vw := 2 * w
      let xv ← if s then sext w vw x else zext w vw x
      let yv ← if s then sext w vw y else zext w vw y
      let pr ← bin .mul vw xv yv
      pure (.int w (← extract vw w w pr))
    | true, [.int w x, .int w1 y, .int w2 z] =>
      unless w == w1 && w == w2 && okW w && isIntTy (c.L.resolve rty) w do unsup s!"{name} widths"
      let vw := 2 * w
      let xv ← if s then sext w vw x else zext w vw x
      let yv ← if s then sext w vw y else zext w vw y
      let pr ← bin .mul vw xv yv
      let hi ← extract vw w w pr
      pure (.int w (← bin .add w hi z))
    | _, _ => unsup s!"{name} operands"
  else if isNormFC name then
    match vs with
    | [.int w x] =>
      unless okW w && isIntTy rty w do unsup s!"{name} widths"
      let nz ← not1 (← eqN w x (.imm 0))
      pure (.int w (← ite w nz (.imm 1) (.imm 0)))
    | _ => unsup s!"{name} operands"
  else extTailVal c rty name vs

/-- Pure value-returning intrinsic on one scalar lane (`fma`, `fshl`/`fshr`, `expect`, `clamp`,
`minmax3`, `air.abs`, `abs_diff`, `air.convert`, and `extMoreVal`). -/
def extPureScalar (c : Code) (rty : Ty) (name : String) (vs : List SV) : SM SV := do
  if isFma name then
    match vs with
    | [.flt k x, .flt k' y, .flt k'' z] =>
      unless k == k' && k == k'' && isFloatTy (c.L.resolve rty) k do unsup "fma formats"
      pure (.flt k (← opq (.fma k c.ftz) x y z))
    | _ => unsup s!"{name} operands"
  else if let some left := funnelOf name then
    match vs with
    | [.int w x, .int w' y, .int w'' z] =>
      unless w == w' && w == w'' && okW w && isIntTy (c.L.resolve rty) w do
        unsup s!"{name} widths"
      let s ← bin .urem w z (.imm w)
      let t ← bin .sub w (.imm w) s
      let (sl, sr) := if left then (s, t) else (t, s)
      let hi ← bin .shl w x sl
      let lo ← bin .lshr w y sr
      pure (.int w (← bin .or w hi lo))
    | _ => unsup s!"{name} operands"
  else if isExpect name then
    match vs with
    | [.int w x, .int w' _] =>
      unless w == w' && okW w && isIntTy (c.L.resolve rty) w do unsup s!"{name} widths"
      pure (.int w x)
    | _ => unsup s!"{name} operands"
  else if let some s := clampOf name then
    match vs with
    | [.int w x, .int w1 lo, .int w2 hi] =>
      unless w == w1 && w == w2 && okW w && isIntTy (c.L.resolve rty) w do unsup s!"{name} widths"
      let lt1 ← cmp (if s then .slt else .ult) w x lo
      let m1 ← ite w lt1 lo x
      let lt2 ← cmp (if s then .slt else .ult) w m1 hi
      pure (.int w (← ite w lt2 m1 hi))
    | _ => unsup s!"{name} operands"
  else if let some (s, mx) := minmax3Of name then
    match vs with
    | [.int w x, .int w1 y, .int w2 z] =>
      unless w == w1 && w == w2 && okW w && isIntTy (c.L.resolve rty) w do unsup s!"{name} widths"
      let lt1 ← cmp (if s then .slt else .ult) w x y
      let m1 ← if mx then ite w lt1 y x else ite w lt1 x y
      let lt2 ← cmp (if s then .slt else .ult) w m1 z
      pure (.int w (← if mx then ite w lt2 z m1 else ite w lt2 m1 z))
    | _ => unsup s!"{name} operands"
  else if let some s := airAbsOf name then
    match vs with
    | [.int w x] =>
      unless okW w && isIntTy (c.L.resolve rty) w do unsup s!"{name} widths"
      if s then
        let neg ← cmp .slt w x (.imm 0)
        let nx ← bin .sub w (.imm 0) x
        pure (.int w (← ite w neg nx x))
      else
        pure (.int w x)
    | _ => unsup s!"{name} operands"
  else if let some s := absDiffOf name then
    match vs with
    | [.int w x, .int w' y] =>
      unless w == w' && okW w && isIntTy (c.L.resolve rty) w do unsup s!"{name} widths"
      let lt ← cmp (if s then .slt else .ult) w x y
      let d1 ← bin .sub w y x
      let d2 ← bin .sub w x y
      pure (.int w (← ite w lt d1 d2))
    | _ => unsup s!"{name} operands"
  else if let some (sat, dk, dt, sk) := convertOf name then
    extConvertVal c rty name sat dk dt sk vs
  else extMoreVal c rty name vs

/-- Lane-wise vector lifting for `extPureScalar` (matching `Concrete.perLane` / `Int.V.lift`). -/
def svVecLen : List SV → Option Nat
  | [] => none
  | .vec es :: _ => some es.length
  | _ :: rest => svVecLen rest

def svLane (n : Nat) : SV → Option (List SV)
  | .vec es => if es.length == n then some es else none
  | v => some (List.replicate n v)

def extPure (c : Code) (rty : Ty) (name : String) (vs : List SV) : SM SV := do
  match svVecLen vs with
  | none => extPureScalar c rty name vs
  | some n =>
    if isNormFC name then unsup s!"{name} on a vector"
    if isLlvmAbs name && (vs.getD 1 .unset matches .vec ..) then unsup s!"{name} vector flag"
    if isExpect name && !(vs.getD 0 .unset matches .vec ..) then unsup s!"{name} scalar operand"
    let .vec n' ety := c.L.resolve rty | unsup s!"{name} vector return type"
    unless (ety matches .int _ || ety matches .float _) do unsup s!"{name} vector element type"
    unless n' == n && n > 0 do unsup s!"{name} vector length"
    let some cols := vs.mapM (svLane n) | unsup s!"{name} vector operand lengths"
    let lanes ← (List.range n).mapM fun i =>
      extPureScalar c ety name (cols.map (·.getD i .unset))
    pure (.vec lanes)

/-- Scalar `ibin` on one lane. -/
def ibinScalar (op : BinOp) (fl : Flags) : SV → SV → SM SV
  | .int w x, .int w' y => do
    unless w == w' && okW w do unsup "integer operands of different widths"
    pure (.int w (← intBin op fl w x y))
  | _, _ => unsup "integer operation operands"

/-- Scalar `icmp` on one lane (integers or pointers). -/
def icmpScalar (p : ICmp) : SV → SV → SM SV
  | .int w x, .int w' y => do
    unless w == w' && okW w do unsup "icmp of different widths"
    pure (.int 1 (← icmpN p w x y))
  | .ptr _ al1 o1, .ptr _ al2 o2 => do
    let a1 ← ptrAddr al1 o1
    let a2 ← ptrAddr al2 o2
    pure (.int 1 (← icmpN p 64 a1 a2))
  | _, _ => unsup "icmp operands"

/-- Scalar `fbin` on one lane. -/
def fbinScalar (c : Code) (f : Float.FBin) (k : FKind) : SV → SV → SM SV
  | .flt k1 x, .flt k2 y => do
    unless k1 == k && k2 == k do unsup "float operands of another format"
    pure (.flt k (← opq (.fbin f k c.ftz) x y))
  | _, _ => unsup "float operation operands"

/-- Scalar `fneg` on one lane. -/
def fnegScalar (k : FKind) : SV → SM SV
  | .flt k1 x => do
    unless k1 == k do unsup "fneg format"
    pure (.flt k (← opq (.fneg k) x))
  | _ => unsup "fneg operand"

/-- Scalar `fcmp` on one lane. -/
def fcmpScalar (c : Code) (p : FCmp) (k : FKind) : SV → SV → SM SV
  | .flt k1 x, .flt k2 y => do
    unless k1 == k && k2 == k do unsup "fcmp formats"
    pure (.int 1 (← opq (.fcmp p k c.ftz) x y))
  | _, _ => unsup "fcmp operands"

/-- Instruction note bit for non-loaded, non-foldable 32/64-bit `udiv`/`urem`: require a symbolic
obligation that the dividend stays outside Apple GPU's anomaly range `[2^32 - 128, 2^32)`. -/
def noteUdivCond : UInt8 := 4

def udivCondWhy : String := "unsigned division dividend in Apple GPU anomaly range"

def udivSafeLane (op : BinOp) : SV → SM Unit
  | .int w x => do
    if op == .udiv || op == .urem then
      if w == 32 then
        let c ← cmp .ult 32 x (.imm 0xFFFFFF80)
        oblige c udivCondWhy
      else if w == 64 then
        let lo ← cmp .ule 64 (.imm 0xFFFFFF80) x
        let hi ← cmp .ult 64 x (.imm 0x100000000)
        let inRange ← and1 lo hi
        let ok ← not1 inRange
        oblige ok udivCondWhy
      else unsup "an approximate integer operation"
    else unsup "an approximate integer operation"
  | _ => unsup "an approximate integer operation"

def udivSafeLanes (op : BinOp) : List SV → SM Unit
  | [] => pure ()
  | x :: xs => udivSafeLane op x >>= fun _ => udivSafeLanes op xs

def checkIbinNote (note : UInt8) (op : BinOp) (sx : SV) : SM Unit := do
  if note == 0 then pure ()
  else if note == noteUdivCond then
    match sx with
    | .vec xs => udivSafeLanes op xs
    | x => udivSafeLane op x
  else unsup "an approximate integer operation"

/-- Execute the instruction at the thread's pc (`Eval.step` on symbolic values). -/
def step (c : Code) (th : STh) : SM SOut := do
  let ins := (c.fns.getD th.fn default).code.getD th.pc default
  let regs := th.regs
  let steps := th.steps + 1
  let put (v : SV) : SOut := .next { th with pc := th.pc + 1, regs := regs.setIfInBounds ins.dst v, steps }
  let jump (e : Edge) : SM STh := do pure { th with pc := e.pc, regs := ← movesS regs e.moves, steps }
  let fetch (o : Opnd) : SM SV := do defined (← fetchS regs o)
  let exactOnly : SM Unit := unless ins.note == 0 do unsup "an approximate float operation"
  match ins.op with
  | .ibin op fl _ a b =>
    let sx ← fetch a
    let _ ← checkIbinNote ins.note op sx
    match sx, ← fetch b with
    | .vec xs, .vec ys => pure (put (.vec (← zipWithM2 (ibinScalar op fl) xs ys)))
    | x, y => pure (put (← ibinScalar op fl x y))
  | .icmp p _ a b =>
    match ← fetch a, ← fetch b with
    | .vec xs, .vec ys => pure (put (.vec (← zipWithM2 (icmpScalar p) xs ys)))
    | x, y => pure (put (← icmpScalar p x y))
  | .fbin op _ k a b =>
    exactOnly
    let some f := Concrete.fbinOf op | unsup "float operation"
    match ← fetch a, ← fetch b with
    | .vec xs, .vec ys => pure (put (.vec (← zipWithM2 (fbinScalar c f k) xs ys)))
    | x, y => pure (put (← fbinScalar c f k x y))
  | .fneg _ k a =>
    exactOnly
    match ← fetch a with
    | .vec xs => pure (put (.vec (← xs.mapM (fnegScalar k))))
    | x => pure (put (← fnegScalar k x))
  | .fcmp p _ k a b =>
    exactOnly
    match ← fetch a, ← fetch b with
    | .vec xs, .vec ys => pure (put (.vec (← zipWithM2 (fcmpScalar c p k) xs ys)))
    | x, y => pure (put (← fcmpScalar c p k x y))
  | .freeze a => pure (put (← fetch a))
  | .select cnd a b _ =>
    match ← fetch cnd with
    | .int 1 x =>
      let av ← fetchS regs a
      let bv ← fetchS regs b
      pure (put (← iteSV x av bv))
    | .vec cs =>
      let av ← fetchS regs a
      let bv ← fetchS regs b
      match av, bv with
      | .vec xs, .vec ys =>
        let res ← zipWithM3 (fun c1 x y => do
          let .int 1 cb := c1 | unsup "vector select condition lane"
          iteSV cb x y) cs xs ys
        pure (put (.vec res))
      | _, _ => unsup "vector select operands"
    | _ => unsup "select condition"
  | .cast op _ src dst a _ =>
    exactOnly
    let x ← fetch a
    castS c op src dst x put
  | .gep src _ base idx _ =>
    match ← fetch base with
    | .ptr as al o =>
      -- `Layout.gepOffset` reads at most 257 indices
      unless idx.size ≤ 257 do unsup "GEP: too many indices"
      let is ← idx.toList.mapM fetch
      let d ← gepOff c.L src is
      let r ← bin .add 64 o d
      oblige (← noOvf sext .add 64 65 o d r) "pointer offset out of the 64-bit range"
      pure (put (.ptr as al r))
    | _ => unsup "getelementptr base"
  | .load ty a _ =>
    match ← fetch a with
    | p@(.ptr as al _) =>
      if as == 4 then unsup "generic pointer load"
      else if as == 0 then
        unless !c.sharedAlloc al do unsup "shared allocation with address space 0"
        pure (.pload ty p ins.dst { th with pc := th.pc + 1, steps })
      else pure (.load ty p ins.dst { th with pc := th.pc + 1, steps })
    | _ => unsup "load address"
  | .store ty v a _ =>
    let x ← fetch v
    match ← fetch a with
    | p@(.ptr as al _) =>
      if as == 4 then unsup "generic pointer store"
      else if as == 0 then
        unless !c.sharedAlloc al do unsup "shared allocation with address space 0"
        pure (.pstore ty x p { th with pc := th.pc + 1, steps })
      else pure (.store ty x p { th with pc := th.pc + 1, steps })
    | _ => unsup "store address"
  | .alloca ty cnt _ =>
    let n ← match cnt with
      | none => pure 1
      | some o => match ← fetch o with
        | .int w (.imm k) => if k < 2 ^ w && w ≤ 64 then pure k else unsup "alloca count"
        | _ => unsup "non-constant alloca count"
    let .ok info := c.L.info ty | unsup "alloca layout"
    unless th.priv.allocs.size < Concrete.privMax do unsup "too many allocas in a thread"
    let (priv', al) := th.priv.alloc (info.alloc * n)
    pure (.next { th with
      pc := th.pc + 1, regs := regs.setIfInBounds ins.dst (.ptr 0 al (.imm 0)),
      allocs := al :: th.allocs, steps, priv := priv' })
  | .call g args =>
    unless th.depth < c.maxDepth do unsup "call depth"
    let callee := c.fns.getD g default
    let avs ← args.toList.mapM (fetchS regs)
    let init := Array.replicate callee.nregs .unset
    let fregs := (List.range avs.length).foldl
      (fun r i => r.setIfInBounds (i + 1) (avs.getD i .unset)) init
    let fr : SFrame := ⟨th.fn, th.pc + 1, regs, th.allocs, th.rdst⟩
    pure (.next ⟨g, 0, fregs, [], ins.dst, fr :: th.stack, th.depth + 1, steps, th.priv, th.lane⟩)
  | .ext name rty args =>
    exactOnly
    if name == "airlean.function_table_entry_not_set" || name == "airlean.indirect_call" then
      unsup s!"{name}"
    else if isMatStore name then
      match args.toList with
      | vOp :: restOps =>
        let vFrag ← fetchS regs vOp
        let .vec (e0 :: e1 :: _) := vFrag | unsup s!"{name}: value"
        discard (defined e0)
        discard (defined e1)
        let (.flt k0 a0, .flt k1 a1) := (e0, e1) | unsup s!"{name}: value"
        unless k0 == k1 && k0 != .double do unsup s!"{name}: value"
        let restVs ← restOps.mapM fetch
        match restVs with
        | .ptr as al off :: rest =>
          unless 0 < as && as ≤ 3 && rest.all (fun x => !x.hasPtr) do unsup s!"{name}: pointer"
          let .ok ti := c.L.info (.float k0) | unsup s!"{name}: layout"
          unless ti.size == k0.bits / 8 do unsup s!"{name}: layout"
          let (d0, d1) ← matOffsetsS th.lane ti.size rest
          let off0 ← shiftOffS off d0
          let off1 ← shiftOffS off d1
          pure (.matStore (.float k0) (.flt k0 a0) (.flt k0 a1) (.ptr as al off0) (.ptr as al off1)
            { th with pc := th.pc + 1, steps })
        | _ => unsup s!"{name}: pointer"
      | [] => unsup s!"{name}: operands"
    else
    let vs ← args.toList.mapM fetch
    if isMatLoad name then
      match rty, vs with
      | .vec n (.float k), .ptr as al off :: rest =>
        unless 2 ≤ n && k != .double && 0 < as && as ≤ 3 && rest.all (fun x => !x.hasPtr) do
          unsup s!"{name}: operands"
        let .ok ti := c.L.info (.float k) | unsup s!"{name}: layout"
        unless ti.size == k.bits / 8 do unsup s!"{name}: layout"
        let (d0, d1) ← matOffsetsS th.lane ti.size rest
        let off0 ← shiftOffS off d0
        let off1 ← shiftOffS off d1
        pure (.matLoad (.float k) n (.ptr as al off0) (.ptr as al off1) ins.dst
          { th with pc := th.pc + 1, steps })
      | _, _ => unsup s!"{name}: operands"
    else if let some isFilled := matInitOf name then
      unless vs.all (fun x => !x.hasPtr) do unsup s!"{name} on a pointer"
      match isFilled, c.L.resolve rty, vs with
      | true, .vec n _, v :: _ =>
        pure (put (.vec (List.replicate n v)))
      | false, .vec n e, v :: _ =>
        match c.L.resolve e with
        | .float k =>
          let (r, col) := Group.fragCoords th.lane
          let z : SV := .flt k (.imm 0)
          pure (put (.vec ([if r == col then v else z, if r == col + 1 then v else z] ++
            List.replicate (n - 2) z)))
        | _ => unsup s!"{name}: type"
      | _, _, _ => unsup s!"{name}: operands"
    else if isLifetime name then
      match vs with
      | [.int w szA, .ptr as al offA] =>
        if (as != 0 && as != 4) || al == 0 then
          pure (.next { th with pc := th.pc + 1, steps })
        else if as == 0 && th.priv.base ≤ al && al < th.priv.base + th.priv.allocs.size && !c.sharedAlloc al then
          if !isLifetimeStart name then
            pure (.next { th with pc := th.pc + 1, steps, priv := th.priv.setLive al false })
          else
            match szA, offA with
            | .imm sz, .imm o =>
              unless okW w && sz < 2 ^ w && o < 2 ^ 63 do unsup s!"{name} operands"
              let a := th.priv.allocs[al - th.priv.base]!
              let n : Int := if sz ≥ 0x8000000000000000 then (a.size : Int) - o else (sz : Int)
              let priv' :=
                if (o : Int) + n ≤ a.size then th.priv.startLife al o n.toNat
                else th.priv.setLive al true
              pure (.next { th with pc := th.pc + 1, steps, priv := priv' })
            | _, _ => unsup s!"{name} non-constant operands"
        else unsup s!"{name} on a private pointer"
      | _ => unsup s!"{name} operands"
    else if isMemset name then
      match vs with
      | .ptr as al off :: .int 8 v :: .int w (.imm n) :: rest =>
        unless okW w && n < 2 ^ w && as ≤ 3 && rest.all (fun x => !x.hasPtr) do
          unsup s!"{name} operands"
        if as == 0 then unless !c.sharedAlloc al do unsup s!"{name} shared alloc in space 0"
        if n == 0 then
          if as == 0 then
            unless al < firstId || (th.priv.base ≤ al && al < th.priv.base + th.priv.allocs.size) do
              unsup s!"{name} private pointer"
          pure (.next { th with pc := th.pc + 1, steps })
        else pure (.memset v (.ptr as al off) n { th with pc := th.pc + 1, steps })
      | _ => unsup s!"{name} operands"
    else if isMemcpy name then
      match vs with
      | .ptr asD alD offD :: .ptr asS alS offS :: .int w (.imm n) :: rest =>
        unless okW w && n < 2 ^ w && asD ≤ 3 && asS ≤ 3 && rest.all (fun x => !x.hasPtr) do
          unsup s!"{name} operands"
        if asD == 0 then unless !c.sharedAlloc alD do unsup s!"{name} shared alloc in space 0"
        if asS == 0 then unless !c.sharedAlloc alS do unsup s!"{name} shared alloc in space 0"
        if n == 0 then
          if asD == 0 then
            unless alD < firstId || (th.priv.base ≤ alD && alD < th.priv.base + th.priv.allocs.size) do
              unsup s!"{name} private pointer"
          if asS == 0 then
            unless alS < firstId || (th.priv.base ≤ alS && alS < th.priv.base + th.priv.allocs.size) do
              unsup s!"{name} private pointer"
          pure (.next { th with pc := th.pc + 1, steps })
        else
          if (asD == 0) != (asS == 0) then
            unless ((c.L.info (.int 8)).toOption.map (·.alloc)) == some 1 do
              unsup s!"{name} i8 layout"
          if asD == 0 && asS == 0 && isMemcpyStrict name then
            unless privMemcpyDisjoint alD offD alS offS n do
              unsup s!"{name} possibly overlapping private ranges"
          pure (.memcpy (.ptr asD alD offD) (.ptr asS alS offS) n { th with pc := th.pc + 1, steps })
      | _ => unsup s!"{name} operands"
    else if isNop name then
      unless vs.all (fun x => !x.hasPtr) do unsup s!"{name} on a pointer"
      pure (.next { th with pc := th.pc + 1, steps })
    else
      unless vs.all (fun x => !x.hasPtr) do unsup s!"{name} on a pointer"
      pure (put (← extPure c rty name vs))
  | .sync (.barrier false) _ args prio =>
    let vs ← args.toList.mapM fetch
    let memFlags : Nat := match vs with
      | [] => 3
      | .int _ (.imm k) :: _ => k
      | _ => 0
    pure (.barrier prio ins.line { th with pc := th.pc + 1, steps } memFlags)
  | .sync (.barrier true) _ args prio =>
    discard (args.toList.mapM fetch)
    pure (.coll ins.line prio { kind := .sync } #[] none { th with pc := th.pc + 1, steps })
  | .sync (.simd name consts) rty args prio =>
    let .ok coll := GroupEval.collOf name rty consts c.ftz | unsup s!"collective {name}"
    let vs ← match coll.kind with
      | .mma _ =>
        args.toList.mapM fun o => do
          let v ← fetchS regs o
          match v with
          | .vec (e0 :: e1 :: rest) =>
            discard (defined e0); discard (defined e1)
            pure (.vec (e0 :: e1 :: rest))
          | _ => unsup "simdgroup_matrix operand"
      | _ => args.toList.mapM fetch
    let dst := if rty == .void then none else some ins.dst
    pure (.coll ins.line prio coll vs.toArray dst { th with pc := th.pc + 1, steps })
  | .extractelement v idx _ =>
    match ← fetchS regs v, ← fetch idx with
    | .vec es, .int w ia =>
      unless okW w && es.length > 0 do unsup "extractelement operands"
      match ia with
      | .imm k =>
        if k < es.length && k < 2 ^ w then pure (put es[k]!)
        else
          oblige (.imm 0) "extractelement index out of bounds"
          pure (put es[0]!)
      | _ =>
        discard (defined (.vec es))
        if es.length < 2 ^ w then
          oblige (← cmp .ult w ia (.imm es.length)) "extractelement index out of bounds"
        let n := min es.length (2 ^ w)
        let r ← (List.range (n - 1)).foldlM (fun acc j => do
          let k := n - 2 - j
          iteSV (← eqN w ia (.imm k)) es[k]! acc) es[n - 1]!
        pure (put r)
    | _, _ => unsup "extractelement operands"
  | .insertelement v e idx _ =>
    match ← fetchS regs v, ← fetchS regs e, ← fetch idx with
    | .vec es, ev, .int w ia =>
      if ev.isUnset then unsup "use of a local before its definition"
      else do
        unless okW w && es.length > 0 do unsup "insertelement operands"
        match ia with
        | .imm k =>
          if k < es.length && k < 2 ^ w then pure (put (.vec (es.set k ev)))
          else
            oblige (.imm 0) "insertelement index out of bounds"
            pure (put (.vec es))
        | _ =>
          discard (defined (.vec es))
          discard (defined ev)
          if es.length < 2 ^ w then
            oblige (← cmp .ult w ia (.imm es.length)) "insertelement index out of bounds"
          let es' ← (List.range es.length).mapM fun j =>
            if j < 2 ^ w then do iteSV (← eqN w ia (.imm j)) ev es[j]!
            else pure es[j]!
          pure (put (.vec es'))
    | _, _, _ => unsup "insertelement operands"
  | .shufflevector a b sh _ =>
    match ← fetchS regs a, ← fetchS regs b with
    | .vec as, .vec bs => pure (put (.vec (← shuffleSV as bs sh)))
    | _, _ => unsup "shufflevector operands"
  | .extractvalue a idx =>
    pure (put (← extractSV (← fetchS regs a) idx))
  | .insertvalue a e idx =>
    let av ← fetchS regs a
    let ev ← fetchS regs e
    if av.isUnset || ev.isUnset then unsup "use of a local before its definition"
    else pure (put (← insertSV av idx ev))
  | .br e => pure (.next (← jump e))
  | .condbr cnd te fe =>
    match ← fetch cnd with
    | .int 1 (.imm b) => pure (.next (← jump (if b % 2 = 1 then te else fe)))
    | .int 1 x => pure (.branch x (← jump te) (← jump fe))
    | _ => unsup "branch condition"
  | .switch cnd dflt cases =>
    match ← fetch cnd with
    | .int w (.imm b) =>
      unless b < 2 ^ w && w ≤ 64 do unsup "switch value"
      pure (.next (← jump ((cases.find? (·.1.toNat == b)).elim dflt (·.2))))
    | .int w x =>
      unless okW w do unsup "switch width"
      let cs ← cases.toList.mapM fun (v, e) => do
        let cond ← if v.toNat < 2 ^ w then eqN w x (.imm v.toNat) else pure (.imm 0)
        pure (cond, ← jump e)
      pure (.switch cs.toArray (← jump dflt))
    | _ => unsup "switch condition"
  | .ret v =>
    let rv ← v.mapM fetch
    let priv' := th.allocs.foldl (fun sp al => sp.setLive al false) th.priv
    match th.stack with
    | [] => pure .done
    | ⟨cf, cpc, cregs, calloc, cdst⟩ :: rest =>
      let cregs' := match rv with
        | some x => cregs.setIfInBounds th.rdst x
        | none => cregs
      pure (.next ⟨cf, cpc, cregs', calloc, cdst, rest, th.depth - 1, steps, priv', th.lane⟩)
  | .fault f => match f with
    | .unsupported w => unsup w
    | f => pure (.fault (reprStr f))
  | _ => unsup "instruction"

end AIRLean.Prove
