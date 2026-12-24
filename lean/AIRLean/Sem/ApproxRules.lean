import AIRLean.Sem.Eval
import AIRLean.Sem.MonitorCore
import AIRLean.Sem.FastDiv

/-!
# Approximate results that depend on operands

The interpreter's measured APPROX rules that `Ops.approx` cannot decide from one instruction,
as `Monitor.Env.approxAt`: used by `lake exe airlean-bin monitorcheck` (`lean/Cmd/MonitorCheck.lean`) and by the
finder (`Sem.Finder`, `lake exe airlean-bin leaneval`).
-/

namespace AIRLean.Sem.ApproxRules
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval AIRLean.Sem.Monitor
/-! ## Measured approximations that depend on operands

`Ops.approx` sees the instruction only. The interpreter's APPROX rules for what Apple's back end
folds (`tests/sem_ref/compile.py`, `tests/sem_ref/intrinsics.py`, docs/apple-gpu.md 4.x) also look
at where operands come from and at their values. `analyze` gives each instruction the
interpreter's rule: the operands it looks at and the test it makes of each lane of their values
(`Cond`), decided per step by `approxAt`. Where the interpreter's test depends on what Lean's
values do not show (an arithmetic NaN and one read from memory look the same; a poison lane holds
no value; `zeroinitializer` and a vector of zeros are one constant), the test is taken as
passed, so Lean is at least as approximate. `loaded` and `folds` are the interpreter's
(`intrinsics.loaded`, `folds`, `_alloca_stores`, `_mem_root`), with the same depths. -/

/-- A test of one lane of an operand's value. -/
inductive Pred where
  /-- A `udiv`/`urem` dividend the back end computes wrongly: `[2^32 - 128, 2^32)`. -/
  | udivBig
  /-- A zero `mad_sat` multiplicand. -/
  | zero
  /-- The all-ones value of the lane's width (`popcount`). -/
  | ones (m : UInt64)
  /-- A signed 64-bit integer the GPU converts to +-inf as half (`fp.s64_half_inf`). -/
  | halfInf
  /-- An fp32 denormal next to a folded constant (with `ftz`; `compile._denormal32`). -/
  | denormal32
  /-- A half divisor whose reciprocal is not exact (`compile.inexact_reciprocal`). -/
  | inexactRcp
  /-- A NaN or (flushed) zero inside a nested min/max the back end makes a saturate
  (`intrinsics._saturate_nest`). -/
  | nanOrZero
  /-- A NaN (`fp.arith_nan`: an arithmetic one, which Lean cannot tell from a loaded one). -/
  | nan
  /-- A NaN or infinity (`fast`/`ninf` fast-math comparisons). -/
  | nonfinite
  /-- An infinity, NaN, or subnormal (`frexp` on non-normal inputs is approximate). -/
  | nonNormal
  deriving Inhabited, BEq

/-- What the interpreter tests of the operands' values. -/
inductive Cond where
  /-- A lane of `x` passes `p` (`intrinsics.approx_when`). -/
  | lane (x : Opnd) (p : Pred)
  /-- An `fadd`/`fsub` the back end fuses with the fast `fmul`s of operands `ps` (`fma`, one
  rounding, `compile._contracted`): one of those products is not exact. -/
  | contract (ps : Array (Opnd × Opnd)) (k : FKind)
  /-- An fp32 operation on values the back end folds (`compile._unflushed`): with `ftz`, a
  denormal operand or a denormal binary64 result. -/
  | unflushed (op : BinOp) (a b : Opnd)
  /-- An fmin / fmax / clamp whose operands tie with different bits (`intrinsics._folded_ties`). -/
  | ties (xs : Array Opnd)
  /-- `fmedian3`: a lane where at least two of the three operands are NaN (`docs/apple-gpu.md 4.5`). -/
  | twoNaN (a b c : Opnd)
  deriving Inhabited

inductive ARule where
  /-- `Ops.approx` decides. -/
  | none
  | always
  /-- Approximate when one of `cs` holds; else exact if `exact` (whatever `Ops.approx` says of
  the instruction alone), else as `Ops.approx` says. -/
  | when (cs : Array Cond) (exact : Bool)
  deriving Inhabited

def udivWrongFrom : UInt64 := 0xFFFFFF80
def two32 : UInt64 := 0x100000000

/-! ### Where values come from (`intrinsics.py`) -/

/-- What `analyze` knows of a function's registers. -/
structure Info where
  nparams : Nat
  defs : Array (Option POp)
  /-- The incoming values of each phi (from the edges' moves). -/
  phis : Array (Array Opnd)
  /-- For each `alloca` register, the values stored into it, or `none` when it may be written
  otherwise (`_alloca_stores`). -/
  stores : Array (Option (Array Opnd))
  /-- `foldT[d][r]`: `folds` of register `r` at depth `d`. -/
  foldT : Array (Array Bool)
  /-- `loadT[d][r]`: `loaded` of register `r` at depth `d`. -/
  loadT : Array (Array Bool)
  /-- The registers holding a half or bfloat converted to float (`_narrow_values`). -/
  narrow : Array Bool

def Info.defOf (I : Info) (r : Nat) : Option POp := (I.defs[r]?).getD Option.none
def Info.isParam (I : Info) (r : Nat) : Bool := r ≥ 1 && r ≤ I.nparams
def Info.isPhi (I : Info) (r : Nat) : Bool := !(I.phis.getD r #[]).isEmpty

def Info.folds (I : Info) (o : Opnd) (d : Nat := 8) : Bool :=
  match o with
  | .const _ => true
  | .reg r => ((I.foldT[d]?).bind (·[r]?)).getD false

def Info.loaded (I : Info) (o : Opnd) (d : Nat := 8) : Bool :=
  match o with
  | .const _ => false
  | .reg r => ((I.loadT[d]?).bind (·[r]?)).getD false

def Info.isNarrow (I : Info) : Opnd → Bool
  | .reg r => I.narrow.getD r false
  | .const _ => false

/-- `_mem_root`: the pointer `p` followed through `getelementptr`, `bitcast` and
`addrspacecast`, and the indices on the way. -/
def memRoot (defs : Array (Option POp)) (p : Opnd) : Opnd × Array Opnd := Id.run do
  let mut p := p
  let mut idx : Array Opnd := #[]
  for _ in [0:32] do
    match p with
    | .reg r => match (defs[r]?).getD Option.none with
      | some (.gep _ _ b is _) => idx := idx ++ is; p := b
      | some (.cast .bitcast _ _ _ a _) | some (.cast .addrspacecast _ _ _ a _) => p := a
      | _ => return (p, idx)
    | .const _ => return (p, idx)
  return (p, idx)

/-- The phi moves of every edge of `f`'s terminators. -/
def edgesOf (op : POp) : List Edge :=
  match op with
  | .br e => [e]
  | .condbr _ t e => [t, e]
  | .switch _ e cs => e :: cs.toList.map (·.2)
  | _ => []

/-- The callee name split at dots. -/
def parts (n : String) : List String := n.splitOn "."

/-- `nm` without a `fast_` and then a `precise_` prefix (`intrinsics._minmax_parts`). -/
def stripFP (nm : String) : String :=
  let nm := ((nm.dropPrefix? "fast_").map (·.toString)).getD nm
  ((nm.dropPrefix? "precise_").map (·.toString)).getD nm

def info (f : PFn) : Info := Id.run do
  let n := f.nregs
  let mut defs : Array (Option POp) := Array.replicate n Option.none
  let mut phis : Array (Array Opnd) := Array.replicate n #[]
  for i in f.code do
    if i.dst != 0 then defs := defs.setIfInBounds i.dst (some i.op)
    for e in edgesOf i.op do
      for (dst, src) in e.moves do
        phis := phis.modify dst (·.push src)
  -- `_alloca_stores`: the alloca each pointer register is moved from, to a fixpoint
  let mut rootA : Array Nat := Array.replicate n 0
  for i in f.code do
    if let .alloca .. := i.op then
      if i.dst != 0 then rootA := rootA.setIfInBounds i.dst i.dst
  let mut changed := true
  while changed do
    changed := false
    for i in f.code do
      if i.dst != 0 && rootA.getD i.dst 0 == 0 then
        let src : Option Opnd := match i.op with
          | .gep _ _ b _ _ | .cast .bitcast _ _ _ b _ | .cast .addrspacecast _ _ _ b _ => some b
          | _ => Option.none
        if let some (.reg b) := src then
          let r := rootA.getD b 0
          if r != 0 then
            rootA := rootA.setIfInBounds i.dst r
            changed := true
  let mut stores : Array (Option (Array Opnd)) := Array.replicate n Option.none
  for i in f.code do
    if let .alloca .. := i.op then
      if i.dst != 0 then stores := stores.setIfInBounds i.dst (some #[])
  let rootOf (o : Opnd) : Nat := match o with
    | .reg x => rootA.getD x 0
    | .const _ => 0
  for i in f.code do
    let rd := FastDiv.reads i
    for k in [0:rd.size] do
      let v := rd[k]!
      let r := rootOf v
      if r != 0 && (stores.getD r Option.none).isSome then
        let ok := match i.op with
          | .load .. => true
          | .gep .. | .cast .bitcast .. | .cast .addrspacecast .. => k == 0
          | .ext name _ _ => name.startsWith "llvm.lifetime."
          | _ => false
        let stored : Option Opnd := match i.op with
          | .store _ x _ _ => if k == 1 then some x else Option.none
          | _ => Option.none
        if let some x := stored then stores := stores.modify r (·.map (·.push x))
        else if !ok then stores := stores.setIfInBounds r Option.none
    for e in edgesOf i.op do
      for (_, src) in e.moves do
        let r := rootOf src
        if r != 0 then stores := stores.setIfInBounds r Option.none
  let defOf (r : Nat) : Option POp := (defs[r]?).getD Option.none
  let isParam (r : Nat) : Bool := r ≥ 1 && r ≤ f.nparams
  let atT (t : Array Bool) : Opnd → Bool
    | .const _ => true
    | .reg r => t.getD r false
  -- `folds` and `loaded`, depth by depth (`folds(v, 0)` is false; `loaded(v, 0)` is true for
  -- an argument only)
  let mut foldT : Array (Array Bool) := #[Array.replicate n false]
  let mut loadT : Array (Array Bool) := #[Array.ofFn (n := n) fun r => isParam r.val]
  for _ in [0:8] do
    let pf := foldT.back!
    let pl := loadT.back!
    let fd : Array Bool := Array.ofFn (n := n) fun ⟨r, _⟩ =>
      if isParam r then false else match defOf r with
      | Option.none => false
      | some op => match op with
        | .alloca .. => false
        | .call .. => true
        | .fault _ => true
        | .load _ p _ =>
          let (root, idx) := memRoot defs p
          match root with
          | .reg q => match defOf q with
            | some (.alloca ..) => match stores.getD q Option.none with
              | Option.none => true
              | some vs => vs.any (atT pf)
            | some (.load ..) => atT pf root
            | _ => false
          | .const (.ptr as _) => as != 3 && idx.all (atT pf)
          | .const _ => idx.all (atT pf)
        | .select _ a b _ => atT pf a && atT pf b
        | op => let xs := FastDiv.reads { op, line := 0 }
          !xs.isEmpty && xs.all (atT pf)
    let ld : Array Bool := Array.ofFn (n := n) fun ⟨r, _⟩ =>
      if isParam r then true else match defOf r with
      | some (.load _ p _) =>
        let (root, _) := memRoot defs p
        match root with
        | .reg q => match defOf q with
          | some (.alloca ..) => match stores.getD q Option.none with
            | Option.none => false
            | some vs => !vs.isEmpty && vs.all fun
              | .reg x => pl.getD x false
              | .const _ => false
          | _ => !pf.getD q false
        | .const (.ptr as p) => as == 3 && p.alloc ≥ firstId
        | .const _ => false
      | _ => false
    foldT := foldT.push fd
    loadT := loadT.push ld
  -- `_narrow_values`, to a fixpoint
  let mut narrow : Array Bool := Array.replicate n false
  changed := true
  while changed do
    changed := false
    let nw := narrow
    let nr (o : Opnd) : Bool := match o with
      | .reg x => nw.getD x false
      | .const _ => false
    for i in f.code do
      if i.dst != 0 && !nw.getD i.dst false then
        let yes := match i.op with
          | .cast .fpext _ src _ _ _ => (laneOf src matches .float .half | .float .bfloat)
          | .fneg _ _ a | .extractelement a _ _ => nr a
          | .insertelement a b _ _ | .shufflevector a b _ _ => nr a || nr b
          | .ext name _ as => match parts name with
            | ["air", "convert", "f", dt, "f", st] =>
              dt.endsWith "f32" && (st.endsWith "f16" || st.endsWith "bf16")
            | p :: fam :: _ =>
              (p == "air" || p == "llvm") &&
                ["fabs", "rint", "floor", "ceil", "trunc", "round"].contains fam &&
                (as[0]?).any nr
            | _ => false
          | _ => false
        if yes then
          narrow := narrow.setIfInBounds i.dst true
          changed := true
    for r in [0:n] do
      if !narrow.getD r false && (phis.getD r #[]).any nr then
        narrow := narrow.setIfInBounds r true
        changed := true
  return { nparams := f.nparams, defs, phis, stores, foldT, loadT, narrow }

/-! ### Constants -/

/-- A scalar float constant, or a vector constant whose lanes have one bit pattern
(`_const_float`), as binary64; a vector of zeros is left out (`zeroinitializer` is not one for
the interpreter). -/
def constFloat : Opnd → Option _root_.Float
  | .const (.flt k b) => some (Float.toF64 k b)
  | .const (.vec es) => match (es[0]? : Option Val) with
    | some (.flt k b) =>
      if b != 0 && es.all (fun (v : Val) => match v with | .flt k' b' => k' == k && b' == b | _ => false) then
        some (Float.toF64 k b)
      else Option.none
    | _ => Option.none
  | _ => Option.none

/-- `constFloat`, a vector of zeros included (as `0.0`). -/
def constFloatZ : Opnd → Option _root_.Float
  | o@(.const (.vec es)) => match constFloat o with
    | some x => some x
    | Option.none =>
      if !es.isEmpty && es.all (fun (v : Val) => match v with | .flt _ 0 => true | _ => false) then some 0 else Option.none
  | o => constFloat o

/-- The lanes of a value. -/
def lanesOf : Val → Array Val
  | .vec es => es
  | v => #[v]

/-- `_int_splat`: an integer constant or a vector constant whose lanes are equal (not a vector
of zeros, which may be a `zeroinitializer`). -/
def intSplat : Opnd → Option UInt64
  | .const (.int _ v) => some v
  | .const (.vec es) => match (es[0]? : Option Val) with
    | some (.int w v) =>
      if v != 0 && es.all (fun (u : Val) => match u with | .int w' v' => w' == w && v' == v | _ => false) then some v
      else Option.none
    | _ => Option.none
  | _ => Option.none

/-- `_one`: the constant +1.0 (scalar or every vector lane). -/
def isOne : Opnd → Bool
  | .const v => let ls := lanesOf v
    !ls.isEmpty && ls.all fun | .flt k b => Float.toF64 k b == 1 | _ => false
  | .reg _ => false

/-! ### `minmax_const_operand` -/

/-- `_half_inexact`: a float constant with a lane half cannot represent, or a value the back end
may fold (an operand of unknown type counts as a float). -/
def halfInexact (I : Info) : Opnd → Bool
  | o@(.reg _) => I.folds o
  | .const v => (lanesOf v).any fun
    | .flt k b =>
      let x := Float.toF64 k b
      x == x && Float.toF64 .half (Float.cvtR .double .half (Float.rndFor .half) x.toBits) != x
    | _ => false

/-- `_int_half_inexact`: an integer constant above 2048 in magnitude (an address too), or a value
the back end may fold. -/
def intHalfInexact (I : Info) : Opnd → Bool
  | o@(.reg _) => I.folds o
  | .const v => (lanesOf v).any fun
    | .int _ x => 2048 < x && x < 0 - 2048
    | .ptr .. => true
    | _ => false

/-- The direct arms of `o` (`_arms` one level): a `select`'s, a phi's incoming values, the values
stored into the private variable it is loaded from; `some #[]` when none; `none` when that
variable may be written otherwise. -/
def directArms (I : Info) (o : Opnd) : Option (Array Opnd) :=
  match o with
  | .reg r =>
    if I.isPhi r then some (I.phis.getD r #[]) else
    match I.defOf r with
    | some (.select _ a b _) => some #[a, b]
    | some (.load _ p _) => match (memRoot I.defs p).1 with
      | .reg q => match I.defOf q with
        | some (.alloca ..) => I.stores.getD q Option.none
        | _ => some #[]
      | .const _ => some #[]
    | _ => some #[]
  | .const _ => some #[]

/-- `_arms`: the values `o` may take as an arm, followed `d` levels; `#[o]` when it has none. -/
def arms (I : Info) (o : Opnd) (d : Nat) : Option (Array Opnd) :=
  match d with
  | 0 => some #[o]
  | d + 1 =>
    match directArms I o with
    | Option.none => Option.none
    | some xs =>
      if xs.isEmpty then some #[o]
      else xs.foldlM (fun acc x => (acc ++ ·) <$> arms I x d) #[]

/-- The operand `a` of a conversion to float: an integer half need not represent. -/
def convArms (I : Info) (a : Opnd) (d : Nat) : Bool :=
  match arms I a d with
  | Option.none => true
  | some xs => xs.any (intHalfInexact I)

private def mcoTailWith (I : Info) (go : Opnd → Bool) (o : Opnd) : Bool :=
  match directArms I o with
  | Option.none => true
  | some xs =>
    if !xs.isEmpty then xs.any fun a => halfInexact I a || go a
    else match o with
      | .reg r => match I.defOf r with
        | some (.ext n _ as) => match parts n with
          | "air" :: fam :: _ =>
            if ["fmin", "fmax", "fast_fmin", "fast_fmax"].contains fam then as.any (halfInexact I)
            else (fam == "clamp" || fam == "fast_clamp") && as.size == 3 && halfInexact I as[2]!
          | _ => false
        | _ => false
      | .const _ => false

/-- `minmax_const_operand`: `o`, the float operand of a conversion to half, is (a lane of) a min
or max with a float constant half cannot represent, through `select`, phi and private variables;
or an integer such value converted to float; or a call of a function not inlined. -/
def mco (I : Info) (o : Opnd) (d : Nat := 4) : Bool :=
  match d with
  | 0 => false
  | d + 1 =>
    let o := match o with
      | .reg r => match I.defOf r with
        | some (.extractelement a@(.reg _) _ _) => a
        | _ => o
      | _ => o
    match o with
    | .const _ => false
    | .reg r =>
      if I.isParam r || (!I.isPhi r && (I.defOf r).isNone) then false else
      match (if I.isPhi r then Option.none else I.defOf r) with
      | some (.call ..) => true
      | some (.cast .uitofp _ _ _ a _) | some (.cast .sitofp _ _ _ a _) => convArms I a (d + 1)
      | some (.ext n _ as) =>
        if n.startsWith "air.convert.f." then (as[0]?).any (convArms I · (d + 1)) else mcoTailWith I (fun a => mco I a d) o
      | _ => mcoTailWith I (fun a => mco I a d) o

def mcoTail (I : Info) (o : Opnd) (d : Nat) : Bool :=
  mcoTailWith I (fun a => mco I a (d - 1)) o

/-! ### `compile._nan_tests_only` -/

/-- The users of each register (an instruction index; a phi move: `none`). -/
def usersOf (f : PFn) : Array (Array (Option Nat)) := Id.run do
  let mut us : Array (Array (Option Nat)) := Array.replicate f.nregs #[]
  for pc in [0:f.code.size] do
    let i := f.code[pc]!
    for o in FastDiv.reads i do
      if let .reg x := o then us := us.modify x (·.push (some pc))
    for e in edgesOf i.op do
      for (_, src) in e.moves do
        if let .reg x := src then us := us.modify x (·.push Option.none)
  return us

/-- `make_icmp_fn(p, w)(x, y)`. -/
def icmpW (p : ICmp) (w : Nat) (x y : UInt64) : Bool :=
  let s (v : UInt64) : Int := if w > 0 && (v >>> (w - 1).toUInt64) &&& 1 == 1 then v.toNat - 2 ^ w else v.toNat
  match p with
  | .eq => x == y | .ne => x != y
  | .ugt => x > y | .uge => x ≥ y | .ult => x < y | .ule => x ≤ y
  | .sgt => s x > s y | .sge => s x ≥ s y | .slt => s x < s y | .sle => s x ≤ s y

/-- Every use of register `r`, the bits of a float of kind `k` as a `w`-bit integer, is an `and`
with a constant whose uses all compare it with a constant, with the same answer for every NaN
(isnan, isinf as metal_stdlib writes them). -/
def nanTestsOnly (f : PFn) (us : Array (Array (Option Nat))) (r : Nat) (k : FKind) (w : Nat) :
    Bool :=
  let e : Option UInt64 := match k with
    | .float => some 0x7F800000 | .half => some 0x7C00 | .bfloat => some 0x7F80 | .double => Option.none
  let full : UInt64 := if w ≥ 64 then 0 - 1 else (1 <<< w.toUInt64) - 1
  match e with
  | Option.none => false
  | some e => (us.getD r #[]).all fun
    | Option.none => false
    | some pc => match ((f.code[pc]?).map (·.op) : Option POp), (f.code[pc]?).map (·.dst) with
      | some (.ibin .and _ _ (.reg x) b), some dst =>
        match intSplat b with
        | Option.none => false
        | some m =>
          x == r && dst != 0 && m &&& e == e &&
          let man := ((1 <<< (w - 1).toUInt64) - 1) &&& ~~~e
          let lo := e ||| (if m &&& man == man then 1 else 0)
          let hi := m &&& full
          let signedOk := (m &&& full) >>> (w - 1).toUInt64 == 0
          (us.getD dst #[]).all fun
            | Option.none => false
            | some pc' => match ((f.code[pc']?).map (·.op) : Option POp) with
              | some (.icmp p _ (.reg y) c) => match intSplat c with
                | Option.none => false
                | some k =>
                  let k := k &&& full
                  let signed := match p with | .sgt | .sge | .slt | .sle => true | _ => false
                  y == dst && !(signed && !signedOk) &&
                    (if p == .eq || p == .ne then !(lo ≤ k && k ≤ hi && lo != hi)
                     else icmpW p w lo k == icmpW p w hi k)
              | _ => false
      | _, _ => false

/-! ### The rules -/

private def contractSource (I : Info) (contractFl : Flags → Bool) : Nat → Opnd → Option (Bool × Opnd × Opnd)
  | 0, _ => Option.none
  | d + 1, .reg r => match I.defOf r with
    | some (.fneg _ _ a) => contractSource I contractFl d a
    | some (.fbin .fmul fl _ x y) => if contractFl fl then some (false, x, y) else Option.none
    | some (.fbin .fdiv fl _ x y) => if contractFl fl then some (true, x, y) else Option.none
    | _ => Option.none
  | _ + 1, .const _ => Option.none

/-- The rule of each instruction of a function, and `folds` (depth 8). -/
def analyze (f : PFn) : Array ARule × (Opnd → Bool) := Id.run do
  let I := info f
  let us := usersOf f
  let folds (o : Opnd) : Bool := I.folds o
  let loaded (o : Opnd) : Bool := I.loaded o
  let isReg (o : Opnd) : Bool := o matches .reg _
  let contractFl (fl : Flags) : Bool := fl.any fun x => x == "fast" || x == "contract"
  -- the fast `fmul`/`fdiv` an operand is, also through `fneg` (`compile._contract_source`)
  let source := contractSource I contractFl
  let mk (cs : Array Cond) (exact : Bool) : ARule :=
    if cs.isEmpty && !exact then .none else .when cs exact
  let fbinRule (op : BinOp) (fl : Flags) (k : FKind) (a b : Opnd) : ARule := Id.run do
    -- `rcp_division`: approximate (`Ops.approx`), unless `FastDiv` marks it (`withRules`)
    if (op == .fdiv || op == .frem) && (k == .float || k == .bfloat) &&
        fl.any (fun x => x == "fast" || x == "arcp" || x == "afn") then return .none
    -- 1.0 / x of a narrow x, also with a 1.0 the back end folds
    if op == .fdiv && k == .float && (isOne a || (isReg a && folds a)) && I.isNarrow b then
      return .always
    let mut cs : Array Cond := #[]
    -- half x / c with a c the back end knows: x * half(1 / c)
    if op == .fdiv && k == .half && folds b then cs := cs.push (.lane b .inexactRcp)
    -- fp32 next to folded values (with `ftz`, `approxAt`)
    if k == .float then
      let ka := isReg a && folds a
      let kb := isReg b && folds b
      if (ka || kb) && folds a && folds b then cs := cs.push (.unflushed op a b)
      else
        if ka then cs := cs.push (.lane b .denormal32)
        if kb then cs := cs.push (.lane a .denormal32)
    if (op == .fadd || op == .fsub) && contractFl fl then
      let srcs := [a, b].filterMap (source 4)
      if srcs.any (·.1) then return .always
      if !srcs.isEmpty then cs := cs.push (.contract (srcs.map (·.2)).toArray k)
    return mk cs ((op == .fadd || op == .fsub) && k != .double)
  -- fmin / fmax / clamp / minnum / maxnum: ties (`_folded_ties`) and nested saturates
  -- (`_saturate_nest`)
  let mmName (n : String) : Option String := match parts n with
    | "air" :: fam :: _ => let nm := stripFP fam
      if nm == "fmin" || nm == "fmax" || nm == "clamp" || nm == "fmin3" || nm == "fmax3" then
        some nm
      else Option.none
    | "llvm" :: b :: _ => if b == "minnum" || b == "maxnum" then some b else Option.none
    | _ => Option.none
  let nest (as : Array Opnd) : Array Cond := Id.run do
    if !(as.any (constFloatZ · |>.isSome)) then return #[]
    let mut cs : Array Cond := #[]
    for v in as do
      if let .reg r := v then
        if let some (.ext n' _ as') := I.defOf r then
          if (mmName n').isSome then
            let cs' := (as.filterMap constFloatZ) ++ as'.filterMap constFloatZ
            if as'.any (constFloatZ · |>.isSome) && cs'.any (· == 0) && cs'.any (· == 1) then
              for x in as' do
                if (constFloat x).isNone then cs := cs.push (.lane x .nanOrZero)
    return cs
  let minmaxRule (nm : String) (as : Array Opnd) : ARule :=
    let n := if nm == "clamp" || nm == "fmin3" || nm == "fmax3" then 3 else 2
    let xs := as.extract 0 n
    let tiesC : Array Cond :=
      if xs.all (fun x => !isReg x || loaded x) && (n == 2 || (xs[0]?).any loaded) then #[]
      else #[.ties xs]
    if nm == "clamp" && as.size == 3 then
      match constFloat as[1]!, constFloat as[2]! with
      | some lo, some hi =>
        if lo == 0 && hi == 1 then
          -- a saturate: Lean's clamp gives its value, unless the lower bound is -0.0
          let negZero := match as[1]! with
            | .const v => (lanesOf v).any fun | .flt k b => Float.neg k b | _ => true
            | _ => true
          if negZero then .always else mk (nest as) false
        else mk (tiesC ++ nest as) false
      | _, _ => mk (tiesC ++ nest as) false
    else if nm == "fmin" || nm == "fmax" then
      if as.size == 2 then mk (tiesC ++ nest as) false else .none
    else if nm == "fmin3" || nm == "fmax3" then
      if as.size == 3 then mk (tiesC ++ nest as) false else .none
    else mk (tiesC ++ nest as) false
  let rules := f.code.map fun i => match i.op with
    | .ibin op _ (.int w) a _ =>
      if (op == .udiv || op == .urem) && (w == 32 || w == 64) && !loaded a then
        .when #[.lane a .udivBig] false
      else .none
    | .fbin op fl k a b => fbinRule op fl k a b
    | .fneg _ k a =>
      -- Apple GPU back end (docs/apple-gpu.md 4.4, matching `DiffExec.mark`):
      -- half negation of a NaN may flip/canonicalize the sign bit differently.
      if k == .half then .when #[.lane a .nan] false else .none
    | .fcmp _ fl _ a b =>
      -- Mesa KK_WORKAROUND_14 (measured on M4 Pro / macOS 27.2, docs/apple-gpu.md 12):
      -- under MTLMathModeRelaxed (reassoc/nsz/arcp/contract/afn, without nnan) Apple's back end
      -- folds `0.0 < abs(NaN)` to `true`; under `fast`/`ninf`, ±Inf and NaN operands are also
      -- approximate (matching `DiffExec.fpInexact`).
      if fl.any (fun x => ["fast", "ninf"].contains x) then
        .when #[.lane a .nonfinite, .lane b .nonfinite] false
      else if fl.any (fun x => ["nnan", "reassoc", "nsz", "arcp", "contract", "afn"].contains x) then
        .when #[.lane a .nan, .lane b .nan] false
      else .none
    | .cast .sitofp _ src dst a _ =>
      if laneOf src matches .int 64 then
        if laneOf dst matches .float .half then .when #[.lane a .halfInf] true else .none
      else .none
    | .cast .fptrunc _ src dst a _ =>
      if laneOf dst matches .float .half then (if mco I a then .always else .none)
      else if (laneOf src matches .float .float) && (laneOf dst matches .float .bfloat) then
        -- Cross-generation Apple GPU rule (docs/apple-gpu.md 10): Apple9 flushes fp32 subnormals
        -- to 0 and maps NaN to 0x7fc0, while Apple7/Apple8 software-emulate bfloat without input
        -- FTZ and map NaN to 0x7fff/0xffff. Normal finite inputs agree bit-for-bit on all chips.
        .when #[.lane a .denormal32, .lane a .nan] false
      else .none
    | .cast .bitcast _ src dst a _ =>
      if (src matches .ptr ..) && (dst matches .ptr ..) || src == dst then .none else
      match laneOf src, laneOf dst with
      | .float k, .int w =>
        let bits := match k with | .half | .bfloat => 16 | .float => 32 | .double => 64
        if w == bits && i.dst != 0 && nanTestsOnly f us i.dst k w then .none
        else .when #[.lane a .nan] false
      | .float _, _ => .when #[.lane a .nan] false
      | _, _ => .none
    | .ext n rty as =>
      let p := parts n
      let fam := (p[1]?).getD ""
      match laneOf rty with
      | .int w =>
        if p.head? == some "air" && fam == "mad_sat" && (w == 16 || w == 32) then
          mk ((as.extract 0 2).filterMap fun x =>
            if loaded x then Option.none else some (.lane x .zero)) false
        else if (p.head? == some "air" && fam == "popcount") ||
            (p.head? == some "llvm" && fam == "ctpop") then
          match (as[0]? : Option Opnd) with
          | some x@(.reg _) =>
            if loaded x then .none
            else .when #[.lane x (.ones (if w ≥ 64 then 0 - 1 else (1 <<< w.toUInt64) - 1))] false
          | _ => .none
        else .none
      | .float k =>
        if n.startsWith "air.simdgroup_matrix_8x8_multiply_accumulate" then .always
        else if p.head? == some "air" && fam == "convert" then
          let rest := p.drop 2
          let rest := if rest.head? == some "sat" then rest.drop 1 else rest
          let strip (t : String) : String :=
            if t.startsWith "v" then (t.drop 1).dropWhile Char.isDigit |>.toString else t
          match rest.map strip with
          | ["f", "f16", "s", "i64"] => (as[0]?.map fun a => .when #[.lane a .halfInf] true).getD .always
          | ["f", "f16", "u", "i64"] => .when #[] true
          | _ =>
            match p with
            | ["air", "convert", "f", dt, "f", st] =>
              if dt.endsWith "f16" && !dt.endsWith "bf16" && st.endsWith "f32" &&
                  (as[0]?).any (mco I) then .always
              else if dt.endsWith "bf16" && st.endsWith "f32" then
                (as[0]?.map fun a => .when #[.lane a .denormal32, .lane a .nan] false).getD .none
              else .none
            | _ => .none
        else if let some nm := mmName n then minmaxRule nm as
        else if k == .half &&
            ((p.head? == some "air" && (stripFP fam == "fabs" || stripFP fam == "fneg")) ||
             (p.head? == some "llvm" && fam == "fabs")) then
          (as[0]?.map fun a => .when #[.lane a .nan] false).getD .none
        else if k == .float && p.head? == some "air" && stripFP fam == "fmedian3" && as.size ≥ 3 then
          .when #[.twoNaN as[0]! as[1]! as[2]!] false
        else if (p.head? == some "air" && stripFP fam == "copysign" && as.size == 2) ||
            (p.head? == some "llvm" && fam == "copysign") then
          if k == .double then .none else (as[1]?.map fun y => .when #[.lane y .nan] true).getD .none
        else if k == .half && p.head? == some "air" && stripFP fam == "fract" then
          (as[0]?.map fun a => .when #[.lane a .nonfinite] true).getD .always
        else if p.head? == some "air" && ["sqrt", "rsqrt"].contains (stripFP fam) &&
            k == .float && (as[0]?).any I.isNarrow then .always
        else if isFrexp n then
          if k == .double then .always
          else (as[0]?.map fun a => .when #[.lane a .nonNormal] true).getD .always
        else .none
      | _ => if n.startsWith "air.simdgroup_matrix_8x8_multiply_accumulate" then .always else .none
    | _ => .none
  return (rules, folds)

/-- The rules for `Check.Replay` (`approxNotes`), which decides the rules on integers and fp32
denormals per value itself: `.always` also where the interpreter's test is one the replay does
not make (a half division by a folded constant, the ties and saturates of min / max). -/
def rules (f : PFn) : Array ARule × (Opnd → Bool) :=
  let (rs, folds) := analyze f
  (rs.map fun
    | .when cs e =>
      if cs.any (fun | .ties _ | .lane _ .inexactRcp | .lane _ .nanOrZero => true | _ => false)
      then .always else .when cs e
    | r => r, folds)

/-- `compile._contracted`'s test: the product of `x` and `y` (of kind `k`, fp32 and bfloat
flushed with `ftz`) is not exact in `k`. Exact in binary64 for these kinds. -/
def inexactProduct (k : FKind) (ftz : Bool) (x y : UInt64) : Bool :=
  let fl := ftz && (k == .float || k == .bfloat)
  let d (a : UInt64) : _root_.Float :=
    let b := Float.fpext k .double false a
    -- below 2^-126 (a binary64 exponent field under 897): flushed to a zero of that sign
    _root_.Float.ofBits (if fl && (b >>> 52) &&& 0x7FF < 897 then b &&& 0x8000000000000000 else b)
  let p := d x * d y
  p == p && d (Float.cvtR .double k (Float.rndFor k) p.toBits) != p

/-- Does a lane value pass the test? A value that is not of the tested kind (poison, undef: the
interpreter tests its garbage value) passes. -/
def Pred.holds (ftz : Bool) : Pred → Val → Bool
  | .udivBig, .int _ x => udivWrongFrom ≤ x && x < two32
  | .zero, .int _ x => x == 0
  | .ones m, .int _ x => x &&& m == m
  | .halfInf, .int _ v =>
    let m := if v >>> 63 == 1 then (0 - v) else v
    65504 < m && m < 65520
  | .denormal32, .flt _ b => ftz && Float.isSub .float b
  | .inexactRcp, .flt k b =>
    let x := Float.toF64 k b
    x != x || (x != 0 && x.abs != 1 / 0 && (x.toBits &&& 0xFFFFFFFFFFFFF != 0 || (k == .half && x.abs < 1.0 / 32768.0)))
  | .nanOrZero, .flt k b => Float.isNaN k b || Float.isZero k (Float.fz32 k ftz b)
  | .nan, .flt k b => Float.isNaN k b
  | .nonfinite, .flt k b => Float.isNaN k b || Float.isInf k b
  | .nonNormal, .flt k b => Float.isInf k b || Float.isNaN k b || Float.isSub k b
  | _, _ => true

/-- A binary64 value an fp32 denormal would be (`_denormal32`). -/
def denormal64 (x : _root_.Float) : Bool := x != 0 && x.abs < 1.1754943508222875e-38

/-- Does the condition hold for the registers `regs`? -/
def Cond.holds (ftz : Bool) (regs : Array Val) : Cond → Bool
  | .lane x p => match fetch regs x with
    | .vec es => es.any (p.holds ftz)
    | v => p.holds ftz v
  | .contract ps k => ps.any fun (a, b) => match fetch regs a, fetch regs b with
    | .flt _ x, .flt _ y => inexactProduct k ftz x y
    | .vec xs, .vec ys => (xs.zip ys).any fun
      | (.flt _ x, .flt _ y) => inexactProduct k ftz x y
      | _ => true
    | _, _ => true
  | .unflushed op a b => ftz &&
    let one (u v : Val) : Bool := match u, v with
      | .flt .float x, .flt .float y =>
        let dx := Float.toF64 .float x
        let dy := Float.toF64 .float y
        let r : _root_.Float := match op with
          | .fadd => dx + dy | .fsub => dx - dy | .fmul => dx * dy
          | .fdiv => if dy == 0 then 0 else dx / dy
          | _ => 0
        Float.isSub .float x || Float.isSub .float y || denormal64 r
      | _, _ => true
    match fetch regs a, fetch regs b with
    | .vec xs, .vec ys => (xs.zip ys).any fun (u, v) => one u v
    | u, v => one u v
  | .ties xs =>
    let vs := xs.map fun x => lanesOf (fetch regs x)
    let w := vs.foldl (fun m l => max m l.size) 0
    (List.range w).any fun i =>
      let ls := vs.map fun l => if l.size == 1 then l[0]! else l.getD i (.poison (.int 1))
      (List.range ls.size).any fun p => (List.range ls.size).any fun q => p < q &&
        match ls[p]!, ls[q]! with
        | .flt k x, .flt k' y =>
          k == k' && Float.toF64 k (Float.fz32 k ftz x) == Float.toF64 k (Float.fz32 k ftz y) &&
            x != y
        | _, _ => true
  | .twoNaN a b c =>
    let la := lanesOf (fetch regs a)
    let lb := lanesOf (fetch regs b)
    let lc := lanesOf (fetch regs c)
    let w := max la.size (max lb.size lc.size)
    let isNan : Val → Bool
      | .flt k x => Float.isNaN k x
      | _ => true
    (List.range w).any fun i =>
      let va := if la.size == 1 then la[0]! else la.getD i (.poison (.int 1))
      let vb := if lb.size == 1 then lb[0]! else lb.getD i (.poison (.int 1))
      let vc := if lc.size == 1 then lc[0]! else lc.getD i (.poison (.int 1))
      [va, vb, vc].countP isNan ≥ 2

/-- `Env.approxAt` from the rules of every function: `none` where `Ops.approx` decides. -/
def approxAt (ftz : Bool) (rs : Array (Array ARule)) (fn pc : Nat) (regs : Array Val) :
    Option Bool :=
  match (rs.getD fn #[]).getD pc .none with
  | .none => none
  | .always => some true
  | .when cs exact =>
    if cs.any (·.holds ftz regs) then some true else if exact then some false else none

/-- A prepared program with the fast divisions the model computes marked (`FastDiv.mark`;
`fast`: fp32 is flushed and the reciprocal table is known), and the rules (`analyze`) of every
function. -/
def withRules (p : Prog) (fast : Bool) : Prog × Array (Array ARule) :=
  let rs := p.fns.map analyze
  if !fast then (p, rs.map (·.1)) else
  let fns := (p.fns.zip rs).map fun (f, (_, folds)) => FastDiv.mark folds f
  ({ p with fns }, (fns.zip rs).map fun (f, (r, _)) =>
    r.mapIdx fun pc a => match ((f.code[pc]?).map (·.op) : Option POp) with
      | some (.fbin .fdiv fl _ _ _) => if fl.contains FastDiv.fastFlag then .none else a
      | _ => a)

end AIRLean.Sem.ApproxRules
