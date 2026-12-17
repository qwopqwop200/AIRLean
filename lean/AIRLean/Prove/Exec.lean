import AIRLean.Prove.Dag
import AIRLean.Sem.Concrete

/-!
# Symbolic evaluation of one thread

`step` runs one instruction of the program `Sem.Eval.prepare` made, as `Sem.Eval.step` does with
`Sem.Concrete.ops`, on symbolic values (`SV`, nodes of a `Dag`): the same prepared code, the same
register numbering and phi moves, the same step count. Where the concrete step would make
poison or fault (signed overflow under `nsw`, a shift by the width or more, division by zero,
an access out of bounds), the symbolic step records an **obligation**, a 1-bit node that must be
1 for the step to have the value given (`Path.obls`). A program a symbolic step does not model
gives `unsupported` (the prove run answers UNKNOWN), never a guess:
* integer operations, comparisons, casts, `select`, `freeze` of non-poison, `getelementptr`;
* float arithmetic, comparisons and conversions of `Sem.Float` as opaque nodes (`Opq`), unless
  the evaluator marks the instruction approximate (`PI.note`);
* loads and stores of scalars in shared memory (the scheduler's requests), the threadgroup
  barrier, branches, `ret`;
* not: private memory (`alloca`), calls of defined functions, atomics, SIMD-group functions,
  vectors and aggregates, pointer comparisons and pointer-integer casts, undef and poison
  constants.
-/

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval

/-- A symbolic value: an integer (a `w`-bit node), a float (a 64-bit node: the `UInt64` pattern
of `Val.flt`), a pointer (address space, allocation, a 64-bit offset node read signed), or a
register not yet written. -/
inductive SV where
  | int (w : Nat) (a : Arg)
  | flt (k : FKind) (a : Arg)
  | ptr (as alloc : Nat) (off : Arg)
  | unset
  deriving Inhabited, BEq, Repr

/-- A 64-bit two's complement offset as a natural number (`none` outside the signed range). -/
def offImm (o : Int) : Option Nat :=
  if -(2 ^ 63 : Int) ≤ o ∧ o < 2 ^ 63 then some (o % (2 ^ 64 : Int)).toNat else none

/-- A constant operand of the prepared program. -/
def SV.ofVal : Val → Option SV
  | .int w b => if 0 < w ∧ w ≤ 64 ∧ b.toNat < 2 ^ w then some (.int w (.imm b.toNat)) else none
  | .flt k b => some (.flt k (.imm b.toNat))
  | .ptr as p => (offImm p.off).map (.ptr as p.alloc <| .imm ·)
  | v => if isUnset v then some .unset else none

/-- A symbolic thread between steps: the evaluator's `fi` is the kernel, its stack empty. -/
structure STh where
  pc : Nat
  regs : Array SV
  steps : Nat
  deriving Inhabited

/-- What one step did. -/
inductive SOut where
  | next (th : STh)
  /-- A conditional branch on a non-constant 1-bit node: the thread after each edge. -/
  | branch (c : Arg) (t f : STh)
  /-- A shared-memory request (`load`: the loaded value goes to register `dst`). -/
  | load (ty : Ty) (p : SV) (dst : Nat) (th : STh)
  | store (ty : Ty) (v p : SV) (th : STh)
  | barrier (prio line : Nat) (th : STh)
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
  liftD (·.opaque o a b c)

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

/-- The kernel's prepared code. -/
structure Code where
  code : Array PI
  /-- The module's layout (GEP offsets, value sizes). -/
  L : Layout
  ftz : Bool

def fetchS (regs : Array SV) : Opnd → SM SV
  | .reg i => pure (regs.getD i .unset)
  | .const v => match SV.ofVal v with
    | some s => pure s
    | none => unsup "a poison, undef, vector or aggregate constant"

def defined (v : SV) : SM SV :=
  match v with
  | .unset => unsup "use of a local before its definition"
  | v => pure v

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
    | .arr _ e | .vec _ e =>
      let s ← match L.info e with
        | .ok i => pure (if (L.resolve t matches .arr ..) then i.alloc else i.size)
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

/-- Calls the concrete semantics treats as doing nothing (`llvm.dbg.*`, `llvm.assume`). -/
def isNop (name : String) : Bool :=
  match name.splitOn "." with
  | "llvm" :: b :: _ => b == "dbg" || b == "assume"
  | _ => false

/-- A cast (`Eval.castVal` with `Concrete.ops`). -/
def castS (c : Code) (op : CastOp) (src dst : Ty) (x : SV) (put : SV → SOut) : SM SOut := do
  match op with
  | .bitcast =>
    if isPtrTy src && isPtrTy dst then return put x
    match x, src, dst with
    | .flt k y, .float k0, .int w =>
      unless k0 == k && w == k.bits do unsup "bitcast sizes"
      return put (.int w (← extract 64 0 w y))
    | .int w y, .int w0, .float k =>
      unless w0 == w && w == k.bits do unsup "bitcast sizes"
      return put (.flt k (← zext w 64 y))
    | _, _, _ => unsup "bitcast of these types"
  | .zext | .sext | .trunc =>
    let .int w y := x | unsup "integer cast operand"
    let .int w0 := src | unsup "integer cast types"
    let .int v := dst | unsup "integer cast types"
    unless w0 == w && okW w && okW v do unsup "integer cast widths"
    match op with
    | .zext =>
      unless w < v do unsup "zext widths"
      return put (.int v (← zext w v y))
    | .sext =>
      unless w < v do unsup "sext widths"
      return put (.int v (← sext w v y))
    | _ =>
      unless v < w do unsup "trunc widths"
      return put (.int v (← extract w 0 v y))
  | .fpext | .fptrunc =>
    let .flt _ y := x | unsup "float cast operand"
    let .float k := src | unsup "float cast types"
    let .float ko := dst | unsup "float cast types"
    let o := if op == .fpext then Opq.fpext k ko c.ftz else .fptrunc k ko c.ftz
    return put (.flt ko (← opq o y))
  | .sitofp | .uitofp =>
    let .int w y := x | unsup "int to float operand"
    let .int w0 := src | unsup "int to float type"
    let .float ko := dst | unsup "int to float type"
    unless w0 == w && okW w do unsup "int to float width"
    return put (.flt ko (← opq (.itof (op == .sitofp) w ko) y))
  | .addrspacecast =>
    let .ptr as0 al o := x | unsup "addrspacecast operand"
    let .ptr _ as := dst | unsup "addrspacecast type"
    return put (.ptr (if al == 0 then as else as0) al o)
  | _ => unsup s!"cast {reprStr op}"

/-- Execute the instruction at the thread's pc (`Eval.step` on symbolic values). -/
def step (c : Code) (th : STh) : SM SOut := do
  let ins := c.code.getD th.pc default
  let regs := th.regs
  let steps := th.steps + 1
  let put (v : SV) : SOut := .next ⟨th.pc + 1, regs.setIfInBounds ins.dst v, steps⟩
  let jump (e : Edge) : SM STh := do pure ⟨e.pc, ← movesS regs e.moves, steps⟩
  let fetch (o : Opnd) : SM SV := do defined (← fetchS regs o)
  let exactOnly : SM Unit := unless ins.note == 0 do unsup "an approximate float operation"
  match ins.op with
  | .ibin op fl _ a b =>
    match ← fetch a, ← fetch b with
    | .int w x, .int w' y =>
      unless w == w' && okW w do unsup "integer operands of different widths"
      pure (put (.int w (← intBin op fl w x y)))
    | _, _ => unsup "integer operation operands"
  | .icmp p _ a b =>
    match ← fetch a, ← fetch b with
    | .int w x, .int w' y =>
      unless w == w' && okW w do unsup "icmp of different widths"
      pure (put (.int 1 (← icmpN p w x y)))
    | _, _ => unsup "pointer comparison"
  | .fbin op _ k a b =>
    exactOnly
    let some f := Concrete.fbinOf op | unsup "float operation"
    match ← fetch a, ← fetch b with
    | .flt k1 x, .flt k2 y =>
      unless k1 == k && k2 == k do unsup "float operands of another format"
      pure (put (.flt k (← opq (.fbin f k c.ftz) x y)))
    | _, _ => unsup "float operation operands"
  | .fneg _ k a =>
    exactOnly
    match ← fetch a with
    | .flt _ x => pure (put (.flt k (← opq (.fneg k) x)))
    | _ => unsup "fneg operand"
  | .fcmp p _ k a b =>
    exactOnly
    match ← fetch a, ← fetch b with
    | .flt _ x, .flt _ y => pure (put (.int 1 (← opq (.fcmp p k c.ftz) x y)))
    | _, _ => unsup "fcmp operands"
  | .freeze a => pure (put (← fetch a))
  | .select cnd a b _ =>
    let x ← match ← fetch cnd with
      | .int 1 x => pure x
      | _ => unsup "select condition"
    match ← fetchS regs a, ← fetchS regs b with
    | .int w y, .int w' z =>
      unless w == w' do unsup "select of different widths"
      pure (put (.int w (← ite w x y z)))
    | .flt k y, .flt k' z =>
      unless k == k' do unsup "select of different formats"
      pure (put (.flt k (← ite 64 x y z)))
    | .ptr as al y, .ptr as' al' z =>
      if as == as' && al == al' then
        pure (put (.ptr as al (← ite 64 x y z)))
      else
        match x with
        | .imm v => pure (put (if v % 2 = 1 then .ptr as al y else .ptr as' al' z))
        | _ => unsup "select of pointers into different allocations"
    | _, _ => unsup "select operands"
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
    | p@(.ptr as _ _) =>
      if as == 0 || as == 4 then unsup "private memory" else
      pure (.load ty p ins.dst ⟨th.pc + 1, regs, steps⟩)
    | _ => unsup "load address"
  | .store ty v a _ =>
    let x ← fetch v
    match ← fetch a with
    | p@(.ptr as _ _) =>
      if as == 0 || as == 4 then unsup "private memory" else
      pure (.store ty x p ⟨th.pc + 1, regs, steps⟩)
    | _ => unsup "store address"
  | .ext name rty args =>
    exactOnly
    let vs ← args.toList.mapM fetch
    if isFma name then
      match vs with
      | [.flt k x, .flt k' y, .flt k'' z] =>
        unless k == k' && k == k'' && isFloatTy (c.L.resolve rty) k do unsup "fma formats"
        pure (put (.flt k (← opq (.fma k c.ftz) x y z)))
      | _ => unsup s!"{name} operands"
    else if isNop name then
      -- a pointer operand would be a scheduler event or a private-memory check
      unless vs.all (fun | .ptr .. => false | _ => true) do unsup s!"{name} on a pointer"
      pure (.next ⟨th.pc + 1, regs, steps⟩)
    else if let some left := funnelOf name then
      match vs with
      | [.int w x, .int w' y, .int w'' z] =>
        unless w == w' && w == w'' && okW w && isIntTy (c.L.resolve rty) w do
          unsup s!"{name} widths"
        -- shifts by the width give 0, so a shift amount of 0 gives `x` (left) or `y` (right)
        let s ← bin .urem w z (.imm w)
        let t ← bin .sub w (.imm w) s
        let (sl, sr) := if left then (s, t) else (t, s)
        let hi ← bin .shl w x sl
        let lo ← bin .lshr w y sr
        pure (put (.int w (← bin .or w hi lo)))
      | _ => unsup s!"{name} operands"
    else if isExpect name then
      match vs with
      | [.int w x, .int w' _] =>
        unless w == w' && okW w && isIntTy (c.L.resolve rty) w do unsup s!"{name} widths"
        pure (put (.int w x))
      | _ => unsup s!"{name} operands"
    else if let some s := clampOf name then
      match vs with
      | [.int w x, .int w1 lo, .int w2 hi] =>
        unless w == w1 && w == w2 && okW w && isIntTy (c.L.resolve rty) w do unsup s!"{name} widths"
        let lt1 ← cmp (if s then .slt else .ult) w x lo
        let m1 ← ite w lt1 lo x
        let lt2 ← cmp (if s then .slt else .ult) w m1 hi
        pure (put (.int w (← ite w lt2 m1 hi)))
      | _ => unsup s!"{name} operands"
    else if let some (s, mx) := minmax3Of name then
      match vs with
      | [.int w x, .int w1 y, .int w2 z] =>
        unless w == w1 && w == w2 && okW w && isIntTy (c.L.resolve rty) w do unsup s!"{name} widths"
        let lt1 ← cmp (if s then .slt else .ult) w x y
        let m1 ← if mx then ite w lt1 y x else ite w lt1 x y
        let lt2 ← cmp (if s then .slt else .ult) w m1 z
        pure (put (.int w (← if mx then ite w lt2 z m1 else ite w lt2 m1 z)))
      | _ => unsup s!"{name} operands"
    else if let some s := airAbsOf name then
      match vs with
      | [.int w x] =>
        unless okW w && isIntTy (c.L.resolve rty) w do unsup s!"{name} widths"
        if s then
          let neg ← cmp .slt w x (.imm 0)
          let nx ← bin .sub w (.imm 0) x
          pure (put (.int w (← ite w neg nx x)))
        else
          pure (put (.int w x))
      | _ => unsup s!"{name} operands"
    else if let some s := absDiffOf name then
      match vs with
      | [.int w x, .int w' y] =>
        unless w == w' && okW w && isIntTy (c.L.resolve rty) w do unsup s!"{name} widths"
        let lt ← cmp (if s then .slt else .ult) w x y
        let d1 ← bin .sub w y x
        let d2 ← bin .sub w x y
        pure (put (.int w (← ite w lt d1 d2)))
      | _ => unsup s!"{name} operands"
    else match minmaxOf name, vs with
      | some (s, mx), [.int w x, .int w' y] =>
        unless w == w' && okW w && isIntTy (c.L.resolve rty) w do unsup s!"{name} widths"
        let lt ← cmp (if s then .slt else .ult) w x y
        pure (put (.int w (← if mx then ite w lt y x else ite w lt x y)))
      | _, _ => unsup s!"call of {name}"
  | .sync (.barrier false) _ args prio =>
    discard (args.toList.mapM fetch)
    pure (.barrier prio ins.line ⟨th.pc + 1, regs, steps⟩)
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
    | _ => unsup "switch on a non-constant"
  | .ret v =>
    if let some o := v then discard (fetch o)
    pure .done
  | .fault f => match f with
    | .unsupported w => unsup w
    | f => pure (.fault (reprStr f))
  | _ => unsup "instruction"

end AIRLean.Prove
