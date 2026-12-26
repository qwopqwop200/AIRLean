import AIRLean.IR.Syntax
import AIRLean.Sem.Value
import AIRLean.Sem.Layout
import AIRLean.Sem.Ops

/-!
# Shared Abstract Evaluation Domain (`AIRLean.IR.EvalDomainDefs`)

Runtime-safe, zero-overhead shared abstract domain interfaces and total dispatch combinators
for AIRLean's evaluation engines (`Sem/`, `Symb/`, `Prove/`, `Overflow/`, `Check/Replay`, `Fuzz/`):

1. **Vector & Aggregate Lifting (`VecDomain`, `AggDomain`)**:
   - `liftVec1M`, `liftVec2M`, `liftVec3M`, `liftVecNM` (total monadic lane-wise lifters);
   - `shuffleIndices` and `evalShuffleM` (shared `shufflevector` planning & dispatch);
   - `extractAggAt` and `insertAggAt` (structural `extractvalue` / `insertvalue`);
   - `selectValM` and `selectValIdxM` (scalar + lane-wise vector `select`).
2. **Multi-Index GEP Offset Skeleton (`GepDomain`)**:
   - `GepStep` (`baseStride`, `seqStride`, `structField`);
   - `planGep` (single shared type-walk & byte-stride planner over `Sem.Layout`);
   - `evalGepFromM` / `evalGepM` (domain-parameterized offset fold).
3. **Bit-Manipulation & Derived Integer Intrinsic Builders (`IntDomain`)**:
   - `evalPopcount`, `evalClz`, `evalCtz`, `evalBitReverse`;
   - `evalMinMax`, `evalAbs`, `evalAbsDiff`, `evalClamp`, `evalMinMax3`, `evalMedian3`;
   - `evalClampToWidth`, `evalHadd`, `evalSatAddSub`, `evalMulHi`, `evalFunnelShift`,
     `evalRotate`, `evalIntConvert`.
4. **CFG / Register / Phi / Switch Dispatch Helpers (`CfgDomain`)**:
   - `writeMoves`, `applyMoves`, `applyMovesM` (parallel phi-move evaluators);
   - `SwitchMatch`, `CfgDomain`, `evalSwitchChainM` (concrete & symbolic `switch` chains).

This module is runtime-safe for `AirleanBin` (imports only `Syntax`, `Value`, `Layout`, `Ops`).
Simulation proofs live in `AIRLean.IR.EvalDomain` (proof-only).
-/

namespace AIRLean.IR.EvalDomain
open AIRLean.IR AIRLean.Sem

/-! ## 1. Vector & Aggregate Lifting (`VecDomain`, `AggDomain`) -/

/-- Domain interface for vector values: deconstruct, construct, and report shape errors. -/
structure VecDomain (V : Type) (M : Type → Type) where
  asVec? : V → Option (Array V)
  mkVec : Array V → V
  fail : String → M V

/-- Domain interface for aggregate (struct / array) values. -/
structure AggDomain (V : Type) (M : Type → Type) where
  asAgg? : V → Option (Array V)
  mkAgg : Array V → V
  fail : String → M V

/-- Total structural monadic map over a list (uses only `pure` and `bind`). -/
def mapListM {M : Type → Type} [Monad M] {α β : Type} (f : α → M β) : List α → M (List β)
  | [] => pure []
  | x :: xs => do
    let y ← f x
    let ys ← mapListM f xs
    pure (y :: ys)

/-- Total structural monadic binary zip over two lists of equal length. -/
def zipList2M {M : Type → Type} [Monad M] {α β γ : Type}
    (fail : String → M (List γ)) (f : α → β → M γ) : List α → List β → M (List γ)
  | [], [] => pure []
  | x :: xs, y :: ys => do
    let z ← f x y
    let zs ← zipList2M fail f xs ys
    pure (z :: zs)
  | _, _ => fail "vector operands of different lengths"

/-- Total structural monadic ternary zip over three lists of equal length. -/
def zipList3M {M : Type → Type} [Monad M] {α β γ δ : Type}
    (fail : String → M (List δ)) (f : α → β → γ → M δ) : List α → List β → List γ → M (List δ)
  | [], [], [] => pure []
  | x :: xs, y :: ys, z :: zs => do
    let w ← f x y z
    let ws ← zipList3M fail f xs ys zs
    pure (w :: ws)
  | _, _, _ => fail "vector operands of different lengths"

/-- Total indexed monadic map over `i = 0, 1, ..., n - 1`, preserving bounds without panics. -/
def mapRangeGo {M : Type → Type} [Monad M] {α : Type} (n : Nat)
    (f : (i : Nat) → i < n → M α) (i : Nat) (acc : Array α) : M (Array α) :=
  if h : i < n then do
    let v ← f i h
    mapRangeGo n f (i + 1) (acc.push v)
  else pure acc
termination_by n - i

/-- Build an array of length `n` by evaluating `f i` for `i = 0 .. n - 1`. -/
def mapRangeM {M : Type → Type} [Monad M] {α : Type} (n : Nat)
    (f : (i : Nat) → i < n → M α) : M (Array α) :=
  mapRangeGo n f 0 (Array.mkEmpty n)

/-- Lift a unary scalar operation `f` across a vector or scalar value. -/
def liftVec1M {V : Type} {M : Type → Type} [Monad M]
    (D : VecDomain V M) (f : V → M V) (x : V) : M V :=
  match D.asVec? x with
  | some xs => do
    let out ← mapRangeM xs.size fun i hi => f xs[i]
    pure (D.mkVec out)
  | none => f x

/-- Lift a binary scalar operation `f` across two vectors of equal length or two scalars. -/
def liftVec2M {V : Type} {M : Type → Type} [Monad M]
    (D : VecDomain V M) (f : V → V → M V) (x y : V) : M V :=
  match D.asVec? x, D.asVec? y with
  | some xs, some ys =>
    if h : xs.size = ys.size then do
      let out ← mapRangeM xs.size fun i hi => f xs[i] (ys[i]'(h ▸ hi))
      pure (D.mkVec out)
    else D.fail "vector operands of different lengths"
  | some _, none | none, some _ => D.fail "vector and scalar operands"
  | none, none => f x y

/-- Lift a ternary scalar operation `f` across three vectors of equal length or three scalars. -/
def liftVec3M {V : Type} {M : Type → Type} [Monad M]
    (D : VecDomain V M) (f : V → V → V → M V) (x y z : V) : M V :=
  match D.asVec? x, D.asVec? y, D.asVec? z with
  | some xs, some ys, some zs =>
    if h : xs.size = ys.size ∧ ys.size = zs.size then do
      let out ← mapRangeM xs.size fun i hi =>
        f xs[i] (ys[i]'(h.1 ▸ hi)) (zs[i]'(h.2 ▸ h.1 ▸ hi))
      pure (D.mkVec out)
    else D.fail "vector operands of different lengths"
  | none, none, none => f x y z
  | _, _, _ => D.fail "vector and scalar operands"

/-- Find the vector length of the first vector argument in `args`, if any. -/
def vecLenOf {V : Type} (asVec? : V → Option (Array V)) (args : Array V) : Option Nat :=
  args.findSome? fun a => (asVec? a).map Array.size

/-- Expand argument `a` into `n` lanes; if `broadcast = true`, scalar arguments replicate `n` times. -/
def lanesOfArg {V : Type} (asVec? : V → Option (Array V)) (broadcast : Bool)
    (n : Nat) (a : V) : Option (Array V) :=
  match asVec? a with
  | some xs => if xs.size = n then some xs else none
  | none => if broadcast then some (Array.replicate n a) else none

/-- Gather lane `i` across `cols`, each of size `n` (total, panic-free using `getD`). -/
def gatherLane {V : Type} [Inhabited V] (cols : Array (Array V)) (i : Nat) : Array V :=
  cols.map fun col => col.getD i default

/-- Lift an N-ary scalar operation `f` lane-wise over `args` (optionally broadcasting scalars). -/
def liftVecNM {V : Type} [Inhabited V] {M : Type → Type} [Monad M]
    (D : VecDomain V M) (broadcast : Bool) (f : Array V → M V) (args : Array V) : M V :=
  match vecLenOf D.asVec? args with
  | none => f args
  | some n =>
    match args.mapM (lanesOfArg D.asVec? broadcast n) with
    | none => D.fail "vector operands of different lengths"
    | some cols => do
      let out ← mapRangeM n fun i _ => f (gatherLane cols i)
      pure (D.mkVec out)

/-! ### Shuffle, Aggregate Extract/Insert, and Select -/

/-- Source lane selected by one entry of a `shufflevector` mask. -/
inductive ShuffleSrc where
  | left (i : Nat)
  | right (i : Nat)
  | undef
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Plan a `shufflevector` mask for left operand of length `n` and right operand of length `n2`
(defaults to `n`). Returns `none` if any mask lane is out of bounds (`≥ n + n2`). -/
def shuffleIndices (n : Nat) (mask : List (Option Nat)) (n2 : Nat := n) :
    Option (List ShuffleSrc) :=
  mask.mapM fun
    | none => some .undef
    | some k =>
      if k < n then some (.left k)
      else if k < n + n2 then some (.right (k - n))
      else none

/-- Execute a `shufflevector` over lane arrays `as`, `bs` using `shuffleIndices`, producing
`undefLane` for `none` mask entries and `fail` on out-of-range masks. -/
def evalShuffleM {V : Type} {M : Type → Type} [Monad M]
    (as bs : Array V) (mask : List (Option Nat))
    (undefLane : M V) (fail : String → M (Array V)) : M (Array V) :=
  match shuffleIndices as.size mask bs.size with
  | none => fail "shufflevector mask out of range"
  | some plan => do
    let lanes ← mapListM (fun src =>
      match src with
      | .left i =>
        match as[i]? with
        | some v => pure v
        | none => undefLane
      | .right j =>
        match bs[j]? with
        | some v => pure v
        | none => undefLane
      | .undef => undefLane) plan
    pure lanes.toArray

/-- Structural `extractvalue` over an arbitrary aggregate domain `D`. -/
def extractAggAt {V : Type} {M : Type → Type} [Monad M]
    (D : AggDomain V M) : V → List Nat → M V
  | v, [] => pure v
  | v, i :: rest =>
    match D.asAgg? v with
    | some fs =>
      if h : i < fs.size then extractAggAt D fs[i] rest
      else D.fail "extractvalue index out of range"
    | none => D.fail "extractvalue of a non-aggregate"

/-- Structural `insertvalue` over an arbitrary aggregate domain `D`. -/
def insertAggAt {V : Type} {M : Type → Type} [Monad M]
    (D : AggDomain V M) : V → List Nat → V → M V
  | _, [], e => pure e
  | v, i :: rest, e =>
    match D.asAgg? v with
    | some fs =>
      if h : i < fs.size then do
        let x ← insertAggAt D fs[i] rest e
        pure (D.mkAgg (fs.set i x))
      else D.fail "insertvalue index out of range"
    | none => D.fail "insertvalue of a non-aggregate"

/-- Shared scalar + lane-wise vector `select`, passing `some laneIdx` on vector lanes and
`none` for a scalar condition (supports per-lane poison lookup in `Sem.Eval` / `Symb.SymEval`). -/
def selectValIdxM {V : Type} {M : Type → Type} [Monad M]
    (D : VecDomain V M) (selectLane : Option Nat → V → V → V → M V)
    (c t f : V) : M V :=
  match D.asVec? c with
  | none => selectLane none c t f
  | some cs =>
    match D.asVec? t, D.asVec? f with
    | some ts, some fs =>
      if h : cs.size = ts.size ∧ ts.size = fs.size then do
        let out ← mapRangeM cs.size fun i hi =>
          selectLane (some i) cs[i] (ts[i]'(h.1 ▸ hi)) (fs[i]'(h.2 ▸ h.1 ▸ hi))
        pure (D.mkVec out)
      else D.fail "select of vectors of different lengths"
    | _, _ => D.fail "vector select of non-vectors"

/-- Shared scalar + lane-wise vector `select`. -/
def selectValM {V : Type} {M : Type → Type} [Monad M]
    (D : VecDomain V M) (selectScalar : V → V → V → M V)
    (c t f : V) : M V :=
  selectValIdxM D (fun _ => selectScalar) c t f

/-! ## 2. Multi-Index GEP Offset Skeleton (`GepDomain`) -/

/-- One byte-offset contribution in a compiled GEP type walk. -/
inductive GepStep where
  /-- Index 0: scale by the allocation size of `srcTy`. -/
  | baseStride (sz : Nat)
  /-- Array or vector index: scale by the element stride (`alloc` for arrays, `size` for vectors). -/
  | seqStride (sz : Nat)
  /-- Struct field index: add the constant byte offset of the selected field. -/
  | structField (off : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Domain operations for accumulating a planned GEP byte offset. -/
structure GepDomain (Idx Off : Type) (M : Type → Type) where
  zero : M Off
  addConst : Off → Nat → M Off
  addScaled : Off → Idx → Nat → M Off

/-- Convert a `Sem.Layout` fault into an `Except String` error message. -/
private def liftLayoutR {α : Type} : R α → Except String α
  | .ok a => .ok a
  | .error (.unsupported msg) => .error msg
  | .error f => .error (reprStr f)

/-- Walk remaining GEP indices (`rem` steps starting at index position `pos`) through `curTy`,
recording each step's index position and byte-offset rule, and returning the final pointee type. -/
def planGepRest (L : Layout) :
    Nat → Nat → Ty → Nat → (Nat → Option Int) → Except String (List (Nat × GepStep) × Ty)
  | _, 0, curTy, _, _ => pure ([], curTy)
  | 0, _ + 1, _, _, _ => .error "GEP: type nesting too deep"
  | fuel + 1, rem + 1, curTy, pos, constIdx =>
    match L.resolve curTy with
    | .struct fs packed => do
      let some kInt := constIdx pos | .error "GEP: non-constant struct index"
      if kInt < 0 then .error s!"GEP: negative struct index {kInt}"
      else
        let k := kInt.toNat
        match fs[k]? with
        | some f => do
          let offs ← liftLayoutR (L.fieldOffsets fs packed)
          let off := offs.getD k 0
          let (rest, finalTy) ← planGepRest L fuel rem f (pos + 1) constIdx
          pure ((pos, .structField off) :: rest, finalTy)
        | none => .error s!"GEP: struct index {k} out of range"
    | .arr _ e => do
      let ie ← liftLayoutR (L.info e)
      let (rest, finalTy) ← planGepRest L fuel rem e (pos + 1) constIdx
      pure ((pos, .seqStride ie.alloc) :: rest, finalTy)
    | .vec _ e =>
      match L.resolve e with
      | .int 1 => .error "GEP into bit-packed <n x i1> vector"
      | _ => do
        let ie ← liftLayoutR (L.info e)
        let (rest, finalTy) ← planGepRest L fuel rem e (pos + 1) constIdx
        pure ((pos, .seqStride ie.size) :: rest, finalTy)
    | t' => .error s!"GEP into non-aggregate {repr t'}"

/-- Compute the exact GEP type walk and byte-offset steps ONCE using `Layout.info` and
`Layout.fieldOffsets`. Returns `(steps, resultPointeeTy)`.
- `numIdx = 0`: returns `([], srcTy)`.
- `numIdx ≥ 1`: index 0 steps by `(L.info srcTy).alloc`, followed by up to `Sem.layoutFuel`
  aggregate indices resolved via `L.resolve`, `L.info`, and `L.fieldOffsets`. -/
def planGep (L : Layout) (srcTy : Ty) (numIdx : Nat) (constIdx : Nat → Option Int) :
    Except String (List (Nat × GepStep) × Ty) :=
  match numIdx with
  | 0 => pure ([], srcTy)
  | rem + 1 => do
    let i0 ← liftLayoutR (L.info srcTy)
    let (rest, finalTy) ← planGepRest L layoutFuel rem srcTy 1 constIdx
    pure ((0, .baseStride i0.alloc) :: rest, finalTy)

/-- Fold planned GEP steps starting from an initial byte offset `init`. -/
def evalGepFromM {Idx Off : Type} {M : Type → Type} [Monad M]
    (D : GepDomain Idx Off M) (idxAt : Nat → M Idx)
    (init : Off) : List (Nat × GepStep) → M Off
  | [] => pure init
  | (pos, step) :: rest => do
    let acc ← match step with
      | .baseStride sz | .seqStride sz => do
        let ix ← idxAt pos
        D.addScaled init ix sz
      | .structField off => D.addConst init off
    evalGepFromM D idxAt acc rest

/-- Evaluate a planned GEP step list starting from `D.zero`. -/
def evalGepM {Idx Off : Type} {M : Type → Type} [Monad M]
    (D : GepDomain Idx Off M) (idxAt : Nat → M Idx)
    (steps : List (Nat × GepStep)) : M Off := do
  let z ← D.zero
  evalGepFromM D idxAt z steps

/-! ## 3. Bit-Manipulation & Derived Integer Intrinsic Builders (`IntDomain`) -/

/-- Primitive integer domain operations shared by concrete, symbolic, DAG, and overflow engines. -/
structure IntDomain (V : Type) (M : Type → Type) [Monad M] where
  /-- Construct a `w`-bit integer constant representing `v mod 2^w`. -/
  constInt : (w : Nat) → (v : Nat) → M V
  /-- Standard `w`-bit integer binary operation (`add`, `sub`, `mul`, `urem`, `shl`, `lshr`,
  `ashr`, `and`, `or`, `xor`, etc.). -/
  bin : (op : BinOp) → (w : Nat) → V → V → M V
  /-- `w`-bit integer comparison returning an `i1` value (`0` or `1`). -/
  icmp : (p : ICmp) → (w : Nat) → V → V → M V
  /-- Conditional select of two `w`-bit values driven by an `i1` condition. -/
  ite : (w : Nat) → (c t f : V) → M V
  /-- Resize a `w1`-bit integer to `w2` bits (`sext`/`zext` if `w1 < w2`, `trunc` if `w2 < w1`,
  identity if `w1 = w2`). -/
  resize : (w1 w2 : Nat) → (signed : Bool) → V → M V
  /-- Extract bit `i` (`0 ≤ i < w`, 0 = LSB) of a `w`-bit integer as an `i1` value. -/
  extractBit : (w i : Nat) → V → M V

section IntBuilders
variable {V : Type} {M : Type → Type} [Monad M] (D : IntDomain V M)

/-- Accumulate bit popcount over bits `0 .. n - 1` of `w`-bit `x`. -/
def evalPopcountGo (w : Nat) (x : V) : Nat → V → M V
  | 0, acc => pure acc
  | n + 1, acc => do
    let b ← D.extractBit w n x
    let bz ← D.resize 1 w false b
    let acc' ← D.bin .add w acc bz
    evalPopcountGo w x n acc'

/-- Population count (`llvm.ctpop` / `air.popcount`) on a `w`-bit integer. -/
def evalPopcount (w : Nat) (x : V) : M V :=
  if w == 0 then D.constInt 0 0
  else do
    let z ← D.constInt w 0
    evalPopcountGo D w x w z

/-- Count leading zeros helper: scans from bit `i` up to `w - 1`, updating `acc` when bit `i` is 1. -/
def evalClzGo (w : Nat) (x : V) : Nat → V → M V
  | 0, acc => pure acc
  | rem + 1, acc => do
    let i := w - (rem + 1)
    let b ← D.extractBit w i x
    let c ← D.constInt w (w - 1 - i)
    let acc' ← D.ite w b c acc
    evalClzGo w x rem acc'

/-- Count leading zeros (`llvm.ctlz` / `air.clz`) on a `w`-bit integer. -/
def evalClz (w : Nat) (x : V) : M V :=
  if w == 0 then D.constInt 0 0
  else do
    let init ← D.constInt w w
    evalClzGo D w x w init

/-- Count trailing zeros helper: scans from bit `n - 1` down to `0`, updating `acc` when bit `i` is 1. -/
def evalCtzGo (w : Nat) (x : V) : Nat → V → M V
  | 0, acc => pure acc
  | n + 1, acc => do
    let b ← D.extractBit w n x
    let c ← D.constInt w n
    let acc' ← D.ite w b c acc
    evalCtzGo w x n acc'

/-- Count trailing zeros (`llvm.cttz` / `air.ctz`) on a `w`-bit integer. -/
def evalCtz (w : Nat) (x : V) : M V :=
  if w == 0 then D.constInt 0 0
  else do
    let init ← D.constInt w w
    evalCtzGo D w x w init

/-- Reverse bits `0 .. n - 1` of `w`-bit `x` into bits `w - 1 .. w - n` of `acc`. -/
def evalBitReverseGo (w : Nat) (x : V) : Nat → V → M V
  | 0, acc => pure acc
  | n + 1, acc => do
    let b ← D.extractBit w n x
    let bz ← D.resize 1 w false b
    let sh ← D.constInt w (w - 1 - n)
    let placed ← D.bin .shl w bz sh
    let acc' ← D.bin .or w acc placed
    evalBitReverseGo w x n acc'

/-- Bit reversal (`llvm.bitreverse` / `air.reverse_bits`) on a `w`-bit integer. -/
def evalBitReverse (w : Nat) (x : V) : M V :=
  if w ≤ 1 then pure x
  else do
    let z ← D.constInt w 0
    evalBitReverseGo D w x w z

/-- Signed/unsigned integer min or max (`llvm.{s,u}{min,max}`, `air.{min,max}.{s,u}`). -/
def evalMinMax (signed isMax : Bool) (w : Nat) (a b : V) : M V := do
  let pred : ICmp := if signed then .slt else .ult
  let lt ← D.icmp pred w a b
  if isMax then D.ite w lt b a else D.ite w lt a b

/-- Signed integer absolute value (`llvm.abs` / `air.abs.s`): `if x <s 0 then 0 - x else x`. -/
def evalAbs (w : Nat) (x : V) : M V := do
  let zero ← D.constInt w 0
  let neg ← D.icmp .slt w x zero
  let nx ← D.bin .sub w zero x
  D.ite w neg nx x

/-- Signed or unsigned absolute difference (`air.abs_diff.{s,u}`): `|a - b|` mod `2^w`. -/
def evalAbsDiff (signed : Bool) (w : Nat) (a b : V) : M V := do
  let pred : ICmp := if signed then .slt else .ult
  let lt ← D.icmp pred w a b
  let d1 ← D.bin .sub w b a
  let d2 ← D.bin .sub w a b
  D.ite w lt d1 d2

/-- Clamp `x` to `[lo, hi]` (`air.clamp.{s,u}`): `min(max(x, lo), hi)`. -/
def evalClamp (signed : Bool) (w : Nat) (x lo hi : V) : M V := do
  let m ← evalMinMax D signed true w x lo
  evalMinMax D signed false w m hi

/-- 3-operand integer min or max (`air.{min3,max3}.{s,u}`). -/
def evalMinMax3 (signed isMax : Bool) (w : Nat) (a b c : V) : M V := do
  let m ← evalMinMax D signed isMax w a b
  evalMinMax D signed isMax w m c

/-- 3-operand integer median (`air.median3.{s,u}`): `max(min(a, b), min(max(a, b), c))`. -/
def evalMedian3 (signed : Bool) (w : Nat) (a b c : V) : M V := do
  let mn ← evalMinMax D signed false w a b
  let mx ← evalMinMax D signed true w a b
  let m2 ← evalMinMax D signed false w mx c
  evalMinMax D signed true w mn m2

/-- Clamp a signed `vw`-bit value `v` (`vw > w2`) to the signed or unsigned `w2`-bit range
and truncate to `w2` bits. -/
def evalClampToWidth (vw w2 : Nat) (dstSigned : Bool) (v : V) : M V := do
  let loVal : Nat := if dstSigned then 2 ^ vw - 2 ^ (w2 - 1) else 0
  let hiVal : Nat := if dstSigned then 2 ^ (w2 - 1) - 1 else 2 ^ w2 - 1
  let loC ← D.constInt vw loVal
  let hiC ← D.constInt vw hiVal
  let ltLo ← D.icmp .slt vw v loC
  let c1 ← D.ite vw ltLo loC v
  let gtHi ← D.icmp .slt vw hiC c1
  let c2 ← D.ite vw gtHi hiC c1
  D.resize vw w2 false c2

/-- Halving addition (`air.hadd.{s,u}` when `round = false`, `air.rhadd.{s,u}` when `round = true`):
computes `(a + b + (if round then 1 else 0)) >> 1` without intermediate overflow in `w + 1` bits. -/
def evalHadd (signed round : Bool) (w : Nat) (a b : V) : M V := do
  let vw := w + 1
  let ae ← D.resize w vw signed a
  let be ← D.resize w vw signed b
  let s0 ← D.bin .add vw ae be
  let s1 ← if round then do
      let one ← D.constInt vw 1
      D.bin .add vw s0 one
    else pure s0
  let one ← D.constInt vw 1
  let sh ← D.bin (if signed then .ashr else .lshr) vw s1 one
  D.resize vw w false sh

/-- Saturating integer add (`isSub = false`) or sub (`isSub = true`), signed or unsigned
(`llvm.{s,u}{add,sub}.sat`, `air.{add,sub}_sat.{s,u}`). -/
def evalSatAddSub (signed isSub : Bool) (w : Nat) (a b : V) : M V :=
  if signed then do
    let vw := w + 1
    let ae ← D.resize w vw true a
    let be ← D.resize w vw true b
    let r ← D.bin (if isSub then .sub else .add) vw ae be
    evalClampToWidth D vw w true r
  else if !isSub then do
    let r ← D.bin .add w a b
    let ov ← D.icmp .ult w r a
    let hi ← D.constInt w (2 ^ w - 1)
    D.ite w ov hi r
  else do
    let uf ← D.icmp .ult w a b
    let r ← D.bin .sub w a b
    let zero ← D.constInt w 0
    D.ite w uf zero r

/-- Upper half of widening multiplication (`air.mul_hi.{s,u}`): high `w` bits of `a * b`
in `2 * w` bits. -/
def evalMulHi (signed : Bool) (w : Nat) (a b : V) : M V := do
  let vw := 2 * w
  let ae ← D.resize w vw signed a
  let be ← D.resize w vw signed b
  let prod ← D.bin .mul vw ae be
  let sh ← D.constInt vw w
  let hi ← D.bin .lshr vw prod sh
  D.resize vw w false hi

/-- Funnel shift (`llvm.fshl` when `isRight = false`, `llvm.fshr` when `isRight = true`).
Guards `z % w == 0` so shift amounts passed to `shl`/`lshr` are always strictly `< w`
(avoiding poison in `Sem.Int` and spurious shift obligations in `Prove`). -/
def evalFunnelShift (isRight : Bool) (w : Nat) (x y z : V) : M V := do
  let wC ← D.constInt w w
  let zero ← D.constInt w 0
  let s ← D.bin .urem w z wC
  let inv ← D.bin .sub w wC s
  let isZero ← D.icmp .eq w s zero
  let safeInv ← D.ite w isZero zero inv
  let (sl, sr) := if isRight then (safeInv, s) else (s, safeInv)
  let hi ← D.bin .shl w x sl
  let lo ← D.bin .lshr w y sr
  let comb ← D.bin .or w hi lo
  D.ite w isZero (if isRight then y else x) comb

/-- Left rotation (`air.rotate`): identical to `evalFunnelShift false w x x y`. -/
def evalRotate (w : Nat) (x y : V) : M V :=
  evalFunnelShift D false w x x y

/-- Integer-to-integer conversion (`air.convert[.sat].{s,u}.i<w2>.{s,u}.i<w1>`). -/
def evalIntConvert (w1 w2 : Nat) (srcSigned dstSigned sat : Bool) (x : V) : M V :=
  if !sat then
    D.resize w1 w2 srcSigned x
  else do
    let vw := max w1 w2 + 1
    let xv ← D.resize w1 vw srcSigned x
    evalClampToWidth D vw w2 dstSigned xv

end IntBuilders

/-! ## 4. CFG / Register / Phi / Switch Dispatch Helpers (`CfgDomain`) -/

/-- Write `(dst, val)` pairs into `regs` sequentially (helper for parallel phi moves). -/
def writeMoves {V : Type} (regs : Array V) (vs : List (Nat × V)) : Array V :=
  vs.foldl (fun r dv => r.setIfInBounds dv.1 dv.2) regs

/-- Pure parallel phi-move evaluator: every source is read from `regs` before any write. -/
def applyMoves {V S : Type} (fetch : Array V → S → V) (regs : Array V)
    (ms : List (Nat × S)) : Array V :=
  writeMoves regs (ms.map fun (d, s) => (d, fetch regs s))

/-- Monadic parallel phi-move evaluator: every source is fetched from `regs` before any write. -/
def applyMovesM {V S : Type} {M : Type → Type} [Monad M]
    (fetch : Array V → S → M V) (regs : Array V) (ms : List (Nat × S)) : M (Array V) := do
  let vs ← mapListM (fun ds => do
    let v ← fetch regs ds.2
    pure (ds.1, v)) ms
  pure (writeMoves regs vs)

/-- Outcome of comparing a `switch` scrutinee against one case constant. -/
inductive SwitchMatch (C : Type) where
  | yes
  | no
  | sym (cond : C)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Domain interface for concrete or symbolic `switch` chain dispatch. -/
structure CfgDomain (V C R : Type) (M : Type → Type) where
  matchCase : V → Int → M (SwitchMatch C)
  branch : C → R → R → M R

/-- Evaluate a `switch` statement over ordered `cases : List (Int × α)` with fallback `dflt`.
Short-circuits on definite `.yes`, skips definite `.no`, and combines symbolic `.sym c` via
`D.branch`. -/
def evalSwitchChainM {V C α R : Type} {M : Type → Type} [Monad M]
    (D : CfgDomain V C R M) (onTarget : α → M R)
    (scrut : V) (dflt : α) : List (Int × α) → M R
  | [] => onTarget dflt
  | (k, tgt) :: rest => do
    match ← D.matchCase scrut k with
    | .yes => onTarget tgt
    | .no => evalSwitchChainM D onTarget scrut dflt rest
    | .sym cond => do
      let tRes ← onTarget tgt
      let fRes ← evalSwitchChainM D onTarget scrut dflt rest
      D.branch cond tRes fRes

end AIRLean.IR.EvalDomain
