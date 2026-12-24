import AIRLean.Prove.RoundoffDefs
import AIRLean.Prove.RoundoffExtDefs
import Lean.Data.Json

namespace AIRLean.Prove.FpCert
open AIRLean.IR
open AIRLean.Prove
open Lean (Json JsonNumber)

/-- Closed GCD-free dyadic interval `[lo, hi]`. -/
structure DyInterval where
  lo : Dy
  hi : Dy
  deriving BEq, DecidableEq, Repr, Inhabited


/-- Input hyper-box mapping variable names to closed dyadic intervals. -/
abbrev InputBox := List (String × DyInterval)


/-- Floating-point kernel expression AST supported by `FpErrorCert`. -/
inductive FpExpr where
  | var (name : String)
  | const (val : Dy)
  | neg (a : FpExpr)
  | add (a b : FpExpr)
  | sub (a b : FpExpr)
  | mul (a b : FpExpr)
  | fma (a b c : FpExpr)
  | div (a b : FpExpr)
  | sqrt (a : FpExpr)
  deriving BEq, DecidableEq, Repr, Inhabited


/-- Hardware / IEEE-754 rounding configuration. -/
structure FpConfig where
  format : FKind
  ftz : Bool := false
  appleBfloatFma : Bool := true
  useSterbenz : Bool := true
  deriving BEq, DecidableEq, Repr, Inhabited


/-- Self-contained, JSON-serializable proof-carrying FP error-bound certificate for
`--equiv-tier bounded-error` (`|opt(x) - ref(x)| ≤ atol + rtol * |ref(x)|` over all `x ∈ inputs`). -/
structure FpErrorCert where
  format : FKind
  ftz : Bool := false
  appleBfloatFma : Bool := true
  useSterbenz : Bool := true
  refIsExact : Bool := false
  inputs : InputBox
  ref : FpExpr
  opt : FpExpr
  atol : Rat
  rtol : Rat
  subdivDepth : Nat := 0
  deriving BEq, DecidableEq, Repr, Inhabited


/-- Extract the rounding configuration from an `FpErrorCert`. -/
def FpErrorCert.config (cert : FpErrorCert) : FpConfig :=
  { format := cert.format
    ftz := cert.ftz
    appleBfloatFma := cert.appleBfloatFma
    useSterbenz := cert.useSterbenz }


/-- Explicit `BoundedEquivTier` denoted by this certificate. -/
def FpErrorCert.equivTier (cert : FpErrorCert) : BoundedEquivTier :=
  .boundedError cert.atol cert.rtol


/-- Exact unrounded mathematical semantics of `FpExpr` over `Rat`. -/
inductive EvalExact : FpExpr → (String → Rat) → Rat → Prop where
  | var {name : String} {env : String → Rat} :
      EvalExact (.var name) env (env name)
  | const {c : Dy} {env : String → Rat} :
      EvalExact (.const c) env c.toRat
  | neg {a : FpExpr} {env : String → Rat} {v : Rat} :
      EvalExact a env v →
      EvalExact (.neg a) env (-v)
  | add {a b : FpExpr} {env : String → Rat} {va vb : Rat} :
      EvalExact a env va → EvalExact b env vb →
      EvalExact (.add a b) env (va + vb)
  | sub {a b : FpExpr} {env : String → Rat} {va vb : Rat} :
      EvalExact a env va → EvalExact b env vb →
      EvalExact (.sub a b) env (va - vb)
  | mul {a b : FpExpr} {env : String → Rat} {va vb : Rat} :
      EvalExact a env va → EvalExact b env vb →
      EvalExact (.mul a b) env (va * vb)
  | fma {a b c : FpExpr} {env : String → Rat} {va vb vc : Rat} :
      EvalExact a env va → EvalExact b env vb → EvalExact c env vc →
      EvalExact (.fma a b c) env (va * vb + vc)
  | div {a b : FpExpr} {env : String → Rat} {va vb : Rat} :
      EvalExact a env va → EvalExact b env vb → vb ≠ 0 →
      EvalExact (.div a b) env (va / vb)
  | sqrt {a : FpExpr} {env : String → Rat} {va r : Rat} :
      EvalExact a env va → 0 ≤ r → r * r = va →
      EvalExact (.sqrt a) env r


/-- Find the first `(idx, interval)` binding for variable `name` in `box`. -/
def findVarWithIdx (box : InputBox) (name : String) : Option (Nat × DyInterval) :=
  go 0 box
where
  go (idx : Nat) : InputBox → Option (Nat × DyInterval)
    | [] => none
    | (k, iv) :: rest => if k == name then some (idx, iv) else go (idx + 1) rest


/-- Check that a list of variable names has no duplicates. -/
def namesNodupB : List String → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && namesNodupB xs


/-- Check that every input interval is non-empty (`lo ≤ hi`) and variable names are unique. -/
def boxValidB (box : InputBox) : Bool :=
  namesNodupB (box.map Prod.fst) && box.all (fun p => p.2.lo.leB p.2.hi)


/-- Default precision bits for outward-rounded `DyEst.div?` and `DyEst.sqrt?`. -/
def defaultDivPrec : Nat := 64

def defaultSqrtPrec : Nat := 32


/-- Rounded `DyEst` abstract interpreter matching `EvalRounded cfg` with overflow gating,
FTZ input flushing, Sterbenz exact subtraction, and Apple `.bfloat` `viaF32` FMA double-rounding. -/
def evalEstRounded? (cfg : FpConfig) (box : InputBox) : FpExpr → Option DyEst
  | .var name =>
    match findVarWithIdx box name with
    | some (_, iv) =>
      if iv.lo.leB iv.hi then some (DyEst.var iv.lo iv.hi) else none
    | none => none
  | .const c => some (DyEst.const c)
  | .neg a => (evalEstRounded? cfg box a).map DyEst.neg
  | .add a b => do
    let ea ← evalEstRounded? cfg box a
    let eb ← evalEstRounded? cfg box b
    let ea' := ea.flushInput cfg.format cfg.ftz
    let eb' := eb.flushInput cfg.format cfg.ftz
    (ea'.add eb').roundAddFmtChecked? cfg.format cfg.ftz
  | .sub a b => do
    let ea ← evalEstRounded? cfg box a
    let eb ← evalEstRounded? cfg box b
    let ea' := ea.flushInput cfg.format cfg.ftz
    let eb' := eb.flushInput cfg.format cfg.ftz
    if cfg.useSterbenz then
      let raw := ea'.sub eb'
      if raw.implMaxAbs.ltB (Dy.rneOverflow cfg.format) then
        some (DyEst.subRoundFmt ea' eb' cfg.format cfg.ftz)
      else none
    else
      (ea'.sub eb').roundAddFmtChecked? cfg.format cfg.ftz
  | .mul a b => do
    let ea ← evalEstRounded? cfg box a
    let eb ← evalEstRounded? cfg box b
    let ea' := ea.flushInput cfg.format cfg.ftz
    let eb' := eb.flushInput cfg.format cfg.ftz
    (ea'.mul eb').roundFmtChecked? cfg.format cfg.ftz
  | .fma a b c => do
    let ea ← evalEstRounded? cfg box a
    let eb ← evalEstRounded? cfg box b
    let ec ← evalEstRounded? cfg box c
    let ea' := ea.flushInput cfg.format cfg.ftz
    let eb' := eb.flushInput cfg.format cfg.ftz
    let ec' := ec.flushInput cfg.format cfg.ftz
    let raw := DyEst.fma ea' eb' ec'
    if cfg.appleBfloatFma then
      raw.fmaRoundFmtChecked? cfg.format cfg.ftz
    else
      raw.roundFmtChecked? cfg.format cfg.ftz
  | .div a b => do
    let ea ← evalEstRounded? cfg box a
    let eb ← evalEstRounded? cfg box b
    let ea' := ea.flushInput cfg.format cfg.ftz
    let eb' := eb.flushInput cfg.format cfg.ftz
    let raw ← ea'.div? eb' defaultDivPrec
    raw.roundFmtChecked? cfg.format cfg.ftz
  | .sqrt a => do
    let ea ← evalEstRounded? cfg box a
    let ea' := ea.flushInput cfg.format cfg.ftz
    let raw ← ea'.sqrt? defaultSqrtPrec
    raw.roundFmtChecked? cfg.format cfg.ftz


/-- Unrounded exact `DyEst` abstract interpreter matching `EvalExact` (zero rounding error). -/
def evalEstExact? (box : InputBox) : FpExpr → Option DyEst
  | .var name =>
    match findVarWithIdx box name with
    | some (_, iv) =>
      if iv.lo.leB iv.hi then some (DyEst.var iv.lo iv.hi) else none
    | none => none
  | .const c => some (DyEst.const c)
  | .neg a => (evalEstExact? box a).map DyEst.neg
  | .add a b => do
    let ea ← evalEstExact? box a
    let eb ← evalEstExact? box b
    some (ea.add eb)
  | .sub a b => do
    let ea ← evalEstExact? box a
    let eb ← evalEstExact? box b
    some (ea.sub eb)
  | .mul a b => do
    let ea ← evalEstExact? box a
    let eb ← evalEstExact? box b
    some (ea.mul eb)
  | .fma a b c => do
    let ea ← evalEstExact? box a
    let eb ← evalEstExact? box b
    let ec ← evalEstExact? box c
    some (DyEst.fma ea eb ec)
  | .div a b => do
    let ea ← evalEstExact? box a
    let eb ← evalEstExact? box b
    ea.div? eb defaultDivPrec
  | .sqrt a => do
    let ea ← evalEstExact? box a
    ea.sqrt? defaultSqrtPrec


/-- Desugar `fma a b c ↦ add (mul a b) c` and `sub a b ↦ add a (neg b)` while preserving
exact mathematical semantics. -/
def desugar : FpExpr → FpExpr
  | .var x => .var x
  | .const c => .const c
  | .neg a => .neg (desugar a)
  | .add a b => .add (desugar a) (desugar b)
  | .sub a b => .add (desugar a) (.neg (desugar b))
  | .mul a b => .mul (desugar a) (desugar b)
  | .fma a b c => .add (.mul (desugar a) (desugar b)) (desugar c)
  | .div a b => .div (desugar a) (desugar b)
  | .sqrt a => .sqrt (desugar a)


/-- Bounded structural + algebraic equivalence matcher (FMA contraction, `add`/`mul` commutativity
and associativity, distributivity, double negation). Zero `partial def` via explicit `fuel`. -/
def algEquivAux : Nat → FpExpr → FpExpr → Bool
  | 0, e1, e2 => decide (e1 = e2)
  | fuel + 1, e1, e2 =>
    if e1 = e2 then true
    else
      let negMatch := match e1, e2 with
        | .neg (.neg a), b => algEquivAux fuel a b
        | a, .neg (.neg b) => algEquivAux fuel a b
        | .neg a, .neg b => algEquivAux fuel a b
        | _, _ => false
      let addAssocLR := match e1, e2 with
        | .add (.add a b) c, .add a' (.add b' c') =>
          algEquivAux fuel a a' && algEquivAux fuel b b' && algEquivAux fuel c c'
        | _, _ => false
      let addAssocRL := match e1, e2 with
        | .add a (.add b c), .add (.add a' b') c' =>
          algEquivAux fuel a a' && algEquivAux fuel b b' && algEquivAux fuel c c'
        | _, _ => false
      let addComm := match e1, e2 with
        | .add a b, .add c d =>
          (algEquivAux fuel a c && algEquivAux fuel b d) ||
          (algEquivAux fuel a d && algEquivAux fuel b c)
        | _, _ => false
      let mulAssocLR := match e1, e2 with
        | .mul (.mul a b) c, .mul a' (.mul b' c') =>
          algEquivAux fuel a a' && algEquivAux fuel b b' && algEquivAux fuel c c'
        | _, _ => false
      let mulAssocRL := match e1, e2 with
        | .mul a (.mul b c), .mul (.mul a' b') c' =>
          algEquivAux fuel a a' && algEquivAux fuel b b' && algEquivAux fuel c c'
        | _, _ => false
      let mulComm := match e1, e2 with
        | .mul a b, .mul c d =>
          (algEquivAux fuel a c && algEquivAux fuel b d) ||
          (algEquivAux fuel a d && algEquivAux fuel b c)
        | _, _ => false
      let distribLR := match e1, e2 with
        | .mul a (.add b c), .add (.mul a1 b1) (.mul a2 c1) =>
          algEquivAux fuel a a1 && algEquivAux fuel a a2 &&
          ((algEquivAux fuel b b1 && algEquivAux fuel c c1) ||
           (algEquivAux fuel b c1 && algEquivAux fuel c b1))
        | _, _ => false
      let distribRL := match e1, e2 with
        | .add (.mul a1 b1) (.mul a2 c1), .mul a (.add b c) =>
          algEquivAux fuel a a1 && algEquivAux fuel a a2 &&
          ((algEquivAux fuel b b1 && algEquivAux fuel c c1) ||
           (algEquivAux fuel b c1 && algEquivAux fuel c b1))
        | _, _ => false
      let divSqrt := match e1, e2 with
        | .div a b, .div c d => algEquivAux fuel a c && algEquivAux fuel b d
        | .sqrt a, .sqrt b => algEquivAux fuel a b
        | _, _ => false
      negMatch || addAssocLR || addAssocRL || addComm ||
      mulAssocLR || mulAssocRL || mulComm || distribLR || distribRL || divSqrt


/-- Verified exact algebraic equivalence check (`e1 ≡ e2` over `Rat`). -/
def exactEquivB (e1 e2 : FpExpr) (fuel : Nat := 32) : Bool :=
  algEquivAux fuel (desugar e1) (desugar e2)


/-- Correlated `DyAffine` evaluator sharing noise symbols `0, 1, ...` across every variable in
`box` (returns `none` on `div`/`sqrt`, falling back to interval difference). -/
def evalAffine? (box : InputBox) : FpExpr → Option DyAffine
  | .var name =>
    match findVarWithIdx box name with
    | some (idx, iv) =>
      if iv.lo.leB iv.hi then some (DyAffine.var idx iv.lo iv.hi) else none
    | none => none
  | .const c => some (DyAffine.const c)
  | .neg a => (evalAffine? box a).map DyAffine.neg
  | .add a b => do
    let aa ← evalAffine? box a
    let ab ← evalAffine? box b
    some (aa.add ab)
  | .sub a b => do
    let aa ← evalAffine? box a
    let ab ← evalAffine? box b
    some (aa.sub ab)
  | .mul a b => do
    let aa ← evalAffine? box a
    let ab ← evalAffine? box b
    some (aa.mul ab)
  | .fma a b c => do
    let aa ← evalAffine? box a
    let ab ← evalAffine? box b
    let ac ← evalAffine? box c
    some ((aa.mul ab).add ac)
  | .div _ _ => none
  | .sqrt _ => none


/-- Sound dyadic upper bound on `|exactOpt - exactRef|` over `box`:
1. `0` when `exactEquivB ref opt = true`,
2. Correlated `DyAffine` cancellation bound `|(evalAffine opt - evalAffine ref).toInterval|`
   when both expressions are affine-evaluable,
3. Sound interval difference fallback from `eOpt` and `eRef` otherwise. -/
def boundAlgDiff (box : InputBox) (ref opt : FpExpr) (eRef eOpt : DyEst) : Dy :=
  if exactEquivB ref opt then
    Dy.zero
  else
    match evalAffine? box opt, evalAffine? box ref with
    | some aOpt, some aRef =>
      let (lo, hi) := (aOpt.sub aRef).toInterval
      lo.abs.max hi.abs
    | _, _ =>
      let lo := eOpt.lo.sub eRef.hi
      let hi := eOpt.hi.sub eRef.lo
      lo.abs.max hi.abs


/-- Combine `eRef` (`Holds vRef exactRef`), `eOpt` (`Holds vOpt exactOpt`), and an algebraic
difference bound `algDiff ≥ |exactOpt - exactRef|` into a single `DyEst` witnessing
`Holds vOpt vRef` (`|vOpt - vRef| ≤ absErr + relErr * |vRef|`, `vRef ∈ [lo, hi]`). -/
def diffEnvelope (eRef eOpt : DyEst) (algDiff : Dy) : DyEst :=
  let combRel := eOpt.relErr.add eRef.relErr
  let algTerm := (Dy.one.add eOpt.relErr).mul algDiff
  let refShift := combRel.mul eRef.totalErr
  let combAbs := (eOpt.absErr.add eRef.absErr).add (algTerm.add refShift)
  { lo := eRef.implLo
    hi := eRef.implHi
    absErr := combAbs
    relErr := combRel }


/-- Exact-rational tolerance verifier supporting arbitrary (including non-dyadic, e.g. `1/1000`)
`atol, rtol : Rat` and both `maxAbs` and `minAbs` (`0 ∉ [lo, hi]`) trade-offs. -/
def withinRatTolB (e : DyEst) (atol rtol : Rat) : Bool :=
  let a := e.absErr.toRat
  let r := e.relErr.toRat
  let mMax := e.maxAbs.toRat
  let mMin := e.minAbs.toRat
  decide (
    (a ≤ atol ∧ r ≤ rtol) ∨
    (rtol ≤ r ∧ a + (r - rtol) * mMax ≤ atol) ∨
    (0 ≤ rtol ∧ a + r * mMax ≤ atol) ∨
    (atol ≤ a ∧ r ≤ rtol ∧ a - atol ≤ (rtol - r) * mMin)
  )


/-- Compute the differential `(opt, ref)` envelope on a single input box `box`. -/
def evalDiffOnBox? (cert : FpErrorCert) (box : InputBox) : Option DyEst :=
  let eRefOpt := if cert.refIsExact then evalEstExact? box cert.ref
                 else evalEstRounded? cert.config box cert.ref
  match eRefOpt, evalEstRounded? cert.config box cert.opt with
  | some eRef, some eOpt =>
    some (diffEnvelope eRef eOpt (boundAlgDiff box cert.ref cert.opt eRef eOpt))
  | _, _ => none


/-- Single-box tolerance check (fails closed if any operand overflows, divides by zero, takes
negative sqrt, or references an unbound variable). -/
def checkSingleBox (cert : FpErrorCert) (box : InputBox) : Bool :=
  match evalDiffOnBox? cert box with
  | some env => withinRatTolB env cert.atol cert.rtol
  | none => false


/-- Update index `idx` of `box` with a new `DyInterval` (preserving variable name and length). -/
def setBoxIdx : InputBox → Nat → DyInterval → InputBox
  | [], _, _ => []
  | (name, _) :: rest, 0, iv => (name, iv) :: rest
  | p :: rest, idx + 1, iv => p :: setBoxIdx rest idx iv


/-- Pick the index of the widest interval `(hi - lo)` in `box` for dichotomy subdivision. -/
def widestVarIdx (box : InputBox) : Option Nat :=
  go 0 none box
where
  go (idx : Nat) (best : Option (Nat × Dy)) : InputBox → Option Nat
    | [] => best.map Prod.fst
    | (_, iv) :: rest =>
      let w := iv.hi.sub iv.lo
      let best' := match best with
        | none => some (idx, w)
        | some (bi, bw) => if bw.ltB w then some (idx, w) else some (bi, bw)
      go (idx + 1) best' rest


/-- Certified recursive interval subdivision using `RoundoffExt.checkDichotomyB`:
at each level, tries the unsplit box first (fast path); if that fails, bisects the widest variable
interval `[lo, hi]` at its exact dyadic midpoint `mid = (lo + hi).half` and verifies the 2-piece
cover via `checkDichotomyB`. -/
def checkBoxSubdiv (cert : FpErrorCert) (box : InputBox) : Nat → Bool
  | 0 => checkSingleBox cert box
  | depth + 1 =>
    if checkSingleBox cert box then true
    else
      match widestVarIdx box with
      | none => false
      | some idx =>
        match box[idx]? with
        | none => false
        | some (_, iv) =>
          let mid := (iv.lo.add iv.hi).half
          let splits : List (Dy × Dy) := [(iv.lo, mid), (mid, iv.hi)]
          checkDichotomyB iv.lo iv.hi splits (fun a b =>
            checkBoxSubdiv cert (setBoxIdx box idx ⟨a, b⟩) depth)


/-- Pure executable Lean checker for an `FpErrorCert`.
Verifies that:
1. Input intervals are valid (`lo ≤ hi`) and variable names are unique (`boxValidB`),
2. Declared tolerances are non-negative (`0 ≤ atol ∧ 0 ≤ rtol`),
3. The certified `DyEst` / `DyAffine` / `checkDichotomyB` envelope holds within `(atol, rtol)`
   across the entire input hyper-box (with no overflow, no division by zero, and no negative sqrt). -/
def checkFpErrorCert (cert : FpErrorCert) : Bool :=
  boxValidB cert.inputs &&
  decide (0 ≤ cert.atol ∧ 0 ≤ cert.rtol) &&
  checkBoxSubdiv cert cert.inputs cert.subdivDepth


/-- Maximum subdivision depth explored by `inferTightestBound` (keeps diagnostic runtime bounded). -/
def maxInferSubdivDepth : Nat := 6


private def inferBoundAux (cert : FpErrorCert) (box : InputBox) : Nat → Option (Rat × Rat)
  | 0 =>
    (evalDiffOnBox? cert box).map fun env => (env.absErr.toRat, env.relErr.toRat)
  | depth + 1 =>
    match widestVarIdx box with
    | none =>
      (evalDiffOnBox? cert box).map fun env => (env.absErr.toRat, env.relErr.toRat)
    | some idx =>
      match box[idx]? with
      | none => none
      | some (_, iv) =>
        let mid := (iv.lo.add iv.hi).half
        if iv.lo.leB mid && mid.leB iv.hi then
          match inferBoundAux cert (setBoxIdx box idx ⟨iv.lo, mid⟩) depth,
                inferBoundAux cert (setBoxIdx box idx ⟨mid, iv.hi⟩) depth with
          | some (a1, r1), some (a2, r2) => some (max a1 a2, max r1 r2)
          | _, _ => none
        else
          (evalDiffOnBox? cert box).map fun env => (env.absErr.toRat, env.relErr.toRat)


/-- Diagnostic: infer a sound `(atol, rtol)` pair directly from the certificate's `DyEst` /
`DyAffine` evaluation (subdividing up to `min cert.subdivDepth maxInferSubdivDepth`).
Returns `none` if the input box is invalid or any sub-box fails overflow/div/sqrt checks. -/
def inferTightestBound (cert : FpErrorCert) : Option (Rat × Rat) :=
  if !boxValidB cert.inputs then none
  else inferBoundAux cert cert.inputs (min cert.subdivDepth maxInferSubdivDepth)


def fkindToJson : FKind → Json
  | .half => Json.str "fp16"
  | .bfloat => Json.str "bf16"
  | .float => Json.str "fp32"
  | .double => Json.str "fp64"


def fkindOfJson? : Json → Except String FKind
  | .str "fp16" | .str "half" | .str "f16" => .ok .half
  | .str "bf16" | .str "bfloat" | .str "bfloat16" => .ok .bfloat
  | .str "fp32" | .str "float" | .str "f32" => .ok .float
  | .str "fp64" | .str "double" | .str "f64" => .ok .double
  | other => .error s!"invalid float format: {other.compress}"


private def jsonToInt? : Json → Except String Int
  | .num n =>
    if n.exponent == 0 then .ok n.mantissa
    else .error s!"expected integer, got decimal {n}"
  | other => .error s!"expected integer, got {other.compress}"


private def jsonToNat? (j : Json) : Except String Nat := do
  let i ← jsonToInt? j
  if i ≥ 0 then .ok i.toNat else .error s!"expected non-negative integer, got {i}"


def dyToJson (d : Dy) : Json :=
  Json.mkObj [("m", Json.num d.m), ("e", Json.num d.e)]


def dyOfJson? : Json → Except String Dy
  | .num n =>
    if n.exponent == 0 then .ok (Dy.ofInt n.mantissa)
    else .error s!"dyadic shorthand requires integer, got {n}"
  | j => do
    let m ← j.getObjVal? "m" >>= jsonToInt?
    let e ← j.getObjVal? "e" >>= jsonToInt?
    .ok ⟨m, e⟩


def ratToJson (r : Rat) : Json :=
  Json.mkObj [("num", Json.num r.num), ("den", Json.num (r.den : Int))]


def ratOfJson? : Json → Except String Rat
  | .num n =>
    .ok (mkRat n.mantissa (10 ^ n.exponent))
  | j => do
    let num ← j.getObjVal? "num" >>= jsonToInt?
    let den ← j.getObjVal? "den" >>= jsonToNat?
    if den == 0 then .error "rational denominator must be > 0"
    else .ok (mkRat num den)


def fpExprToJson : FpExpr → Json
  | .var name => Json.mkObj [("op", Json.str "var"), ("name", Json.str name)]
  | .const v => Json.mkObj [("op", Json.str "const"), ("val", dyToJson v)]
  | .neg a => Json.mkObj [("op", Json.str "neg"), ("a", fpExprToJson a)]
  | .add a b => Json.mkObj [("op", Json.str "add"), ("a", fpExprToJson a), ("b", fpExprToJson b)]
  | .sub a b => Json.mkObj [("op", Json.str "sub"), ("a", fpExprToJson a), ("b", fpExprToJson b)]
  | .mul a b => Json.mkObj [("op", Json.str "mul"), ("a", fpExprToJson a), ("b", fpExprToJson b)]
  | .fma a b c =>
    Json.mkObj [("op", Json.str "fma"), ("a", fpExprToJson a), ("b", fpExprToJson b), ("c", fpExprToJson c)]
  | .div a b => Json.mkObj [("op", Json.str "div"), ("a", fpExprToJson a), ("b", fpExprToJson b)]
  | .sqrt a => Json.mkObj [("op", Json.str "sqrt"), ("a", fpExprToJson a)]


/-- Fuel-bounded total JSON parser for `FpExpr` (zero `partial def`). -/
def fpExprOfJsonAux : Nat → Json → Except String FpExpr
  | 0, _ => .error "FpExpr JSON nesting depth exceeded"
  | fuel + 1, j => do
    let op ← j.getObjValAs? String "op"
    match op with
    | "var" =>
      let name ← j.getObjValAs? String "name"
      .ok (.var name)
    | "const" =>
      let v ← j.getObjVal? "val" >>= dyOfJson?
      .ok (.const v)
    | "neg" =>
      let a ← j.getObjVal? "a" >>= fpExprOfJsonAux fuel
      .ok (.neg a)
    | "add" =>
      let a ← j.getObjVal? "a" >>= fpExprOfJsonAux fuel
      let b ← j.getObjVal? "b" >>= fpExprOfJsonAux fuel
      .ok (.add a b)
    | "sub" =>
      let a ← j.getObjVal? "a" >>= fpExprOfJsonAux fuel
      let b ← j.getObjVal? "b" >>= fpExprOfJsonAux fuel
      .ok (.sub a b)
    | "mul" =>
      let a ← j.getObjVal? "a" >>= fpExprOfJsonAux fuel
      let b ← j.getObjVal? "b" >>= fpExprOfJsonAux fuel
      .ok (.mul a b)
    | "fma" =>
      let a ← j.getObjVal? "a" >>= fpExprOfJsonAux fuel
      let b ← j.getObjVal? "b" >>= fpExprOfJsonAux fuel
      let c ← j.getObjVal? "c" >>= fpExprOfJsonAux fuel
      .ok (.fma a b c)
    | "div" =>
      let a ← j.getObjVal? "a" >>= fpExprOfJsonAux fuel
      let b ← j.getObjVal? "b" >>= fpExprOfJsonAux fuel
      .ok (.div a b)
    | "sqrt" =>
      let a ← j.getObjVal? "a" >>= fpExprOfJsonAux fuel
      .ok (.sqrt a)
    | other => .error s!"unknown FpExpr op: {other}"


def defaultJsonFuel : Nat := 1024


def fpExprOfJson? (j : Json) : Except String FpExpr :=
  fpExprOfJsonAux defaultJsonFuel j


private def optBoolField (j : Json) (key : String) (default : Bool) : Except String Bool :=
  match j.getObjVal? key with
  | .error _ => .ok default
  | .ok .null => .ok default
  | .ok v => v.getBool?


private def optNatField (j : Json) (key : String) (default : Nat) : Except String Nat :=
  match j.getObjVal? key with
  | .error _ => .ok default
  | .ok .null => .ok default
  | .ok v => jsonToNat? v


private def inputEntryToJson (p : String × DyInterval) : Json :=
  Json.mkObj [("name", Json.str p.1), ("lo", dyToJson p.2.lo), ("hi", dyToJson p.2.hi)]


private def inputEntryOfJson? (j : Json) : Except String (String × DyInterval) := do
  let name ← j.getObjValAs? String "name"
  let lo ← j.getObjVal? "lo" >>= dyOfJson?
  let hi ← j.getObjVal? "hi" >>= dyOfJson?
  .ok (name, ⟨lo, hi⟩)


private def parseInputList : List Json → Except String InputBox
  | [] => .ok []
  | j :: rest => do
    let head ← inputEntryOfJson? j
    let tail ← parseInputList rest
    .ok (head :: tail)


/-- Serialize an `FpErrorCert` to canonical JSON. -/
def FpErrorCert.toJson (cert : FpErrorCert) : Json :=
  Json.mkObj
    [ ("format", fkindToJson cert.format)
    , ("ftz", Json.bool cert.ftz)
    , ("appleBfloatFma", Json.bool cert.appleBfloatFma)
    , ("useSterbenz", Json.bool cert.useSterbenz)
    , ("refIsExact", Json.bool cert.refIsExact)
    , ("inputs", Json.arr (cert.inputs.map inputEntryToJson).toArray)
    , ("ref", fpExprToJson cert.ref)
    , ("opt", fpExprToJson cert.opt)
    , ("atol", ratToJson cert.atol)
    , ("rtol", ratToJson cert.rtol)
    , ("subdivDepth", Json.num cert.subdivDepth)
    ]


/-- Parse an `FpErrorCert` from JSON. -/
def FpErrorCert.ofJson? (j : Json) : Except String FpErrorCert := do
  let format ← j.getObjVal? "format" >>= fkindOfJson?
  let ftz ← optBoolField j "ftz" false
  let appleBfloatFma ← optBoolField j "appleBfloatFma" true
  let useSterbenz ← optBoolField j "useSterbenz" true
  let refIsExact ← optBoolField j "refIsExact" false
  let inputsArr ← match j.getObjVal? "inputs" with
    | .ok (.arr arr) => .ok arr.toList
    | .ok other => .error s!"expected array for inputs, got {other.compress}"
    | .error e => .error e
  let inputs ← parseInputList inputsArr
  let ref ← j.getObjVal? "ref" >>= fpExprOfJson?
  let opt ← j.getObjVal? "opt" >>= fpExprOfJson?
  let atol ← j.getObjVal? "atol" >>= ratOfJson?
  let rtol ← j.getObjVal? "rtol" >>= ratOfJson?
  let subdivDepth ← optNatField j "subdivDepth" 0
  .ok { format, ftz, appleBfloatFma, useSterbenz, refIsExact, inputs, ref, opt, atol, rtol, subdivDepth }


/-- Parse an `FpErrorCert` from a JSON string. -/
def FpErrorCert.parseJson? (s : String) : Except String FpErrorCert :=
  Json.parse s >>= FpErrorCert.ofJson?


/-- High-level JSON-in / JSON-out entry point for CLI integration (`proveCheck --fp-cert`). -/
def verifyFpCertJson (j : Json) : Json :=
  match FpErrorCert.ofJson? j with
  | .error err =>
    Json.mkObj [("ok", Json.bool false), ("status", Json.str "invalid"), ("error", Json.str err)]
  | .ok cert =>
    let ok := checkFpErrorCert cert
    let inferred := match inferTightestBound cert with
      | some (a, r) => Json.mkObj [("atol", ratToJson a), ("rtol", ratToJson r)]
      | none => Json.null
    Json.mkObj
      [ ("ok", Json.bool ok)
      , ("status", Json.str (if ok then "proved" else "rejected"))
      , ("equivTier", Json.str cert.equivTier.label)
      , ("format", fkindToJson cert.format)
      , ("inferredBound", inferred)
      ]

end AIRLean.Prove.FpCert
