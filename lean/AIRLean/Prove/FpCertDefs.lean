import AIRLean.Prove.RoundoffDefs
import AIRLean.Prove.RoundoffExtDefs
import Lean.Data.Json
import AIRLean.JsonUtil

namespace AIRLean.Prove.FpCert
open AIRLean.IR AIRLean.Prove AIRLean.JsonUtil
open Lean (Json JsonNumber)

structure DyInterval where
  lo : Dy
  hi : Dy
  deriving BEq, DecidableEq, Repr, Inhabited

abbrev InputBox := List (String × DyInterval)

inductive FpExpr where
  | var (name : String) | const (val : Dy) | neg (a : FpExpr)
  | add (a b : FpExpr) | sub (a b : FpExpr) | mul (a b : FpExpr)
  | fma (a b c : FpExpr) | div (a b : FpExpr) | sqrt (a : FpExpr)
  deriving BEq, DecidableEq, Repr, Inhabited

structure FpConfig where
  format : FKind
  ftz : Bool := false
  appleBfloatFma : Bool := true
  useSterbenz : Bool := true
  deriving BEq, DecidableEq, Repr, Inhabited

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

def FpErrorCert.config (cert : FpErrorCert) : FpConfig :=
  { format := cert.format, ftz := cert.ftz, appleBfloatFma := cert.appleBfloatFma, useSterbenz := cert.useSterbenz }

def FpErrorCert.equivTier (cert : FpErrorCert) : BoundedEquivTier :=
  .boundedError cert.atol cert.rtol

/-- Exact unrounded mathematical semantics of `FpExpr` over `Rat`. -/
inductive EvalExact : FpExpr → (String → Rat) → Rat → Prop where
  | var {name : String} {env : String → Rat} : EvalExact (.var name) env (env name)
  | const {c : Dy} {env : String → Rat} : EvalExact (.const c) env c.toRat
  | neg {a : FpExpr} {env : String → Rat} {v : Rat} : EvalExact a env v → EvalExact (.neg a) env (-v)
  | add {a b : FpExpr} {env : String → Rat} {va vb : Rat} :
      EvalExact a env va → EvalExact b env vb → EvalExact (.add a b) env (va + vb)
  | sub {a b : FpExpr} {env : String → Rat} {va vb : Rat} :
      EvalExact a env va → EvalExact b env vb → EvalExact (.sub a b) env (va - vb)
  | mul {a b : FpExpr} {env : String → Rat} {va vb : Rat} :
      EvalExact a env va → EvalExact b env vb → EvalExact (.mul a b) env (va * vb)
  | fma {a b c : FpExpr} {env : String → Rat} {va vb vc : Rat} :
      EvalExact a env va → EvalExact b env vb → EvalExact c env vc → EvalExact (.fma a b c) env (va * vb + vc)
  | div {a b : FpExpr} {env : String → Rat} {va vb : Rat} :
      EvalExact a env va → EvalExact b env vb → vb ≠ 0 → EvalExact (.div a b) env (va / vb)
  | sqrt {a : FpExpr} {env : String → Rat} {va r : Rat} :
      EvalExact a env va → 0 ≤ r → r * r = va → EvalExact (.sqrt a) env r

def findVarWithIdx (box : InputBox) (name : String) : Option (Nat × DyInterval) := go 0 box
where
  go (idx : Nat) : InputBox → Option (Nat × DyInterval)
    | [] => none
    | (k, iv) :: rest => if k == name then some (idx, iv) else go (idx + 1) rest

def namesNodupB : List String → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && namesNodupB xs

def boxValidB (box : InputBox) : Bool :=
  namesNodupB (box.map Prod.fst) && box.all (fun p => p.2.lo.leB p.2.hi)

def defaultDivPrec : Nat := 64
def defaultSqrtPrec : Nat := 32

def evalEstRounded? (cfg : FpConfig) (box : InputBox) : FpExpr → Option DyEst
  | .var name =>
    match findVarWithIdx box name with
    | some (_, iv) => if iv.lo.leB iv.hi then some (DyEst.var iv.lo iv.hi) else none
    | none => none
  | .const c => some (DyEst.const c)
  | .neg a => (evalEstRounded? cfg box a).map DyEst.neg
  | .add a b => do
    let ea ← evalEstRounded? cfg box a; let eb ← evalEstRounded? cfg box b
    let ea' := ea.flushInput cfg.format cfg.ftz; let eb' := eb.flushInput cfg.format cfg.ftz
    (ea'.add eb').roundAddFmtChecked? cfg.format cfg.ftz
  | .sub a b => do
    let ea ← evalEstRounded? cfg box a; let eb ← evalEstRounded? cfg box b
    let ea' := ea.flushInput cfg.format cfg.ftz; let eb' := eb.flushInput cfg.format cfg.ftz
    if cfg.useSterbenz then
      let raw := ea'.sub eb'
      if raw.implMaxAbs.ltB (Dy.rneOverflow cfg.format) then
        some (DyEst.subRoundFmt ea' eb' cfg.format cfg.ftz)
      else none
    else (ea'.sub eb').roundAddFmtChecked? cfg.format cfg.ftz
  | .mul a b => do
    let ea ← evalEstRounded? cfg box a; let eb ← evalEstRounded? cfg box b
    let ea' := ea.flushInput cfg.format cfg.ftz; let eb' := eb.flushInput cfg.format cfg.ftz
    (ea'.mul eb').roundFmtChecked? cfg.format cfg.ftz
  | .fma a b c => do
    let ea ← evalEstRounded? cfg box a; let eb ← evalEstRounded? cfg box b; let ec ← evalEstRounded? cfg box c
    let ea' := ea.flushInput cfg.format cfg.ftz; let eb' := eb.flushInput cfg.format cfg.ftz
    let ec' := ec.flushInput cfg.format cfg.ftz
    let raw := DyEst.fma ea' eb' ec'
    if cfg.appleBfloatFma then raw.fmaRoundFmtChecked? cfg.format cfg.ftz
    else raw.roundFmtChecked? cfg.format cfg.ftz
  | .div a b => do
    let ea ← evalEstRounded? cfg box a; let eb ← evalEstRounded? cfg box b
    let ea' := ea.flushInput cfg.format cfg.ftz; let eb' := eb.flushInput cfg.format cfg.ftz
    let raw ← ea'.div? eb' defaultDivPrec
    raw.roundFmtChecked? cfg.format cfg.ftz
  | .sqrt a => do
    let ea ← evalEstRounded? cfg box a
    let ea' := ea.flushInput cfg.format cfg.ftz
    let raw ← ea'.sqrt? defaultSqrtPrec
    raw.roundFmtChecked? cfg.format cfg.ftz

def evalEstExact? (box : InputBox) : FpExpr → Option DyEst
  | .var name =>
    match findVarWithIdx box name with
    | some (_, iv) => if iv.lo.leB iv.hi then some (DyEst.var iv.lo iv.hi) else none
    | none => none
  | .const c => some (DyEst.const c)
  | .neg a => (evalEstExact? box a).map DyEst.neg
  | .add a b => do some ((← evalEstExact? box a).add (← evalEstExact? box b))
  | .sub a b => do some ((← evalEstExact? box a).sub (← evalEstExact? box b))
  | .mul a b => do some ((← evalEstExact? box a).mul (← evalEstExact? box b))
  | .fma a b c => do some (DyEst.fma (← evalEstExact? box a) (← evalEstExact? box b) (← evalEstExact? box c))
  | .div a b => do (← evalEstExact? box a).div? (← evalEstExact? box b) defaultDivPrec
  | .sqrt a => do (← evalEstExact? box a).sqrt? defaultSqrtPrec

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

def algEquivAux : Nat → FpExpr → FpExpr → Bool
  | 0, e1, e2 => decide (e1 = e2)
  | fuel + 1, e1, e2 =>
    if e1 = e2 then true
    else
      let negMatch := match e1, e2 with
        | .neg (.neg a), b | a, .neg (.neg b) | .neg a, .neg b => algEquivAux fuel a b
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
          (algEquivAux fuel a c && algEquivAux fuel b d) || (algEquivAux fuel a d && algEquivAux fuel b c)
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
          (algEquivAux fuel a c && algEquivAux fuel b d) || (algEquivAux fuel a d && algEquivAux fuel b c)
        | _, _ => false
      let distribLR := match e1, e2 with
        | .mul a (.add b c), .add (.mul a1 b1) (.mul a2 c1) =>
          algEquivAux fuel a a1 && algEquivAux fuel a a2 &&
          ((algEquivAux fuel b b1 && algEquivAux fuel c c1) || (algEquivAux fuel b c1 && algEquivAux fuel c b1))
        | _, _ => false
      let distribRL := match e1, e2 with
        | .add (.mul a1 b1) (.mul a2 c1), .mul a (.add b c) =>
          algEquivAux fuel a a1 && algEquivAux fuel a a2 &&
          ((algEquivAux fuel b b1 && algEquivAux fuel c c1) || (algEquivAux fuel b c1 && algEquivAux fuel c b1))
        | _, _ => false
      let divSqrt := match e1, e2 with
        | .div a b, .div c d => algEquivAux fuel a c && algEquivAux fuel b d
        | .sqrt a, .sqrt b => algEquivAux fuel a b
        | _, _ => false
      negMatch || addAssocLR || addAssocRL || addComm ||
      mulAssocLR || mulAssocRL || mulComm || distribLR || distribRL || divSqrt

def exactEquivB (e1 e2 : FpExpr) (fuel : Nat := 32) : Bool :=
  algEquivAux fuel (desugar e1) (desugar e2)

def evalAffine? (box : InputBox) : FpExpr → Option DyAffine
  | .var name =>
    match findVarWithIdx box name with
    | some (idx, iv) => if iv.lo.leB iv.hi then some (DyAffine.var idx iv.lo iv.hi) else none
    | none => none
  | .const c => some (DyAffine.const c)
  | .neg a => (evalAffine? box a).map DyAffine.neg
  | .add a b => do some ((← evalAffine? box a).add (← evalAffine? box b))
  | .sub a b => do some ((← evalAffine? box a).sub (← evalAffine? box b))
  | .mul a b => do some ((← evalAffine? box a).mul (← evalAffine? box b))
  | .fma a b c => do some (((← evalAffine? box a).mul (← evalAffine? box b)).add (← evalAffine? box c))
  | .div _ _ | .sqrt _ => none

def boundAlgDiff (box : InputBox) (ref opt : FpExpr) (eRef eOpt : DyEst) : Dy :=
  if exactEquivB ref opt then Dy.zero
  else match evalAffine? box opt, evalAffine? box ref with
    | some aOpt, some aRef => let (lo, hi) := (aOpt.sub aRef).toInterval; lo.abs.max hi.abs
    | _, _ => (eOpt.lo.sub eRef.hi).abs.max (eOpt.hi.sub eRef.lo).abs

def diffEnvelope (eRef eOpt : DyEst) (algDiff : Dy) : DyEst :=
  let combRel := eOpt.relErr.add eRef.relErr
  let algTerm := (Dy.one.add eOpt.relErr).mul algDiff
  let refShift := combRel.mul eRef.totalErr
  { lo := eRef.implLo, hi := eRef.implHi,
    absErr := (eOpt.absErr.add eRef.absErr).add (algTerm.add refShift), relErr := combRel }

def withinRatTolB (e : DyEst) (atol rtol : Rat) : Bool :=
  let a := e.absErr.toRat; let r := e.relErr.toRat
  let mMax := e.maxAbs.toRat; let mMin := e.minAbs.toRat
  decide ((a ≤ atol ∧ r ≤ rtol) ∨ (rtol ≤ r ∧ a + (r - rtol) * mMax ≤ atol) ∨
    (0 ≤ rtol ∧ a + r * mMax ≤ atol) ∨ (atol ≤ a ∧ r ≤ rtol ∧ a - atol ≤ (rtol - r) * mMin))

def evalDiffOnBox? (cert : FpErrorCert) (box : InputBox) : Option DyEst :=
  let eRefOpt := if cert.refIsExact then evalEstExact? box cert.ref
                 else evalEstRounded? cert.config box cert.ref
  match eRefOpt, evalEstRounded? cert.config box cert.opt with
  | some eRef, some eOpt => some (diffEnvelope eRef eOpt (boundAlgDiff box cert.ref cert.opt eRef eOpt))
  | _, _ => none

def checkSingleBox (cert : FpErrorCert) (box : InputBox) : Bool :=
  match evalDiffOnBox? cert box with | some env => withinRatTolB env cert.atol cert.rtol | none => false

def setBoxIdx : InputBox → Nat → DyInterval → InputBox
  | [], _, _ => []
  | (name, _) :: rest, 0, iv => (name, iv) :: rest
  | p :: rest, idx + 1, iv => p :: setBoxIdx rest idx iv

def widestVarIdx (box : InputBox) : Option Nat := go 0 none box
where
  go (idx : Nat) (best : Option (Nat × Dy)) : InputBox → Option Nat
    | [] => best.map Prod.fst
    | (_, iv) :: rest =>
      let w := iv.hi.sub iv.lo
      let best' := match best with
        | none => some (idx, w)
        | some (bi, bw) => if bw.ltB w then some (idx, w) else some (bi, bw)
      go (idx + 1) best' rest

def checkBoxSubdiv (cert : FpErrorCert) (box : InputBox) : Nat → Bool
  | 0 => checkSingleBox cert box
  | depth + 1 =>
    if checkSingleBox cert box then true
    else match widestVarIdx box with
      | none => false
      | some idx => match box[idx]? with
        | none => false
        | some (_, iv) =>
          let mid := (iv.lo.add iv.hi).half
          checkDichotomyB iv.lo iv.hi [(iv.lo, mid), (mid, iv.hi)] (fun a b =>
            checkBoxSubdiv cert (setBoxIdx box idx ⟨a, b⟩) depth)

def checkFpErrorCert (cert : FpErrorCert) : Bool :=
  boxValidB cert.inputs && decide (0 ≤ cert.atol ∧ 0 ≤ cert.rtol) &&
  checkBoxSubdiv cert cert.inputs cert.subdivDepth

def maxInferSubdivDepth : Nat := 6

private def inferBoundAux (cert : FpErrorCert) (box : InputBox) : Nat → Option (Rat × Rat)
  | 0 => (evalDiffOnBox? cert box).map fun env => (env.absErr.toRat, env.relErr.toRat)
  | depth + 1 =>
    let fallback := (evalDiffOnBox? cert box).map fun env => (env.absErr.toRat, env.relErr.toRat)
    match widestVarIdx box with
    | none => fallback
    | some idx => match box[idx]? with
      | none => none
      | some (_, iv) =>
        let mid := (iv.lo.add iv.hi).half
        if iv.lo.leB mid && mid.leB iv.hi then
          match inferBoundAux cert (setBoxIdx box idx ⟨iv.lo, mid⟩) depth,
                inferBoundAux cert (setBoxIdx box idx ⟨mid, iv.hi⟩) depth with
          | some (a1, r1), some (a2, r2) => some (max a1 a2, max r1 r2)
          | _, _ => none
        else fallback

def inferTightestBound (cert : FpErrorCert) : Option (Rat × Rat) :=
  if !boxValidB cert.inputs then none
  else inferBoundAux cert cert.inputs (min cert.subdivDepth maxInferSubdivDepth)

def fkindToJson : FKind → Json
  | .half => .str "fp16" | .bfloat => .str "bf16" | .float => .str "fp32" | .double => .str "fp64"

def fkindOfJson? : Json → Except String FKind
  | .str "fp16" | .str "half" | .str "f16" => .ok .half
  | .str "bf16" | .str "bfloat" | .str "bfloat16" => .ok .bfloat
  | .str "fp32" | .str "float" | .str "f32" => .ok .float
  | .str "fp64" | .str "double" | .str "f64" => .ok .double
  | other => .error s!"invalid float format: {other.compress}"

def dyToJson (d : Dy) : Json := Json.mkObj [("m", .num d.m), ("e", .num d.e)]

def dyOfJson? : Json → Except String Dy
  | .num n => if n.exponent == 0 then .ok (Dy.ofInt n.mantissa) else .error s!"dyadic shorthand requires integer, got {n}"
  | j => do .ok ⟨← reqInt j "m", ← reqInt j "e"⟩

def ratToJson (r : Rat) : Json := Json.mkObj [("num", .num r.num), ("den", .num (r.den : Int))]

def ratOfJson? : Json → Except String Rat
  | .num n => .ok (mkRat n.mantissa (10 ^ n.exponent))
  | j => do
    let num ← reqInt j "num"; let den ← reqNat j "den"
    if den == 0 then .error "rational denominator must be > 0" else .ok (mkRat num den)

def fpExprToJson : FpExpr → Json
  | .var name => Json.mkObj [("op", .str "var"), ("name", .str name)]
  | .const v => Json.mkObj [("op", .str "const"), ("val", dyToJson v)]
  | .neg a => Json.mkObj [("op", .str "neg"), ("a", fpExprToJson a)]
  | .add a b => Json.mkObj [("op", .str "add"), ("a", fpExprToJson a), ("b", fpExprToJson b)]
  | .sub a b => Json.mkObj [("op", .str "sub"), ("a", fpExprToJson a), ("b", fpExprToJson b)]
  | .mul a b => Json.mkObj [("op", .str "mul"), ("a", fpExprToJson a), ("b", fpExprToJson b)]
  | .fma a b c => Json.mkObj [("op", .str "fma"), ("a", fpExprToJson a), ("b", fpExprToJson b), ("c", fpExprToJson c)]
  | .div a b => Json.mkObj [("op", .str "div"), ("a", fpExprToJson a), ("b", fpExprToJson b)]
  | .sqrt a => Json.mkObj [("op", .str "sqrt"), ("a", fpExprToJson a)]

def fpExprOfJsonAux : Nat → Json → Except String FpExpr
  | 0, _ => .error "FpExpr JSON nesting depth exceeded"
  | fuel + 1, j => do
    let sub k := reqField j k >>= fpExprOfJsonAux fuel
    match ← reqStr j "op" with
    | "var" => .ok (.var (← reqStr j "name"))
    | "const" => .ok (.const (← reqField j "val" >>= dyOfJson?))
    | "neg" => .ok (.neg (← sub "a"))
    | "add" => .ok (.add (← sub "a") (← sub "b"))
    | "sub" => .ok (.sub (← sub "a") (← sub "b"))
    | "mul" => .ok (.mul (← sub "a") (← sub "b"))
    | "fma" => .ok (.fma (← sub "a") (← sub "b") (← sub "c"))
    | "div" => .ok (.div (← sub "a") (← sub "b"))
    | "sqrt" => .ok (.sqrt (← sub "a"))
    | other => .error s!"unknown FpExpr op: {other}"

def defaultJsonFuel : Nat := 1024
def fpExprOfJson? (j : Json) : Except String FpExpr := fpExprOfJsonAux defaultJsonFuel j

private def optFieldD {α : Type} (j : Json) (k : String) (d : α) (req : Json → String → Except String α) :
    Except String α :=
  if (jFirst? j [k]).isNone then .ok d else req j k

private def inputEntryToJson (p : String × DyInterval) : Json :=
  Json.mkObj [("name", .str p.1), ("lo", dyToJson p.2.lo), ("hi", dyToJson p.2.hi)]

private def inputEntryOfJson? (j : Json) : Except String (String × DyInterval) := do
  .ok (← reqStr j "name", ⟨← reqField j "lo" >>= dyOfJson?, ← reqField j "hi" >>= dyOfJson?⟩)

def FpErrorCert.toJson (cert : FpErrorCert) : Json :=
  Json.mkObj [("format", fkindToJson cert.format), ("ftz", .bool cert.ftz),
    ("appleBfloatFma", .bool cert.appleBfloatFma), ("useSterbenz", .bool cert.useSterbenz),
    ("refIsExact", .bool cert.refIsExact),
    ("inputs", .arr (cert.inputs.map inputEntryToJson).toArray),
    ("ref", fpExprToJson cert.ref), ("opt", fpExprToJson cert.opt),
    ("atol", ratToJson cert.atol), ("rtol", ratToJson cert.rtol),
    ("subdivDepth", .num cert.subdivDepth)]

def FpErrorCert.ofJson? (j : Json) : Except String FpErrorCert := do
  .ok { format := ← reqField j "format" >>= fkindOfJson?,
        ftz := ← optFieldD j "ftz" false reqBool,
        appleBfloatFma := ← optFieldD j "appleBfloatFma" true reqBool,
        useSterbenz := ← optFieldD j "useSterbenz" true reqBool,
        refIsExact := ← optFieldD j "refIsExact" false reqBool,
        inputs := ← (← reqArr j "inputs").mapM inputEntryOfJson?,
        ref := ← reqField j "ref" >>= fpExprOfJson?,
        opt := ← reqField j "opt" >>= fpExprOfJson?,
        atol := ← reqField j "atol" >>= ratOfJson?,
        rtol := ← reqField j "rtol" >>= ratOfJson?,
        subdivDepth := ← optFieldD j "subdivDepth" 0 reqNat }

def FpErrorCert.parseJson? (s : String) : Except String FpErrorCert :=
  Json.parse s >>= FpErrorCert.ofJson?

def verifyFpCertJson (j : Json) : Json :=
  match FpErrorCert.ofJson? j with
  | .error err => Json.mkObj [("ok", .bool false), ("status", .str "invalid"), ("error", .str err)]
  | .ok cert =>
    let ok := checkFpErrorCert cert
    let inferred := jOpt (fun (a, r) => Json.mkObj [("atol", ratToJson a), ("rtol", ratToJson r)])
      (inferTightestBound cert)
    Json.mkObj [("ok", .bool ok), ("status", .str (if ok then "proved" else "rejected")),
      ("equivTier", .str cert.equivTier.label), ("format", fkindToJson cert.format),
      ("inferredBound", inferred)]

end AIRLean.Prove.FpCert
