import AIRLean.Prove.Roundoff
import AIRLean.Prove.RoundoffExt
import Lean.Data.Json

/-!
# Proof-Carrying Floating-Point Error-Bound Certificate Prover & Verifier (`Prove/FpCert.lean`)

Executable, proof-carrying Lean 4 verifier for `--equiv-tier bounded-error`
(`|opt(x) - ref(x)| ≤ atol + rtol * |ref(x)|` over all inputs in a declared hyper-box) and
standalone floating-point round-off certificates.

Wires together the verified building blocks from `Prove/Roundoff.lean` and `Prove/RoundoffExt.lean`:
1. **GCD-free dyadic round-off envelopes (`DyEst`)**:
   - IEEE-754 formats (`half`/`fp16`, `bfloat`/`bf16`, `float`/`fp32`, `double`/`fp64`),
   - Apple Silicon FTZ input flushing (`DyEst.flushInput`) and underflow margins (`Dy.appleRoundEta`),
   - Apple Silicon `.bfloat` `viaF32` FMA double-rounding (`DyEst.fmaRoundFmtChecked?`),
   - Guarded Sterbenz exact subtraction (`DyEst.sterbenzExactB` / `DyEst.subRoundFmt`),
   - Outward-rounded division (`DyEst.div?`) and square root (`DyEst.sqrt?`),
   - Fail-closed IEEE RNE overflow gating (`Dy.rneOverflow`).
2. **Correlated affine arithmetic (`DyAffine`)**:
   - Shares noise symbols across `ref` and `opt` over the input box to bound exact algebraic
     differences `|exactOpt - exactRef|` with exact linear cancellation (`DyAffine.sub_sound`)
     and Daisy's O(1) diagonal quadratic midpoint shift (`DyAffine.mul_sound`), paired with a
     verified algebraic equivalence fast path (`exactEquivB`) for FMA contraction, commutativity,
     associativity, and distributivity.
3. **Certified interval dichotomy subdivision (`checkDichotomyB`)**:
   - Recursively subdivides the widest input dimension at its exact dyadic midpoint (`Dy.half`) up
     to `subdivDepth` and dispatches to `checkDichotomyB` / `checkDichotomyB_sound`.

## Headline theorems
* `evalEstRounded?_sound` — soundness of `evalEstRounded?` against IEEE/Apple Silicon FP semantics
* `evalEstExact?_sound` — soundness of `evalEstExact?` against exact real/rational semantics
* `exactEquivB_sound` — soundness of algebraic equivalence fast path (FMA/comm/assoc/distrib)
* `diffEnvelope_sound` — soundness of combined `(opt, ref)` differential error envelope
* `withinRatTolB_sound` — soundness of exact-rational `(atol, rtol)` tolerance verification
* `checkFpErrorCert_sound` — end-to-end soundness: `checkFpErrorCert cert = true` proves
  `|vOpt - vRef| ≤ cert.atol + cert.rtol * |vRef|` for ALL inputs in the declared box
* `fpErrorCert_boundedError_ne_bitExact` — tier-separation reminder tying certificates to
  `BoundedEquivTier.boundedError`
-/

namespace AIRLean.Prove.FpCert

open AIRLean.IR
open AIRLean.Prove
open Lean (Json JsonNumber)

/-! ## Local rational helper lemmas (pure Lean 4, zero Mathlib) -/

private theorem two_zpow_pos (k : Int) : (0 : Rat) < (2 : Rat) ^ k := by
  cases k with
  | ofNat n =>
    change (0 : Rat) < (2 : Rat) ^ n
    induction n with
    | zero => decide
    | succ m ih =>
      rw [Rat.pow_succ]
      exact Rat.mul_pos ih (by decide : (0 : Rat) < 2)
  | negSucc n =>
    change (0 : Rat) < ((2 : Rat) ^ (n + 1))⁻¹
    have hpow : (0 : Rat) < (2 : Rat) ^ (n + 1) := by
      induction n with
      | zero => decide
      | succ m ih =>
        rw [Rat.pow_succ]
        exact Rat.mul_pos ih (by decide : (0 : Rat) < 2)
    exact Rat.inv_pos.mpr hpow

private theorem rat_abs_neg (x : Rat) : (-x).abs = x.abs := by
  unfold Rat.abs
  by_cases h : 0 ≤ x
  · by_cases h0 : x = 0
    · subst h0; decide
    · have hneg : ¬ (0 ≤ -x) := by grind
      simp [h, hneg]
  · have hneg : 0 ≤ -x := by grind
    simp [h, hneg]

private theorem rat_abs_le_iff (x b : Rat) : x.abs ≤ b ↔ -b ≤ x ∧ x ≤ b := by
  unfold Rat.abs
  split <;> grind

private theorem rat_le_abs (x : Rat) : x ≤ x.abs := by
  unfold Rat.abs
  split <;> grind

private theorem rat_neg_le_abs (x : Rat) : -x ≤ x.abs := by
  unfold Rat.abs
  split <;> grind

private theorem rat_abs_add_le (x y : Rat) : (x + y).abs ≤ x.abs + y.abs := by
  rw [rat_abs_le_iff]
  have hx1 := rat_le_abs x
  have hx2 := rat_neg_le_abs x
  have hy1 := rat_le_abs y
  have hy2 := rat_neg_le_abs y
  grind

private theorem rat_abs_sub_le (x y z : Rat) : (x - z).abs ≤ (x - y).abs + (y - z).abs := by
  have h : x - z = (x - y) + (y - z) := by grind
  rw [h]
  exact rat_abs_add_le (x - y) (y - z)

private theorem rat_abs_sub_comm (x y : Rat) : (x - y).abs = (y - x).abs := by
  have h : x - y = -(y - x) := by grind
  rw [h, rat_abs_neg]

private theorem rat_abs_of_nonneg {x : Rat} (h : 0 ≤ x) : x.abs = x := by
  simp [Rat.abs, h]

private theorem rat_abs_mul (x y : Rat) : (x * y).abs = x.abs * y.abs := by
  unfold Rat.abs
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · have hxy : 0 ≤ x * y := Rat.mul_nonneg hx hy
      simp [hx, hy, hxy]
    · have hny : 0 ≤ -y := by grind
      have hxy_le : x * y ≤ 0 := by
        have h := Rat.mul_nonneg hx hny
        have heq : x * (-y) = -(x * y) := by grind
        grind
      by_cases hxy0 : x * y = 0
      · have : x * (-y) = 0 := by grind
        simp [hx, hy, hxy0, this]
      · have hnot : ¬ (0 ≤ x * y) := by grind
        simp only [hx, hy, hnot, ↓reduceIte]
        grind
  · have hnx : 0 ≤ -x := by grind
    by_cases hy : 0 ≤ y
    · have hxy_le : x * y ≤ 0 := by
        have h := Rat.mul_nonneg hnx hy
        have heq : (-x) * y = -(x * y) := by grind
        grind
      by_cases hxy0 : x * y = 0
      · have : (-x) * y = 0 := by grind
        simp [hx, hy, hxy0, this]
      · have hnot : ¬ (0 ≤ x * y) := by grind
        simp only [hx, hy, hnot, ↓reduceIte]
        grind
    · have hny : 0 ≤ -y := by grind
      have hxy : 0 ≤ x * y := by
        have h := Rat.mul_nonneg hnx hny
        have heq : (-x) * (-y) = x * y := by grind
        grind
      simp only [hx, hy, hxy, ↓reduceIte]
      grind

private theorem rat_sq_eq_unique {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (heq : a * a = b * b) : a = b := by
  have hdiff : (a - b) * (a + b) = 0 := by grind
  by_cases hab : a = b
  · exact hab
  · have hne : a - b ≠ 0 := by grind
    have hsum : a + b = 0 := by
      have h := congrArg (fun t => (a - b)⁻¹ * t) hdiff
      rw [← Rat.mul_assoc, Rat.inv_mul_cancel (a - b) hne, Rat.one_mul, Rat.mul_zero] at h
      exact h
    grind

/-! ## Certificate data structures (`DyInterval`, `FpExpr`, `FpConfig`, `FpErrorCert`) -/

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

/-! ## Exact real/rational and IEEE/Apple Silicon rounded semantics -/

/-- Valuation `env` lies inside the declared input hyper-box `box`. -/
def InBox (box : InputBox) (env : String → Rat) : Prop :=
  ∀ p ∈ box, p.2.lo.toRat ≤ env p.1 ∧ env p.1 ≤ p.2.hi.toRat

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

/-- `EvalExact` is deterministic (every expression has at most one exact value). -/
theorem EvalExact.det {e : FpExpr} {env : String → Rat} {v1 v2 : Rat}
    (h1 : EvalExact e env v1) (h2 : EvalExact e env v2) : v1 = v2 := by
  induction h1 generalizing v2 with
  | var => cases h2; rfl
  | const => cases h2; rfl
  | neg _ ih => cases h2 with | neg h2' => rw [ih h2']
  | add _ _ iha ihb => cases h2 with | add ha hb => rw [iha ha, ihb hb]
  | sub _ _ iha ihb => cases h2 with | sub ha hb => rw [iha ha, ihb hb]
  | mul _ _ iha ihb => cases h2 with | mul ha hb => rw [iha ha, ihb hb]
  | fma _ _ _ iha ihb ihc => cases h2 with | fma ha hb hc => rw [iha ha, ihb hb, ihc hc]
  | div _ _ _ iha ihb => cases h2 with | div ha hb _ => rw [iha ha, ihb hb]
  | sqrt _ hr1 hsq1 ih =>
    cases h2 with
    | sqrt ha2 hr2 hsq2 =>
      have hva := ih ha2
      exact rat_sq_eq_unique hr1 hr2 (hsq1.trans (hva.trans hsq2.symm))

/-- Pure semantic Apple Silicon FTZ input flushing step (independent of `DyEst`). -/
def AppleFlushStep (fk : FKind) (ftz : Bool) (x x' : Rat) : Prop :=
  if ftz && (fk == .float || fk == .bfloat) then
    (x.abs < (Dy.ftzTau fk).toRat → x' = 0) ∧
    (¬ (x.abs < (Dy.ftzTau fk).toRat) → x' = x)
  else x' = x

/-- Pure semantic Apple Silicon single-step rounding (`mul`, `div`, `sqrt`, non-`viaF32` `fma`). -/
def AppleRoundStep (fk : FKind) (ftz : Bool) (x x' : Rat) : Prop :=
  (x' - x).abs ≤ (Dy.unitRoundoff fk).toRat * x.abs + (Dy.appleRoundEta fk ftz).toRat

/-- Pure semantic Apple Silicon addition/subtraction rounding (`eta = 0` when no FTZ and not `bf16`,
matching IEEE-754 exact subnormal add/sub). -/
def AppleAddRoundStep (fk : FKind) (ftz : Bool) (x x' : Rat) : Prop :=
  (x' - x).abs ≤
    (Dy.unitRoundoff fk).toRat * x.abs +
    (if fk == .half || (!ftz && fk != .bfloat) then Dy.zero else Dy.appleRoundEta fk ftz).toRat

/-- Pure semantic IEEE-754 / Apple Silicon subtraction combining Sterbenz exact cancellation with
`AppleAddRoundStep` (completely independent of `DyEst`). -/
def AppleSubStep (fk : FKind) (ftz : Bool) (x y out : Rat) : Prop :=
  (((fk = .half ∨ (ftz = false ∧ fk ≠ .bfloat)) ∧
    ((0 ≤ x ∧ 0 ≤ y ∧ y ≤ 2 * x ∧ x ≤ 2 * y) ∨
     (x ≤ 0 ∧ y ≤ 0 ∧ 2 * x ≤ y ∧ 2 * y ≤ x))) → out = x - y) ∧
  AppleAddRoundStep fk ftz (x - y) out

/-- IEEE-754 / Apple Silicon rounded execution semantics of `FpExpr` under configuration `cfg`,
incorporating FTZ input flushing, Sterbenz exact subtraction, and Apple `.bfloat` `viaF32` FMA
double-rounding. -/
inductive EvalRounded (cfg : FpConfig) : FpExpr → (String → Rat) → Rat → Prop where
  | var {name : String} {env : String → Rat} :
      EvalRounded cfg (.var name) env (env name)
  | const {c : Dy} {env : String → Rat} :
      EvalRounded cfg (.const c) env c.toRat
  | neg {a : FpExpr} {env : String → Rat} {v : Rat} :
      EvalRounded cfg a env v →
      EvalRounded cfg (.neg a) env (-v)
  | add {a b : FpExpr} {env : String → Rat} {va vb fa fb out : Rat} :
      EvalRounded cfg a env va → EvalRounded cfg b env vb →
      AppleFlushStep cfg.format cfg.ftz va fa →
      AppleFlushStep cfg.format cfg.ftz vb fb →
      AppleAddRoundStep cfg.format cfg.ftz (fa + fb) out →
      EvalRounded cfg (.add a b) env out
  | sub {a b : FpExpr} {env : String → Rat} {va vb fa fb out : Rat} :
      EvalRounded cfg a env va → EvalRounded cfg b env vb →
      AppleFlushStep cfg.format cfg.ftz va fa →
      AppleFlushStep cfg.format cfg.ftz vb fb →
      (if cfg.useSterbenz then AppleSubStep cfg.format cfg.ftz fa fb out
       else AppleAddRoundStep cfg.format cfg.ftz (fa - fb) out) →
      EvalRounded cfg (.sub a b) env out
  | mul {a b : FpExpr} {env : String → Rat} {va vb fa fb out : Rat} :
      EvalRounded cfg a env va → EvalRounded cfg b env vb →
      AppleFlushStep cfg.format cfg.ftz va fa →
      AppleFlushStep cfg.format cfg.ftz vb fb →
      AppleRoundStep cfg.format cfg.ftz (fa * fb) out →
      EvalRounded cfg (.mul a b) env out
  | fma {a b c : FpExpr} {env : String → Rat} {va vb vc fa fb fc out : Rat} :
      EvalRounded cfg a env va → EvalRounded cfg b env vb → EvalRounded cfg c env vc →
      AppleFlushStep cfg.format cfg.ftz va fa →
      AppleFlushStep cfg.format cfg.ftz vb fb →
      AppleFlushStep cfg.format cfg.ftz vc fc →
      (if cfg.appleBfloatFma then DyEst.AppleFmaRoundStep cfg.format cfg.ftz (fa * fb + fc) out
       else AppleRoundStep cfg.format cfg.ftz (fa * fb + fc) out) →
      EvalRounded cfg (.fma a b c) env out
  | div {a b : FpExpr} {env : String → Rat} {va vb fa fb out : Rat} :
      EvalRounded cfg a env va → EvalRounded cfg b env vb →
      AppleFlushStep cfg.format cfg.ftz va fa →
      AppleFlushStep cfg.format cfg.ftz vb fb →
      fb ≠ 0 →
      AppleRoundStep cfg.format cfg.ftz (fa / fb) out →
      EvalRounded cfg (.div a b) env out
  | sqrt {a : FpExpr} {env : String → Rat} {va fa r out : Rat} :
      EvalRounded cfg a env va →
      AppleFlushStep cfg.format cfg.ftz va fa →
      0 ≤ r → r * r = fa →
      AppleRoundStep cfg.format cfg.ftz r out →
      EvalRounded cfg (.sqrt a) env out

/-- Reference evaluation relation parameterized by `cert.refIsExact`:
* `refIsExact = true`: exact real/rational semantics (`EvalExact`),
* `refIsExact = false`: rounded floating-point semantics (`EvalRounded cert.config`). -/
def EvalRef (cert : FpErrorCert) (env : String → Rat) (vRef exactRef : Rat) : Prop :=
  EvalExact cert.ref env exactRef ∧
  if cert.refIsExact then vRef = exactRef else EvalRounded cert.config cert.ref env vRef

/-! ## Box lookup and validation helpers -/

/-- Find the first `(idx, interval)` binding for variable `name` in `box`. -/
def findVarWithIdx (box : InputBox) (name : String) : Option (Nat × DyInterval) :=
  go 0 box
where
  go (idx : Nat) : InputBox → Option (Nat × DyInterval)
    | [] => none
    | (k, iv) :: rest => if k == name then some (idx, iv) else go (idx + 1) rest

private theorem findVarWithIdx_go_sound :
    ∀ (idx : Nat) (xs : InputBox) (name : String) (i : Nat) (iv : DyInterval),
      findVarWithIdx.go name idx xs = some (i, iv) →
      idx ≤ i ∧ xs[i - idx]? = some (name, iv) ∧ (name, iv) ∈ xs
  | _, [], _, _, _, h => by simp [findVarWithIdx.go] at h
  | idx, (k, v) :: rest, name, i, iv, h => by
    unfold findVarWithIdx.go at h
    split at h
    · rename_i heq
      have hk : k = name := beq_iff_eq.mp heq
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      subst hk
      exact ⟨Nat.le_refl _, by simp, List.mem_cons_self⟩
    · have ⟨hle, hget, hmem⟩ := findVarWithIdx_go_sound (idx + 1) rest name i iv h
      have hsub : i - idx = (i - (idx + 1)) + 1 := by omega
      refine ⟨by omega, ?_, List.mem_cons_of_mem _ hmem⟩
      rw [hsub]
      simpa using hget

theorem findVarWithIdx_sound {box : InputBox} {name : String} {i : Nat} {iv : DyInterval}
    (h : findVarWithIdx box name = some (i, iv)) :
    box[i]? = some (name, iv) ∧ (name, iv) ∈ box := by
  have ⟨_, hget, hmem⟩ := findVarWithIdx_go_sound 0 box name i iv h
  simpa using ⟨hget, hmem⟩

/-- Check that a list of variable names has no duplicates. -/
def namesNodupB : List String → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && namesNodupB xs

/-- Check that every input interval is non-empty (`lo ≤ hi`) and variable names are unique. -/
def boxValidB (box : InputBox) : Bool :=
  namesNodupB (box.map Prod.fst) && box.all (fun p => p.2.lo.leB p.2.hi)

/-! ## Certified `DyEst` abstract evaluators (`evalEstRounded?`, `evalEstExact?`) -/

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

/-- Helper: extract soundness from `roundAddFmtChecked?`. -/
private theorem roundAddFmtChecked?_sound {e e' : DyEst} {fk : FKind} {ftz : Bool}
    {impl impl' exact : Rat}
    (he : e.Holds impl exact)
    (hchk : e.roundAddFmtChecked? fk ftz = some e')
    (hrnd : AppleAddRoundStep fk ftz impl impl') :
    e'.Holds impl' exact := by
  unfold DyEst.roundAddFmtChecked? at hchk
  split at hchk
  · simp only [Option.some.injEq] at hchk
    subst hchk
    exact DyEst.roundAddFmt_sound he hrnd
  · cases hchk

/-- **Soundness of `evalEstRounded?`**: whenever `evalEstRounded? cfg box expr = some e`, every
valuation `env` inside `box` with exact value `exact` and rounded execution `impl` satisfies
`e.Holds impl exact`. -/
theorem evalEstRounded?_sound {cfg : FpConfig} {box : InputBox} {expr : FpExpr} {e : DyEst}
    {env : String → Rat} {impl exact : Rat}
    (hbox : InBox box env)
    (heval : evalEstRounded? cfg box expr = some e)
    (hrnd : EvalRounded cfg expr env impl)
    (hexact : EvalExact expr env exact) :
    e.Holds impl exact := by
  induction expr generalizing e impl exact with
  | var name =>
    cases hrnd; cases hexact
    simp only [evalEstRounded?] at heval
    cases hf : findVarWithIdx box name with
    | none => simp [hf] at heval
    | some p =>
      rcases p with ⟨i, iv⟩
      simp only [hf] at heval
      split at heval
      · simp only [Option.some.injEq] at heval
        subst heval
        have hmem := (findVarWithIdx_sound hf).2
        have ⟨hlo, hhi⟩ := hbox (name, iv) hmem
        exact DyEst.var_sound hlo hhi
      · cases heval
  | const c =>
    cases hrnd; cases hexact
    simp only [evalEstRounded?, Option.some.injEq] at heval
    subst heval
    exact DyEst.const_sound c
  | neg a iha =>
    cases hrnd with
    | neg hra =>
      cases hexact with
      | neg hea =>
        simp only [evalEstRounded?, Option.map_eq_some_iff] at heval
        obtain ⟨ea, hea_eq, rfl⟩ := heval
        exact DyEst.neg_sound (iha hea_eq hra hea)
  | add a b iha ihb =>
    cases hrnd with
    | add hra hrb hfa hfb hstep =>
      cases hexact with
      | add hea heb =>
        simp only [evalEstRounded?, bind, Option.bind_eq_some_iff] at heval
        obtain ⟨ea, hea_eq, eb, heb_eq, hchk⟩ := heval
        have ha' := DyEst.flushInput_sound (iha hea_eq hra hea) hfa
        have hb' := DyEst.flushInput_sound (ihb heb_eq hrb heb) hfb
        exact roundAddFmtChecked?_sound (DyEst.add_sound ha' hb') hchk hstep
  | sub a b iha ihb =>
    cases hrnd with
    | sub hra hrb hfa hfb hstep =>
      cases hexact with
      | sub hea heb =>
        simp only [evalEstRounded?, bind, Option.bind_eq_some_iff] at heval
        obtain ⟨ea, hea_eq, eb, heb_eq, hchk⟩ := heval
        have ha' := DyEst.flushInput_sound (iha hea_eq hra hea) hfa
        have hb' := DyEst.flushInput_sound (ihb heb_eq hrb heb) hfb
        cases hst : cfg.useSterbenz with
        | true =>
          simp only [hst, ↓reduceIte] at hchk hstep
          split at hchk
          · simp only [Option.some.injEq] at hchk
            subst hchk
            refine DyEst.subRoundFmt_sound ha' hb' ?_
            split
            · rename_i hsb
              exact hstep.1 (DyEst.sterbenzExactB_sound ha' hb' hsb)
            · exact hstep.2
          · cases hchk
        | false =>
          simp only [hst, Bool.false_eq_true, ↓reduceIte] at hchk hstep
          exact roundAddFmtChecked?_sound (DyEst.sub_sound ha' hb') hchk hstep
  | mul a b iha ihb =>
    cases hrnd with
    | mul hra hrb hfa hfb hstep =>
      cases hexact with
      | mul hea heb =>
        simp only [evalEstRounded?, bind, Option.bind_eq_some_iff] at heval
        obtain ⟨ea, hea_eq, eb, heb_eq, hchk⟩ := heval
        have ha' := DyEst.flushInput_sound (iha hea_eq hra hea) hfa
        have hb' := DyEst.flushInput_sound (ihb heb_eq hrb heb) hfb
        exact (DyEst.roundFmtChecked?_sound (DyEst.mul_sound ha' hb') hchk).2 _ hstep
  | fma a b c iha ihb ihc =>
    cases hrnd with
    | fma hra hrb hrc hfa hfb hfc hstep =>
      cases hexact with
      | fma hea heb hec =>
        simp only [evalEstRounded?, bind, Option.bind_eq_some_iff] at heval
        obtain ⟨ea, hea_eq, eb, heb_eq, ec, hec_eq, hchk⟩ := heval
        have ha' := DyEst.flushInput_sound (iha hea_eq hra hea) hfa
        have hb' := DyEst.flushInput_sound (ihb heb_eq hrb heb) hfb
        have hc' := DyEst.flushInput_sound (ihc hec_eq hrc hec) hfc
        have hraw := DyEst.fma_sound ha' hb' hc'
        cases hbf : cfg.appleBfloatFma with
        | true =>
          simp only [hbf, ↓reduceIte] at hchk hstep
          exact (DyEst.fmaRoundFmtChecked?_sound hraw hchk hstep).1
        | false =>
          simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hchk hstep
          exact (DyEst.roundFmtChecked?_sound hraw hchk).2 _ hstep
  | div a b iha ihb =>
    cases hrnd with
    | div hra hrb hfa hfb _ hstep =>
      cases hexact with
      | div hea heb _ =>
        simp only [evalEstRounded?, bind, Option.bind_eq_some_iff] at heval
        obtain ⟨ea, hea_eq, eb, heb_eq, raw, hdiv, hchk⟩ := heval
        have ha' := DyEst.flushInput_sound (iha hea_eq hra hea) hfa
        have hb' := DyEst.flushInput_sound (ihb heb_eq hrb heb) hfb
        have ⟨_, _, hraw⟩ := DyEst.div?_sound ha' hb' hdiv
        exact (DyEst.roundFmtChecked?_sound hraw hchk).2 _ hstep
  | sqrt a iha =>
    cases hrnd with
    | sqrt hra hfa hrNN hrSq hstep =>
      cases hexact with
      | sqrt hea heNN heSq =>
        simp only [evalEstRounded?, bind, Option.bind_eq_some_iff] at heval
        obtain ⟨ea, hea_eq, raw, hsq, hchk⟩ := heval
        have ha' := DyEst.flushInput_sound (iha hea_eq hra hea) hfa
        have hraw := DyEst.sqrt?_sound ha' hsq hrNN hrSq heNN heSq
        exact (DyEst.roundFmtChecked?_sound hraw hchk).2 _ hstep

/-- **Soundness of `evalEstExact?`**: whenever `evalEstExact? box expr = some e`, every valuation
`env` inside `box` with exact value `exact` satisfies `e.Holds exact exact`. -/
theorem evalEstExact?_sound {box : InputBox} {expr : FpExpr} {e : DyEst}
    {env : String → Rat} {exact : Rat}
    (hbox : InBox box env)
    (heval : evalEstExact? box expr = some e)
    (hexact : EvalExact expr env exact) :
    e.Holds exact exact := by
  induction expr generalizing e exact with
  | var name =>
    cases hexact
    simp only [evalEstExact?] at heval
    cases hf : findVarWithIdx box name with
    | none => simp [hf] at heval
    | some p =>
      rcases p with ⟨i, iv⟩
      simp only [hf] at heval
      split at heval
      · simp only [Option.some.injEq] at heval
        subst heval
        have hmem := (findVarWithIdx_sound hf).2
        have ⟨hlo, hhi⟩ := hbox (name, iv) hmem
        exact DyEst.var_sound hlo hhi
      · cases heval
  | const c =>
    cases hexact
    simp only [evalEstExact?, Option.some.injEq] at heval
    subst heval
    exact DyEst.const_sound c
  | neg a iha =>
    cases hexact with
    | neg hea =>
      simp only [evalEstExact?, Option.map_eq_some_iff] at heval
      obtain ⟨ea, hea_eq, rfl⟩ := heval
      exact DyEst.neg_sound (iha hea_eq hea)
  | add a b iha ihb =>
    cases hexact with
    | add hea heb =>
      simp only [evalEstExact?, bind, Option.bind_eq_some_iff] at heval
      obtain ⟨ea, hea_eq, eb, heb_eq, hsome⟩ := heval
      simp only [Option.some.injEq] at hsome
      subst hsome
      exact DyEst.add_sound (iha hea_eq hea) (ihb heb_eq heb)
  | sub a b iha ihb =>
    cases hexact with
    | sub hea heb =>
      simp only [evalEstExact?, bind, Option.bind_eq_some_iff] at heval
      obtain ⟨ea, hea_eq, eb, heb_eq, hsome⟩ := heval
      simp only [Option.some.injEq] at hsome
      subst hsome
      exact DyEst.sub_sound (iha hea_eq hea) (ihb heb_eq heb)
  | mul a b iha ihb =>
    cases hexact with
    | mul hea heb =>
      simp only [evalEstExact?, bind, Option.bind_eq_some_iff] at heval
      obtain ⟨ea, hea_eq, eb, heb_eq, hsome⟩ := heval
      simp only [Option.some.injEq] at hsome
      subst hsome
      exact DyEst.mul_sound (iha hea_eq hea) (ihb heb_eq heb)
  | fma a b c iha ihb ihc =>
    cases hexact with
    | fma hea heb hec =>
      simp only [evalEstExact?, bind, Option.bind_eq_some_iff] at heval
      obtain ⟨ea, hea_eq, eb, heb_eq, ec, hec_eq, hsome⟩ := heval
      simp only [Option.some.injEq] at hsome
      subst hsome
      exact DyEst.fma_sound (iha hea_eq hea) (ihb heb_eq heb) (ihc hec_eq hec)
  | div a b iha ihb =>
    cases hexact with
    | div hea heb _ =>
      simp only [evalEstExact?, bind, Option.bind_eq_some_iff] at heval
      obtain ⟨ea, hea_eq, eb, heb_eq, hdiv⟩ := heval
      exact (DyEst.div?_sound (iha hea_eq hea) (ihb heb_eq heb) hdiv).2.2
  | sqrt a iha =>
    cases hexact with
    | sqrt hea hrNN hrSq =>
      simp only [evalEstExact?, bind, Option.bind_eq_some_iff] at heval
      obtain ⟨ea, hea_eq, hsq⟩ := heval
      exact DyEst.sqrt?_sound (iha hea_eq hea) hsq hrNN hrSq hrNN hrSq

/-! ## Algebraic equivalence fast path (`exactEquivB`) & correlated `DyAffine` difference -/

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

theorem evalExact_desugar {e : FpExpr} {env : String → Rat} {v : Rat}
    (h : EvalExact e env v) : EvalExact (desugar e) env v := by
  induction h with
  | var => exact .var
  | const => exact .const
  | neg _ ih => exact .neg ih
  | add _ _ iha ihb => exact .add iha ihb
  | @sub _ _ _ va vb _ _ iha ihb =>
    have hsub : va - vb = va + -vb := by grind
    rw [hsub]
    exact .add iha (.neg ihb)
  | mul _ _ iha ihb => exact .mul iha ihb
  | fma _ _ _ iha ihb ihc => exact .add (.mul iha ihb) ihc
  | div _ _ hne iha ihb => exact .div iha ihb hne
  | sqrt _ hrNN hrSq ih => exact .sqrt ih hrNN hrSq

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

private theorem algEquivAux_sound :
    ∀ (fuel : Nat) (e1 e2 : FpExpr) {env : String → Rat} {v1 v2 : Rat},
      algEquivAux fuel e1 e2 = true →
      EvalExact e1 env v1 → EvalExact e2 env v2 → v1 = v2
  | 0, e1, e2, _, _, _, h, h1, h2 => by
    simp only [algEquivAux, decide_eq_true_eq] at h
    subst h
    exact EvalExact.det h1 h2
  | fuel + 1, e1, e2, env, v1, v2, h, h1, h2 => by
    unfold algEquivAux at h
    split at h
    · rename_i heq
      subst heq
      exact EvalExact.det h1 h2
    · dsimp only at h
      simp only [Bool.or_eq_true] at h
      rcases h with ((((((((hNeg | hA1) | hA2) | hAC) | hM1) | hM2) | hMC) | hD1) | hD2) | hDS
      · match e1, e2, hNeg with
        | .neg (.neg a), b, hn =>
          cases h1 with | neg h1' => cases h1' with | neg ha =>
            have := algEquivAux_sound fuel a b hn ha h2; grind
        | .var _, .neg (.neg b), hn | .const _, .neg (.neg b), hn
        | .add _ _, .neg (.neg b), hn | .sub _ _, .neg (.neg b), hn
        | .mul _ _, .neg (.neg b), hn | .fma _ _ _, .neg (.neg b), hn
        | .div _ _, .neg (.neg b), hn | .sqrt _, .neg (.neg b), hn =>
          cases h2 with | neg h2' => cases h2' with | neg hb =>
            have := algEquivAux_sound fuel _ b hn h1 hb; grind
        | .neg a, .neg (.neg b), hn =>
          cases a with
          | neg a0 =>
            cases h1 with | neg h1' => cases h1' with | neg ha =>
              have := algEquivAux_sound fuel a0 (.neg (.neg b)) hn ha h2; grind
          | _ =>
            cases h2 with | neg h2' => cases h2' with | neg hb =>
              have := algEquivAux_sound fuel (.neg _) b hn h1 hb; grind
        | .neg a, .neg b, hn =>
          cases a with
          | neg a0 =>
            cases h1 with | neg h1' => cases h1' with | neg ha =>
              have := algEquivAux_sound fuel a0 (.neg b) hn ha h2; grind
          | _ =>
            cases b with
            | neg b0 =>
              cases h2 with | neg h2' => cases h2' with | neg hb =>
                have := algEquivAux_sound fuel (.neg _) b0 hn h1 hb; grind
            | _ =>
              cases h1 with | neg ha => cases h2 with | neg hb =>
                have := algEquivAux_sound fuel _ _ hn ha hb; grind
      · match e1, e2, hA1 with
        | .add (.add a b) c, .add a' (.add b' c'), ha =>
          cases h1 with | add h1ab h1c => cases h1ab with | add h1a h1b =>
          cases h2 with | add h2a h2bc => cases h2bc with | add h2b h2c =>
          simp only [Bool.and_eq_true] at ha
          have eA := algEquivAux_sound fuel a a' ha.1.1 h1a h2a
          have eB := algEquivAux_sound fuel b b' ha.1.2 h1b h2b
          have eC := algEquivAux_sound fuel c c' ha.2 h1c h2c
          grind
      · match e1, e2, hA2 with
        | .add a (.add b c), .add (.add a' b') c', ha =>
          cases h1 with | add h1a h1bc => cases h1bc with | add h1b h1c =>
          cases h2 with | add h2ab h2c => cases h2ab with | add h2a h2b =>
          simp only [Bool.and_eq_true] at ha
          have eA := algEquivAux_sound fuel a a' ha.1.1 h1a h2a
          have eB := algEquivAux_sound fuel b b' ha.1.2 h1b h2b
          have eC := algEquivAux_sound fuel c c' ha.2 h1c h2c
          grind
      · match e1, e2, hAC with
        | .add a b, .add c d, ha =>
          cases h1 with | add h1a h1b => cases h2 with | add h2c h2d =>
          simp only [Bool.or_eq_true, Bool.and_eq_true] at ha
          rcases ha with ⟨hl, hr⟩ | ⟨hl, hr⟩
          · have e1 := algEquivAux_sound fuel a c hl h1a h2c
            have e2 := algEquivAux_sound fuel b d hr h1b h2d
            grind
          · have e1 := algEquivAux_sound fuel a d hl h1a h2d
            have e2 := algEquivAux_sound fuel b c hr h1b h2c
            grind
      · match e1, e2, hM1 with
        | .mul (.mul a b) c, .mul a' (.mul b' c'), hm =>
          cases h1 with | mul h1ab h1c => cases h1ab with | mul h1a h1b =>
          cases h2 with | mul h2a h2bc => cases h2bc with | mul h2b h2c =>
          simp only [Bool.and_eq_true] at hm
          have eA := algEquivAux_sound fuel a a' hm.1.1 h1a h2a
          have eB := algEquivAux_sound fuel b b' hm.1.2 h1b h2b
          have eC := algEquivAux_sound fuel c c' hm.2 h1c h2c
          grind
      · match e1, e2, hM2 with
        | .mul a (.mul b c), .mul (.mul a' b') c', hm =>
          cases h1 with | mul h1a h1bc => cases h1bc with | mul h1b h1c =>
          cases h2 with | mul h2ab h2c => cases h2ab with | mul h2a h2b =>
          simp only [Bool.and_eq_true] at hm
          have eA := algEquivAux_sound fuel a a' hm.1.1 h1a h2a
          have eB := algEquivAux_sound fuel b b' hm.1.2 h1b h2b
          have eC := algEquivAux_sound fuel c c' hm.2 h1c h2c
          grind
      · match e1, e2, hMC with
        | .mul a b, .mul c d, hm =>
          cases h1 with | mul h1a h1b => cases h2 with | mul h2c h2d =>
          simp only [Bool.or_eq_true, Bool.and_eq_true] at hm
          rcases hm with ⟨hl, hr⟩ | ⟨hl, hr⟩
          · have e1 := algEquivAux_sound fuel a c hl h1a h2c
            have e2 := algEquivAux_sound fuel b d hr h1b h2d
            grind
          · have e1 := algEquivAux_sound fuel a d hl h1a h2d
            have e2 := algEquivAux_sound fuel b c hr h1b h2c
            grind
      · match e1, e2, hD1 with
        | .mul a (.add b c), .add (.mul a1 b1) (.mul a2 c1), hd =>
          cases h1 with | mul h1a h1bc => cases h1bc with | add h1b h1c =>
          cases h2 with | add h2l h2r => cases h2l with | mul h2a1 h2b1 => cases h2r with | mul h2a2 h2c1 =>
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hd
          rcases hd with ⟨⟨ha1, ha2⟩, ⟨hb, hc⟩ | ⟨hb, hc⟩⟩
          · have eA1 := algEquivAux_sound fuel a a1 ha1 h1a h2a1
            have eA2 := algEquivAux_sound fuel a a2 ha2 h1a h2a2
            have eB := algEquivAux_sound fuel b b1 hb h1b h2b1
            have eC := algEquivAux_sound fuel c c1 hc h1c h2c1
            grind
          · have eA1 := algEquivAux_sound fuel a a1 ha1 h1a h2a1
            have eA2 := algEquivAux_sound fuel a a2 ha2 h1a h2a2
            have eB := algEquivAux_sound fuel b c1 hb h1b h2c1
            have eC := algEquivAux_sound fuel c b1 hc h1c h2b1
            grind
      · match e1, e2, hD2 with
        | .add (.mul a1 b1) (.mul a2 c1), .mul a (.add b c), hd =>
          cases h1 with | add h1l h1r => cases h1l with | mul h1a1 h1b1 => cases h1r with | mul h1a2 h1c1 =>
          cases h2 with | mul h2a h2bc => cases h2bc with | add h2b h2c =>
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hd
          rcases hd with ⟨⟨ha1, ha2⟩, ⟨hb, hc⟩ | ⟨hb, hc⟩⟩
          · have eA1 := algEquivAux_sound fuel a a1 ha1 h2a h1a1
            have eA2 := algEquivAux_sound fuel a a2 ha2 h2a h1a2
            have eB := algEquivAux_sound fuel b b1 hb h2b h1b1
            have eC := algEquivAux_sound fuel c c1 hc h2c h1c1
            grind
          · have eA1 := algEquivAux_sound fuel a a1 ha1 h2a h1a1
            have eA2 := algEquivAux_sound fuel a a2 ha2 h2a h1a2
            have eB := algEquivAux_sound fuel b c1 hb h2b h1c1
            have eC := algEquivAux_sound fuel c b1 hc h2c h1b1
            grind
      · match e1, e2, hDS with
        | .div a b, .div c d, hdiv =>
          cases h1 with | div h1a h1b _ => cases h2 with | div h2c h2d _ =>
          simp only [Bool.and_eq_true] at hdiv
          have e1 := algEquivAux_sound fuel a c hdiv.1 h1a h2c
          have e2 := algEquivAux_sound fuel b d hdiv.2 h1b h2d
          rw [e1, e2]
        | .sqrt a, .sqrt b, hsq =>
          cases h1 with | sqrt h1a hr1 hsq1 => cases h2 with | sqrt h2b hr2 hsq2 =>
          have e1 := algEquivAux_sound fuel a b hsq h1a h2b
          exact rat_sq_eq_unique hr1 hr2 (hsq1.trans (e1.trans hsq2.symm))

/-- **Soundness of `exactEquivB`**: when `exactEquivB e1 e2 = true`, `e1` and `e2` have identical
exact mathematical values on every valuation. -/
theorem exactEquivB_sound {e1 e2 : FpExpr} {fuel : Nat} {env : String → Rat} {v1 v2 : Rat}
    (h : exactEquivB e1 e2 fuel = true)
    (h1 : EvalExact e1 env v1) (h2 : EvalExact e2 env v2) : v1 = v2 :=
  algEquivAux_sound fuel (desugar e1) (desugar e2) h (evalExact_desugar h1) (evalExact_desugar h2)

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

/-- Shared noise assignment `ε : Nat → Rat` for all variables in `box` simultaneously. -/
private def mkBoxEps (box : InputBox) (env : String → Rat) : Nat → Rat :=
  fun idx =>
    match box[idx]? with
    | some (name, iv) =>
      let mid := (iv.lo.add iv.hi).half
      let rad := (iv.hi.sub iv.lo).half
      if rad.m == 0 then 0 else (env name - mid.toRat) * rad.toRat⁻¹
    | none => 0

private theorem mkBoxEps_valid {box : InputBox} {env : String → Rat} (hbox : InBox box env) :
    DyAffine.ValidEps (mkBoxEps box env) := by
  intro idx
  unfold mkBoxEps
  cases hget : box[idx]? with
  | none => change (0 : Rat).abs ≤ 1; decide
  | some p =>
    rcases p with ⟨name, iv⟩
    have hmem : (name, iv) ∈ box := List.mem_of_getElem? hget
    have ⟨hlo, hhi⟩ := hbox (name, iv) hmem
    dsimp only
    let mid := (iv.lo.add iv.hi).half
    let rad := (iv.hi.sub iv.lo).half
    have hmid : mid.toRat * 2 = iv.lo.toRat + iv.hi.toRat := by
      have h := Dy.half_toRat_mul_two (iv.lo.add iv.hi)
      rw [Dy.add_toRat] at h; exact h
    have hrad : rad.toRat * 2 = iv.hi.toRat - iv.lo.toRat := by
      have h := Dy.half_toRat_mul_two (iv.hi.sub iv.lo)
      rw [Dy.sub_toRat] at h; exact h
    split
    · change (0 : Rat).abs ≤ 1; decide
    · rename_i hrm
      have hrad_pos : 0 < rad.toRat := by
        have hnn : 0 ≤ rad.toRat := by grind
        have hm_ne : rad.m ≠ 0 := fun hm => hrm (beq_iff_eq.mpr hm)
        have h2pos := two_zpow_pos rad.e
        by_cases hm_pos : 0 < rad.m
        · have hmR : (0 : Rat) < (rad.m : Rat) := by
            simpa using (Rat.intCast_lt_intCast (a := 0) (b := rad.m)).mpr hm_pos
          exact Rat.mul_pos hmR h2pos
        · have hm_lt : rad.m < 0 := by omega
          have hmR : (rad.m : Rat) < 0 := by
            simpa using (Rat.intCast_lt_intCast (a := rad.m) (b := 0)).mpr hm_lt
          have hnegR : (0 : Rat) < -(rad.m : Rat) := by grind
          have hprod : (0 : Rat) < (-(rad.m : Rat)) * (2 : Rat) ^ rad.e := Rat.mul_pos hnegR h2pos
          simp only [Dy.toRat] at hnn
          grind
      have hdiff : (env name - mid.toRat).abs ≤ rad.toRat := by
        rw [rat_abs_le_iff]; grind
      have hne : rad.toRat ≠ 0 := by grind
      have hinv_pos : 0 < rad.toRat⁻¹ := Rat.inv_pos.mpr hrad_pos
      have h1 : ((env name - mid.toRat) * rad.toRat⁻¹).abs =
          (env name - mid.toRat).abs * rad.toRat⁻¹ := by
        rw [rat_abs_mul, rat_abs_of_nonneg (Rat.le_of_lt hinv_pos)]
      rw [h1]
      have h2 := Rat.mul_le_mul_of_nonneg_right hdiff (Rat.le_of_lt hinv_pos)
      rw [Rat.mul_inv_cancel rad.toRat hne] at h2
      exact h2

private theorem mkBoxEps_var {box : InputBox} {env : String → Rat} {name : String} {idx : Nat}
    {iv : DyInterval} (hbox : InBox box env) (hget : box[idx]? = some (name, iv)) :
    (DyAffine.var idx iv.lo iv.hi).HoldsWith (mkBoxEps box env) (env name) := by
  have hmem : (name, iv) ∈ box := List.mem_of_getElem? hget
  have ⟨hlo, hhi⟩ := hbox (name, iv) hmem
  let mid := (iv.lo.add iv.hi).half
  let rad := (iv.hi.sub iv.lo).half
  have hmid : mid.toRat * 2 = iv.lo.toRat + iv.hi.toRat := by
    have h := Dy.half_toRat_mul_two (iv.lo.add iv.hi)
    rw [Dy.add_toRat] at h; exact h
  have hrad : rad.toRat * 2 = iv.hi.toRat - iv.lo.toRat := by
    have h := Dy.half_toRat_mul_two (iv.hi.sub iv.lo)
    rw [Dy.sub_toRat] at h; exact h
  refine ⟨mkBoxEps_valid hbox, by simp [DyAffine.var], ?_⟩
  by_cases hrm : rad.m == 0
  · have hrad0 : rad.toRat = 0 := Dy.zero_m_toRat (beq_iff_eq.mp hrm)
    have hxeq : env name = mid.toRat := by grind
    simp only [DyAffine.var, mid, rad, hrm, ↓reduceIte, DyAffine.evalNoise, Dy.zero_toRat, hxeq,
      Rat.abs]
    grind
  · have hrad_ne : rad.toRat ≠ 0 := by
      have hm_ne : rad.m ≠ 0 := fun hm => hrm (beq_iff_eq.mpr hm)
      have h2pos := two_zpow_pos rad.e
      by_cases hm_pos : 0 < rad.m
      · have hmR : (0 : Rat) < (rad.m : Rat) := by
          simpa using (Rat.intCast_lt_intCast (a := 0) (b := rad.m)).mpr hm_pos
        have := Rat.mul_pos hmR h2pos
        simp only [Dy.toRat]; grind
      · have hm_lt : rad.m < 0 := by omega
        have hmR : (rad.m : Rat) < 0 := by
          simpa using (Rat.intCast_lt_intCast (a := rad.m) (b := 0)).mpr hm_lt
        have hnegR : (0 : Rat) < -(rad.m : Rat) := by grind
        have hprod : (0 : Rat) < (-(rad.m : Rat)) * (2 : Rat) ^ rad.e := Rat.mul_pos hnegR h2pos
        simp only [Dy.toRat]; grind
    have hval : mid.toRat + rad.toRat * ((env name - mid.toRat) * rad.toRat⁻¹) = env name := by
      calc mid.toRat + rad.toRat * ((env name - mid.toRat) * rad.toRat⁻¹)
          = mid.toRat + (env name - mid.toRat) * (rad.toRat * rad.toRat⁻¹) := by grind
        _ = mid.toRat + (env name - mid.toRat) * 1 := by rw [Rat.mul_inv_cancel rad.toRat hrad_ne]
        _ = env name := by grind
    simp only [DyAffine.var, rad, hrm, Bool.false_eq_true, ↓reduceIte, DyAffine.evalNoise,
      Dy.zero_toRat, mkBoxEps, hget]
    have h0 : env name - (mid.toRat + (rad.toRat * ((env name - mid.toRat) * rad.toRat⁻¹) + 0)) = 0 := by
      grind
    rw [h0]; decide

/-- Soundness of correlated `evalAffine?` under the shared box noise assignment `mkBoxEps`. -/
theorem evalAffine?_sound {box : InputBox} {expr : FpExpr} {a : DyAffine}
    {env : String → Rat} {exact : Rat}
    (hbox : InBox box env)
    (heval : evalAffine? box expr = some a)
    (hexact : EvalExact expr env exact) :
    a.HoldsWith (mkBoxEps box env) exact := by
  induction expr generalizing a exact with
  | var name =>
    cases hexact
    simp only [evalAffine?] at heval
    cases hf : findVarWithIdx box name with
    | none => simp [hf] at heval
    | some p =>
      rcases p with ⟨idx, iv⟩
      simp only [hf] at heval
      split at heval
      · simp only [Option.some.injEq] at heval
        subst heval
        exact mkBoxEps_var hbox (findVarWithIdx_sound hf).1
      · cases heval
  | const c =>
    cases hexact
    simp only [evalAffine?, Option.some.injEq] at heval
    subst heval
    exact DyAffine.const_sound_with c (mkBoxEps_valid hbox)
  | neg x ih =>
    cases hexact with
    | neg hx =>
      simp only [evalAffine?, Option.map_eq_some_iff] at heval
      obtain ⟨ax, hax, rfl⟩ := heval
      exact DyAffine.neg_sound_with (ih hax hx)
  | add x y ihx ihy =>
    cases hexact with
    | add hx hy =>
      simp only [evalAffine?, bind, Option.bind_eq_some_iff] at heval
      obtain ⟨ax, hax, ay, hay, hsome⟩ := heval
      simp only [Option.some.injEq] at hsome
      subst hsome
      exact DyAffine.add_sound (ihx hax hx) (ihy hay hy)
  | sub x y ihx ihy =>
    cases hexact with
    | sub hx hy =>
      simp only [evalAffine?, bind, Option.bind_eq_some_iff] at heval
      obtain ⟨ax, hax, ay, hay, hsome⟩ := heval
      simp only [Option.some.injEq] at hsome
      subst hsome
      exact DyAffine.sub_sound (ihx hax hx) (ihy hay hy)
  | mul x y ihx ihy =>
    cases hexact with
    | mul hx hy =>
      simp only [evalAffine?, bind, Option.bind_eq_some_iff] at heval
      obtain ⟨ax, hax, ay, hay, hsome⟩ := heval
      simp only [Option.some.injEq] at hsome
      subst hsome
      exact DyAffine.mul_sound (ihx hax hx) (ihy hay hy)
  | fma x y z ihx ihy ihz =>
    cases hexact with
    | fma hx hy hz =>
      simp only [evalAffine?, bind, Option.bind_eq_some_iff] at heval
      obtain ⟨ax, hax, ay, hay, az, haz, hsome⟩ := heval
      simp only [Option.some.injEq] at hsome
      subst hsome
      exact DyAffine.add_sound (DyAffine.mul_sound (ihx hax hx) (ihy hay hy)) (ihz haz hz)
  | div _ _ => simp [evalAffine?] at heval
  | sqrt _ => simp [evalAffine?] at heval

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

theorem boundAlgDiff_sound {box : InputBox} {ref opt : FpExpr} {eRef eOpt : DyEst}
    {env : String → Rat} {vRef exactRef vOpt exactOpt : Rat}
    (hbox : InBox box env)
    (heRef : eRef.Holds vRef exactRef) (heOpt : eOpt.Holds vOpt exactOpt)
    (hExRef : EvalExact ref env exactRef) (hExOpt : EvalExact opt env exactOpt) :
    0 ≤ (boundAlgDiff box ref opt eRef eOpt).toRat ∧
    (exactOpt - exactRef).abs ≤ (boundAlgDiff box ref opt eRef eOpt).toRat := by
  unfold boundAlgDiff
  split
  · rename_i heq
    have hsame := exactEquivB_sound heq hExRef hExOpt
    subst hsame
    refine ⟨by simp, ?_⟩
    simp only [Dy.zero_toRat, Rat.abs]
    grind
  · cases haOpt : evalAffine? box opt with
    | some aOpt =>
      cases haRef : evalAffine? box ref with
      | some aRef =>
        have h1 := evalAffine?_sound hbox haOpt hExOpt
        have h2 := evalAffine?_sound hbox haRef hExRef
        have hdiff : (aOpt.sub aRef).Holds (exactOpt - exactRef) :=
          ⟨mkBoxEps box env, DyAffine.sub_sound h1 h2⟩
        have ⟨hlo, hhi⟩ := DyAffine.toInterval_sound hdiff
        have hL : (aOpt.sub aRef).toInterval.1.toRat.abs ≤
            ((aOpt.sub aRef).toInterval.1.abs.max (aOpt.sub aRef).toInterval.2.abs).toRat := by
          rw [← Dy.abs_toRat]; exact Dy.max_ge_left _ _
        have hR : (aOpt.sub aRef).toInterval.2.toRat.abs ≤
            ((aOpt.sub aRef).toInterval.1.abs.max (aOpt.sub aRef).toInterval.2.abs).toRat := by
          rw [← Dy.abs_toRat]; exact Dy.max_ge_right _ _
        have habs : (exactOpt - exactRef).abs ≤
            ((aOpt.sub aRef).toInterval.1.abs.max (aOpt.sub aRef).toInterval.2.abs).toRat := by
          have hhi_abs := rat_le_abs (aOpt.sub aRef).toInterval.2.toRat
          have hlo_abs := rat_neg_le_abs (aOpt.sub aRef).toInterval.1.toRat
          unfold Rat.abs; split <;> grind
        exact ⟨Rat.le_trans Rat.abs_nonneg habs, habs⟩
      | none =>
        rcases heRef with ⟨hrLo, hrHi, _, _, _⟩
        rcases heOpt with ⟨hoLo, hoHi, _, _, _⟩
        have hlo : (eOpt.lo.sub eRef.hi).toRat ≤ exactOpt - exactRef := by
          rw [Dy.sub_toRat]; grind
        have hhi : exactOpt - exactRef ≤ (eOpt.hi.sub eRef.lo).toRat := by
          rw [Dy.sub_toRat]; grind
        have hL : (eOpt.lo.sub eRef.hi).toRat.abs ≤
            ((eOpt.lo.sub eRef.hi).abs.max (eOpt.hi.sub eRef.lo).abs).toRat := by
          rw [← Dy.abs_toRat]; exact Dy.max_ge_left _ _
        have hR : (eOpt.hi.sub eRef.lo).toRat.abs ≤
            ((eOpt.lo.sub eRef.hi).abs.max (eOpt.hi.sub eRef.lo).abs).toRat := by
          rw [← Dy.abs_toRat]; exact Dy.max_ge_right _ _
        have habs : (exactOpt - exactRef).abs ≤
            ((eOpt.lo.sub eRef.hi).abs.max (eOpt.hi.sub eRef.lo).abs).toRat := by
          have hhi_abs := rat_le_abs (eOpt.hi.sub eRef.lo).toRat
          have hlo_abs := rat_neg_le_abs (eOpt.lo.sub eRef.hi).toRat
          unfold Rat.abs; split <;> grind
        exact ⟨Rat.le_trans Rat.abs_nonneg habs, habs⟩
    | none =>
      rcases heRef with ⟨hrLo, hrHi, _, _, _⟩
      rcases heOpt with ⟨hoLo, hoHi, _, _, _⟩
      have hlo : (eOpt.lo.sub eRef.hi).toRat ≤ exactOpt - exactRef := by
        rw [Dy.sub_toRat]; grind
      have hhi : exactOpt - exactRef ≤ (eOpt.hi.sub eRef.lo).toRat := by
        rw [Dy.sub_toRat]; grind
      have hL : (eOpt.lo.sub eRef.hi).toRat.abs ≤
          ((eOpt.lo.sub eRef.hi).abs.max (eOpt.hi.sub eRef.lo).abs).toRat := by
        rw [← Dy.abs_toRat]; exact Dy.max_ge_left _ _
      have hR : (eOpt.hi.sub eRef.lo).toRat.abs ≤
          ((eOpt.lo.sub eRef.hi).abs.max (eOpt.hi.sub eRef.lo).abs).toRat := by
        rw [← Dy.abs_toRat]; exact Dy.max_ge_right _ _
      have habs : (exactOpt - exactRef).abs ≤
          ((eOpt.lo.sub eRef.hi).abs.max (eOpt.hi.sub eRef.lo).abs).toRat := by
        have hhi_abs := rat_le_abs (eOpt.hi.sub eRef.lo).toRat
        have hlo_abs := rat_neg_le_abs (eOpt.lo.sub eRef.hi).toRat
        unfold Rat.abs; split <;> grind
      exact ⟨Rat.le_trans Rat.abs_nonneg habs, habs⟩

/-! ## Differential `(opt, ref)` error envelope & exact-rational tolerance checker -/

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

/-- **Soundness of `diffEnvelope`**: combining sound `eRef` and `eOpt` envelopes with a sound
`algDiff` bound yields a sound `DyEst` envelope directly bounding `|vOpt - vRef|` in terms of
`|vRef|`. -/
theorem diffEnvelope_sound {eRef eOpt : DyEst} {algDiff : Dy}
    {vRef exactRef vOpt exactOpt : Rat}
    (hRef : eRef.Holds vRef exactRef) (hOpt : eOpt.Holds vOpt exactOpt)
    (halgNN : 0 ≤ algDiff.toRat) (halg : (exactOpt - exactRef).abs ≤ algDiff.toRat) :
    (diffEnvelope eRef eOpt algDiff).Holds vOpt vRef := by
  have ⟨hiLo, hiHi⟩ := DyEst.impl_bounds hRef
  have hRefTot := DyEst.err_le_totalErr hRef
  have hRefTotNN := DyEst.totalErr_nonneg hRef
  rcases hRef with ⟨_, _, hrAbs, hrRel, hrErr⟩
  rcases hOpt with ⟨_, _, hoAbs, hoRel, hoErr⟩
  have hRelNN : 0 ≤ (eOpt.relErr.add eRef.relErr).toRat := by
    rw [Dy.add_toRat]; grind
  have hAbsNN : 0 ≤ (diffEnvelope eRef eOpt algDiff).absErr.toRat := by
    simp only [diffEnvelope, Dy.add_toRat, Dy.mul_toRat, Dy.one_toRat]
    have t1 := Rat.mul_nonneg (by grind : 0 ≤ 1 + eOpt.relErr.toRat) halgNN
    have t2 := Rat.mul_nonneg (by grind : 0 ≤ eOpt.relErr.toRat + eRef.relErr.toRat) hRefTotNN
    grind
  refine ⟨hiLo, hiHi, hAbsNN, hRelNN, ?_⟩
  have htri1 : (vOpt - vRef).abs ≤ (vOpt - exactOpt).abs + (exactOpt - vRef).abs :=
    rat_abs_sub_le vOpt exactOpt vRef
  have htri2 : (exactOpt - vRef).abs ≤ (exactOpt - exactRef).abs + (exactRef - vRef).abs :=
    rat_abs_sub_le exactOpt exactRef vRef
  have hsym : (exactRef - vRef).abs = (vRef - exactRef).abs := rat_abs_sub_comm exactRef vRef
  have hExOptAbs : exactOpt.abs ≤ exactRef.abs + algDiff.toRat := by
    have h1 := rat_abs_add_le (exactOpt - exactRef) exactRef
    have h2 : (exactOpt - exactRef) + exactRef = exactOpt := by grind
    rw [h2] at h1; grind
  have hExRefAbs : exactRef.abs ≤ vRef.abs + eRef.totalErr.toRat := by
    have h1 := rat_abs_add_le (exactRef - vRef) vRef
    have h2 : (exactRef - vRef) + vRef = exactRef := by grind
    rw [h2] at h1; rw [hsym] at h1; grind
  have hm1 := Rat.mul_le_mul_of_nonneg_left hExOptAbs hoRel
  have hm2 := Rat.mul_le_mul_of_nonneg_left hExRefAbs
    (by grind : 0 ≤ eOpt.relErr.toRat + eRef.relErr.toRat)
  simp only [diffEnvelope, Dy.add_toRat, Dy.mul_toRat, Dy.one_toRat]
  grind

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

/-- **Soundness of `withinRatTolB`**: whenever `e.Holds impl exact` and
`withinRatTolB e atol rtol = true`, `|impl - exact| ≤ atol + rtol * |exact|`. -/
theorem withinRatTolB_sound {e : DyEst} {atol rtol impl exact : Rat}
    (he : e.Holds impl exact) (htol : withinRatTolB e atol rtol = true) :
    (impl - exact).abs ≤ atol + rtol * exact.abs := by
  rcases he with ⟨hlo, hhi, _, hrel, herr⟩
  unfold withinRatTolB at htol
  simp only [decide_eq_true_eq] at htol
  rcases htol with ⟨hA, hR⟩ | ⟨hR, hA⟩ | ⟨hRnn, hA⟩ | ⟨_, hR, hMin⟩
  · have hm := Rat.mul_le_mul_of_nonneg_right hR (Rat.abs_nonneg (x := exact))
    grind
  · have hmax := DyEst.abs_le_maxAbs hlo hhi
    have hdiff : 0 ≤ e.relErr.toRat - rtol := by grind
    have hm := Rat.mul_le_mul_of_nonneg_left hmax hdiff
    grind
  · have hmax := DyEst.abs_le_maxAbs hlo hhi
    have hm1 := Rat.mul_le_mul_of_nonneg_left hmax hrel
    have hm2 := Rat.mul_nonneg hRnn (Rat.abs_nonneg (x := exact))
    grind
  · have hmin := DyEst.minAbs_le_abs hlo hhi
    have hdiff : 0 ≤ rtol - e.relErr.toRat := by grind
    have hm := Rat.mul_le_mul_of_nonneg_left hmin hdiff
    grind

/-! ## Single-box evaluation and `checkDichotomyB` interval subdivision -/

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

theorem checkSingleBox_sound {cert : FpErrorCert} {box : InputBox}
    {env : String → Rat} {vRef exactRef vOpt exactOpt : Rat}
    (hchk : checkSingleBox cert box = true)
    (hbox : InBox box env)
    (hRef : EvalRef cert env vRef exactRef)
    (hOptExact : EvalExact cert.opt env exactOpt)
    (hOptRnd : EvalRounded cert.config cert.opt env vOpt) :
    (vOpt - vRef).abs ≤ cert.atol + cert.rtol * vRef.abs := by
  unfold checkSingleBox evalDiffOnBox? at hchk
  dsimp only at hchk
  cases hERef : (if cert.refIsExact then evalEstExact? box cert.ref
                 else evalEstRounded? cert.config box cert.ref) with
  | none => simp [hERef] at hchk
  | some eRef =>
    cases hEOpt : evalEstRounded? cert.config box cert.opt with
    | none => simp [hERef, hEOpt] at hchk
    | some eOpt =>
      simp only [hERef, hEOpt] at hchk
      have heRefHolds : eRef.Holds vRef exactRef := by
        rcases hRef with ⟨hExRef, hMode⟩
        cases hm : cert.refIsExact with
        | true =>
          simp only [hm, ↓reduceIte] at hERef hMode
          subst hMode
          exact evalEstExact?_sound hbox hERef hExRef
        | false =>
          simp only [hm, Bool.false_eq_true, ↓reduceIte] at hERef hMode
          exact evalEstRounded?_sound hbox hERef hMode hExRef
      have heOptHolds : eOpt.Holds vOpt exactOpt :=
        evalEstRounded?_sound hbox hEOpt hOptRnd hOptExact
      have ⟨halgNN, halg⟩ := boundAlgDiff_sound hbox heRefHolds heOptHolds hRef.1 hOptExact
      have hdiff := diffEnvelope_sound heRefHolds heOptHolds halgNN halg
      exact withinRatTolB_sound hdiff hchk

/-- Update index `idx` of `box` with a new `DyInterval` (preserving variable name and length). -/
def setBoxIdx : InputBox → Nat → DyInterval → InputBox
  | [], _, _ => []
  | (name, _) :: rest, 0, iv => (name, iv) :: rest
  | p :: rest, idx + 1, iv => p :: setBoxIdx rest idx iv

private theorem mem_setBoxIdx {box : InputBox} {idx : Nat} {name : String}
    {oldIv newIv : DyInterval} (hget : box[idx]? = some (name, oldIv)) :
    ∀ q ∈ setBoxIdx box idx newIv, q = (name, newIv) ∨ q ∈ box := by
  induction box generalizing idx with
  | nil => simp at hget
  | cons p rest ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      intro q hq
      simp only [setBoxIdx, List.mem_cons] at hq
      rcases hq with rfl | hrest
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ hrest)
    | succ k =>
      simp only [List.getElem?_cons_succ] at hget
      intro q hq
      simp only [setBoxIdx, List.mem_cons] at hq
      rcases hq with rfl | hrest
      · exact Or.inr List.mem_cons_self
      · rcases ih hget q hrest with heq | hmem
        · exact Or.inl heq
        · exact Or.inr (List.mem_cons_of_mem _ hmem)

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

theorem checkBoxSubdiv_sound {cert : FpErrorCert} {depth : Nat} {box : InputBox}
    {env : String → Rat} {vRef exactRef vOpt exactOpt : Rat}
    (hchk : checkBoxSubdiv cert box depth = true)
    (hbox : InBox box env)
    (hRef : EvalRef cert env vRef exactRef)
    (hOptExact : EvalExact cert.opt env exactOpt)
    (hOptRnd : EvalRounded cert.config cert.opt env vOpt) :
    (vOpt - vRef).abs ≤ cert.atol + cert.rtol * vRef.abs := by
  induction depth generalizing box with
  | zero =>
    exact checkSingleBox_sound hchk hbox hRef hOptExact hOptRnd
  | succ d ih =>
    unfold checkBoxSubdiv at hchk
    split at hchk
    · rename_i hfast
      exact checkSingleBox_sound hfast hbox hRef hOptExact hOptRnd
    · cases hwid : widestVarIdx box with
      | none => simp [hwid] at hchk
      | some idx =>
        simp only [hwid] at hchk
        cases hget : box[idx]? with
        | none => simp [hget] at hchk
        | some p =>
          rcases p with ⟨name, iv⟩
          simp only [hget] at hchk
          have hmem : (name, iv) ∈ box := List.mem_of_getElem? hget
          have ⟨hlo, hhi⟩ := hbox (name, iv) hmem
          obtain ⟨sub, _, hsubLo, hsubHi, hsubOk⟩ := checkDichotomyB_sound hchk hlo hhi
          have hsubBox : InBox (setBoxIdx box idx ⟨sub.1, sub.2⟩) env := by
            intro q hq
            rcases mem_setBoxIdx hget q hq with rfl | hqOrig
            · exact ⟨hsubLo, hsubHi⟩
            · exact hbox q hqOrig
          exact ih hsubOk hsubBox

/-! ## Top-level executable certificate verifier & tightest-bound diagnostic -/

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

/-- **Headline soundness theorem (`checkFpErrorCert_sound`)**:
If `checkFpErrorCert cert = true`, then for EVERY input valuation `env` in `cert.inputs`, EVERY
exact evaluation `(exactRef, exactOpt)` of `cert.ref` / `cert.opt`, and EVERY IEEE-754 / Apple
Silicon rounded evaluation `vOpt` (and `vRef`), the certified bounded-error guarantee holds:
`|vOpt - vRef| ≤ cert.atol + cert.rtol * |vRef|`. -/
theorem checkFpErrorCert_sound {cert : FpErrorCert}
    (hchk : checkFpErrorCert cert = true) :
    ∀ (env : String → Rat) (vRef exactRef vOpt exactOpt : Rat),
      InBox cert.inputs env →
      EvalRef cert env vRef exactRef →
      EvalExact cert.opt env exactOpt →
      EvalRounded cert.config cert.opt env vOpt →
      (vOpt - vRef).abs ≤ cert.atol + cert.rtol * vRef.abs := by
  unfold checkFpErrorCert at hchk
  simp only [Bool.and_eq_true] at hchk
  intro env vRef exactRef vOpt exactOpt hbox hRef hOptEx hOptRnd
  exact checkBoxSubdiv_sound hchk.2 hbox hRef hOptEx hOptRnd

/-- Tier-separation guarantee: a certificate's `BoundedEquivTier` is strictly distinct from
bit-exact IEEE-754 equivalence (`bitExact`) and unrounded ideal-real equivalence (`idealReal`). -/
theorem fpErrorCert_tier_separation (cert : FpErrorCert) :
    cert.equivTier ≠ BoundedEquivTier.bitExact ∧
    cert.equivTier ≠ BoundedEquivTier.idealReal :=
  ⟨boundedError_ne_bitExact cert.atol cert.rtol, boundedError_ne_idealReal cert.atol cert.rtol⟩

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

/-! ## JSON serialization & parsing (`FpErrorCert.toJson`, `FpErrorCert.ofJson?`) -/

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
