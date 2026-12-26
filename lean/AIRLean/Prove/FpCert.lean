import AIRLean.Prove.Roundoff
import AIRLean.Prove.RoundoffExt
import AIRLean.Prove.FpCertDefs
import AIRLean.Prove.ProofUtil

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
open AIRLean.Prove.ProofUtil
open Lean (Json JsonNumber)

/-! ## Local rational helper lemma -/

private theorem rat_sq_eq_unique {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (heq : a * a = b * b) : a = b := by
  by_cases hab : a = b
  · exact hab
  · have hsum : a + b = 0 := by
      have h := congrArg (fun t => (a - b)⁻¹ * t) (show (a - b) * (a + b) = 0 by grind)
      rwa [← Rat.mul_assoc, Rat.inv_mul_cancel (a - b) (by grind), Rat.one_mul, Rat.mul_zero] at h
    grind


/-! ## Certificate data structures (`DyInterval`, `FpExpr`, `FpConfig`, `FpErrorCert`) -/


/-! ## Exact real/rational and IEEE/Apple Silicon rounded semantics -/


/-- Valuation `env` lies inside the declared input hyper-box `box`. -/
def InBox (box : InputBox) (env : String → Rat) : Prop :=
  ∀ p ∈ box, p.2.lo.toRat ≤ env p.1 ∧ env p.1 ≤ p.2.hi.toRat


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


/-! ## Certified `DyEst` abstract evaluators (`evalEstRounded?`, `evalEstExact?`) -/


private theorem varLookup_ok {α : Type} {box : InputBox} {name : String} {f : Nat → DyInterval → α} {r : α}
    (h : (match findVarWithIdx box name with
      | some (idx, iv) => if iv.lo.leB iv.hi then some (f idx iv) else none
      | none => none) = some r) :
    ∃ idx iv, box[idx]? = some (name, iv) ∧ (name, iv) ∈ box ∧ r = f idx iv := by
  cases hf : findVarWithIdx box name with
  | none => simp [hf] at h
  | some p =>
    rcases p with ⟨idx, iv⟩; simp only [hf] at h
    split at h
    · simp only [Option.some.injEq] at h; exact ⟨idx, iv, (findVarWithIdx_sound hf).1, (findVarWithIdx_sound hf).2, h.symm⟩
    · cases h

private theorem roundAddFmtChecked?_sound {e e' : DyEst} {fk : FKind} {ftz : Bool}
    {impl impl' exact : Rat} (he : e.Holds impl exact)
    (hchk : e.roundAddFmtChecked? fk ftz = some e') (hrnd : AppleAddRoundStep fk ftz impl impl') :
    e'.Holds impl' exact := by
  unfold DyEst.roundAddFmtChecked? at hchk; split at hchk
  · simp only [Option.some.injEq] at hchk; subst hchk; exact DyEst.roundAddFmt_sound he hrnd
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
    obtain ⟨_, iv, _, hmem, rfl⟩ := varLookup_ok (f := fun _ iv => DyEst.var iv.lo iv.hi) heval
    have ⟨hlo, hhi⟩ := hbox (name, iv) hmem; exact DyEst.var_sound hlo hhi
  | const c =>
    cases hrnd; cases hexact
    simp only [evalEstRounded?, Option.some.injEq] at heval; subst heval; exact DyEst.const_sound c
  | neg a iha =>
    cases hrnd with | neg hra => cases hexact with | neg hea =>
      simp only [evalEstRounded?, Option.map_eq_some_iff] at heval
      obtain ⟨ea, hea_eq, rfl⟩ := heval; exact DyEst.neg_sound (iha hea_eq hra hea)
  | add a b iha ihb =>
    cases hrnd with | add hra hrb hfa hfb hstep => cases hexact with | add hea heb =>
      simp only [evalEstRounded?, bind, Option.bind_eq_some_iff] at heval
      obtain ⟨ea, hea_eq, eb, heb_eq, hchk⟩ := heval
      exact roundAddFmtChecked?_sound
        (DyEst.add_sound (DyEst.flushInput_sound (iha hea_eq hra hea) hfa)
          (DyEst.flushInput_sound (ihb heb_eq hrb heb) hfb)) hchk hstep
  | sub a b iha ihb =>
    cases hrnd with | sub hra hrb hfa hfb hstep => cases hexact with | sub hea heb =>
      simp only [evalEstRounded?, bind, Option.bind_eq_some_iff] at heval
      obtain ⟨ea, hea_eq, eb, heb_eq, hchk⟩ := heval
      have ha' := DyEst.flushInput_sound (iha hea_eq hra hea) hfa
      have hb' := DyEst.flushInput_sound (ihb heb_eq hrb heb) hfb
      cases hst : cfg.useSterbenz with
      | true =>
        simp only [hst, ↓reduceIte] at hchk hstep; split at hchk
        · simp only [Option.some.injEq] at hchk; subst hchk
          refine DyEst.subRoundFmt_sound ha' hb' ?_
          split
          · rename_i hsb; exact hstep.1 (DyEst.sterbenzExactB_sound ha' hb' hsb)
          · exact hstep.2
        · cases hchk
      | false =>
        simp only [hst, Bool.false_eq_true, ↓reduceIte] at hchk hstep
        exact roundAddFmtChecked?_sound (DyEst.sub_sound ha' hb') hchk hstep
  | mul a b iha ihb =>
    cases hrnd with | mul hra hrb hfa hfb hstep => cases hexact with | mul hea heb =>
      simp only [evalEstRounded?, bind, Option.bind_eq_some_iff] at heval
      obtain ⟨ea, hea_eq, eb, heb_eq, hchk⟩ := heval
      exact (DyEst.roundFmtChecked?_sound
        (DyEst.mul_sound (DyEst.flushInput_sound (iha hea_eq hra hea) hfa)
          (DyEst.flushInput_sound (ihb heb_eq hrb heb) hfb)) hchk).2 _ hstep
  | fma a b c iha ihb ihc =>
    cases hrnd with | fma hra hrb hrc hfa hfb hfc hstep => cases hexact with | fma hea heb hec =>
      simp only [evalEstRounded?, bind, Option.bind_eq_some_iff] at heval
      obtain ⟨ea, hea_eq, eb, heb_eq, ec, hec_eq, hchk⟩ := heval
      have hraw := DyEst.fma_sound (DyEst.flushInput_sound (iha hea_eq hra hea) hfa)
        (DyEst.flushInput_sound (ihb heb_eq hrb heb) hfb) (DyEst.flushInput_sound (ihc hec_eq hrc hec) hfc)
      cases hbf : cfg.appleBfloatFma with
      | true => simp only [hbf, ↓reduceIte] at hchk hstep; exact (DyEst.fmaRoundFmtChecked?_sound hraw hchk hstep).1
      | false => simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hchk hstep; exact (DyEst.roundFmtChecked?_sound hraw hchk).2 _ hstep
  | div a b iha ihb =>
    cases hrnd with | div hra hrb hfa hfb _ hstep => cases hexact with | div hea heb _ =>
      simp only [evalEstRounded?, bind, Option.bind_eq_some_iff] at heval
      obtain ⟨ea, hea_eq, eb, heb_eq, raw, hdiv, hchk⟩ := heval
      have ⟨_, _, hraw⟩ := DyEst.div?_sound (DyEst.flushInput_sound (iha hea_eq hra hea) hfa)
        (DyEst.flushInput_sound (ihb heb_eq hrb heb) hfb) hdiv
      exact (DyEst.roundFmtChecked?_sound hraw hchk).2 _ hstep
  | sqrt a iha =>
    cases hrnd with | sqrt hra hfa hrNN hrSq hstep => cases hexact with | sqrt hea heNN heSq =>
      simp only [evalEstRounded?, bind, Option.bind_eq_some_iff] at heval
      obtain ⟨ea, hea_eq, raw, hsq, hchk⟩ := heval
      have hraw := DyEst.sqrt?_sound (DyEst.flushInput_sound (iha hea_eq hra hea) hfa) hsq hrNN hrSq heNN heSq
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
    obtain ⟨_, iv, _, hmem, rfl⟩ := varLookup_ok (f := fun _ iv => DyEst.var iv.lo iv.hi) heval
    have ⟨hlo, hhi⟩ := hbox (name, iv) hmem; exact DyEst.var_sound hlo hhi
  | const c =>
    cases hexact; simp only [evalEstExact?, Option.some.injEq] at heval; subst heval; exact DyEst.const_sound c
  | neg a iha =>
    cases hexact with | neg hea =>
      simp only [evalEstExact?, Option.map_eq_some_iff] at heval
      obtain ⟨ea, hea_eq, rfl⟩ := heval; exact DyEst.neg_sound (iha hea_eq hea)
  | add a b iha ihb =>
    cases hexact with | add hea heb =>
      simp only [evalEstExact?, bind, Option.bind_eq_some_iff, Option.some.injEq] at heval
      obtain ⟨ea, hea_eq, eb, heb_eq, rfl⟩ := heval; exact DyEst.add_sound (iha hea_eq hea) (ihb heb_eq heb)
  | sub a b iha ihb =>
    cases hexact with | sub hea heb =>
      simp only [evalEstExact?, bind, Option.bind_eq_some_iff, Option.some.injEq] at heval
      obtain ⟨ea, hea_eq, eb, heb_eq, rfl⟩ := heval; exact DyEst.sub_sound (iha hea_eq hea) (ihb heb_eq heb)
  | mul a b iha ihb =>
    cases hexact with | mul hea heb =>
      simp only [evalEstExact?, bind, Option.bind_eq_some_iff, Option.some.injEq] at heval
      obtain ⟨ea, hea_eq, eb, heb_eq, rfl⟩ := heval; exact DyEst.mul_sound (iha hea_eq hea) (ihb heb_eq heb)
  | fma a b c iha ihb ihc =>
    cases hexact with | fma hea heb hec =>
      simp only [evalEstExact?, bind, Option.bind_eq_some_iff, Option.some.injEq] at heval
      obtain ⟨ea, hea_eq, eb, heb_eq, ec, hec_eq, rfl⟩ := heval
      exact DyEst.fma_sound (iha hea_eq hea) (ihb heb_eq heb) (ihc hec_eq hec)
  | div a b iha ihb =>
    cases hexact with | div hea heb _ =>
      simp only [evalEstExact?, bind, Option.bind_eq_some_iff] at heval
      obtain ⟨ea, hea_eq, eb, heb_eq, hdiv⟩ := heval
      exact (DyEst.div?_sound (iha hea_eq hea) (ihb heb_eq heb) hdiv).2.2
  | sqrt a iha =>
    cases hexact with | sqrt hea hrNN hrSq =>
      simp only [evalEstExact?, bind, Option.bind_eq_some_iff] at heval
      obtain ⟨ea, hea_eq, hsq⟩ := heval
      exact DyEst.sqrt?_sound (iha hea_eq hea) hsq hrNN hrSq hrNN hrSq


/-! ## Algebraic equivalence fast path (`exactEquivB`) & correlated `DyAffine` difference -/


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


private theorem algEquivAux_sound :
    ∀ (fuel : Nat) (e1 e2 : FpExpr) {env : String → Rat} {v1 v2 : Rat},
      algEquivAux fuel e1 e2 = true →
      EvalExact e1 env v1 → EvalExact e2 env v2 → v1 = v2
  | 0, e1, e2, _, _, _, h, h1, h2 => by
    simp only [algEquivAux, decide_eq_true_eq] at h; subst h; exact EvalExact.det h1 h2
  | fuel + 1, e1, e2, env, v1, v2, h, h1, h2 => by
    have hDist : ∀ {a b c a1 b1 a2 c1 : FpExpr} {va vb vc va1 vb1 va2 vc1 : Rat},
        ((algEquivAux fuel a a1 && algEquivAux fuel a a2) &&
          ((algEquivAux fuel b b1 && algEquivAux fuel c c1) ||
           (algEquivAux fuel b c1 && algEquivAux fuel c b1))) = true →
        EvalExact a env va → EvalExact b env vb → EvalExact c env vc →
        EvalExact a1 env va1 → EvalExact b1 env vb1 → EvalExact a2 env va2 → EvalExact c1 env vc1 →
        va * (vb + vc) = va1 * vb1 + va2 * vc1 := fun hd ha hb hc ha1 hb1 ha2 hc1 => by
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hd
      have eA1 := algEquivAux_sound fuel _ _ hd.1.1 ha ha1
      have eA2 := algEquivAux_sound fuel _ _ hd.1.2 ha ha2
      rcases hd.2 with ⟨hbb, hcc⟩ | ⟨hbc, hcb⟩
      · have := algEquivAux_sound fuel _ _ hbb hb hb1; have := algEquivAux_sound fuel _ _ hcc hc hc1; grind
      · have := algEquivAux_sound fuel _ _ hbc hb hc1; have := algEquivAux_sound fuel _ _ hcb hc hb1; grind
    unfold algEquivAux at h
    split at h
    · subst_vars; exact EvalExact.det h1 h2
    · dsimp only at h; simp only [Bool.or_eq_true] at h
      rcases h with ((((((((hNeg | hA1) | hA2) | hAC) | hM1) | hM2) | hMC) | hD1) | hD2) | hDS
      · split at hNeg
        · cases h1 with | neg h1' => cases h1' with | neg ha =>
            have := algEquivAux_sound fuel _ _ hNeg ha h2; grind
        · cases h2 with | neg h2' => cases h2' with | neg hb =>
            have := algEquivAux_sound fuel _ _ hNeg h1 hb; grind
        · cases h1 with | neg ha => cases h2 with | neg hb =>
            have := algEquivAux_sound fuel _ _ hNeg ha hb; grind
        · cases hNeg
      · split at hA1
        · cases h1 with | add h1ab h1c => cases h1ab with | add h1a h1b =>
          cases h2 with | add h2a h2bc => cases h2bc with | add h2b h2c =>
          simp only [Bool.and_eq_true] at hA1
          have := algEquivAux_sound fuel _ _ hA1.1.1 h1a h2a
          have := algEquivAux_sound fuel _ _ hA1.1.2 h1b h2b
          have := algEquivAux_sound fuel _ _ hA1.2 h1c h2c; grind
        · cases hA1
      · split at hA2
        · cases h1 with | add h1a h1bc => cases h1bc with | add h1b h1c =>
          cases h2 with | add h2ab h2c => cases h2ab with | add h2a h2b =>
          simp only [Bool.and_eq_true] at hA2
          have := algEquivAux_sound fuel _ _ hA2.1.1 h1a h2a
          have := algEquivAux_sound fuel _ _ hA2.1.2 h1b h2b
          have := algEquivAux_sound fuel _ _ hA2.2 h1c h2c; grind
        · cases hA2
      · split at hAC
        · cases h1 with | add h1a h1b => cases h2 with | add h2c h2d =>
          simp only [Bool.or_eq_true, Bool.and_eq_true] at hAC
          rcases hAC with ⟨hl, hr⟩ | ⟨hl, hr⟩
          · have := algEquivAux_sound fuel _ _ hl h1a h2c; have := algEquivAux_sound fuel _ _ hr h1b h2d; grind
          · have := algEquivAux_sound fuel _ _ hl h1a h2d; have := algEquivAux_sound fuel _ _ hr h1b h2c; grind
        · cases hAC
      · split at hM1
        · cases h1 with | mul h1ab h1c => cases h1ab with | mul h1a h1b =>
          cases h2 with | mul h2a h2bc => cases h2bc with | mul h2b h2c =>
          simp only [Bool.and_eq_true] at hM1
          have := algEquivAux_sound fuel _ _ hM1.1.1 h1a h2a
          have := algEquivAux_sound fuel _ _ hM1.1.2 h1b h2b
          have := algEquivAux_sound fuel _ _ hM1.2 h1c h2c; grind
        · cases hM1
      · split at hM2
        · cases h1 with | mul h1a h1bc => cases h1bc with | mul h1b h1c =>
          cases h2 with | mul h2ab h2c => cases h2ab with | mul h2a h2b =>
          simp only [Bool.and_eq_true] at hM2
          have := algEquivAux_sound fuel _ _ hM2.1.1 h1a h2a
          have := algEquivAux_sound fuel _ _ hM2.1.2 h1b h2b
          have := algEquivAux_sound fuel _ _ hM2.2 h1c h2c; grind
        · cases hM2
      · split at hMC
        · cases h1 with | mul h1a h1b => cases h2 with | mul h2c h2d =>
          simp only [Bool.or_eq_true, Bool.and_eq_true] at hMC
          rcases hMC with ⟨hl, hr⟩ | ⟨hl, hr⟩
          · have := algEquivAux_sound fuel _ _ hl h1a h2c; have := algEquivAux_sound fuel _ _ hr h1b h2d; grind
          · have := algEquivAux_sound fuel _ _ hl h1a h2d; have := algEquivAux_sound fuel _ _ hr h1b h2c; grind
        · cases hMC
      · split at hD1
        · cases h1 with | mul h1a h1bc => cases h1bc with | add h1b h1c =>
          cases h2 with | add h2l h2r => cases h2l with | mul h2a1 h2b1 => cases h2r with | mul h2a2 h2c1 =>
          exact hDist hD1 h1a h1b h1c h2a1 h2b1 h2a2 h2c1
        · cases hD1
      · split at hD2
        · cases h1 with | add h1l h1r => cases h1l with | mul h1a1 h1b1 => cases h1r with | mul h1a2 h1c1 =>
          cases h2 with | mul h2a h2bc => cases h2bc with | add h2b h2c =>
          exact (hDist hD2 h2a h2b h2c h1a1 h1b1 h1a2 h1c1).symm
        · cases hD2
      · split at hDS
        · cases h1 with | div h1a h1b _ => cases h2 with | div h2c h2d _ =>
          simp only [Bool.and_eq_true] at hDS
          rw [algEquivAux_sound fuel _ _ hDS.1 h1a h2c, algEquivAux_sound fuel _ _ hDS.2 h1b h2d]
        · cases h1 with | sqrt h1a hr1 hsq1 => cases h2 with | sqrt h2b hr2 hsq2 =>
          exact rat_sq_eq_unique hr1 hr2 (hsq1.trans ((algEquivAux_sound fuel _ _ hDS h1a h2b).trans hsq2.symm))
        · cases hDS


/-- **Soundness of `exactEquivB`**: when `exactEquivB e1 e2 = true`, `e1` and `e2` have identical
exact mathematical values on every valuation. -/
theorem exactEquivB_sound {e1 e2 : FpExpr} {fuel : Nat} {env : String → Rat} {v1 v2 : Rat}
    (h : exactEquivB e1 e2 fuel = true)
    (h1 : EvalExact e1 env v1) (h2 : EvalExact e2 env v2) : v1 = v2 :=
  algEquivAux_sound fuel (desugar e1) (desugar e2) h (evalExact_desugar h1) (evalExact_desugar h2)


/-- Shared noise assignment `ε : Nat → Rat` for all variables in `box` simultaneously. -/
private def mkBoxEps (box : InputBox) (env : String → Rat) : Nat → Rat :=
  fun idx =>
    match box[idx]? with
    | some (name, iv) =>
      let mid := (iv.lo.add iv.hi).half
      let rad := (iv.hi.sub iv.lo).half
      if rad.m == 0 then 0 else (env name - mid.toRat) * rad.toRat⁻¹
    | none => 0


private theorem mkBoxEps_spec {box : InputBox} {env : String → Rat} {name : String} {idx : Nat}
    {iv : DyInterval} (hbox : InBox box env) (hget : box[idx]? = some (name, iv)) :
    (mkBoxEps box env idx).abs ≤ 1 ∧
    (iv.lo.add iv.hi).half.toRat + (iv.hi.sub iv.lo).half.toRat * mkBoxEps box env idx = env name := by
  have ⟨hlo, hhi⟩ := hbox (name, iv) (List.mem_of_getElem? hget)
  let mid := (iv.lo.add iv.hi).half; let rad := (iv.hi.sub iv.lo).half
  have hmid : mid.toRat * 2 = iv.lo.toRat + iv.hi.toRat := by rw [Dy.half_toRat_mul_two, Dy.add_toRat]
  have hrad : rad.toRat * 2 = iv.hi.toRat - iv.lo.toRat := by rw [Dy.half_toRat_mul_two, Dy.sub_toRat]
  unfold mkBoxEps; simp only [hget]
  split
  · rename_i hrm; have hrad0 := Dy.zero_m_toRat (beq_iff_eq.mp hrm)
    exact ⟨by change (0 : Rat).abs ≤ 1; decide, by grind⟩
  · rename_i hrm
    have hrad_pos := Dy.pos_of_nonneg_of_m_ne (by grind) (fun hm => hrm (beq_iff_eq.mpr hm))
    have hinv_pos : 0 < rad.toRat⁻¹ := Rat.inv_pos.mpr hrad_pos
    have hdiff : (env name - mid.toRat).abs ≤ rad.toRat := by rw [rat_abs_le_iff]; grind
    have h2 := Rat.mul_le_mul_of_nonneg_right hdiff (Rat.le_of_lt hinv_pos)
    rw [Rat.mul_inv_cancel rad.toRat (by grind)] at h2
    refine ⟨by rw [rat_abs_mul, rat_abs_of_nonneg (Rat.le_of_lt hinv_pos)]; exact h2, ?_⟩
    rw [show rad.toRat * ((env name - mid.toRat) * rad.toRat⁻¹) =
      (env name - mid.toRat) * (rad.toRat * rad.toRat⁻¹) by grind, Rat.mul_inv_cancel rad.toRat (by grind)]
    grind

private theorem mkBoxEps_valid {box : InputBox} {env : String → Rat} (hbox : InBox box env) :
    DyAffine.ValidEps (mkBoxEps box env) := fun idx => by
  cases hget : box[idx]? with
  | none => unfold mkBoxEps; simp only [hget]; change (0 : Rat).abs ≤ 1; decide
  | some p => exact (mkBoxEps_spec hbox hget).1

private theorem mkBoxEps_var {box : InputBox} {env : String → Rat} {name : String} {idx : Nat}
    {iv : DyInterval} (hbox : InBox box env) (hget : box[idx]? = some (name, iv)) :
    (DyAffine.var idx iv.lo iv.hi).HoldsWith (mkBoxEps box env) (env name) := by
  have ⟨_, hval⟩ := mkBoxEps_spec hbox hget
  refine ⟨mkBoxEps_valid hbox, by simp [DyAffine.var], ?_⟩
  unfold DyAffine.var; dsimp only; split
  · rename_i hrm; have hrad0 := Dy.zero_m_toRat (beq_iff_eq.mp hrm)
    simp only [DyAffine.evalNoise, Dy.zero_toRat]
    rw [show env name - ((iv.lo.add iv.hi).half.toRat + 0) = 0 by grind]; decide
  · simp only [DyAffine.evalNoise, Dy.zero_toRat]
    rw [show env name - ((iv.lo.add iv.hi).half.toRat + ((iv.hi.sub iv.lo).half.toRat * mkBoxEps box env idx + 0)) = 0 by grind]
    decide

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
    obtain ⟨idx, iv, hget, _, rfl⟩ := varLookup_ok (f := fun idx iv => DyAffine.var idx iv.lo iv.hi) heval
    exact mkBoxEps_var hbox hget
  | const c =>
    cases hexact; simp only [evalAffine?, Option.some.injEq] at heval; subst heval
    exact DyAffine.const_sound_with c (mkBoxEps_valid hbox)
  | neg x ih =>
    cases hexact with | neg hx =>
      simp only [evalAffine?, Option.map_eq_some_iff] at heval
      obtain ⟨ax, hax, rfl⟩ := heval; exact DyAffine.neg_sound_with (ih hax hx)
  | add x y ihx ihy =>
    cases hexact with | add hx hy =>
      simp only [evalAffine?, bind, Option.bind_eq_some_iff, Option.some.injEq] at heval
      obtain ⟨ax, hax, ay, hay, rfl⟩ := heval; exact DyAffine.add_sound (ihx hax hx) (ihy hay hy)
  | sub x y ihx ihy =>
    cases hexact with | sub hx hy =>
      simp only [evalAffine?, bind, Option.bind_eq_some_iff, Option.some.injEq] at heval
      obtain ⟨ax, hax, ay, hay, rfl⟩ := heval; exact DyAffine.sub_sound (ihx hax hx) (ihy hay hy)
  | mul x y ihx ihy =>
    cases hexact with | mul hx hy =>
      simp only [evalAffine?, bind, Option.bind_eq_some_iff, Option.some.injEq] at heval
      obtain ⟨ax, hax, ay, hay, rfl⟩ := heval; exact DyAffine.mul_sound (ihx hax hx) (ihy hay hy)
  | fma x y z ihx ihy ihz =>
    cases hexact with | fma hx hy hz =>
      simp only [evalAffine?, bind, Option.bind_eq_some_iff, Option.some.injEq] at heval
      obtain ⟨ax, hax, ay, hay, az, haz, rfl⟩ := heval
      exact DyAffine.add_sound (DyAffine.mul_sound (ihx hax hx) (ihy hay hy)) (ihz haz hz)
  | div _ _ | sqrt _ => simp [evalAffine?] at heval

private theorem abs_le_max_endpoints {lo hi : Dy} {x : Rat} (hlo : lo.toRat ≤ x) (hhi : x ≤ hi.toRat) :
    0 ≤ (lo.abs.max hi.abs).toRat ∧ x.abs ≤ (lo.abs.max hi.abs).toRat := by
  have habs := DyEst.abs_le_maxAbs (e := { lo := lo, hi := hi, absErr := Dy.zero, relErr := Dy.zero }) hlo hhi
  exact ⟨Rat.le_trans Rat.abs_nonneg habs, habs⟩

theorem boundAlgDiff_sound {box : InputBox} {ref opt : FpExpr} {eRef eOpt : DyEst}
    {env : String → Rat} {vRef exactRef vOpt exactOpt : Rat}
    (hbox : InBox box env)
    (heRef : eRef.Holds vRef exactRef) (heOpt : eOpt.Holds vOpt exactOpt)
    (hExRef : EvalExact ref env exactRef) (hExOpt : EvalExact opt env exactOpt) :
    0 ≤ (boundAlgDiff box ref opt eRef eOpt).toRat ∧
    (exactOpt - exactRef).abs ≤ (boundAlgDiff box ref opt eRef eOpt).toRat := by
  unfold boundAlgDiff
  split
  · rename_i heq; rw [exactEquivB_sound heq hExRef hExOpt]
    exact ⟨by simp, by simp only [Dy.zero_toRat, Rat.abs]; grind⟩
  · have hfallback : 0 ≤ ((eOpt.lo.sub eRef.hi).abs.max (eOpt.hi.sub eRef.lo).abs).toRat ∧
        (exactOpt - exactRef).abs ≤ ((eOpt.lo.sub eRef.hi).abs.max (eOpt.hi.sub eRef.lo).abs).toRat := by
      rcases heRef with ⟨hrLo, hrHi, _, _, _⟩; rcases heOpt with ⟨hoLo, hoHi, _, _, _⟩
      exact abs_le_max_endpoints (by rw [Dy.sub_toRat]; grind) (by rw [Dy.sub_toRat]; grind)
    match haOpt : evalAffine? box opt, haRef : evalAffine? box ref with
    | some aOpt, some aRef =>
      have ⟨hlo, hhi⟩ := DyAffine.toInterval_sound (a := aOpt.sub aRef)
        ⟨mkBoxEps box env, DyAffine.sub_sound (evalAffine?_sound hbox haOpt hExOpt) (evalAffine?_sound hbox haRef hExRef)⟩
      exact abs_le_max_endpoints hlo hhi
    | some _, none | none, _ => exact hfallback


/-! ## Differential `(opt, ref)` error envelope & exact-rational tolerance checker -/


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


/-! ## JSON serialization & parsing (`FpErrorCert.toJson`, `FpErrorCert.ofJson?`) -/


end AIRLean.Prove.FpCert
