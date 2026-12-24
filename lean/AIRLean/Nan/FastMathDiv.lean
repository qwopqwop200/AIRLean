import AIRLean.IR.Syntax
import AIRLean.Nan.Birth
import AIRLean.Fuzz.Check

/-!
# Differential Fast-Math vs Safe/IEEE Transcendental & Domain Divergence Decider (`Nan/FastMathDiv.lean`)

Pure Lean decider classifying exact class/domain divergences between a `MTLMathModeSafe` +
`precise` GPU/interpreter replay and a fast-math (`MTLMathModeFast` / `air.fast_*`) replay:
* `finiteVsNan`: one replay is finite/zero while the other is `NaN`
* `finiteVsInf`: one replay is finite/zero while the other is `±Inf`
* `nanVsInf`: one replay is `NaN` while the other is `±Inf`
* `signFlip`: both replays are nonzero finite (or both `±Inf`) with opposite signs
* `ulpGapExceeded`: both replays are finite with exact ULP distance strictly exceeding `maxUlp`

A divergence is promoted to `FastMathTier.definite` **only** when every determinism and
clean-input guard holds:
* all inputs are finite (`inputsFinite = true`),
* inputs and memory reads are taint-free (`taintFree = true`),
* both safe and fast-math replays are deterministic across at least 2 repetitions
  (`safeDeterministic = true`, `fastDeterministic = true`, `safeReps ≥ 2`, `fastReps ≥ 2`).

## Headline theorems
* `identical_outputs_never_flagged` — identical safe and fast lanes ALWAYS return `(.clean, .none)`
* `fastMathDiv_definite_sound` — `decideFastMathDiv obs = (.definite, kind)` proves every guard,
  non-identity of lanes, and the exact mathematical divergence condition for `kind`
* `tainted_or_nondet_never_definite` — missing any determinism, finite-input, or taint-free guard
  prevents `FastMathTier.definite`
-/

namespace AIRLean.Nan.FastMathDiv

open AIRLean.IR (FKind)
open AIRLean.Nan (Cls)
open AIRLean.Fuzz (pow2 flog2)

/-- Significand precision `p` (including hidden bit) of format `fk`. -/
def precBits : FKind → Nat
  | .half => 11
  | .bfloat => 8
  | .float => 24
  | .double => 53

/-- Minimum normal exponent `emin` of format `fk`. -/
def eminExp : FKind → Int
  | .half => -14
  | .bfloat => -126
  | .float => -126
  | .double => -1022

/-- Exact ULP spacing `2^(max(⌊log₂|x|⌋, emin) - p + 1)` of format `fk` at `x`. -/
def ulpSpacing (fk : FKind) (x : Rat) : Rat :=
  let e : Int := if pow2 (eminExp fk) ≤ x.abs then flog2 x.abs else eminExp fk
  pow2 (e - (precBits fk : Int) + 1)

/-- Observed single-lane replay outcome from either `MTLMathModeSafe` or fast-math mode. -/
structure ReplayLane where
  cls : Cls := .zero
  neg : Bool := false
  val : Option Rat := none
  deriving DecidableEq, Repr

instance : Inhabited ReplayLane := ⟨{}⟩

/-- Whether a `Cls` is finite (`.fin` or `.zero`). -/
def clsIsFinite : Cls → Bool
  | .fin | .zero => true
  | .nan | .inf => false

/-- Typed classification of a differential fast-math vs safe/IEEE divergence. -/
inductive DivKind where
  | none
  | finiteVsNan
  | finiteVsInf
  | nanVsInf
  | signFlip
  | ulpGapExceeded
  deriving DecidableEq, Repr, Inhabited

/-- Decision tier emitted by `decideFastMathDiv`. -/
inductive FastMathTier where
  | clean
  | suspect
  | definite
  deriving DecidableEq, Repr, Inhabited

/-- Complete differential replay observation comparing safe/IEEE vs fast-math execution. -/
structure FastMathObs where
  format : FKind
  inputsFinite : Bool
  taintFree : Bool
  safeDeterministic : Bool
  fastDeterministic : Bool
  safeReps : Nat
  fastReps : Nat
  safeLane : ReplayLane
  fastLane : ReplayLane
  maxUlp : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Classify the exact divergence kind between `obs.safeLane` and `obs.fastLane`.
Identical lanes always return `DivKind.none`. -/
def classifyFastMathDiv (obs : FastMathObs) : DivKind :=
  let s := obs.safeLane
  let f := obs.fastLane
  if s == f then
    .none
  else if (s.cls == .nan && clsIsFinite f.cls) || (f.cls == .nan && clsIsFinite s.cls) then
    .finiteVsNan
  else if (s.cls == .inf && clsIsFinite f.cls) || (f.cls == .inf && clsIsFinite s.cls) then
    .finiteVsInf
  else if (s.cls == .nan && f.cls == .inf) || (f.cls == .nan && s.cls == .inf) then
    .nanVsInf
  else if (s.cls == .inf && f.cls == .inf && s.neg != f.neg) ||
          (s.cls == .fin && f.cls == .fin && s.neg != f.neg) then
    .signFlip
  else if clsIsFinite s.cls && clsIsFinite f.cls then
    match s.val, f.val with
    | some sv, some fv =>
      let tol := (obs.maxUlp : Rat) * ulpSpacing obs.format sv
      if decide (tol < (fv - sv).abs) then .ulpGapExceeded else .none
    | _, _ => .none
  else
    .none

/-- Strict determinism, finite-input, and taint-free guard required for `FastMathTier.definite`. -/
def guardsHold (obs : FastMathObs) : Bool :=
  obs.inputsFinite &&
  obs.taintFree &&
  obs.safeDeterministic &&
  obs.fastDeterministic &&
  decide (2 ≤ obs.safeReps) &&
  decide (2 ≤ obs.fastReps)

/-- Pure Lean decider for fast-math vs safe/IEEE divergence:
* `(.clean, .none)` when no divergence is observed,
* `(.definite, kind)` only when a typed divergence occurs AND all determinism/taint-free guards hold,
* `(.suspect, kind)` when a divergence occurs without all guards satisfied. -/
def decideFastMathDiv (obs : FastMathObs) : FastMathTier × DivKind :=
  let kind := classifyFastMathDiv obs
  if kind == .none then
    (.clean, .none)
  else if guardsHold obs then
    (.definite, kind)
  else
    (.suspect, kind)

/-! ## Soundness theorems -/

/-- **Zero-FP on identical outputs**: if `obs.safeLane = obs.fastLane`, `classifyFastMathDiv` returns
`.none` and `decideFastMathDiv` ALWAYS returns `(.clean, .none)`. -/
theorem identical_outputs_never_flagged {obs : FastMathObs}
    (heq : obs.safeLane = obs.fastLane) :
    classifyFastMathDiv obs = .none ∧ decideFastMathDiv obs = (.clean, .none) := by
  have hcls : classifyFastMathDiv obs = .none := by
    unfold classifyFastMathDiv
    simp [heq]
  exact ⟨hcls, by simp [decideFastMathDiv, hcls]⟩

/-- Semantic meaning of each non-`none` `DivKind` witness. -/
def DivKindSemantics (obs : FastMathObs) : DivKind → Prop
  | .none => True
  | .finiteVsNan =>
    (obs.safeLane.cls = .nan ∧ clsIsFinite obs.fastLane.cls = true) ∨
    (obs.fastLane.cls = .nan ∧ clsIsFinite obs.safeLane.cls = true)
  | .finiteVsInf =>
    (obs.safeLane.cls = .inf ∧ clsIsFinite obs.fastLane.cls = true) ∨
    (obs.fastLane.cls = .inf ∧ clsIsFinite obs.safeLane.cls = true)
  | .nanVsInf =>
    (obs.safeLane.cls = .nan ∧ obs.fastLane.cls = .inf) ∨
    (obs.fastLane.cls = .nan ∧ obs.safeLane.cls = .inf)
  | .signFlip =>
    obs.safeLane.neg ≠ obs.fastLane.neg ∧
    ((obs.safeLane.cls = .inf ∧ obs.fastLane.cls = .inf) ∨
     (obs.safeLane.cls = .fin ∧ obs.fastLane.cls = .fin))
  | .ulpGapExceeded =>
    clsIsFinite obs.safeLane.cls = true ∧
    clsIsFinite obs.fastLane.cls = true ∧
    ∃ sv fv, obs.safeLane.val = some sv ∧ obs.fastLane.val = some fv ∧
      (obs.maxUlp : Rat) * ulpSpacing obs.format sv < (fv - sv).abs

private theorem classifyFastMathDiv_sem {obs : FastMathObs} {kind : DivKind}
    (h : classifyFastMathDiv obs = kind) (hne : kind ≠ .none) :
    obs.safeLane ≠ obs.fastLane ∧ DivKindSemantics obs kind := by
  unfold classifyFastMathDiv at h
  dsimp only at h
  by_cases hsame : (obs.safeLane == obs.fastLane) = true
  · simp [hsame] at h
    exact absurd h.symm hne
  · have hneq : obs.safeLane ≠ obs.fastLane := fun e => hsame (beq_iff_eq.mpr e)
    simp only [hsame, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · rename_i hc
      subst h
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
      exact ⟨hneq, hc⟩
    · split at h
      · rename_i hc
        subst h
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
        exact ⟨hneq, hc⟩
      · split at h
        · rename_i hc
          subst h
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
          exact ⟨hneq, hc⟩
        · split at h
          · rename_i hc
            subst h
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
            rcases hc with ⟨⟨h1, h2⟩, hs⟩ | ⟨⟨h1, h2⟩, hs⟩
            · exact ⟨hneq, hs, Or.inl ⟨h1, h2⟩⟩
            · exact ⟨hneq, hs, Or.inr ⟨h1, h2⟩⟩
          · split at h
            · rename_i hfin
              simp only [Bool.and_eq_true] at hfin
              cases hs : obs.safeLane.val with
              | none => simp [hs] at h; exact absurd h.symm hne
              | some sv =>
                cases hf : obs.fastLane.val with
                | none => simp [hs, hf] at h; exact absurd h.symm hne
                | some fv =>
                  simp only [hs, hf] at h
                  split at h
                  · rename_i hgap
                    subst h
                    refine ⟨hneq, hfin.1, hfin.2, sv, fv, hs, hf, decide_eq_true_eq.mp hgap⟩
                  · exact absurd h.symm hne
            · exact absurd h.symm hne

/-- **Soundness of `decideFastMathDiv` at `FastMathTier.definite`**:
whenever `decideFastMathDiv obs = (.definite, kind)`, then:
1. `kind ≠ .none` and `obs.safeLane ≠ obs.fastLane`,
2. all inputs are finite (`obs.inputsFinite = true`) and taint-free (`obs.taintFree = true`),
3. both safe and fast-math replays are deterministic with `≥ 2` repetitions, and
4. `DivKindSemantics obs kind` holds (exact class mismatch, sign flip, or ULP gap exceedance). -/
theorem fastMathDiv_definite_sound {obs : FastMathObs} {kind : DivKind}
    (h : decideFastMathDiv obs = (.definite, kind)) :
    kind ≠ .none ∧
    obs.safeLane ≠ obs.fastLane ∧
    obs.inputsFinite = true ∧
    obs.taintFree = true ∧
    obs.safeDeterministic = true ∧
    obs.fastDeterministic = true ∧
    2 ≤ obs.safeReps ∧
    2 ≤ obs.fastReps ∧
    DivKindSemantics obs kind := by
  unfold decideFastMathDiv at h
  dsimp only at h
  split at h
  · simp at h
  · rename_i hnotnone
    split at h
    · rename_i hguards
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      have hne : classifyFastMathDiv obs ≠ .none := fun e => hnotnone (beq_iff_eq.mpr e)
      have ⟨hlane, hsem⟩ := classifyFastMathDiv_sem rfl hne
      unfold guardsHold at hguards
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hguards
      rcases hguards with ⟨⟨⟨⟨⟨hf, ht⟩, hsd⟩, hfd⟩, hsr⟩, hfr⟩
      exact ⟨hne, hlane, hf, ht, hsd, hfd, hsr, hfr, hsem⟩
    · simp at h

/-- Any missing determinism, taint-free, or finite-input guard prevents `FastMathTier.definite`. -/
theorem tainted_or_nondet_never_definite {obs : FastMathObs}
    (hbad : obs.inputsFinite = false ∨ obs.taintFree = false ∨
            obs.safeDeterministic = false ∨ obs.fastDeterministic = false ∨
            obs.safeReps < 2 ∨ obs.fastReps < 2) :
    (decideFastMathDiv obs).1 ≠ .definite := by
  intro hdef
  have hpair : decideFastMathDiv obs = (.definite, (decideFastMathDiv obs).2) := by
    cases h : decideFastMathDiv obs with
    | mk t k =>
      simp only [h] at hdef
      subst hdef
      rfl
  have hs := fastMathDiv_definite_sound hpair
  rcases hbad with h1 | h2 | h3 | h4 | h5 | h6
  · rw [hs.2.2.1] at h1; cases h1
  · rw [hs.2.2.2.1] at h2; cases h2
  · rw [hs.2.2.2.2.1] at h3; cases h3
  · rw [hs.2.2.2.2.2.1] at h4; cases h4
  · omega
  · omega

end AIRLean.Nan.FastMathDiv
