/-!
# Counterfactual 1-Minimal FP16/BF16 Promotion Auto-Blame Certificate (`Nan/BlameCert.lean`)

Formalizes counterfactual precision-promotion evaluation over a finite set of instruction sites `S`:
a set `S*` is a certified **1-minimal blame set** for tolerance `tol` iff:
1. **Sufficiency**: promoting all sites in `S*` (e.g., FP16/BF16 → FP32) reduces the kernel's
   numerical error to `≤ tol`, AND
2. **1-Minimality (Necessity)**: for every single site `l ∈ S*`, promoting `S* \ {l}` still
   exceeds `tol` (`tol < err(S* \ {l})`).

A caller (`Cmd.NanCheck` / `AIRLean.Native.Pipeline`) searches via Zeller's `ddmin` for a candidate
`S*` and records counterfactual evaluations; this pure-Lean module verifies the certificate
(`checkBlameCert`) and proves its mathematical guarantees.

## Headline theorems
* `blameCert_sufficient` — verified certificate guarantees `errOf S* ≤ tol`
* `blameCert_minimal_necessary` — verified certificate guarantees `∀ l ∈ S*, tol < errOf (S* \ {l})`
* `blameCert_nonempty_of_failing` — whenever the baseline unpromoted error fails (`tol < errOf []`),
  any verified blame set `S*` is strictly non-empty (`S* ≠ []`)
* `checkBlameCertWithOracle_iff_isMinimalBlame` — executable oracle checker is equivalent to
  `IsMinimalBlame`
-/

namespace AIRLean.Nan.BlameCert

/-- Instruction site identifier (e.g., 1-based AIR `.ll` line or SSA instruction ID). -/
abbrev SiteId := Nat

/-- Remove all occurrences of site `l` from promotion set `s` (`S \ {l}`). -/
def removeSite (l : SiteId) (s : List SiteId) : List SiteId :=
  s.filter (· != l)

/-- Executable duplicate-freedom check for a site list. -/
def nodupB : List SiteId → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs

theorem nodupB_iff_nodup : ∀ s : List SiteId, nodupB s = true ↔ s.Nodup
  | [] => by simp [nodupB]
  | x :: xs => by
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.nodup_cons, nodupB_iff_nodup xs]
    constructor
    · rintro ⟨hc, hn⟩
      refine ⟨fun hmem => ?_, hn⟩
      have ht : xs.contains x = true := List.contains_iff_mem.mpr hmem
      rw [ht] at hc
      cases hc
    · rintro ⟨hnm, hn⟩
      refine ⟨?_, hn⟩
      cases hc : xs.contains x with
      | false => rfl
      | true => exact absurd (List.contains_iff_mem.mp hc) hnm

/-- Abstract specification of a certified 1-minimal promotion blame set `S` with respect to
counterfactual error oracle `errOf : List SiteId → Rat` and tolerance `tol : Rat`. -/
def IsMinimalBlame (errOf : List SiteId → Rat) (tol : Rat) (S : List SiteId) : Prop :=
  S.Nodup ∧
  errOf S ≤ tol ∧
  ∀ l ∈ S, tol < errOf (removeSite l S)

/-- Self-contained, serializable counterfactual 1-minimal promotion blame certificate produced by
a `ddmin` searcher and checked by Lean:
* `tol`: target error tolerance
* `baseErr`: unpromoted baseline error (`errOf []`)
* `blameSet`: candidate 1-minimal promotion site set `S*`
* `promotedErr`: measured error when promoting `S*` (`errOf S*`)
* `dropEvals`: for each `l ∈ S*`, measured error when promoting `S* \ {l}` (`errOf (S* \ {l})`) -/
structure BlameCert where
  tol : Rat
  baseErr : Rat
  blameSet : List SiteId
  promotedErr : Rat
  dropEvals : List (SiteId × Rat)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Pure Lean executable verifier for a recorded `BlameCert`:
checks duplicate-freedom of `blameSet`, sufficiency (`promotedErr ≤ tol`), and 1-minimality
(every `l ∈ blameSet` has a recorded drop evaluation strictly exceeding `tol`). -/
def checkBlameCert (c : BlameCert) : Bool :=
  nodupB c.blameSet &&
  decide (c.promotedErr ≤ c.tol) &&
  c.blameSet.all fun l =>
    match c.dropEvals.lookup l with
    | some e => decide (c.tol < e)
    | none => false

/-- Executable verifier directly over an in-Lean counterfactual oracle `errOf`. -/
def checkBlameCertWithOracle (errOf : List SiteId → Rat) (tol : Rat) (S : List SiteId) : Bool :=
  nodupB S &&
  decide (errOf S ≤ tol) &&
  S.all fun l => decide (tol < errOf (removeSite l S))

/-- Consistency predicate linking a recorded `BlameCert` to a ground-truth counterfactual
promotion oracle `errOf : List SiteId → Rat`. -/
def CertMatchesOracle (errOf : List SiteId → Rat) (c : BlameCert) : Prop :=
  c.baseErr = errOf [] ∧
  c.promotedErr = errOf c.blameSet ∧
  ∀ l ∈ c.blameSet, c.dropEvals.lookup l = some (errOf (removeSite l c.blameSet))

/-! ## Headline soundness theorems -/

/-- **Sufficiency of a verified blame certificate**: promoting `c.blameSet` reduces error to
`≤ c.tol` (both on the recorded value and against any matching oracle `errOf`). -/
theorem blameCert_sufficient {c : BlameCert} (h : checkBlameCert c = true) :
    c.promotedErr ≤ c.tol ∧
    ∀ errOf : List SiteId → Rat, CertMatchesOracle errOf c → errOf c.blameSet ≤ c.tol := by
  unfold checkBlameCert at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.2, fun errOf hm => ?_⟩
  rw [← hm.2.1]
  exact h.1.2

/-- **1-Minimality (Necessity) of every site in a verified blame certificate**:
1. `c.blameSet` has no duplicate sites,
2. every site `l ∈ c.blameSet` has a recorded drop evaluation `e > c.tol`, and
3. against any matching oracle `errOf`, `IsMinimalBlame errOf c.tol c.blameSet` holds
   (`∀ l ∈ c.blameSet, c.tol < errOf (removeSite l c.blameSet)`). -/
theorem blameCert_minimal_necessary {c : BlameCert} (h : checkBlameCert c = true) :
    c.blameSet.Nodup ∧
    (∀ l ∈ c.blameSet, ∃ e, c.dropEvals.lookup l = some e ∧ c.tol < e) ∧
    (∀ errOf : List SiteId → Rat, CertMatchesOracle errOf c →
      IsMinimalBlame errOf c.tol c.blameSet) := by
  unfold checkBlameCert at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨hnodup, hsuff⟩, hdrop⟩
  have hnd : c.blameSet.Nodup := (nodupB_iff_nodup c.blameSet).mp hnodup
  have hnecc : ∀ l ∈ c.blameSet, ∃ e, c.dropEvals.lookup l = some e ∧ c.tol < e := by
    intro l hl
    have hd := hdrop l hl
    cases hlu : c.dropEvals.lookup l with
    | none => simp [hlu] at hd
    | some e =>
      simp only [hlu, decide_eq_true_eq] at hd
      exact ⟨e, rfl, hd⟩
  refine ⟨hnd, hnecc, fun errOf hm => ?_⟩
  refine ⟨hnd, by rw [← hm.2.1]; exact hsuff, ?_⟩
  intro l hl
  obtain ⟨e, hlu, hgt⟩ := hnecc l hl
  have hmatch := hm.2.2 l hl
  rw [hmatch] at hlu
  cases hlu
  exact hgt

/-- **Non-emptiness on failing baselines**: if the unpromoted baseline fails (`c.tol < errOf []`)
and `c` is a verified certificate matching `errOf`, then `c.blameSet` MUST be non-empty
(`c.blameSet ≠ []` and `0 < c.blameSet.length`). -/
theorem blameCert_nonempty_of_failing {errOf : List SiteId → Rat} {c : BlameCert}
    (h : checkBlameCert c = true)
    (hm : CertMatchesOracle errOf c)
    (hfail : c.tol < errOf []) :
    c.blameSet ≠ [] ∧ 0 < c.blameSet.length := by
  have hsuff : errOf c.blameSet ≤ c.tol := (blameCert_sufficient h).2 errOf hm
  have hne : c.blameSet ≠ [] := by
    intro hemp
    rw [hemp] at hsuff
    grind
  refine ⟨hne, ?_⟩
  cases hbl : c.blameSet with
  | nil => exact absurd hbl hne
  | cons _ _ => simp

/-- Exact equivalence between the executable oracle checker `checkBlameCertWithOracle` and the
abstract specification `IsMinimalBlame`. -/
theorem checkBlameCertWithOracle_iff_isMinimalBlame (errOf : List SiteId → Rat)
    (tol : Rat) (S : List SiteId) :
    checkBlameCertWithOracle errOf tol S = true ↔ IsMinimalBlame errOf tol S := by
  unfold checkBlameCertWithOracle IsMinimalBlame
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, nodupB_iff_nodup]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

/-- Monotonicity helper: if `S` is a verified 1-minimal blame set for `tol`, then no strict
single-site drop `removeSite l S` (`l ∈ S`) satisfies `errOf (removeSite l S) ≤ tol`. -/
theorem blameCert_no_redundant_site {errOf : List SiteId → Rat} {c : BlameCert}
    (h : checkBlameCert c = true) (hm : CertMatchesOracle errOf c)
    {l : SiteId} (hl : l ∈ c.blameSet) :
    ¬ (errOf (removeSite l c.blameSet) ≤ c.tol) := by
  have hmin := (blameCert_minimal_necessary h).2.2 errOf hm
  have hgt := hmin.2.2 l hl
  grind

end AIRLean.Nan.BlameCert
