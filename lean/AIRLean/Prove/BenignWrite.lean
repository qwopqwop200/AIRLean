import AIRLean.Model.BenignRaces
import AIRLean.Prove.DagSem
import AIRLean.Prove.Run
import AIRLean.Prove.BenignWriteDefs

/-!
# Symbolic same-value write-write tolerance (`StoredBytesEquality`)

Extends prove mode's per-interval race check so that two threads concurrently writing the same
byte location are tolerated when their final written byte values are provably equal (`v1 = v2` at
width 8), matching `AIRLean.BenignRaces.final_unique_of_agree`.

* **Fast path**: when `v1 == v2` (identical hash-consed `Dag` node), `benignWriteObl` returns
  `(d, .imm 1)` without adding any DAG nodes or SAT clauses.
* **General path**: builds `(wc1 ∧ wc2) → (v1 =₈ v2)` in the `Dag`.
* **Fail-closed safety**: when either writer's byte value is absent from `TSum.writes`, or for
  any write-read or region-read pair, `benignRaceCheck` requires strict disjointness (`¬(wc1 ∧ c2)`),
  preserving zero false positives.

## Main results
* `benignWriteObl_same_dag` -- identical DAG operands short-circuit to `.imm 1`.
* `benignWriteObl_iff` -- exact semantic characterization `(holds V wc1 → holds V wc2 → v1 =₈ v2)`.
* `benignWriteObl_sound` -- preserves `Dag.Sub` and guarantees `v1.val V 8 = v2.val V 8` whenever
  the obligation and both write guards hold.
* `benignWrite_final_unique` -- bridges directly to `AIRLean.BenignRaces.final_unique_of_agree`:
  when every pair of concurrent writers satisfies `benignWriteObl`, every interleaving ends with
  the exact same final byte memory.
-/

namespace AIRLean.Prove
open AIRLean.Symb
open AIRLean.Sem.Group (Loc)


/-! ## Soundness proofs -/

private theorem insertWriteVal_get?_ne (m : Std.HashMap Loc (Option Arg))
    (l' : Loc) (v' : Arg) {l : Loc} (hne : l' ≠ l) :
    (insertWriteVal m (l', v')).get? l = m.get? l := by
  have hbeq : (l' == l) = false := by
    cases hb : (l' == l)
    · rfl
    · exact absurd (beq_iff_eq.mp hb) hne
  unfold insertWriteVal
  dsimp only
  cases hm : m.get? l' with
  | none =>
    simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, hbeq, Bool.false_eq_true, ↓reduceIte]
  | some opt =>
    cases opt with
    | none => rfl
    | some v0 =>
      dsimp only
      by_cases hv : (v0 == v') = true
      · simp [hv]
      · simp only [hv, ↓reduceIte, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert,
          hbeq, Bool.false_eq_true]

private theorem insertWriteVal_get?_eq_ne_none (m : Std.HashMap Loc (Option Arg))
    (l : Loc) (v' : Arg) :
    (insertWriteVal m (l, v')).get? l ≠ none := by
  unfold insertWriteVal
  dsimp only
  cases hm : m.get? l with
  | none =>
    simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, beq_self_eq_true, ↓reduceIte]
    intro h; cases h
  | some opt =>
    cases opt with
    | none => rw [hm]; intro h; cases h
    | some v0 =>
      dsimp only
      by_cases hv : (v0 == v') = true
      · simp only [hv, ↓reduceIte, hm]; intro h; cases h
      · simp only [hv, Bool.false_eq_true, ↓reduceIte, Std.HashMap.get?_eq_getElem?,
          Std.HashMap.getElem?_insert, beq_self_eq_true]
        intro h; cases h

private theorem insertWriteVal_get?_some_some (m : Std.HashMap Loc (Option Arg))
    (e : Loc × Arg) {l : Loc} {v : Arg}
    (h : (insertWriteVal m e).get? l = some (some v)) :
    (m.get? l = none ∨ m.get? l = some (some v)) ∧ (e.1 = l → e.2 = v) := by
  rcases e with ⟨l', v'⟩
  dsimp only
  by_cases heq : l' = l
  · subst heq
    unfold insertWriteVal at h
    dsimp only at h
    cases hm : m.get? l' with
    | none =>
      rw [hm] at h
      simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, beq_self_eq_true, ↓reduceIte] at h
      cases h
      exact ⟨Or.inl rfl, fun _ => rfl⟩
    | some opt =>
      cases opt with
      | none =>
        rw [hm] at h
        dsimp only at h
        rw [hm] at h
        cases h
      | some v0 =>
        rw [hm] at h
        dsimp only at h
        split at h
        · rename_i hv
          have hv' : v0 = v' := beq_iff_eq.mp hv
          rw [hm] at h
          cases h
          exact ⟨Or.inr rfl, fun _ => hv'.symm⟩
        · simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, beq_self_eq_true, ↓reduceIte] at h
          cases h
  · rw [insertWriteVal_get?_ne m l' v' heq] at h
    exact ⟨Or.inr h, fun hc => absurd hc heq⟩

private theorem foldl_insertWriteVal_unique :
    ∀ (xs : List (Loc × Arg)) (m : Std.HashMap Loc (Option Arg)) {l : Loc} {v : Arg},
      (xs.foldl insertWriteVal m).get? l = some (some v) →
      (m.get? l = none ∨ m.get? l = some (some v)) ∧
      (∀ p ∈ xs, p.1 = l → p.2 = v)
  | [], m, _, _, h => ⟨Or.inr h, fun _ hp => by cases hp⟩
  | e :: rest, m, l, v, h => by
    have ⟨hmid, hrest⟩ := foldl_insertWriteVal_unique rest (insertWriteVal m e) h
    rcases hmid with hnone | hsome
    · rcases e with ⟨l', v'⟩
      by_cases heq : l' = l
      · subst heq
        exact absurd hnone (insertWriteVal_get?_eq_ne_none m l' v')
      · rw [insertWriteVal_get?_ne m l' v' heq] at hnone
        refine ⟨Or.inl hnone, fun p hp => ?_⟩
        cases hp with
        | head => intro hc; exact absurd hc heq
        | tail _ hmem => exact hrest p hmem
    · have ⟨hm0, he0⟩ := insertWriteVal_get?_some_some m e hsome
      refine ⟨hm0, fun p hp => ?_⟩
      cases hp with
      | head => exact he0
      | tail _ hmem => exact hrest p hmem

/-- **Uniqueness of `writeValMap`**: whenever `writeValMap s` returns `some (some v)` for byte
location `l`, EVERY write to `l` in `s.writes` carries that exact same `Arg` `v`. If `s.writes`
contains two distinct `Arg`s for `l`, `writeValMap` fails closed to `some none` (forcing strict
disjointness `¬(gi ∧ gj)`). -/
theorem writeValMap_unique_of_some {s : TSum} {l : Loc} {v : Arg}
    (h : (writeValMap s).get? l = some (some v)) :
    ∀ p ∈ s.writes.toList, p.1 = l → p.2 = v := by
  unfold writeValMap at h
  rw [← Array.foldl_toList] at h
  exact (foldl_insertWriteVal_unique s.writes.toList {} h).2

/-- **Fail-closed conflict corollary**: if `s.writes` contains two distinct values `v1 ≠ v2` for
the same location `l`, `((writeValMap s).get? l).join` is `none`. -/
theorem writeValMap_conflict_none {s : TSum} {l : Loc} {v1 v2 : Arg}
    (h1 : (l, v1) ∈ s.writes.toList) (h2 : (l, v2) ∈ s.writes.toList) (hne : v1 ≠ v2) :
    ((writeValMap s).get? l).join = none := by
  cases hg : (writeValMap s).get? l with
  | none => rfl
  | some opt =>
    cases opt with
    | none => rfl
    | some v =>
      have hv1 := writeValMap_unique_of_some hg (l, v1) h1 rfl
      have hv2 := writeValMap_unique_of_some hg (l, v2) h2 rfl
      exact absurd (hv1.trans hv2.symm) hne

/-- **Fast path**: identical hash-consed DAG operands short-circuit to `.imm 1` with zero new nodes. -/
theorem benignWriteObl_same_dag (d : Dag) (wc1 wc2 v1 v2 : Arg) (h : v1 = v2) :
    (benignWriteObl d wc1 wc2 v1 v2).2 = .imm 1 := by
  subst h
  simp [benignWriteObl]

/-- **Exact semantic characterization of `benignWriteObl`**: extends `d` (`Dag.Sub`) and holds
under any consistent valuation `V` iff both writes firing implies equal 8-bit values. -/
theorem benignWriteObl_iff {d d' : Dag} {wc1 wc2 v1 v2 obl : Arg}
    (h : benignWriteObl d wc1 wc2 v1 v2 = (d', obl)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      (holds V obl ↔ (holds V wc1 → holds V wc2 → v1.val V 8 = v2.val V 8)) := by
  unfold benignWriteObl at h
  split at h
  · rename_i heq
    simp only [beq_iff_eq] at heq
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    subst heq
    exact ⟨Dag.Sub.refl _, fun V _ _ _ => by simp [holds_imm]⟩
  · rcases h1 : d.and1 wc1 wc2 with ⟨d1, both⟩
    rw [h1] at h; dsimp only at h
    rcases h2 : d1.eq 8 v1 v2 with ⟨d2, eq⟩
    rw [h2] at h; dsimp only at h
    obtain ⟨hs1, hv1⟩ := and1_val h1
    obtain ⟨hs2, hv2⟩ := eq_val h2
    obtain ⟨hs3, hv3⟩ := imp_val h
    refine ⟨hs1.trans (hs2.trans hs3), fun V m0 mf hc => ?_⟩
    rw [hv3 V m0 mf hc, hv1 V m0 mf (hc.mono (hs2.trans hs3)), hv2 V m0 mf (hc.mono hs3)]
    exact ⟨fun himp hwc1 hwc2 => himp ⟨hwc1, hwc2⟩, fun himp ⟨hwc1, hwc2⟩ => himp hwc1 hwc2⟩

/-- **Soundness of `benignWriteObl`**: preserves `Dag.Sub` and implies `v1.val V 8 = v2.val V 8`
whenever the obligation and both write guards hold under a consistent valuation `V`. -/
theorem benignWriteObl_sound {d d' : Dag} {wc1 wc2 v1 v2 obl : Arg}
    (h : benignWriteObl d wc1 wc2 v1 v2 = (d', obl)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      holds V obl → holds V wc1 → holds V wc2 → v1.val V 8 = v2.val V 8 := by
  obtain ⟨hs, hiff⟩ := benignWriteObl_iff h
  exact ⟨hs, fun V m0 mf hc hobl hwc1 hwc2 => (hiff V m0 mf hc).mp hobl hwc1 hwc2⟩

/-! ## Bridge to `AIRLean.BenignRaces.final_unique_of_agree` -/

/-- Thread pair `(t, t')` at byte `i` has a `benignWriteObl` built on some sub-DAG of `dFinal`
that holds under valuation `V`. -/
def PairBenignChecked {T β : Type} (dFinal : Dag) (V : Nat → PBV)
    (wcond wval : T → β → Arg) (t t' : T) (i : β) : Prop :=
  ∃ d0 d1 obl,
    benignWriteObl d0 (wcond t i) (wcond t' i) (wval t i) (wval t' i) = (d1, obl) ∧
    d1.Sub dFinal ∧ holds V obl

/-- **Interleaving invariance under satisfied `benignWriteObl`s**: if `(wcond, wval)` soundly
captures each thread's last-written byte in `tr` under consistent valuation `V` and every distinct
pair of concurrent writers satisfies `benignWriteObl`, then every interleaving `tr'` of `tr` ends
with the exact same byte memory (`AIRLean.BenignRaces.final_unique_of_agree`). -/
theorem benignWrite_final_unique {T β : Type} [DecidableEq T]
    {dFinal : Dag} {V : Nat → PBV} {m0Dag mfDag : Loc → UInt8}
    (hc : dFinal.Cons V m0Dag mfDag)
    (wcond wval : T → β → Arg)
    (m0 : β → BitVec 8)
    {tr tr' : List (AIRLean.BenignRaces.Ev T β (BitVec 8))}
    (hrep : ∀ t i v, AIRLean.BenignRaces.lastVal t i tr = some v →
      holds V (wcond t i) ∧ (wval t i).val V 8 = v)
    (hchecked : ∀ t t' i, t ≠ t' →
      PairBenignChecked dFinal V wcond wval t t' i ∨
      PairBenignChecked dFinal V wcond wval t' t i)
    (hil : AIRLean.BenignRaces.Interleaving tr tr') :
    AIRLean.BenignRaces.mem m0 tr = AIRLean.BenignRaces.mem m0 tr' := by
  have hag : AIRLean.BenignRaces.AgreeLast tr := by
    intro t t' i v v' hv hv'
    by_cases ht : t = t'
    · subst ht
      rw [hv] at hv'
      exact Option.some.inj hv'
    · obtain ⟨hwc, hval⟩ := hrep t i v hv
      obtain ⟨hwc', hval'⟩ := hrep t' i v' hv'
      rcases hchecked t t' i ht with ⟨d0, d1, obl, hobl, hsub, hholds⟩ |
        ⟨d0, d1, obl, hobl, hsub, hholds⟩
      · have heq := (benignWriteObl_sound hobl).2 V m0Dag mfDag (hc.mono hsub) hholds hwc hwc'
        rw [← hval, ← hval', heq]
      · have heq := (benignWriteObl_sound hobl).2 V m0Dag mfDag (hc.mono hsub) hholds hwc' hwc
        rw [← hval, ← hval', heq]
  exact AIRLean.BenignRaces.final_unique_of_agree m0 hag hil

end AIRLean.Prove
