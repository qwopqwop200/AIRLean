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

private theorem insertWriteVal_get? (m : Std.HashMap Loc (Option Arg)) (l' l : Loc) (v' : Arg) :
    (insertWriteVal m (l', v')).get? l =
      if l' = l then
        match m.get? l with
        | none => some (some v')
        | some none => some none
        | some (some v0) => if v0 = v' then some (some v0) else some none
      else m.get? l := by
  unfold insertWriteVal; dsimp only
  by_cases heq : l' = l
  · subst heq; simp only [↓reduceIte]
    cases hm : m.get? l' with
    | none => simp [Std.HashMap.get?_eq_getElem?]
    | some opt =>
      cases opt with
      | none => exact hm
      | some v0 =>
        by_cases hv : v0 = v'
        · subst hv; simp only [beq_self_eq_true, ↓reduceIte]; exact hm
        · simp [beq_eq_false_iff_ne.mpr hv, hv, Std.HashMap.get?_eq_getElem?]
  · simp only [heq, ↓reduceIte]
    have hbeq : (l' == l) = false := beq_eq_false_iff_ne.mpr heq
    cases m.get? l' with
    | none => simp [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, hbeq]
    | some opt =>
      cases opt with
      | none => rfl
      | some v0 =>
        dsimp only; split
        · rfl
        · simp [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, hbeq]

private theorem foldl_insertWriteVal_unique :
    ∀ (xs : List (Loc × Arg)) (m : Std.HashMap Loc (Option Arg)) {l : Loc} {v : Arg},
      (xs.foldl insertWriteVal m).get? l = some (some v) →
      (m.get? l = none ∨ m.get? l = some (some v)) ∧
      (∀ p ∈ xs, p.1 = l → p.2 = v)
  | [], m, _, _, h => ⟨Or.inr h, fun _ hp => by cases hp⟩
  | (l', v') :: rest, m, l, v, h => by
    obtain ⟨hmid, hrest⟩ := foldl_insertWriteVal_unique rest (insertWriteVal m (l', v')) h
    rw [insertWriteVal_get?] at hmid
    have ⟨hm0, he0⟩ : (m.get? l = none ∨ m.get? l = some (some v)) ∧ (l' = l → v' = v) := by
      by_cases heq : l' = l
      · subst heq; simp only [↓reduceIte] at hmid
        cases hm : m.get? l' with
        | none => rw [hm] at hmid; rcases hmid with h1 | h1 <;> cases h1; exact ⟨Or.inl rfl, fun _ => rfl⟩
        | some opt =>
          cases opt with
          | none => rw [hm] at hmid; rcases hmid with h1 | h1 <;> cases h1
          | some v0 =>
            rw [hm] at hmid; dsimp only at hmid
            split at hmid <;> rcases hmid with h1 | h1 <;> cases h1
            exact ⟨Or.inr rfl, fun _ => by symm; assumption⟩
      · simp only [heq, ↓reduceIte] at hmid
        exact ⟨hmid, fun hc => absurd hc heq⟩
    exact ⟨hm0, fun p hp => by cases hp with | head => exact he0 | tail _ hm => exact hrest p hm⟩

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
