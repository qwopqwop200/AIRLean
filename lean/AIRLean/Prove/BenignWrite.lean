import AIRLean.Model.BenignRaces
import AIRLean.Prove.DagSem
import AIRLean.Prove.Run
import AIRLean.Prove.BenignWriteDefs

/-! # Symbolic same-value write-write tolerance (`StoredBytesEquality`) -/

namespace AIRLean.Prove
open AIRLean.Symb
open AIRLean.Sem.Group (Loc)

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
  · simp only [heq, ↓reduceIte]; have hbeq := beq_eq_false_iff_ne.mpr heq
    cases m.get? l' with
    | none => simp [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, hbeq]
    | some opt => cases opt with
      | none => rfl
      | some _ =>
        dsimp only; split
        · rfl
        · simp [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, hbeq]

private theorem foldl_insertWriteVal_unique :
    ∀ (xs : List (Loc × Arg)) (m : Std.HashMap Loc (Option Arg)) {l : Loc} {v : Arg},
      (xs.foldl insertWriteVal m).get? l = some (some v) →
      (m.get? l = none ∨ m.get? l = some (some v)) ∧ (∀ p ∈ xs, p.1 = l → p.2 = v)
  | [], _, _, _, h => ⟨Or.inr h, fun _ hp => by cases hp⟩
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
          | some v0 => rw [hm] at hmid; dsimp only at hmid; split at hmid <;> rcases hmid with h1 | h1 <;> cases h1; exact ⟨Or.inr rfl, fun _ => by symm; assumption⟩
      · simp only [heq, ↓reduceIte] at hmid; exact ⟨hmid, fun hc => absurd hc heq⟩
    exact ⟨hm0, fun p hp => by cases hp with | head => exact he0 | tail _ hm => exact hrest p hm⟩

theorem writeValMap_unique_of_some {s : TSum} {l : Loc} {v : Arg} (h : (writeValMap s).get? l = some (some v)) :
    ∀ p ∈ s.writes.toList, p.1 = l → p.2 = v := by
  unfold writeValMap at h; rw [← Array.foldl_toList] at h; exact (foldl_insertWriteVal_unique s.writes.toList {} h).2

theorem writeValMap_conflict_none {s : TSum} {l : Loc} {v1 v2 : Arg}
    (h1 : (l, v1) ∈ s.writes.toList) (h2 : (l, v2) ∈ s.writes.toList) (hne : v1 ≠ v2) :
    ((writeValMap s).get? l).join = none := by
  cases hg : (writeValMap s).get? l with
  | none => rfl
  | some opt => cases opt with
    | none => rfl
    | some _ => exact absurd ((writeValMap_unique_of_some hg _ h1 rfl).trans (writeValMap_unique_of_some hg _ h2 rfl).symm) hne

theorem benignWriteObl_same_dag (d : Dag) (wc1 wc2 v1 v2 : Arg) (h : v1 = v2) :
    (benignWriteObl d wc1 wc2 v1 v2).2 = .imm 1 := by subst h; simp [benignWriteObl]

theorem benignWriteObl_iff {d d' : Dag} {wc1 wc2 v1 v2 obl : Arg} (h : benignWriteObl d wc1 wc2 v1 v2 = (d', obl)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → (holds V obl ↔ (holds V wc1 → holds V wc2 → v1.val V 8 = v2.val V 8)) := by
  unfold benignWriteObl at h; split at h
  · rename_i heq; simp only [beq_iff_eq] at heq; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; subst heq
    exact ⟨Dag.Sub.refl _, fun _ _ _ _ => by simp [holds_imm]⟩
  · rcases h1 : d.and1 wc1 wc2 with ⟨d1, both⟩; rw [h1] at h; dsimp only at h
    rcases h2 : d1.eq 8 v1 v2 with ⟨d2, eq⟩; rw [h2] at h; dsimp only at h
    obtain ⟨hs1, hv1⟩ := and1_val h1; obtain ⟨hs2, hv2⟩ := eq_val h2; obtain ⟨hs3, hv3⟩ := imp_val h
    refine ⟨hs1.trans (hs2.trans hs3), fun V m0 mf hc => ?_⟩
    rw [hv3 V m0 mf hc, hv1 V m0 mf (hc.mono (hs2.trans hs3)), hv2 V m0 mf (hc.mono hs3)]
    exact ⟨fun hi h1 h2 => hi ⟨h1, h2⟩, fun hi ⟨h1, h2⟩ => hi h1 h2⟩

theorem benignWriteObl_sound {d d' : Dag} {wc1 wc2 v1 v2 obl : Arg} (h : benignWriteObl d wc1 wc2 v1 v2 = (d', obl)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → holds V obl → holds V wc1 → holds V wc2 → v1.val V 8 = v2.val V 8 :=
  let ⟨hs, hiff⟩ := benignWriteObl_iff h; ⟨hs, fun V m0 mf hc ho h1 h2 => (hiff V m0 mf hc).mp ho h1 h2⟩

def PairBenignChecked {T β : Type} (dFinal : Dag) (V : Nat → PBV) (wcond wval : T → β → Arg) (t t' : T) (i : β) : Prop :=
  ∃ d0 d1 obl, benignWriteObl d0 (wcond t i) (wcond t' i) (wval t i) (wval t' i) = (d1, obl) ∧ d1.Sub dFinal ∧ holds V obl

theorem benignWrite_final_unique {T β : Type} [DecidableEq T]
    {dFinal : Dag} {V : Nat → PBV} {m0Dag mfDag : Loc → UInt8} (hc : dFinal.Cons V m0Dag mfDag)
    (wcond wval : T → β → Arg) (m0 : β → BitVec 8) {tr tr' : List (AIRLean.BenignRaces.Ev T β (BitVec 8))}
    (hrep : ∀ t i v, AIRLean.BenignRaces.lastVal t i tr = some v → holds V (wcond t i) ∧ (wval t i).val V 8 = v)
    (hchecked : ∀ t t' i, t ≠ t' → PairBenignChecked dFinal V wcond wval t t' i ∨ PairBenignChecked dFinal V wcond wval t' t i)
    (hil : AIRLean.BenignRaces.Interleaving tr tr') :
    AIRLean.BenignRaces.mem m0 tr = AIRLean.BenignRaces.mem m0 tr' := by
  refine AIRLean.BenignRaces.final_unique_of_agree m0 (fun t t' i v v' hv hv' => ?_) hil
  by_cases ht : t = t'
  · subst ht; rw [hv] at hv'; exact Option.some.inj hv'
  · obtain ⟨hwc, hval⟩ := hrep t i v hv; obtain ⟨hwc', hval'⟩ := hrep t' i v' hv'
    rcases hchecked t t' i ht with ⟨_, _, _, hobl, hsub, hholds⟩ | ⟨_, _, _, hobl, hsub, hholds⟩
    · rw [← hval, ← hval', (benignWriteObl_sound hobl).2 V m0Dag mfDag (hc.mono hsub) hholds hwc hwc']
    · rw [← hval, ← hval', (benignWriteObl_sound hobl).2 V m0Dag mfDag (hc.mono hsub) hholds hwc' hwc]

end AIRLean.Prove
