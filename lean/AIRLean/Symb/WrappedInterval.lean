import AIRLean.Symb.WrappedIntervalDefs
import AIRLean.Symb.ProofUtil

/-!
# Wrapped Intervals over Modular Bit-Vectors (`Symb/WrappedInterval.lean`)

Soundness proofs for `WInt` (`memB_iff`, `arcCoversB_sound`, `mem_add`, `mem_neg`, `mem_sub`,
`mem_join_left`, `mem_join_right`, `disjointB_sound`, `mem_exactMeet_iff`, `mem_meet`).
-/

namespace AIRLean.Symb.WInt

theorem memB_iff {w : Nat} (iv : WInt w) (x : BitVec w) : iv.memB x = true ↔ iv.mem x := by
  unfold memB mem; cases iv.isBot <;> cases iv.isTop <;> simp

theorem mem_top {w : Nat} (x : BitVec w) : (WInt.top w).mem x := by simp [WInt.top, WInt.mem]

theorem mem_const {w : Nat} (c x : BitVec w) : (WInt.const c).mem x ↔ x = c := by
  simp only [WInt.const, WInt.mem, Bool.false_eq_true, ↓reduceIte, BitVec.sub_self,
    BitVec.toNat_ofNat, Nat.zero_mod, Nat.le_zero]
  exact ⟨fun h => by have : x - c = 0#w := BitVec.eq_of_toNat_eq (by simpa using h); grind, fun h => by subst h; simp⟩

private theorem mem_of_arc {w : Nat} {iv : WInt w} (hb : iv.isBot = false) (ht : iv.isTop = false) (x : BitVec w) :
    iv.mem x ↔ (x - iv.start).toNat ≤ (iv.stop - iv.start).toNat := by simp [mem, hb, ht]

private theorem mem_mkArc_iff {w : Nat} (a b x : BitVec w) :
    (mkArc a b).mem x ↔ (x - a).toNat ≤ (b - a).toNat := by simp [mkArc, mem]

theorem arcCoversB_sound {w : Nat} {outer inner : WInt w}
    (hoBot : outer.isBot = false) (hoTop : outer.isTop = false)
    (hiBot : inner.isBot = false) (hiTop : inner.isTop = false)
    (hCov : arcCoversB outer inner = true) {x : BitVec w} (hx : inner.mem x) : outer.mem x := by
  simp only [arcCoversB, decide_eq_true_eq] at hCov
  rw [mem_of_arc hiBot hiTop] at hx; rw [mem_of_arc hoBot hoTop]
  have := (outer.stop - outer.start).isLt
  rw [show x - outer.start = (x - inner.start) + (inner.start - outer.start) by grind,
      ProofUtil.bv_toNat_add_of_lt (by omega)]; omega

theorem mem_add {w : Nat} {a b : WInt w} {x y : BitVec w} (hx : a.mem x) (hy : b.mem y) :
    (a.add b).mem (x + y) := by
  unfold add; cases haB : a.isBot <;> cases hbB : b.isBot
  · cases haT : a.isTop <;> cases hbT : b.isTop <;> simp only [Bool.false_eq_true, Bool.or_false, Bool.or_true, ↓reduceIte]
    · split
      · rw [mem_of_arc haB haT] at hx; rw [mem_of_arc hbB hbT] at hy; rw [mem_mkArc_iff]
        rw [show (x + y) - (a.start + b.start) = (x - a.start) + (y - b.start) by grind,
            show (a.stop + b.stop) - (a.start + b.start) = (a.stop - a.start) + (b.stop - b.start) by grind,
            ProofUtil.bv_toNat_add_of_lt (by omega), ProofUtil.bv_toNat_add_of_lt (by omega)]; omega
      · exact mem_top _
    all_goals exact mem_top _
  all_goals simp [mem, haB, hbB] at hx hy

theorem mem_neg {w : Nat} {a : WInt w} {x : BitVec w} (hx : a.mem x) : a.neg.mem (-x) := by
  unfold neg; cases haB : a.isBot
  · cases haT : a.isTop <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [mem_of_arc haB haT] at hx; rw [mem_mkArc_iff]
      rw [show (-x) - (-a.stop) = (a.stop - a.start) - (x - a.start) by grind,
          show (-a.start) - (-a.stop) = a.stop - a.start by grind, ProofUtil.bv_toNat_sub_of_le hx]; omega
    · exact mem_top _
  · simp [mem, haB] at hx

theorem mem_sub {w : Nat} {a b : WInt w} {x y : BitVec w} (hx : a.mem x) (hy : b.mem y) :
    (a.sub b).mem (x - y) := by rw [BitVec.sub_eq_add_neg]; exact mem_add hx (mem_neg hy)

private theorem pickShorter_sound_union {w : Nat} {a b cand best : WInt w}
    (haB : a.isBot = false) (haT : a.isTop = false) (hbB : b.isBot = false) (hbT : b.isTop = false)
    (hcB : cand.isBot = false) (hcT : cand.isTop = false)
    (hBest : ∀ x, (a.mem x ∨ b.mem x) → best.mem x) :
    ∀ x, (a.mem x ∨ b.mem x) → (pickShorter a b cand best).mem x := by
  intro x hx; unfold pickShorter; split
  · next hCov =>
    simp only [Bool.and_eq_true] at hCov; split
    · exact hx.elim (arcCoversB_sound hcB hcT haB haT hCov.1) (arcCoversB_sound hcB hcT hbB hbT hCov.2)
    · exact hBest x hx
  · exact hBest x hx

private theorem mem_join_union {w : Nat} {a b : WInt w} {x : BitVec w}
    (hx : a.mem x ∨ b.mem x) : (a.join b).mem x := by
  unfold join; cases haB : a.isBot <;> cases hbB : b.isBot <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · cases haT : a.isTop <;> cases hbT : b.isTop <;> simp only [Bool.or_false, Bool.or_true, Bool.false_eq_true, ↓reduceIte]
    · simp only [List.foldl_cons, List.foldl_nil]
      have h4 :=
        pickShorter_sound_union haB haT hbB hbT rfl rfl (cand := mkArc b.start a.stop) <|
        pickShorter_sound_union haB haT hbB hbT rfl rfl (cand := mkArc a.start b.stop) <|
        pickShorter_sound_union haB haT hbB hbT hbB hbT <|
        pickShorter_sound_union haB haT hbB hbT haB haT (fun y _ => mem_top y)
      by_cases htop : (!((a.pickShorter b (mkArc b.start a.stop)
          (a.pickShorter b (mkArc a.start b.stop) (a.pickShorter b b (a.pickShorter b a (top w))))).isTop) &&
          ((a.pickShorter b (mkArc b.start a.stop)
          (a.pickShorter b (mkArc a.start b.stop) (a.pickShorter b b (a.pickShorter b a (top w))))).span + 1 == 2 ^ w)) = true
      · simp only [htop, ↓reduceIte]; exact mem_top x
      · simp only [htop, ↓reduceIte]; exact h4 x hx
    all_goals exact mem_top x
  all_goals rcases hx with h | h <;> first | exact h | simp [mem, haB, hbB] at h

theorem mem_join_left {w : Nat} {a b : WInt w} {x : BitVec w} (hx : a.mem x) : (a.join b).mem x := mem_join_union (.inl hx)
theorem mem_join_right {w : Nat} {a b : WInt w} {x : BitVec w} (hx : b.mem x) : (a.join b).mem x := mem_join_union (.inr hx)

private theorem inter_implies_start_in_le {w : Nat} {a1 b1 b2 x : BitVec w}
    (hb : (x - b1).toNat ≤ (b2 - b1).toNat) (hle : (x - a1).toNat ≤ (x - b1).toNat) :
    (a1 - b1).toNat ≤ (b2 - b1).toNat ∧ (x - a1).toNat ≤ (b2 - a1).toNat := by
  have hD1 : (a1 - b1).toNat = (x - b1).toNat - (x - a1).toNat := by
    rw [show a1 - b1 = (x - b1) - (x - a1) by grind, ProofUtil.bv_toNat_sub_of_le hle]
  have hD2 : (b2 - a1).toNat = (b2 - b1).toNat - (a1 - b1).toNat := by
    rw [show b2 - a1 = (b2 - b1) - (a1 - b1) by grind, ProofUtil.bv_toNat_sub_of_le (by omega)]
  omega

private theorem inter_implies_start_in {w : Nat} {a1 a2 b1 b2 x : BitVec w}
    (ha : (x - a1).toNat ≤ (a2 - a1).toNat) (hb : (x - b1).toNat ≤ (b2 - b1).toNat) :
    ((a1 - b1).toNat ≤ (b2 - b1).toNat ∧ (x - a1).toNat ≤ (b2 - a1).toNat) ∨
    ((b1 - a1).toNat ≤ (a2 - a1).toNat ∧ (x - b1).toNat ≤ (a2 - b1).toNat) :=
  if hle : (x - a1).toNat ≤ (x - b1).toNat then .inl (inter_implies_start_in_le hb hle)
  else .inr (inter_implies_start_in_le ha (by omega))

theorem disjointB_sound {w : Nat} {a b : WInt w} (hd : a.disjointB b = true) (x : BitVec w) :
    ¬ (a.mem x ∧ b.mem x) := by
  rintro ⟨hxa, hxb⟩; unfold disjointB at hd
  cases haB : a.isBot <;> cases hbB : b.isBot <;> simp only [haB, hbB] at hd
  · cases haT : a.isTop <;> cases hbT : b.isTop <;>
      simp only [haT, hbT, Bool.or_false, Bool.or_true, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, Bool.not_eq_true'] at hd <;> try cases hd
    rw [mem_of_arc haB haT] at hxa; rw [mem_of_arc hbB hbT] at hxb
    rcases inter_implies_start_in hxa hxb with ⟨h1, _⟩ | ⟨h2, _⟩
    · have := (memB_iff b a.start).mpr ((mem_of_arc hbB hbT _).mpr h1); simp_all
    · have := (memB_iff a b.start).mpr ((mem_of_arc haB haT _).mpr h2); simp_all
  all_goals simp [mem, haB, hbB] at hxa hxb

private theorem mem_subarc_left {w : Nat} {a b : WInt w}
    (haB : a.isBot = false) (haT : a.isTop = false) (hbB : b.isBot = false) (hbT : b.isTop = false)
    (hNotCov : arcCoversB b a = false) (hAInB : b.memB a.start = true)
    {x : BitVec w} (hx : (mkArc a.start b.stop).mem x) : a.mem x ∧ b.mem x := by
  have hAB := (mem_of_arc hbB hbT _).mp ((memB_iff b a.start).mp hAInB)
  rw [mem_mkArc_iff] at hx; rw [mem_of_arc haB haT, mem_of_arc hbB hbT]
  simp only [arcCoversB, decide_eq_false_iff_not, Nat.not_le] at hNotCov
  have hSpan : (b.stop - a.start).toNat = (b.stop - b.start).toNat - (a.start - b.start).toNat := by
    rw [show b.stop - a.start = (b.stop - b.start) - (a.start - b.start) by grind, ProofUtil.bv_toNat_sub_of_le hAB]
  have := (b.stop - b.start).isLt
  refine ⟨by omega, ?_⟩
  rw [show x - b.start = (x - a.start) + (a.start - b.start) by grind, ProofUtil.bv_toNat_add_of_lt (by omega)]; omega

theorem mem_exactMeet_iff {w : Nat} (a b : WInt w) (x : BitVec w) :
    (∃ iv ∈ a.exactMeet b, iv.mem x) ↔ a.mem x ∧ b.mem x := by
  unfold exactMeet
  cases haB : a.isBot <;> cases hbB : b.isBot <;> simp only [Bool.or_false, Bool.or_true, Bool.false_eq_true, ↓reduceIte]
  · cases haT : a.isTop <;> cases hbT : b.isTop <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · cases hCovBA : arcCoversB b a
      · cases hCovAB : arcCoversB a b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hBNot : a.memB b.start = false → ¬ (b.start - a.start).toNat ≤ (a.stop - a.start).toNat :=
            fun h hm => by have := (memB_iff a b.start).mpr ((mem_of_arc haB haT _).mpr hm); simp_all
          have hANot : b.memB a.start = false → ¬ (a.start - b.start).toNat ≤ (b.stop - b.start).toNat :=
            fun h hm => by have := (memB_iff b a.start).mpr ((mem_of_arc hbB hbT _).mpr hm); simp_all
          have hRight : a.memB b.start = true → (mkArc b.start a.stop).mem x → a.mem x ∧ b.mem x :=
            fun h hx => let r := mem_subarc_left hbB hbT haB haT hCovAB h hx; ⟨r.2, r.1⟩
          cases hBInA : a.memB b.start <;> cases hAInB : b.memB a.start <;>
            simp only [List.not_mem_nil, List.mem_cons, false_and, exists_false, or_false, exists_eq_or_imp, exists_eq_left]
          · exact ⟨False.elim, fun ⟨hxa, hxb⟩ => (inter_implies_start_in ((mem_of_arc haB haT _).mp hxa) ((mem_of_arc hbB hbT _).mp hxb)).elim (hANot hAInB ·.1) (hBNot hBInA ·.1)⟩
          · exact ⟨mem_subarc_left haB haT hbB hbT hCovBA hAInB, fun ⟨hxa, hxb⟩ => (inter_implies_start_in ((mem_of_arc haB haT _).mp hxa) ((mem_of_arc hbB hbT _).mp hxb)).elim (fun h => (mem_mkArc_iff _ _ _).mpr h.2) (fun h => absurd h.1 (hBNot hBInA))⟩
          · exact ⟨hRight hBInA, fun ⟨hxa, hxb⟩ => (inter_implies_start_in ((mem_of_arc haB haT _).mp hxa) ((mem_of_arc hbB hbT _).mp hxb)).elim (fun h => absurd h.1 (hANot hAInB)) (fun h => (mem_mkArc_iff _ _ _).mpr h.2)⟩
          · exact ⟨fun h => h.elim (mem_subarc_left haB haT hbB hbT hCovBA hAInB) (hRight hBInA), fun ⟨hxa, hxb⟩ => (inter_implies_start_in ((mem_of_arc haB haT _).mp hxa) ((mem_of_arc hbB hbT _).mp hxb)).elim (fun h => .inl ((mem_mkArc_iff _ _ _).mpr h.2)) (fun h => .inr ((mem_mkArc_iff _ _ _).mpr h.2))⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton, exists_eq_left]
          exact ⟨fun h => ⟨arcCoversB_sound haB haT hbB hbT hCovAB h, h⟩, (·.2)⟩
      · simp only [↓reduceIte, List.mem_singleton, exists_eq_left]
        exact ⟨fun h => ⟨h, arcCoversB_sound hbB hbT haB haT hCovBA h⟩, (·.1)⟩
    all_goals simp [mem, haB, hbB, haT, hbT]
  all_goals simp [mem, haB, hbB]

theorem mem_meet {w : Nat} {a b : WInt w} {x : BitVec w} (ha : a.mem x) (hb : b.mem x) : (a.meet b).mem x := by
  have hEx := (mem_exactMeet_iff a b x).mpr ⟨ha, hb⟩; unfold meet
  cases hM : a.exactMeet b with
  | nil => simp [hM] at hEx
  | cons _ rest => cases rest with | nil => simp [hM] at hEx; exact hEx | cons _ _ => dsimp only; split <;> assumption

end AIRLean.Symb.WInt
