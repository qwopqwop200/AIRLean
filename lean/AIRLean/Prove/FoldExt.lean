import AIRLean.Prove.Fold

/-! # Nested 2D `BitVec` reductions and log-depth interleave matrix transpose -/

namespace AIRLean.Prove

def foldBVRange (op : IntRedOp) (w : Nat) : Nat → (Nat → BitVec w) → BitVec w
  | 0, _ => op.ident w
  | n + 1, f => op.eval (foldBVRange op w n f) (f n)

def doubleFoldBV (op : IntRedOp) (w m n : Nat) (f : Nat → Nat → BitVec w) : BitVec w :=
  foldBVRange op w m (fun i => foldBVRange op w n (fun j => f i j))

theorem foldBVRange_ident (op : IntRedOp) (w : Nat) :
    ∀ n : Nat, foldBVRange op w n (fun _ => op.ident w) = op.ident w
  | 0 => rfl
  | n + 1 => by simp only [foldBVRange, foldBVRange_ident op w n, op.eval_ident_right]

theorem foldBVRange_eval (op : IntRedOp) (w : Nat) :
    ∀ (n : Nat) (f g : Nat → BitVec w),
      foldBVRange op w n (fun i => op.eval (f i) (g i)) = op.eval (foldBVRange op w n f) (foldBVRange op w n g)
  | 0, _, _ => by simp only [foldBVRange, op.eval_ident_left]
  | n + 1, f, g => by
    simp only [foldBVRange]; rw [foldBVRange_eval op w n f g]
    rw [op.eval_assoc _ _ (op.eval _ _), ← op.eval_assoc (foldBVRange op w n g) (f n) (g n),
        op.eval_comm (foldBVRange op w n g) (f n), op.eval_assoc (f n) _ _, ← op.eval_assoc]

theorem foldBVRange_eq_foldBV_range (op : IntRedOp) (w : Nat) :
    ∀ (n : Nat) (f : Nat → BitVec w), foldBVRange op w n f = foldBV op (op.ident w) ((List.range n).map f)
  | 0, _ => rfl
  | n + 1, f => by
    rw [foldBVRange, List.range_succ, List.map_append, List.map_singleton, foldBV_append, foldBVRange_eq_foldBV_range op w n f]
    simp only [foldBV, List.foldl, op.eval_ident_left]

theorem doubleFoldBV_transpose (op : IntRedOp) (w m n : Nat) (f : Nat → Nat → BitVec w) :
    doubleFoldBV op w m n f = doubleFoldBV op w n m (fun j i => f i j) := by
  induction m with
  | zero => simp only [doubleFoldBV, foldBVRange, foldBVRange_ident]
  | succ m ih =>
    unfold doubleFoldBV at ih ⊢; simp only [foldBVRange]
    rw [ih, ← foldBVRange_eval op w n (fun j => foldBVRange op w m (fun i => f i j)) (fun j => f m j)]

theorem doubleFoldBV_eq_foldBV_flatten (op : IntRedOp) (w m n : Nat) (f : Nat → Nat → BitVec w) :
    doubleFoldBV op w m n f =
      foldBV op (op.ident w) ((List.range m).flatMap (fun i => (List.range n).map (fun j => f i j))) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold doubleFoldBV at ih ⊢; simp only [foldBVRange]
    rw [ih, List.range_succ, List.flatMap_append, List.flatMap_singleton, foldBV_append, foldBVRange_eq_foldBV_range]

/-! ## Log-depth interleave-network matrix transpose -/

private theorem xor_pow2_lt {x k s : Nat} (hx : x < 2 ^ k) (hs : s < k) : x ^^^ (1 <<< s) < 2 ^ k := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by omega) hs)

private theorem testBit_one_shiftLeft (s j : Nat) : (1 <<< s).testBit j = decide (j = s) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]; by_cases h : j = s <;> simp [h, Ne.symm]

def swapBitStage {α : Type} (k s : Nat) (M : Fin (2 ^ k) → Fin (2 ^ k) → α) : Fin (2 ^ k) → Fin (2 ^ k) → α :=
  fun r c =>
    if hs : s < k then
      if r.val.testBit s == c.val.testBit s then M r c
      else M ⟨r.val ^^^ (1 <<< s), xor_pow2_lt r.isLt hs⟩ ⟨c.val ^^^ (1 <<< s), xor_pow2_lt c.isLt hs⟩
    else M r c

def transposePow2Stages {α : Type} (k : Nat) : Nat → (Fin (2 ^ k) → Fin (2 ^ k) → α) → (Fin (2 ^ k) → Fin (2 ^ k) → α)
  | 0, M => M
  | t + 1, M => swapBitStage k t (transposePow2Stages k t M)

def transposePow2 {α : Type} (k : Nat) (M : Fin (2 ^ k) → Fin (2 ^ k) → α) : Fin (2 ^ k) → Fin (2 ^ k) → α :=
  transposePow2Stages k k M

def transpose4x4 {α : Type} (M : Fin 4 → Fin 4 → α) : Fin 4 → Fin 4 → α := transposePow2 2 M
def transpose8x8 {α : Type} (M : Fin 8 → Fin 8 → α) : Fin 8 → Fin 8 → α := transposePow2 3 M

def transposeWxW {α : Type} (w : Nat) (M : Fin w → Fin w → α) : Fin w → Fin w → α :=
  if h : w = 2 ^ Nat.log2 w then
    let T' := transposePow2 (Nat.log2 w) (fun r c => M (r.cast h.symm) (c.cast h.symm))
    fun r c => T' (r.cast h) (c.cast h)
  else fun r c => M c r

private theorem swapBit_row_testBit {r c s j : Nat} (hne : r.testBit s ≠ c.testBit s) :
    (r ^^^ (1 <<< s)).testBit j = if j = s then c.testBit s else r.testBit j := by
  rw [Nat.testBit_xor, testBit_one_shiftLeft]
  by_cases hj : j = s
  · subst hj; simp only [decide_true, ↓reduceIte, Bool.bne_true]; cases hr : r.testBit j <;> cases hc : c.testBit j <;> simp_all
  · simp [hj]

private theorem swapBitStage_invariant {α : Type} (k : Nat) (M : Fin (2 ^ k) → Fin (2 ^ k) → α) :
    ∀ (t : Nat), t ≤ k → ∀ (r c : Fin (2 ^ k)), ∃ r' c' : Fin (2 ^ k),
      transposePow2Stages k t M r c = M r' c' ∧
      (∀ j < t, r'.val.testBit j = c.val.testBit j ∧ c'.val.testBit j = r.val.testBit j) ∧
      (∀ j, t ≤ j → r'.val.testBit j = r.val.testBit j ∧ c'.val.testBit j = c.val.testBit j)
  | 0, _, r, c => ⟨r, c, rfl, fun _ hj => by omega, fun _ _ => ⟨rfl, rfl⟩⟩
  | t + 1, htk, r, c => by
    have hlt : t < k := by omega
    unfold transposePow2Stages swapBitStage; simp only [hlt, ↓reduceDIte]
    by_cases heq : r.val.testBit t = c.val.testBit t
    · simp only [heq, beq_self_eq_true, ↓reduceIte]
      obtain ⟨r', c', hM, hlo, hhi⟩ := swapBitStage_invariant k M t (by omega) r c
      refine ⟨r', c', hM, fun j hj => ?_, fun j hj => hhi j (by omega)⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjt | rfl
      · exact hlo j hjt
      · have ⟨hr, hc⟩ := hhi j (Nat.le_refl j); exact ⟨hr.trans heq, hc.trans heq.symm⟩
    · have hbeq : (r.val.testBit t == c.val.testBit t) = false := by cases hr : r.val.testBit t <;> cases hc : c.val.testBit t <;> simp_all
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      let r1 : Fin (2 ^ k) := ⟨r.val ^^^ (1 <<< t), xor_pow2_lt r.isLt hlt⟩
      let c1 : Fin (2 ^ k) := ⟨c.val ^^^ (1 <<< t), xor_pow2_lt c.isLt hlt⟩
      have hr1 : ∀ j, r1.val.testBit j = if j = t then c.val.testBit t else r.val.testBit j := fun _ => swapBit_row_testBit heq
      have hc1 : ∀ j, c1.val.testBit j = if j = t then r.val.testBit t else c.val.testBit j := fun _ => swapBit_row_testBit (Ne.symm heq)
      obtain ⟨r', c', hM, hlo, hhi⟩ := swapBitStage_invariant k M t (by omega) r1 c1
      refine ⟨r', c', hM, fun j hj => ?_, fun j hj => ?_⟩
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjt | rfl
        · have ⟨hr, hc⟩ := hlo j hjt; simp only [hr1, hc1, Nat.ne_of_lt hjt, ↓reduceIte] at hr hc; exact ⟨hr, hc⟩
        · have ⟨hr, hc⟩ := hhi j (Nat.le_refl j); simp only [hr1, hc1, ↓reduceIte] at hr hc; exact ⟨hr, hc⟩
      · have ⟨hr, hc⟩ := hhi j (by omega); simp only [hr1, hc1, show j ≠ t by omega, ↓reduceIte] at hr hc; exact ⟨hr, hc⟩

private theorem fin_eq_of_testBit_lt {k : Nat} {a b : Fin (2 ^ k)} (h : ∀ j < k, a.val.testBit j = b.val.testBit j) : a = b := by
  apply Fin.ext; apply Nat.eq_of_testBit_eq; intro j
  by_cases hj : j < k
  · exact h j hj
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hj))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hj)))]

theorem transposePow2_entry_eq {α : Type} (k : Nat) (M : Fin (2 ^ k) → Fin (2 ^ k) → α) (r c : Fin (2 ^ k)) :
    transposePow2 k M r c = M c r := by
  obtain ⟨r', c', hM, hlo, _⟩ := swapBitStage_invariant k M k (Nat.le_refl k) r c
  rw [transposePow2, hM, fin_eq_of_testBit_lt (fun j hj => (hlo j hj).1), fin_eq_of_testBit_lt (fun j hj => (hlo j hj).2)]

theorem transposePow2_involutive {α : Type} (k : Nat) (M : Fin (2 ^ k) → Fin (2 ^ k) → α) :
    transposePow2 k (transposePow2 k M) = M := by funext r c; rw [transposePow2_entry_eq, transposePow2_entry_eq]

theorem transpose4x4_involutive {α : Type} (M : Fin 4 → Fin 4 → α) : transpose4x4 (transpose4x4 M) = M := transposePow2_involutive 2 M
theorem transpose8x8_involutive {α : Type} (M : Fin 8 → Fin 8 → α) : transpose8x8 (transpose8x8 M) = M := transposePow2_involutive 3 M

theorem doubleFoldBV_transposePow2 (op : IntRedOp) (bw k : Nat) (M : Fin (2 ^ k) → Fin (2 ^ k) → BitVec bw) :
    doubleFoldBV op bw (2 ^ k) (2 ^ k)
      (fun i j => if hi : i < 2 ^ k then if hj : j < 2 ^ k then transposePow2 k M ⟨i, hi⟩ ⟨j, hj⟩ else op.ident bw else op.ident bw) =
    doubleFoldBV op bw (2 ^ k) (2 ^ k)
      (fun i j => if hi : i < 2 ^ k then if hj : j < 2 ^ k then M ⟨i, hi⟩ ⟨j, hj⟩ else op.ident bw else op.ident bw) := by
  rw [doubleFoldBV_transpose]; congr 1; funext i j
  by_cases hi : i < 2 ^ k <;> by_cases hj : j < 2 ^ k <;> simp [hi, hj, transposePow2_entry_eq]

end AIRLean.Prove
