import AIRLean.Prove.Fold

/-!
# Nested 2D `BitVec` reductions and log-depth interleave matrix transpose

Extends `AIRLean.Prove.Fold` with:
1. **Nested 2D `BitVec` reductions (`doubleFoldBV`)** modeled on F* `Fold.Nested.fst`:
   proves exact bit-for-bit equality under loop interchange (`doubleFoldBV_transpose`) for all
   9 exact associative-commutative `IntRedOp` operations at arbitrary bit width `w : Nat`.
2. **Log-depth interleave-network matrix transpose** modeled on HACL* `Transpose.fst`:
   defines the `k`-stage bit-swap butterfly interleave network (`swapBitStage`, `transposePow2`),
   instantiates `transpose4x4` (2 stages) and `transpose8x8` (3 stages), and provides generic
   `transposeWxW` with kernel-checked entry correctness (`transpose_entry_eq`), involution
   (`transpose_transpose_id`), and 2D-reduction invariance (`doubleFoldBV_transposePow2`).

All definitions are total (0 `partial def`, 0 `sorry`, standard 3 axioms only).
-/

namespace AIRLean.Prove

/-! ## Nested 2D exact `BitVec` reductions (F* `Fold.Nested.fst`) -/

/-- Exact `IntRedOp` reduction over indices `0, 1, ..., n - 1` at bit width `w`,
seeded with the two-sided identity `op.ident w`. -/
def foldBVRange (op : IntRedOp) (w : Nat) : Nat → (Nat → BitVec w) → BitVec w
  | 0, _ => op.ident w
  | n + 1, f => op.eval (foldBVRange op w n f) (f n)

/-- Nested 2D exact `BitVec w` reduction over `0 ≤ i < m` (outer) and `0 ≤ j < n` (inner). -/
def doubleFoldBV (op : IntRedOp) (w m n : Nat) (f : Nat → Nat → BitVec w) : BitVec w :=
  foldBVRange op w m (fun i => foldBVRange op w n (fun j => f i j))

/-- Folding `op.ident w` over any range yields `op.ident w`. -/
theorem foldBVRange_ident (op : IntRedOp) (w : Nat) :
    ∀ n : Nat, foldBVRange op w n (fun _ => op.ident w) = op.ident w
  | 0 => rfl
  | n + 1 => by
    simp only [foldBVRange, foldBVRange_ident op w n, op.eval_ident_right]

/-- Pointwise `op.eval` distributes out of `foldBVRange` for every `IntRedOp` and bit width `w`. -/
theorem foldBVRange_eval (op : IntRedOp) (w : Nat) :
    ∀ (n : Nat) (f g : Nat → BitVec w),
      foldBVRange op w n (fun i => op.eval (f i) (g i)) =
        op.eval (foldBVRange op w n f) (foldBVRange op w n g)
  | 0, _, _ => by
    simp only [foldBVRange, op.eval_ident_left]
  | n + 1, f, g => by
    simp only [foldBVRange]
    rw [foldBVRange_eval op w n f g]
    let a := foldBVRange op w n f
    let b := foldBVRange op w n g
    let x := f n
    let y := g n
    change op.eval (op.eval a b) (op.eval x y) = op.eval (op.eval a x) (op.eval b y)
    rw [op.eval_assoc a b (op.eval x y),
        ← op.eval_assoc b x y,
        op.eval_comm b x,
        op.eval_assoc x b y,
        ← op.eval_assoc a x (op.eval b y)]

/-- `foldBVRange` agrees with flat `foldBV` over `(List.range n).map f`. -/
theorem foldBVRange_eq_foldBV_range (op : IntRedOp) (w : Nat) :
    ∀ (n : Nat) (f : Nat → BitVec w),
      foldBVRange op w n f = foldBV op (op.ident w) ((List.range n).map f)
  | 0, _ => rfl
  | n + 1, f => by
    rw [foldBVRange, List.range_succ, List.map_append, List.map_singleton,
        foldBV_append, foldBVRange_eq_foldBV_range op w n f]
    simp only [foldBV, op.eval_ident_left]

/-- **Exact 2D loop-interchange equivalence (`Fold.Nested.fst`)**:
swapping outer and inner reduction loops produces the bit-for-bit identical `BitVec w` result
for all 9 `IntRedOp`s and every bit width `w` and dimensions `m, n`. -/
theorem doubleFoldBV_transpose (op : IntRedOp) (w m n : Nat) (f : Nat → Nat → BitVec w) :
    doubleFoldBV op w m n f = doubleFoldBV op w n m (fun j i => f i j) := by
  induction m with
  | zero =>
    unfold doubleFoldBV
    simp only [foldBVRange, foldBVRange_ident]
  | succ m ih =>
    unfold doubleFoldBV at ih ⊢
    simp only [foldBVRange]
    rw [ih, ← foldBVRange_eval op w n (fun j => foldBVRange op w m (fun i => f i j)) (fun j => f m j)]

/-- `doubleFoldBV` equals flat `foldBV` over the row-major flattened 2D grid. -/
theorem doubleFoldBV_eq_foldBV_flatten (op : IntRedOp) (w m n : Nat)
    (f : Nat → Nat → BitVec w) :
    doubleFoldBV op w m n f =
      foldBV op (op.ident w) ((List.range m).flatMap (fun i => (List.range n).map (fun j => f i j))) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold doubleFoldBV at ih ⊢
    simp only [foldBVRange]
    rw [ih, List.range_succ, List.flatMap_append, List.flatMap_singleton,
        foldBV_append, foldBVRange_eq_foldBV_range]

/-! ## Log-depth interleave-network matrix transpose (HACL* `Transpose.fst`) -/

/-- Flipping bit `s < k` of a natural number `< 2^k` stays `< 2^k`. -/
private theorem xor_pow2_lt {x k s : Nat} (hx : x < 2 ^ k) (hs : s < k) :
    x ^^^ (1 <<< s) < 2 ^ k := by
  have hpow : 1 <<< s = 2 ^ s := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hpow]
  have hlt : 2 ^ s < 2 ^ k := Nat.pow_lt_pow_right (by omega) hs
  exact Nat.xor_lt_two_pow hx hlt

private theorem testBit_one_shiftLeft (s j : Nat) :
    (1 <<< s).testBit j = decide (j = s) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  by_cases h : j = s
  · subst h; simp
  · have h' : s ≠ j := Ne.symm h
    simp [h, h']

/-- One stage `s` of the log-depth interleave / butterfly transpose network on a `2^k × 2^k`
matrix: swaps bit `s` between row and column indices (corresponding to SIMD `trn1`/`trn2`
interleaving at lane width `2^s`). -/
def swapBitStage {α : Type} (k s : Nat) (M : Fin (2 ^ k) → Fin (2 ^ k) → α) :
    Fin (2 ^ k) → Fin (2 ^ k) → α :=
  fun r c =>
    if hs : s < k then
      if r.val.testBit s == c.val.testBit s then
        M r c
      else
        M ⟨r.val ^^^ (1 <<< s), xor_pow2_lt r.isLt hs⟩
          ⟨c.val ^^^ (1 <<< s), xor_pow2_lt c.isLt hs⟩
    else
      M r c

/-- Run the first `t` stages (`s = 0, 1, ..., t - 1`) of the log-depth interleave network. -/
def transposePow2Stages {α : Type} (k : Nat) :
    Nat → (Fin (2 ^ k) → Fin (2 ^ k) → α) → (Fin (2 ^ k) → Fin (2 ^ k) → α)
  | 0, M => M
  | t + 1, M => swapBitStage k t (transposePow2Stages k t M)

/-- Log-depth (`k = log2 N` stages) interleave-network transpose of a `2^k × 2^k` matrix. -/
def transposePow2 {α : Type} (k : Nat) (M : Fin (2 ^ k) → Fin (2 ^ k) → α) :
    Fin (2 ^ k) → Fin (2 ^ k) → α :=
  transposePow2Stages k k M

/-- 2-stage interleave-network transpose for `4 × 4` matrices (`2^2 × 2^2`). -/
def transpose4x4 {α : Type} (M : Fin 4 → Fin 4 → α) : Fin 4 → Fin 4 → α :=
  transposePow2 2 M

/-- 3-stage interleave-network transpose for `8 × 8` matrices (`2^3 × 2^3`). -/
def transpose8x8 {α : Type} (M : Fin 8 → Fin 8 → α) : Fin 8 → Fin 8 → α :=
  transposePow2 3 M

/-- Generic `w × w` matrix transpose: runs the log-depth `k`-stage interleave network whenever
`w = 2 ^ k` (including `4 × 4` and `8 × 8`), and direct coordinate swap for arbitrary widths `w`. -/
def transposeWxW {α : Type} (w : Nat) (M : Fin w → Fin w → α) : Fin w → Fin w → α :=
  if h : w = 2 ^ Nat.log2 w then
    let M' : Fin (2 ^ Nat.log2 w) → Fin (2 ^ Nat.log2 w) → α :=
      fun r c => M (r.cast h.symm) (c.cast h.symm)
    let T' := transposePow2 (Nat.log2 w) M'
    fun r c => T' (r.cast h) (c.cast h)
  else
    fun r c => M c r

/-- Swap bit `s` between `r` and `c` when `r.testBit s ≠ c.testBit s`. -/
private theorem swapBit_row_testBit {r c s j : Nat} (hne : r.testBit s ≠ c.testBit s) :
    (r ^^^ (1 <<< s)).testBit j = if j = s then c.testBit s else r.testBit j := by
  rw [Nat.testBit_xor, testBit_one_shiftLeft]
  by_cases hj : j = s
  · subst hj
    simp only [decide_true, ↓reduceIte, Bool.bne_true]
    cases hr : r.testBit j <;> cases hc : c.testBit j <;> simp_all
  · simp [hj]

private theorem swapBitStage_invariant {α : Type} (k : Nat) (M : Fin (2 ^ k) → Fin (2 ^ k) → α) :
    ∀ (t : Nat), t ≤ k →
      ∀ (r c : Fin (2 ^ k)),
        ∃ r' c' : Fin (2 ^ k),
          transposePow2Stages k t M r c = M r' c' ∧
          (∀ j < t, r'.val.testBit j = c.val.testBit j ∧ c'.val.testBit j = r.val.testBit j) ∧
          (∀ j, t ≤ j → r'.val.testBit j = r.val.testBit j ∧ c'.val.testBit j = c.val.testBit j)
  | 0, _, r, c => by
    refine ⟨r, c, rfl, fun j hj => by omega, fun j _ => ⟨rfl, rfl⟩⟩
  | t + 1, htk, r, c => by
    have hlt : t < k := by omega
    have hle : t ≤ k := by omega
    unfold transposePow2Stages swapBitStage
    simp only [hlt, ↓reduceDIte]
    by_cases heq : r.val.testBit t = c.val.testBit t
    · simp only [heq, beq_self_eq_true, ↓reduceIte]
      obtain ⟨r', c', hM, hlo, hhi⟩ := swapBitStage_invariant k M t hle r c
      refine ⟨r', c', hM, fun j hj => ?_, fun j hj => hhi j (by omega)⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjt | rfl
      · exact hlo j hjt
      · have ⟨hr, hc⟩ := hhi j (Nat.le_refl j)
        exact ⟨hr.trans heq, hc.trans heq.symm⟩
    · have hbeq : (r.val.testBit t == c.val.testBit t) = false := by
        cases hr : r.val.testBit t <;> cases hc : c.val.testBit t <;> simp_all
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      let r1 : Fin (2 ^ k) := ⟨r.val ^^^ (1 <<< t), xor_pow2_lt r.isLt hlt⟩
      let c1 : Fin (2 ^ k) := ⟨c.val ^^^ (1 <<< t), xor_pow2_lt c.isLt hlt⟩
      obtain ⟨r', c', hM, hlo, hhi⟩ := swapBitStage_invariant k M t hle r1 c1
      refine ⟨r', c', hM, fun j hj => ?_, fun j hj => ?_⟩
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjt | rfl
        · have ⟨hr, hc⟩ := hlo j hjt
          have hne' : c.val.testBit t ≠ r.val.testBit t := Ne.symm heq
          have hr1 : r1.val.testBit j = r.val.testBit j := by
            have := swapBit_row_testBit (j := j) heq
            simp only [Nat.ne_of_lt hjt, ↓reduceIte] at this
            exact this
          have hc1 : c1.val.testBit j = c.val.testBit j := by
            have := swapBit_row_testBit (j := j) hne'
            simp only [Nat.ne_of_lt hjt, ↓reduceIte] at this
            exact this
          exact ⟨hr.trans hc1, hc.trans hr1⟩
        · have ⟨hr, hc⟩ := hhi j (Nat.le_refl j)
          have hne' : c.val.testBit j ≠ r.val.testBit j := Ne.symm heq
          have hr1 : r1.val.testBit j = c.val.testBit j := by
            have hsw := swapBit_row_testBit (j := j) heq
            simp only [↓reduceIte] at hsw
            exact hsw
          have hc1 : c1.val.testBit j = r.val.testBit j := by
            have hsw := swapBit_row_testBit (j := j) hne'
            simp only [↓reduceIte] at hsw
            exact hsw
          exact ⟨hr.trans hr1, hc.trans hc1⟩
      · have ⟨hr, hc⟩ := hhi j (by omega)
        have hne' : c.val.testBit t ≠ r.val.testBit t := Ne.symm heq
        have hjne : j ≠ t := by omega
        have hr1 : r1.val.testBit j = r.val.testBit j := by
          have := swapBit_row_testBit (j := j) heq
          simp only [hjne, ↓reduceIte] at this
          exact this
        have hc1 : c1.val.testBit j = c.val.testBit j := by
          have := swapBit_row_testBit (j := j) hne'
          simp only [hjne, ↓reduceIte] at this
          exact this
        exact ⟨hr.trans hr1, hc.trans hc1⟩

/-- **Correctness of the `k`-stage log-depth interleave transpose network**:
every entry `(r, c)` of `transposePow2 k M` equals `M c r`. -/
theorem transposePow2_entry_eq {α : Type} (k : Nat) (M : Fin (2 ^ k) → Fin (2 ^ k) → α)
    (r c : Fin (2 ^ k)) :
    transposePow2 k M r c = M c r := by
  obtain ⟨r', c', hM, hlo, _⟩ := swapBitStage_invariant k M k (Nat.le_refl k) r c
  have hr' : r' = c := by
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < k
    · exact (hlo j hj).1
    · have hge : k ≤ j := Nat.le_of_not_lt hj
      have h1 : r'.val < 2 ^ j := Nat.lt_of_lt_of_le r'.isLt (Nat.pow_le_pow_right (by omega) hge)
      have h2 : c.val < 2 ^ j := Nat.lt_of_lt_of_le c.isLt (Nat.pow_le_pow_right (by omega) hge)
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  have hc' : c' = r := by
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < k
    · exact (hlo j hj).2
    · have hge : k ≤ j := Nat.le_of_not_lt hj
      have h1 : c'.val < 2 ^ j := Nat.lt_of_lt_of_le c'.isLt (Nat.pow_le_pow_right (by omega) hge)
      have h2 : r.val < 2 ^ j := Nat.lt_of_lt_of_le r.isLt (Nat.pow_le_pow_right (by omega) hge)
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  unfold transposePow2
  rw [hM, hr', hc']

/-- `transposePow2 k` is an involution (`transpose (transpose M) = M`). -/
theorem transposePow2_involutive {α : Type} (k : Nat) (M : Fin (2 ^ k) → Fin (2 ^ k) → α) :
    transposePow2 k (transposePow2 k M) = M := by
  funext r c
  rw [transposePow2_entry_eq, transposePow2_entry_eq]

/-- Entry-wise correctness of the 2-stage `4 × 4` interleave transpose. -/
theorem transpose4x4_entry_eq {α : Type} (M : Fin 4 → Fin 4 → α) (r c : Fin 4) :
    transpose4x4 M r c = M c r :=
  transposePow2_entry_eq 2 M r c

/-- `transpose4x4` is an involution. -/
theorem transpose4x4_involutive {α : Type} (M : Fin 4 → Fin 4 → α) :
    transpose4x4 (transpose4x4 M) = M :=
  transposePow2_involutive 2 M

/-- Entry-wise correctness of the 3-stage `8 × 8` interleave transpose. -/
theorem transpose8x8_entry_eq {α : Type} (M : Fin 8 → Fin 8 → α) (r c : Fin 8) :
    transpose8x8 M r c = M c r :=
  transposePow2_entry_eq 3 M r c

/-- `transpose8x8` is an involution. -/
theorem transpose8x8_involutive {α : Type} (M : Fin 8 → Fin 8 → α) :
    transpose8x8 (transpose8x8 M) = M :=
  transposePow2_involutive 3 M

/-- **Entry-wise correctness of `transposeWxW`**: for every width `w`, `(transposeWxW w M) r c = M c r`. -/
theorem transpose_entry_eq {α : Type} (w : Nat) (M : Fin w → Fin w → α) (r c : Fin w) :
    transposeWxW w M r c = M c r := by
  unfold transposeWxW
  split
  · next h =>
    dsimp only
    rw [transposePow2_entry_eq]
    rfl
  · rfl

/-- **Involution law (`transpose_transpose_id`)**: `transposeWxW w (transposeWxW w M) = M`. -/
theorem transpose_transpose_id {α : Type} (w : Nat) (M : Fin w → Fin w → α) :
    transposeWxW w (transposeWxW w M) = M := by
  funext r c
  rw [transpose_entry_eq, transpose_entry_eq]

/-- **2D reduction invariance under log-depth interleave transpose**:
reducing a `2^k × 2^k` `BitVec bw` matrix over rows-then-columns yields the exact same
`BitVec bw` before and after `transposePow2 k`. -/
theorem doubleFoldBV_transposePow2 (op : IntRedOp) (bw k : Nat)
    (M : Fin (2 ^ k) → Fin (2 ^ k) → BitVec bw) :
    doubleFoldBV op bw (2 ^ k) (2 ^ k)
      (fun i j =>
        if hi : i < 2 ^ k then
          if hj : j < 2 ^ k then transposePow2 k M ⟨i, hi⟩ ⟨j, hj⟩ else op.ident bw
        else op.ident bw) =
    doubleFoldBV op bw (2 ^ k) (2 ^ k)
      (fun i j =>
        if hi : i < 2 ^ k then
          if hj : j < 2 ^ k then M ⟨i, hi⟩ ⟨j, hj⟩ else op.ident bw
        else op.ident bw) := by
  rw [doubleFoldBV_transpose]
  congr 1
  funext i j
  by_cases hi : i < 2 ^ k <;> by_cases hj : j < 2 ^ k
  · simp only [hi, hj, ↓reduceDIte, transposePow2_entry_eq]
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]

end AIRLean.Prove
