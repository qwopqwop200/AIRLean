import AIRLean.Sem.FloatProof2

/-!
# The Apple layer of `Sem.Float` against IEEE operations

Each executable function of the Apple float layer equals a specification built from the IEEE
model (`FloatSpec`, `Float.Model.UnpackedFloat`) and the flush-to-zero `flushU`, bit for bit:

* `unpack_flush`: `flush` makes a subnormal a zero of its sign (`flushU`).
* `key_compare`: the integer `key` orders non-NaN patterns as `UnpackedFloat.compare` does
  (`-0 = +0`); hence `fcmp_eq`, `minmax_eq`, `fmax3_eq`, `fmedian3_eq`, `clamp_eq`,
  `saturate_eq` against specifications that compare the flushed values in IEEE order and return
  the unflushed operand.
* `roundBf_bfOf`: `roundBf` (bfloat16 rounded through binary32, a binary32 zero or subnormal
  becoming a bfloat16 zero) is `bfOf` of the two IEEE roundings; hence `cvtR_bf`, `fcvt_eq`,
  `fpext_eq`, `fptrunc_eq`, `convertF_eq`.
* `ofIntR_all`: integer to float for every 64-bit magnitude (the top bit is folded into a
  sticky bit); `ofIntR_rndFor`, `itof_eq`.
* `roundInt_eq`, `roundOp_eq`: floor, ceil, trunc, rint and round against the integer rounded
  in the mode.
-/

namespace AIRLean.Sem.FloatProof.Apple
open Float.Model Float.Model.UnpackedFloat
open AIRLean.IR (FKind FCmp)
open AIRLean.Sem.Float
open AIRLean.Sem.FloatSpec (fmt)
open AIRLean.Sem.FloatProof

/-! ## Order -/

theorem cmp_of (a b : Nat) (o : Ordering) (hl : a < b → o = .lt) (he : a = b → o = .eq)
    (hg : b < a → o = .gt) : compare a b = o := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · rw [hl h]; exact Nat.compare_eq_lt.2 h
  · rw [he h]; exact Nat.compare_eq_eq.2 h
  · rw [hg h]; exact Nat.compare_eq_gt.2 h

/-- A canonical finite value `m * 2^(min + t)` has the magnitude bits `t * B + m`, and the
lexicographic order on exponent and significand is the order of the magnitudes. -/
theorem lex (t₁ t₂ m₁ m₂ B : Nat) (mn : Int) (h₁ : m₁ < 2 * B) (h₂ : m₂ < 2 * B)
    (n₁ : 0 < t₁ → B ≤ m₁) (n₂ : 0 < t₂ → B ≤ m₂) :
    (compare (mn + t₁) (mn + t₂)).then (compare m₁ m₂) =
      compare (t₁ * B + m₁) (t₂ * B + m₂) := by
  rcases Nat.lt_trichotomy t₁ t₂ with h | h | h
  · rw [Int.compare_eq_lt.2 (by omega)]
    have := Nat.mul_le_mul_right B (show t₁ + 1 ≤ t₂ by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    exact (Nat.compare_eq_lt.2 (by omega)).symm
  · subst h
    rw [Int.compare_eq_eq.2 rfl]
    exact (cmp_of _ _ _ (fun h => Nat.compare_eq_lt.2 (by omega))
      (fun h => Nat.compare_eq_eq.2 (by omega)) (fun h => Nat.compare_eq_gt.2 (by omega))).symm
  · rw [Int.compare_eq_gt.2 (by omega)]
    have := Nat.mul_le_mul_right B (show t₂ + 1 ≤ t₁ by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    exact (Nat.compare_eq_gt.2 (by omega)).symm

theorem cmp_sub (K a b : Nat) (ha : a ≤ K) (hb : b ≤ K) :
    compare (K - a) (K - b) = (compare a b).swap := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · rw [Nat.compare_eq_lt.2 h]; exact Nat.compare_eq_gt.2 (by omega)
  · rw [Nat.compare_eq_eq.2 h]; exact Nat.compare_eq_eq.2 (by omega)
  · rw [Nat.compare_eq_gt.2 h]; exact Nat.compare_eq_lt.2 (by omega)

/-- A non-NaN value of format `f` with sign `s` whose magnitude bits are `g`. -/
def Rep (f : Format) (s : Sign) (u : UnpackedFloat) (g : Nat) : Prop :=
  (u = .infinity s ∧ g = infN f) ∨ (u = .zero s ∧ g = 0) ∨
  (∃ (t m : Nat) (h : 0 < m), u = .finite s m (f.minExponent + t) h ∧
    g = t * 2 ^ f.mantissaBitsWithoutImplicit + m ∧ m < 2 * 2 ^ f.mantissaBitsWithoutImplicit ∧
    (0 < t → 2 ^ f.mantissaBitsWithoutImplicit ≤ m) ∧ g < infN f)

/-- The total order the executable `key` implements, on sign and magnitude bits. -/
def kv (s : Sign) (g : Nat) : Nat := if s = .negative then 2 ^ 63 - g else 2 ^ 63 + g

theorem compare_rep {f : Format} {s₁ s₂ : Sign} {u₁ u₂ : UnpackedFloat} {g₁ g₂ : Nat}
    (hI : infN f < 2 ^ 63) (r₁ : Rep f s₁ u₁ g₁) (r₂ : Rep f s₂ u₂ g₂) :
    UnpackedFloat.compare u₁ u₂ = some (compare (kv s₁ g₁) (kv s₂ g₂)) := by
  have hI0 : 0 < infN f := Nat.mul_pos (by have := two_le_pow_eb f; omega) (Nat.two_pow_pos _)
  rcases r₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨t₁, m₁, h₁, rfl, rfl, a₁, b₁, c₁⟩ <;>
    rcases r₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨t₂, m₂, h₂, rfl, rfl, a₂, b₂, c₂⟩ <;>
  cases s₁ <;> cases s₂ <;>
  simp only [UnpackedFloat.compare, kv, Option.some.injEq, reduceCtorEq, ite_true, ite_false,
    Nat.sub_zero, Nat.add_zero] <;>
  first
  | exact (cmp_of _ _ _ (fun _ => by first | rfl | (exfalso; omega))
      (fun _ => by first | rfl | (exfalso; omega))
      (fun _ => by first | rfl | (exfalso; omega))).symm
  | rw [lex _ _ _ _ _ _ a₁ a₂ b₁ b₂, cmp_sub _ _ _ (by omega) (by omega)]
  | (rw [lex _ _ _ _ _ _ a₁ a₂ b₁ b₂]
     exact cmp_of _ _ _ (fun h => Nat.compare_eq_lt.2 (by omega))
      (fun h => Nat.compare_eq_eq.2 (by omega)) (fun h => Nat.compare_eq_gt.2 (by omega)))

/-- The value is NaN. -/
def isNaNU : UnpackedFloat → Bool
  | .notANumber => true
  | _ => false

section pattern
variable {k : FKind} (hk : Fits k) (b : UInt64) (hb : b.toNat < 2 ^ k.bits)
include hk hb

/-- Every non-NaN bit pattern is a `Rep` of its sign and magnitude bits. -/
theorem rep_of (hn : isNaN k b = false) :
    Rep (fmt k) (fS (fmt k) b.toNat) (FloatSpec.unpack k b) (b &&& absMask k).toNat := by
  obtain ⟨-, -, hA, -⟩ := fields hk b
  have hx : b.toNat < 2 ^ (fmt k).numBits := by rw [← hk.bits]; exact hb
  have hcl := classify hk b hb
  have hd : FloatSpec.unpack k b = decode (fmt k) b.toNat := unpack_decode _ _ hx
  rw [hA, hd]
  rw [hd] at hcl
  generalize fmt k = f at hcl ⊢
  have hE : fE f b.toNat < 2 ^ f.exponentBits := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hM : fM f b.toNat < 2 ^ f.mantissaBitsWithoutImplicit := Nat.mod_lt _ (Nat.two_pow_pos _)
  have h4 := two_le_pow_eb f
  have hB := Nat.two_pow_pos f.mantissaBitsWithoutImplicit
  unfold Rep
  simp only [decode] at hcl ⊢
  by_cases h1 : fE f b.toNat = 2 ^ f.exponentBits - 1
  · by_cases h2 : fM f b.toNat = 0
    · left; simp [h1, h2, infN]
    · exfalso; simp [h1, h2, hn] at hcl
  · by_cases h2 : fE f b.toNat = 0
    · have h0 : ¬ (0 = 2 ^ f.exponentBits - 1) := by omega
      by_cases h3 : fM f b.toNat = 0
      · right; left; simp [h2, h3, h0]
      · right; right
        simp only [h2, h3, h0, ite_false, dite_true, dite_false]
        refine ⟨0, fM f b.toNat, Nat.pos_of_ne_zero h3, by simp, by simp, by omega, by simp, ?_⟩
        have : 2 ^ f.mantissaBitsWithoutImplicit ≤ infN f := by
          simp only [infN]; exact Nat.le_mul_of_pos_left _ (by omega)
        omega
    · right; right
      simp only [h1, h2, ite_false, dite_false]
      have : (fE f b.toNat + 1) * 2 ^ f.mantissaBitsWithoutImplicit ≤
          (2 ^ f.exponentBits - 1) * 2 ^ f.mantissaBitsWithoutImplicit :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      refine ⟨fE f b.toNat - 1, 2 ^ f.mantissaBitsWithoutImplicit + fM f b.toNat, by omega,
        by simp only [UnpackedFloat.finite.injEq, true_and]; omega, ?_, by omega, by omega, ?_⟩
      · rw [Nat.sub_mul, Nat.one_mul]
        have : 2 ^ f.mantissaBitsWithoutImplicit ≤
            fE f b.toNat * 2 ^ f.mantissaBitsWithoutImplicit :=
          Nat.le_mul_of_pos_left _ (by omega)
        omega
      · simp only [infN]; omega

omit hb in
/-- The executable `key` is `kv` of the sign and the magnitude bits. -/
theorem key_toNat : (key k b).toNat = kv (fS (fmt k) b.toNat) (b &&& absMask k).toNat := by
  have hA : (b &&& absMask k).toNat < 2 ^ 63 := by
    have h1 : (b &&& absMask k).toNat ≤ (absMask k).toNat := by
      rw [UInt64.toNat_and]; exact Nat.and_le_right
    have ⟨hp, heb⟩ := hk.small
    have h2 : (fmt k).mantissaBitsWithoutImplicit + (fmt k).exponentBits ≤ 63 := by
      simp [Format.mantissaBits] at hp; omega
    rw [hk.abs, Nat.shiftLeft_zero] at h1
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) h2
    omega
  simp only [key, neg_eq hk b, kv]
  generalize b &&& absMask k = m at hA ⊢
  cases fS (fmt k) b.toNat
  · simp only [decide_true, ite_true]
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; simp
  · simp only [reduceCtorEq, decide_false, Bool.false_eq_true, ite_false]
    rw [UInt64.toNat_add]; simp; omega

theorem isNaN_eq : isNaN k b = isNaNU (FloatSpec.unpack k b) := by
  rcases classify hk b hb with ⟨hu, hn, -⟩ | ⟨hu, hn, -⟩ | ⟨hu, hn, -⟩ |
    ⟨_, _, _, hu, hn, -⟩ <;> rw [hu, hn] <;> rfl

end pattern

/-- The IEEE comparison of two non-NaN values is the comparison of their executable keys. -/
theorem key_compare {k : FKind} (hk : Fits k) (a b : UInt64) (ha : a.toNat < 2 ^ k.bits)
    (hb : b.toNat < 2 ^ k.bits) (na : isNaN k a = false) (nb : isNaN k b = false) :
    UnpackedFloat.compare (FloatSpec.unpack k a) (FloatSpec.unpack k b) =
      some (compare (key k a).toNat (key k b).toNat) := by
  rw [key_toNat hk, key_toNat hk]
  exact compare_rep (bounds hk).2.1 (rep_of hk a ha na) (rep_of hk b hb nb)

/-! ## Flush to zero -/

/-- Flush to zero on values: a subnormal value (canonical, significand below the implicit bit)
becomes a zero of its sign. -/
def flushU (f : Format) : UnpackedFloat → UnpackedFloat
  | .finite s m e h => if m < 2 ^ f.mantissaBitsWithoutImplicit then .zero s else .finite s m e h
  | u => u

section flush
variable {k : FKind} (hk : Fits k) (b : UInt64) (hb : b.toNat < 2 ^ k.bits)
include hk hb

theorem unpack_flush : FloatSpec.unpack k (flush k b) = flushU (fmt k) (FloatSpec.unpack k b) := by
  obtain ⟨hF, hI, -, -⟩ := fields hk b
  have hx : b.toNat < 2 ^ (fmt k).numBits := by rw [← hk.bits]; exact hb
  have hB := Nat.two_pow_pos (fmt k).mantissaBitsWithoutImplicit
  have pSub : isSub k b = decide (fE (fmt k) b.toNat = 0 ∧ fM (fmt k) b.toNat ≠ 0) := by
    have z1 : (b &&& infBits k == 0) = decide (fE (fmt k) b.toNat = 0) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← UInt64.toNat_inj, hI]
      simp only [UInt64.toNat_zero, Nat.mul_eq_zero]; omega
    have z2 : (b &&& fracMask k != 0) = decide (fM (fmt k) b.toNat ≠ 0) := by
      rw [Bool.eq_iff_iff, bne_iff_ne, ne_eq, decide_eq_true_iff, ← UInt64.toNat_inj, hF]; simp
    simp only [isSub, z1, z2, Bool.decide_and]
  have h4 := two_le_pow_eb (fmt k)
  unfold flush
  rw [pSub]
  simp only [FloatSpec.unpack]
  rw [unpack_decode _ _ hx]
  by_cases hs : fE (fmt k) b.toNat = 0 ∧ fM (fmt k) b.toNat ≠ 0
  · simp only [decide_eq_true hs, ite_true]
    have hsb := uand_mask b (signBit k) _ _ hk.sign
    generalize hn : (fmt k).mantissaBitsWithoutImplicit + (fmt k).exponentBits = n at hsb
    have hc := Nat.mod_lt (b.toNat >>> n) (show 0 < 2 ^ 1 by decide)
    generalize hcd : b.toNat >>> n % 2 ^ 1 = c at hsb hc
    have hy : (b &&& signBit k).toNat < 2 ^ (fmt k).numBits := by
      rw [UInt64.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_left hx
    rw [unpack_decode _ _ hy, hsb]
    have hP : 2 ^ n = 2 ^ (fmt k).mantissaBitsWithoutImplicit * 2 ^ (fmt k).exponentBits := by
      rw [← hn, Nat.pow_add]
    have e1 : fM (fmt k) (c <<< n) = 0 := by
      simp only [fM, Nat.shiftLeft_eq, hP, ← Nat.mul_assoc]
      rw [Nat.mul_right_comm]; exact Nat.mul_mod_left _ _
    have e2 : fE (fmt k) (c <<< n) = 0 := by
      simp only [fE, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, hP]
      rw [← Nat.mul_assoc, Nat.mul_right_comm, Nat.mul_div_cancel _ hB]
      exact Nat.mul_mod_left _ _
    have e3 : fS (fmt k) (c <<< n) = fS (fmt k) b.toNat := by
      simp only [fS, hn, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
        Nat.mul_div_cancel _ (Nat.two_pow_pos n)]
      rw [Nat.mod_eq_of_lt hc, ← hcd, Nat.shiftRight_eq_div_pow]
    have h0 : ¬ (0 = 2 ^ (fmt k).exponentBits - 1) := by omega
    simp only [decode, e1, e2, e3, h0, hs.1, hs.2, ite_false, dite_true, dite_false, flushU,
      ite_true, Nat.mod_lt _ hB]
  · simp only [decide_eq_false hs, Bool.false_eq_true, ite_false]
    rw [unpack_decode _ _ hx]
    simp only [decode]
    split
    · split <;> rfl
    · split
      · rename_i h2
        have : fM (fmt k) b.toNat = 0 := by omega
        simp [this, flushU]
      · simp only [flushU]
        exact (ite_eq_right_iff.2 (fun h => absurd h (by omega))).symm

end flush

section fz
variable {k : FKind} (hk : Fits k) (ftz : Bool) (b : UInt64) (hb : b.toNat < 2 ^ k.bits)
include hk hb

theorem isNaN_fz32 : isNaN k (fz32 k ftz b) = isNaN k b := by
  rw [isNaN_eq hk _ (fz32_lt ftz b hb), isNaN_eq hk b hb]
  unfold fz32; split
  · rw [unpack_flush hk b hb]
    cases FloatSpec.unpack k b with
    | finite s m e h => simp only [flushU]; split <;> rfl
    | _ => rfl
  · rfl

end fz

/-! ## Comparisons, min and max -/

/-- The IEEE comparison of two values, flushed when `ftz` (as `fcmp` and `fmin` see them). -/
def cmpF (k : FKind) (ftz : Bool) (a b : UInt64) : Option Ordering :=
  UnpackedFloat.compare (FloatSpec.unpack k (fz32 k ftz a)) (FloatSpec.unpack k (fz32 k ftz b))

theorem cmpF_key {k : FKind} (hk : Fits k) (ftz : Bool) (a b : UInt64) (ha : a.toNat < 2 ^ k.bits)
    (hb : b.toNat < 2 ^ k.bits) (na : isNaN k a = false) (nb : isNaN k b = false) :
    cmpF k ftz a b = some (compare (key k (fz32 k ftz a)).toNat (key k (fz32 k ftz b)).toNat) :=
  key_compare hk _ _ (fz32_lt ftz a ha) (fz32_lt ftz b hb) (by rw [isNaN_fz32 hk ftz a ha, na])
    (by rw [isNaN_fz32 hk ftz b hb, nb])

/-- `fmin` / `fmax` from IEEE comparison: a NaN operand loses (both NaN: the second), the flushed
values are compared, the chosen operand is returned unflushed, a tie gives the second operand
(`tieFirst`: the first). -/
def minmaxSpec (isMax tieFirst : Bool) (k : FKind) (ftz : Bool) (a b : UInt64) : UInt64 :=
  if isNaNU (FloatSpec.unpack k a) then b else if isNaNU (FloatSpec.unpack k b) then a else
  match cmpF k ftz a b with
  | some .eq => if tieFirst then a else b
  | some .gt => if isMax then a else b
  | _ => if isMax then b else a

theorem minmax_eq (isMax tieFirst : Bool) {k : FKind} (hk : Fits k) (ftz : Bool) (a b : UInt64)
    (ha : a.toNat < 2 ^ k.bits) (hb : b.toNat < 2 ^ k.bits) :
    minmax isMax tieFirst k ftz a b = minmaxSpec isMax tieFirst k ftz a b := by
  unfold minmax minmaxSpec
  rw [← isNaN_eq hk a ha, ← isNaN_eq hk b hb]
  cases na : isNaN k a
  · cases nb : isNaN k b
    · simp only [Bool.false_eq_true, ite_false]
      rw [cmpF_key hk ftz a b ha hb na nb]
      generalize key k (fz32 k ftz a) = x
      generalize key k (fz32 k ftz b) = y
      rcases Nat.lt_trichotomy x.toNat y.toNat with h | h | h
      · simp [Nat.compare_eq_lt.2 h, UInt64.lt_iff_toNat_lt, h, ← UInt64.toNat_inj,
          Nat.ne_of_lt h, Nat.not_lt_of_gt h]
      · simp [UInt64.lt_iff_toNat_lt, h, ← UInt64.toNat_inj]
      · simp [Nat.compare_eq_gt.2 h, UInt64.lt_iff_toNat_lt, h, ← UInt64.toNat_inj,
          Nat.ne_of_gt h, Nat.not_lt_of_gt h]
    · simp
  · simp

theorem minmax_lt (isMax tieFirst : Bool) (k : FKind) (ftz : Bool) (a b : UInt64) (n : Nat)
    (ha : a.toNat < n) (hb : b.toNat < n) : (minmax isMax tieFirst k ftz a b).toNat < n := by
  unfold minmax; dsimp only; repeat' (first | assumption | split)

/-- `fmax3` / `fmin3`. -/
def fmax3Spec (isMax : Bool) (k : FKind) (ftz : Bool) (a b c : UInt64) : UInt64 :=
  minmaxSpec isMax false k ftz (minmaxSpec isMax false k ftz a b) c

/-- `fmedian3`. -/
def fmedian3Spec (k : FKind) (ftz : Bool) (a b c : UInt64) : UInt64 :=
  minmaxSpec false true k ftz (minmaxSpec true false k ftz a b)
    (minmaxSpec true true k ftz (minmaxSpec false false k ftz a b) c)

/-- `clamp` (not a saturate). -/
def clampSpec (k : FKind) (ftz : Bool) (x lo hi : UInt64) : UInt64 :=
  minmaxSpec false false k ftz (minmaxSpec true false k ftz x lo) hi

section three
variable {k : FKind} (hk : Fits k) (ftz : Bool) (a b c : UInt64) (ha : a.toNat < 2 ^ k.bits)
  (hb : b.toNat < 2 ^ k.bits) (hc : c.toNat < 2 ^ k.bits)
include hk ha hb hc

theorem fmax3_eq (isMax : Bool) : fmax3 isMax k ftz a b c = fmax3Spec isMax k ftz a b c := by
  unfold fmax3 fmax3Spec
  rw [← minmax_eq _ _ hk _ _ _ ha hb,
    ← minmax_eq _ _ hk _ _ _ (minmax_lt _ _ _ _ _ _ _ ha hb) hc]

theorem fmedian3_eq : fmedian3 k ftz a b c = fmedian3Spec k ftz a b c := by
  unfold fmedian3 fmedian3Spec
  rw [← minmax_eq _ _ hk _ _ _ ha hb, ← minmax_eq _ _ hk _ _ _ ha hb,
    ← minmax_eq _ _ hk _ _ _ (minmax_lt _ _ _ _ _ _ _ ha hb) hc,
    ← minmax_eq _ _ hk _ _ _ (minmax_lt _ _ _ _ _ _ _ ha hb)
      (minmax_lt _ _ _ _ _ _ _ (minmax_lt _ _ _ _ _ _ _ ha hb) hc)]

theorem clamp_eq : clamp k ftz a b c = clampSpec k ftz a b c := by
  unfold clamp clampSpec
  rw [← minmax_eq _ _ hk _ _ _ ha hb,
    ← minmax_eq _ _ hk _ _ _ (minmax_lt _ _ _ _ _ _ _ ha hb) hc]

end three

/-- `fcmp` from IEEE comparison of the flushed values; unordered when one is NaN. -/
def fcmpSpec (p : FCmp) (k : FKind) (ftz : Bool) (a b : UInt64) : Bool :=
  let x := FloatSpec.unpack k (fz32 k ftz a)
  let y := FloatSpec.unpack k (fz32 k ftz b)
  let un := isNaNU x || isNaNU y
  match p with
  | .false => false
  | .true => true
  | .oeq => x.beq y
  | .ogt => y.lt x
  | .oge => y.le x
  | .olt => x.lt y
  | .ole => x.le y
  | .one => x.lt y || y.lt x
  | .ord => !un
  | .ueq => un || x.beq y
  | .ugt => un || y.lt x
  | .uge => un || y.le x
  | .ult => un || x.lt y
  | .ule => un || x.le y
  | .une => un || !x.beq y
  | .uno => un

theorem compare_nan_left (y : UnpackedFloat) : UnpackedFloat.compare .notANumber y = none := rfl
theorem compare_nan_right (x : UnpackedFloat) : UnpackedFloat.compare x .notANumber = none := by
  cases x <;> rfl

theorem fcmp_eq (p : FCmp) {k : FKind} (hk : Fits k) (ftz : Bool) (a b : UInt64)
    (ha : a.toNat < 2 ^ k.bits) (hb : b.toNat < 2 ^ k.bits) :
    fcmp p k ftz a b = fcmpSpec p k ftz a b := by
  have ha' := fz32_lt ftz a ha
  have hb' := fz32_lt ftz b hb
  unfold fcmp fcmpSpec
  simp only
  have hc := cmpF_key hk ftz a b ha hb
  unfold cmpF at hc
  rw [← isNaN_eq hk _ ha', ← isNaN_eq hk _ hb', isNaN_fz32 hk ftz a ha, isNaN_fz32 hk ftz b hb]
    at *
  unfold UnpackedFloat.lt UnpackedFloat.le UnpackedFloat.beq
  cases na : isNaN k a
  · cases nb : isNaN k b
    · have hc1 := hc na nb
      have hc2 : UnpackedFloat.compare (FloatSpec.unpack k (fz32 k ftz b))
          (FloatSpec.unpack k (fz32 k ftz a)) =
          some (compare (key k (fz32 k ftz b)).toNat (key k (fz32 k ftz a)).toNat) :=
        key_compare hk _ _ hb' ha' (by rw [isNaN_fz32 hk ftz b hb, nb])
          (by rw [isNaN_fz32 hk ftz a ha, na])
      rw [hc1, hc2]
      generalize key k (fz32 k ftz a) = x
      generalize key k (fz32 k ftz b) = y
      rcases Nat.lt_trichotomy x.toNat y.toNat with h | h | h
      · cases p <;> simp [Nat.compare_eq_lt.2 h, Nat.compare_eq_gt.2 h, UInt64.lt_iff_toNat_lt,
          UInt64.le_iff_toNat_le, h, ← UInt64.toNat_inj, Nat.ne_of_lt h, Nat.not_lt_of_gt h,
          Nat.le_of_lt h, Nat.not_le_of_gt h]
      · cases p <;> simp [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, h, ← UInt64.toNat_inj]
      · cases p <;> simp [Nat.compare_eq_lt.2 h, Nat.compare_eq_gt.2 h, UInt64.lt_iff_toNat_lt,
          UInt64.le_iff_toNat_le, h, ← UInt64.toNat_inj, Nat.ne_of_gt h, Nat.not_lt_of_gt h,
          Nat.le_of_lt h, Nat.not_le_of_gt h]
    · have : FloatSpec.unpack k (fz32 k ftz b) = .notANumber := by
        have h := isNaN_eq hk _ hb'
        rw [isNaN_fz32 hk ftz b hb, nb] at h
        revert h; cases FloatSpec.unpack k (fz32 k ftz b) <;> simp [isNaNU]
      rw [this]
      cases p <;> simp [compare_nan_left, compare_nan_right]
  · have : FloatSpec.unpack k (fz32 k ftz a) = .notANumber := by
      have h := isNaN_eq hk _ ha'
      rw [isNaN_fz32 hk ftz a ha, na] at h
      revert h; cases FloatSpec.unpack k (fz32 k ftz a) <;> simp [isNaNU]
    rw [this]
    cases p <;> simp [compare_nan_left, compare_nan_right]

/-- `saturate`: NaN and every value `≤ 0` give `+0`, values above one give one, others are
returned (flushed when `ftz`). -/
def saturateSpec (k : FKind) (ftz : Bool) (x : UInt64) : UInt64 :=
  if isNaNU (FloatSpec.unpack k x) then 0 else
  let z := fz32 k ftz x
  if (FloatSpec.unpack k z).le (.zero .positive) then 0
  else if (FloatSpec.unpack k (one k)).lt (FloatSpec.unpack k z) then one k else z

theorem one_ok (k : FKind) : (one k).toNat < 2 ^ k.bits ∧ isNaN k (one k) = false := by
  cases k <;> decide

theorem saturate_eq {k : FKind} (hk : Fits k) (ftz : Bool) (x : UInt64)
    (hx : x.toNat < 2 ^ k.bits) : saturate k ftz x = saturateSpec k ftz x := by
  unfold saturate saturateSpec
  rw [← isNaN_eq hk x hx]
  cases nx : isNaN k x
  · simp only [Bool.false_eq_true, ite_false]
    have hz := fz32_lt ftz x hx
    have nz : isNaN k (fz32 k ftz x) = false := by rw [isNaN_fz32 hk ftz x hx, nx]
    have hle : (neg k (fz32 k ftz x) || isZero k (fz32 k ftz x)) =
        (FloatSpec.unpack k (fz32 k ftz x)).le (.zero .positive) := by
      rw [neg_eq hk]
      rcases classify hk _ hz with ⟨-, hn, -⟩ | ⟨hu, -, -, hz0⟩ | ⟨hu, -, -, hz0, -⟩ |
        ⟨_, _, _, hu, -, -, hz0, -⟩
      · rw [nz] at hn; cases hn
      all_goals
        rw [hu, hz0]
        cases fS (fmt k) (fz32 k ftz x).toNat <;> rfl
    have hlt : (key k (one k) < key k (fz32 k ftz x)) =
        (FloatSpec.unpack k (one k)).lt (FloatSpec.unpack k (fz32 k ftz x)) := by
      unfold UnpackedFloat.lt
      rw [key_compare hk _ _ (one_ok k).1 hz (one_ok k).2 nz]
      generalize key k (one k) = p
      generalize key k (fz32 k ftz x) = q
      rcases Nat.lt_trichotomy p.toNat q.toNat with h | h | h
      · simp [Nat.compare_eq_lt.2 h, UInt64.lt_iff_toNat_lt, h]
      · simp [UInt64.lt_iff_toNat_lt, h]
      · simp [Nat.compare_eq_gt.2 h, UInt64.lt_iff_toNat_lt, Nat.not_lt_of_gt h]
    simp only [hle, hlt]
  · simp

/-! ## bfloat16 rounding through binary32 -/

/-- `roundG` returns the sign bit plus at most the infinity pattern. -/
theorem roundG_sgn (p : Nat) (em : Int) (inf sb : UInt64) (ng : Bool) (m : UInt64) (e : Int)
    (st : Bool) : ∃ X : UInt64, X.toNat ≤ inf.toNat ∧
      roundG p em inf sb ng m e st = (if ng then sb else 0) + X := by
  unfold roundG
  dsimp only
  split
  · exact ⟨0, by simp, by simp⟩
  split
  · exact ⟨0, by simp, by simp⟩
  split
  · exact ⟨inf, Nat.le_refl _, rfl⟩
  split
  · exact ⟨inf, Nat.le_refl _, rfl⟩
  · rename_i h
    exact ⟨_, by rw [GE.ge, UInt64.le_iff_toNat_le] at h; omega, rfl⟩

/-- The bfloat16 zero of a binary32 rounding's sign is its top half's sign bit. -/
theorem zeroOf_bf (ng : Bool) (m : UInt64) (e : Int) (st : Bool) :
    (roundE .float ng m e st >>> 16) &&& 0x8000 = zeroOf .bfloat ng := by
  obtain ⟨X, hX, h⟩ := roundG_sgn (prec .float) (emin .float) (infBits .float) (signBit .float)
    ng m e st
  rw [roundE, h]
  have hX' : X.toNat ≤ 0x7F800000 := hX
  apply UInt64.toNat_inj.1
  rw [UInt64.toNat_and, show (0x8000 : UInt64).toNat = (2 ^ 1 - 1) <<< 15 from rfl, and_mask]
  simp only [UInt64.toNat_shiftRight, UInt64.toNat_add, zeroOf, signBit]
  cases ng <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;>
    simp only [UInt64.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.reduceMod,
      Nat.reducePow] <;> omega

/-- `roundBf` is `bfOf` of the binary32 and the bfloat16 roundings. -/
theorem roundBf_bfOf (ng : Bool) (m : UInt64) (e : Int) (st : Bool) :
    roundBf ng m e st = bfOf (roundE .float ng m e st) (roundE .bfloat ng m e st) := by
  unfold roundBf bfOf
  rw [zeroOf_bf]

/-! ## Conversions -/

/-- Conversion of the IEEE specification into format `ko`; bfloat16 through binary32. -/
def cvtS (k ko : FKind) (a : UInt64) : UInt64 :=
  if ko = .bfloat then bfOf (FloatSpec.cvt k .float a) (FloatSpec.cvt k .bfloat a)
  else FloatSpec.cvt k ko a

theorem cvtR_bf (k : FKind) (a : UInt64) (ha : a.toNat < 2 ^ k.bits) :
    cvtR k .bfloat roundBf a = bfOf (FloatSpec.cvt k .float a) (FloatSpec.cvt k .bfloat a) := by
  rw [← cvt_eq k _ a ha, ← cvt_eq k _ a ha]
  unfold cvtR
  split
  · decide
  split
  · rename_i h1 h2; cases neg k a <;> decide
  · exact roundBf_bfOf _ _ _ _

theorem cvtR_rndFor (k ko : FKind) (a : UInt64) (ha : a.toNat < 2 ^ k.bits) :
    cvtR k ko (rndFor ko) a = cvtS k ko a := by
  cases ko
  · exact cvt_eq k _ a ha
  · exact cvtR_bf k a ha
  · exact cvt_eq k _ a ha
  · exact cvt_eq k _ a ha

/-- Float to float conversion: the input flushed when `fzi`, IEEE conversion (bfloat16 through
binary32), the result flushed when `fzo`. -/
theorem fcvt_eq (k ko : FKind) (fzi fzo : Bool) (a : UInt64) (ha : a.toNat < 2 ^ k.bits) :
    fcvt k ko fzi fzo a =
      (let r := cvtS k ko (if fzi then flush k a else a); if fzo then flush ko r else r) := by
  unfold fcvt
  dsimp only
  rw [cvtR_rndFor k ko _ (by split; exact flush_lt a ha; exact ha)]

/-- `fpext`: float flushes its input. -/
theorem fpext_eq (k ko : FKind) (ftz : Bool) (a : UInt64) (ha : a.toNat < 2 ^ k.bits) :
    fpext k ko ftz a = cvtS k ko (if ftz && k == .float then flush k a else a) := by
  unfold fpext; rw [fcvt_eq k ko _ _ a ha]; rfl

/-- `fptrunc` and `air.convert` between floats: float flushes input and result. -/
theorem fptrunc_eq (k ko : FKind) (ftz : Bool) (a : UInt64) (ha : a.toNat < 2 ^ k.bits) :
    fptrunc k ko ftz a =
      (let r := cvtS k ko (if ftz && k == .float then flush k a else a)
       if ftz && ko == .float then flush ko r else r) := by
  unfold fptrunc; rw [fcvt_eq k ko _ _ a ha]

theorem convertF_eq (k ko : FKind) (ftz : Bool) (a : UInt64) (ha : a.toNat < 2 ^ k.bits) :
    convertF k ko ftz a =
      ⟨(let r := cvtS k ko (if ftz && k == .float then flush k a else a)
        if ftz && ko == .float then flush ko r else r), ko == .double && isNaN k a⟩ := by
  unfold convertF; rw [fptrunc_eq k ko ftz a ha]

/-! ## Integer to float -/

/-- `sitofp` / `uitofp` of every 64-bit magnitude (the top bit is folded into a sticky bit). -/
theorem ofIntR_all (k : FKind) (ng : Bool) (mag : UInt64) :
    ofIntR (roundE k) ng mag =
      FloatSpec.ofInt k (if ng then -(mag.toNat : Int) else mag.toNat) := by
  by_cases hm : mag.toNat < 2 ^ 63
  · exact ofInt_eq k ng mag hm
  have hk := fits k
  obtain ⟨-, -, hp, heb⟩ := bounds hk
  have hge : mag ≥ 0x8000000000000000 := by
    rw [GE.ge, UInt64.le_iff_toNat_le]; simp; omega
  have hlt := mag.toNat_lt
  have hh : (mag >>> 1).toNat = mag.toNat / 2 := by
    simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have hodd : (mag &&& 1 != 0) = decide (mag.toNat % 2 = 1) := by
    rw [Bool.eq_iff_iff, bne_iff_ne, ne_eq, decide_eq_true_iff, ← UInt64.toNat_inj,
      UInt64.toNat_and, UInt64.toNat_one, Nat.and_one_is_mod]; simp
  -- the specification: `round` of the magnitude
  have hspec : FloatSpec.ofInt k (if ng then -(mag.toNat : Int) else mag.toNat) =
      (rneN (fmt k) (sOf ng) mag.toNat 0).toUInt64 := by
    simp only [FloatSpec.ofInt, UnpackedFloat.ofInt, normalize, FloatSpec.pack]
    cases ng
    · have : compare (mag.toNat : Int) 0 = .gt := by rw [Int.compare_eq_gt]; omega
      simp only [Bool.false_eq_true, ite_false, this, Int.toNat_natCast]
      rw [round_pack _ _ _ _ (by omega)]; rfl
    · have : compare (-(mag.toNat : Int)) 0 = .lt := by rw [Int.compare_eq_lt]; omega
      simp only [ite_true, this, Int.neg_neg, Int.toNat_natCast]
      rw [round_pack _ _ _ _ (by omega)]; rfl
  rw [hspec]
  apply eq_of_toNat
  simp only [ofIntR, ite_eq_left hge, hodd]
  have h62 : 62 ≤ (mag >>> 1).toNat.log2 := (Nat.le_log2 (by omega)).2 (by rw [hh]; omega)
  by_cases h1 : mag.toNat % 2 = 1
  · simp only [h1, decide_true]
    rw [roundE_sticky hk ng _ 1 (by omega) (by omega) (by unfold qN; omega), hh]
    congr 1 <;> omega
  · simp only [h1, decide_false]
    rw [roundE_eq hk, roundG_toNat _ _ _ _ (by omega) hp heb, hh,
      ← rneN_scale (fmt k) _ (mag.toNat / 2) 1 1]
    congr 1 <;> omega

/-- Integer to float in the format, bfloat16 through binary32. -/
def ofS (ko : FKind) (n : Int) : UInt64 :=
  if ko = .bfloat then bfOf (FloatSpec.ofInt .float n) (FloatSpec.ofInt .bfloat n)
  else FloatSpec.ofInt ko n

theorem ofIntR_rndFor (ko : FKind) (ng : Bool) (mag : UInt64) :
    ofIntR (rndFor ko) ng mag = ofS ko (if ng then -(mag.toNat : Int) else mag.toNat) := by
  cases ko
  · exact ofIntR_all _ ng mag
  · simp only [ofS, ↓reduceIte]
    rw [← ofIntR_all, ← ofIntR_all]
    show ofIntR roundBf ng mag = _
    unfold ofIntR; split <;> exact roundBf_bfOf _ _ _ _
  · exact ofIntR_all _ ng mag
  · exact ofIntR_all _ ng mag

/-- `sitofp`, `uitofp`, `air.convert` to float: the IEEE conversion of the integer value; the
half results that Apple GPUs round differently are marked approximate, as in the code. -/
theorem itof_eq (signed : Bool) (w : Nat) (ko : FKind) (x : UInt64) :
    itof signed w ko x =
      (let ng := signed && (x >>> (w - 1).toUInt64) &&& 1 == 1
       let mag := if ng then (0 - x) &&& mask w else x
       if signed && w == 64 && ko == .half && 65504 < mag && mag < 65520 then
         ⟨infOf .half ng, true⟩
       else ⟨ofS ko (if ng then -(mag.toNat : Int) else mag.toNat), false⟩) := by
  unfold itof
  simp only [ofIntR_rndFor]

/-! ## Rounding to an integral value -/

/-- Whether the integer part `I` of a value with sign `s`, dropped part `r` and half unit `h`
rounds up in magnitude. -/
def upS (mode : RMode) (s : Sign) (I r h : Nat) : Bool :=
  match mode with
  | .trunc => false
  | .floor => decide (s = .negative) && decide (r ≠ 0)
  | .ceil => !decide (s = .negative) && decide (r ≠ 0)
  | .rint => decide (r > h) || (decide (r = h) && decide (I % 2 = 1))
  | .away => decide (r ≥ h)

/-- `floor`, `ceil`, `trunc`, `rint`, `round` of a non-NaN value: the integer rounded as the mode
says, as a float of the format (a zero keeps the sign, except `round`'s, which is `+0`). -/
def roundIntS (mode : RMode) (k : FKind) (a : UInt64) : UInt64 :=
  match FloatSpec.unpack k a with
  | .finite s m e _ =>
    if 0 ≤ e then a else
    let n := (-e).toNat
    let I := m / 2 ^ n
    let R := if upS mode s I (m % 2 ^ n) (2 ^ (n - 1)) then I + 1 else I
    if R = 0 then (if mode == .away then 0 else FloatSpec.pack k (.zero s))
    else FloatSpec.ofInt k (if s = .negative then -(R : Int) else R)
  | .zero _ => if mode == .away then 0 else a
  | _ => a

theorem zeroOf_eq {k : FKind} (hk : Fits k) (s : Sign) :
    zeroOf k (decide (s = .negative)) = FloatSpec.pack k (.zero s) := by
  have := sgn_toNat hk s
  simp only [FloatSpec.pack, UnpackedFloat.pack, packedZero_toNat, zeroOf, hk.sgnN]
  cases s <;> simp [sgnN]

theorem emin_neg (k : FKind) : emin k < 0 := by cases k <;> decide

theorem pow_toNat (j : Nat) (hj : j < 64) : ((1 : UInt64) <<< j.toUInt64).toNat = 2 ^ j := by
  simp only [UInt64.toNat_shiftLeft, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.shiftLeft_eq,
    UInt64.toNat_one]
  rw [Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega), Nat.mod_eq_of_lt hj, Nat.one_mul,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hj)]

/-- The integer part, dropped part and half unit the executable computes, as numbers. -/
theorem int_parts (M : UInt64) (n : Nat) (hm : M.toNat < 2 ^ 53) :
    (if n ≥ 64 then 0 else M >>> n.toUInt64).toNat = M.toNat / 2 ^ n ∧
    (if n ≥ 64 then M else M &&& ((1 <<< n.toUInt64) - 1)).toNat = M.toNat % 2 ^ n := by
  by_cases h64 : n ≥ 64
  · have h1 : M.toNat < 2 ^ n :=
      Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega))
    simp only [h64, ite_true, Nat.div_eq_of_lt h1, Nat.mod_eq_of_lt h1, UInt64.toNat_zero]
    exact ⟨trivial, trivial⟩
  · simp only [h64, ite_false]
    have hp1 : (1 : UInt64) ≤ (1 : UInt64) <<< n.toUInt64 := by
      rw [UInt64.le_iff_toNat_le, pow_toNat n (by omega)]; exact Nat.one_le_two_pow
    refine ⟨?_, ?_⟩
    · simp only [UInt64.toNat_shiftRight, Nat.toUInt64_eq, UInt64.toNat_ofNat',
        Nat.shiftRight_eq_div_pow]
      rw [Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show n < 64 by omega)]
    · rw [UInt64.toNat_and, UInt64.toNat_sub_of_le _ _ hp1, pow_toNat n (by omega)]
      simp [Nat.and_two_pow_sub_one_eq_mod]

/-- The bit pattern of a zero. -/
theorem zero_self {k : FKind} (hk : Fits k) (a : UInt64) (ha : a.toNat < 2 ^ k.bits)
    (hz : isZero k a = true) : a = zeroOf k (decide (fS (fmt k) a.toNat = .negative)) := by
  have hx : a.toNat < 2 ^ (fmt k).numBits := by rw [← hk.bits]; exact ha
  obtain ⟨-, -, hA, -⟩ := fields hk a
  simp only [isZero, beq_iff_eq, ← UInt64.toNat_inj, hA, UInt64.toNat_zero] at hz
  have h2 := bits_decomp _ _ hx
  rw [hz, Nat.add_zero] at h2
  rw [zeroOf_eq hk]
  simp only [FloatSpec.pack, UnpackedFloat.pack, packedZero_toNat, ← h2]
  simp

/-- The tail of `roundInt`: the rounded integer as a float. -/
theorem roundInt_tail {k : FKind} (s : Sign) (c up : Bool) (Iu : UInt64) (I : Nat)
    (hI : Iu.toNat = I) (h53 : I < 2 ^ 53) :
    (if (if up then Iu + 1 else Iu) == 0 then (if c then 0 else zeroOf k (decide (s = .negative)))
      else roundE k (decide (s = .negative)) (if up then Iu + 1 else Iu) 0 false) =
    (if (if up then I + 1 else I) = 0 then (if c then 0 else FloatSpec.pack k (.zero s))
      else FloatSpec.ofInt k (if s = .negative then -(((if up then I + 1 else I) : Nat) : Int)
        else (((if up then I + 1 else I) : Nat) : Int))) := by
  have hR : (if up then Iu + 1 else Iu).toNat = (if up then I + 1 else I) := by
    cases up
    · simp [hI]
    · simp only [ite_true, UInt64.toNat_add, UInt64.toNat_one, hI]; omega
  have hN : (if up then I + 1 else I) < 2 ^ 63 := by split <;> omega
  generalize (if up then Iu + 1 else Iu) = R at hR ⊢
  generalize (if up then I + 1 else I) = N at hR hN ⊢
  by_cases h0 : N = 0
  · have : R = 0 := UInt64.toNat_inj.1 (by rw [hR, h0]; rfl)
    simp only [this, h0, beq_self_eq_true, ite_true, zeroOf_eq (fits k)]
  · have : (R == 0) = false := by
      rw [Bool.eq_false_iff, ne_eq, beq_iff_eq, ← UInt64.toNat_inj, hR]; simpa using h0
    simp only [this, h0, Bool.false_eq_true, ite_false]
    have h := ofInt_eq k (decide (s = .negative)) R (by omega)
    have hne : (R != 0) = true := by simpa using this
    simp only [ofIntR, show ¬ (R ≥ 0x8000000000000000) by
      rw [GE.ge, UInt64.le_iff_toNat_le]; simp; omega, ite_false, hne, Bool.and_true] at h
    rw [h, hR]
    cases s <;> rfl

theorem roundInt_eq (mode : RMode) {k : FKind} (hk : Fits k) (a : UInt64)
    (ha : a.toNat < 2 ^ k.bits) (hn : isNaN k a = false) (hi : isInf k a = false) :
    roundInt mode k a = roundIntS mode k a := by
  have hp := (bounds hk).2.2.1
  unfold roundInt roundIntS
  rw [neg_eq hk a]
  rcases classify hk a ha with ⟨-, hn', -⟩ | ⟨-, -, hi', -⟩ | ⟨hu, -, -, hz, hm⟩ |
    ⟨m, e, h, hu, -, -, -, hm, he, hc, -⟩
  · rw [hn] at hn'; cases hn'
  · rw [hi] at hi'; cases hi'
  · -- a zero: the integer part and the dropped part are zero
    have ha0 := zero_self hk a ha hz
    have he : expo k a = emin k := by
      obtain ⟨-, hI, hA, -⟩ := fields hk a
      simp only [isZero, beq_iff_eq, ← UInt64.toNat_inj, hA, UInt64.toNat_zero] at hz
      have hB := Nat.two_pow_pos (fmt k).mantissaBitsWithoutImplicit
      have : ((a &&& infBits k) >>> (prec k - 1).toUInt64).toNat = 0 := by
        rw [UInt64.toNat_shiftRight, hI]
        have : fE (fmt k) a.toNat * 2 ^ (fmt k).mantissaBitsWithoutImplicit = 0 := by omega
        simp [this]
      simp [expo, this]
    rw [hu, he]
    dsimp only
    rw [← ha0, show mant k a = 0 from UInt64.toNat_inj.1 hm]
    have := emin_neg k
    simp only [show (emin k ≥ 0) = False by simp; omega, ite_false]
    generalize (-emin k).toNat = n
    have hz := int_parts 0 n (by simp)
    simp only [UInt64.toNat_zero, Nat.zero_div, Nat.zero_mod] at hz
    generalize (if n ≥ 64 then 0 else (0 : UInt64) >>> n.toUInt64) = Iu at hz ⊢
    generalize (if n ≥ 64 then 0 else (0 : UInt64) &&& (((1 : UInt64) <<< n.toUInt64) - 1)) = Ru
      at hz ⊢
    have hI : Iu = 0 := UInt64.toNat_inj.1 hz.1
    have hR : Ru = 0 := UInt64.toNat_inj.1 hz.2
    subst hI hR
    have hH : (0 : UInt64) <
        (if n ≥ 64 then (0xFFFFFFFFFFFFFFFF : UInt64) else 1 <<< (n - 1).toUInt64) := by
      split
      · decide
      · rw [UInt64.lt_iff_toNat_lt, pow_toNat _ (by omega)]; exact Nat.two_pow_pos _
    generalize (if n ≥ 64 then 0xFFFFFFFFFFFFFFFF else (1 : UInt64) <<< (n - 1).toUInt64) = Hu
      at hH ⊢
    have h2 : ¬ (0 : UInt64) ≥ Hu := fun h => by
      rw [GE.ge, UInt64.le_iff_toNat_le] at h; rw [UInt64.lt_iff_toNat_lt] at hH; simp at h; omega
    have h3 : ¬ Hu < 0 := fun h => by rw [UInt64.lt_iff_toNat_lt] at h; simp at h
    cases mode <;> simp [h2, h3, GT.gt]
  · -- a finite value `m * 2 ^ e`
    have hm53 : m < 2 ^ 53 := canon_lt hp hc
    rw [hu]
    dsimp only
    rw [he]
    by_cases h0 : 0 ≤ e
    · simp only [show (e ≥ 0) = True by simp; omega, ite_true]
    simp only [show (e ≥ 0) = False by simp; omega, ite_false]
    generalize (-e).toNat = n
    obtain ⟨hI, hR⟩ := int_parts (mant k a) n (by omega)
    rw [hm] at hI hR
    generalize (if n ≥ 64 then 0 else mant k a >>> n.toUInt64) = Iu at hI ⊢
    generalize (if n ≥ 64 then mant k a else mant k a &&& ((1 <<< n.toUInt64) - 1)) = Ru at hR ⊢
    have hH : (if n ≥ 64 then 0xFFFFFFFFFFFFFFFF else (1 : UInt64) <<< (n - 1).toUInt64).toNat =
        if n ≥ 64 then 2 ^ 64 - 1 else 2 ^ (n - 1) := by
      split
      · rfl
      · exact pow_toNat _ (by omega)
    have hbig : n ≥ 64 → m % 2 ^ n < 2 ^ (n - 1) := fun h => by
      have : 2 ^ 63 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have := Nat.mod_le m (2 ^ n); omega
    have hlt : Ru.toNat < (if n ≥ 64 then 2 ^ 64 - 1 else 2 ^ (n - 1)) ↔
        m % 2 ^ n < 2 ^ (n - 1) := by
      rw [hR]; split
      · have := hbig (by assumption); have := Nat.mod_le m (2 ^ n); omega
      · exact Iff.rfl
    have heq : Ru.toNat = (if n ≥ 64 then 2 ^ 64 - 1 else 2 ^ (n - 1)) ↔
        m % 2 ^ n = 2 ^ (n - 1) := by
      rw [hR]; split
      · have := hbig (by assumption); have := Nat.mod_le m (2 ^ n); omega
      · exact Iff.rfl
    generalize (if n ≥ 64 then 0xFFFFFFFFFFFFFFFF else (1 : UInt64) <<< (n - 1).toUInt64) = Hu
      at hH ⊢
    rw [← hH] at hlt heq
    have b1 : (Ru != 0) = decide (m % 2 ^ n ≠ 0) := by
      rw [Bool.eq_iff_iff, bne_iff_ne, ne_eq, decide_eq_true_iff, ← UInt64.toNat_inj, hR]; simp
    have b2 : decide (Ru > Hu) = decide (m % 2 ^ n > 2 ^ (n - 1)) := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, GT.gt, UInt64.lt_iff_toNat_lt]
      omega
    have b3 : (Ru == Hu) = decide (m % 2 ^ n = 2 ^ (n - 1)) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← UInt64.toNat_inj]; exact heq
    have b4 : decide (Ru ≥ Hu) = decide (m % 2 ^ n ≥ 2 ^ (n - 1)) := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, GE.ge, UInt64.le_iff_toNat_le]
      omega
    have b5 : (Iu &&& 1 == 1) = decide (m / 2 ^ n % 2 = 1) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← UInt64.toNat_inj, UInt64.toNat_and,
        UInt64.toNat_one, Nat.and_one_is_mod, hI]
    have hI53 : m / 2 ^ n < 2 ^ 53 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hm53
    cases mode <;> simp only [upS, b1, b2, b3, b4, b5] <;> exact roundInt_tail _ _ _ Iu _ hI hI53

/-- The value is an infinity. -/
def isInfU : UnpackedFloat → Bool
  | .infinity _ => true
  | _ => false

theorem isInf_eq {k : FKind} (hk : Fits k) (b : UInt64) (hb : b.toNat < 2 ^ k.bits) :
    isInf k b = isInfU (FloatSpec.unpack k b) := by
  rcases classify hk b hb with ⟨hu, -, hi, -⟩ | ⟨hu, -, hi, -⟩ | ⟨hu, -, hi, -⟩ |
    ⟨_, _, _, hu, -, hi, -⟩ <;> rw [hu, hi] <;> rfl

/-- `floor`, `ceil`, `trunc`, `rint`, `round` with their NaN rule: the input flushed when `ftz`,
infinities kept, finite values rounded by `roundIntS`. -/
def roundOpS (mode : RMode) (keepNaN : Bool) (k : FKind) (ftz : Bool) (a : UInt64) : FRes :=
  if isNaNU (FloatSpec.unpack k a) then
    ⟨if keepNaN then a else FloatSpec.pack k .notANumber, k == .double && !keepNaN⟩ else
  let z := fz32 k ftz a
  if isInfU (FloatSpec.unpack k z) then ⟨z, false⟩ else ⟨roundIntS mode k z, false⟩

theorem roundOp_eq (mode : RMode) (keepNaN : Bool) {k : FKind} (hk : Fits k) (ftz : Bool)
    (a : UInt64) (ha : a.toNat < 2 ^ k.bits) :
    roundOp mode keepNaN k ftz a = roundOpS mode keepNaN k ftz a := by
  have hz := fz32_lt ftz a ha
  unfold roundOp roundOpS
  dsimp only
  rw [← isNaN_eq hk a ha, ← isInf_eq hk _ hz, ← qnan_eq hk]
  cases na : isNaN k a
  · simp only [Bool.false_eq_true, ite_false]
    cases ni : isInf k (fz32 k ftz a)
    · simp only [Bool.false_eq_true, ite_false]
      rw [roundInt_eq mode hk _ hz (by rw [isNaN_fz32 hk ftz a ha, na]) ni]
    · rfl
  · rfl

end AIRLean.Sem.FloatProof.Apple
