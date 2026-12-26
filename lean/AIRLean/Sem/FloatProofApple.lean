import AIRLean.Sem.FloatProof2

/-!
# The Apple layer of `Sem.Float` against IEEE operations
-/

namespace AIRLean.Sem.FloatProof.Apple
open Float.Model Float.Model.UnpackedFloat
open AIRLean.IR (FKind FCmp)
open AIRLean.Sem.Float
open AIRLean.Sem.FloatSpec (fmt)
open AIRLean.Sem.FloatProof
open AIRLean.Sem.ProofUtil (u64_shl_toNat u64_shr_toNat u64_mask_toNat u64_eq_zero_iff)

theorem cmp_of (a b : Nat) (o : Ordering) (hl : a < b → o = .lt) (he : a = b → o = .eq) (hg : b < a → o = .gt) :
    compare a b = o := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · rw [hl h]; exact Nat.compare_eq_lt.2 h
  · rw [he h]; exact Nat.compare_eq_eq.2 h
  · rw [hg h]; exact Nat.compare_eq_gt.2 h

theorem lex (t₁ t₂ m₁ m₂ B : Nat) (mn : Int) (h₁ : m₁ < 2 * B) (h₂ : m₂ < 2 * B)
    (n₁ : 0 < t₁ → B ≤ m₁) (n₂ : 0 < t₂ → B ≤ m₂) :
    (compare (mn + t₁) (mn + t₂)).then (compare m₁ m₂) = compare (t₁ * B + m₁) (t₂ * B + m₂) := by
  rcases Nat.lt_trichotomy t₁ t₂ with h | h | h
  · rw [Int.compare_eq_lt.2 (by omega)]
    have := Nat.mul_le_mul_right B (show t₁ + 1 ≤ t₂ by omega); rw [Nat.add_mul, Nat.one_mul] at this
    exact (Nat.compare_eq_lt.2 (by omega)).symm
  · subst h; rw [Int.compare_eq_eq.2 rfl]
    exact (cmp_of _ _ _ (fun _ => Nat.compare_eq_lt.2 (by omega)) (fun _ => Nat.compare_eq_eq.2 (by omega))
      (fun _ => Nat.compare_eq_gt.2 (by omega))).symm
  · rw [Int.compare_eq_gt.2 (by omega)]
    have := Nat.mul_le_mul_right B (show t₂ + 1 ≤ t₁ by omega); rw [Nat.add_mul, Nat.one_mul] at this
    exact (Nat.compare_eq_gt.2 (by omega)).symm

theorem cmp_sub (K a b : Nat) (ha : a ≤ K) (hb : b ≤ K) : compare (K - a) (K - b) = (compare a b).swap := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · rw [Nat.compare_eq_lt.2 h]; exact Nat.compare_eq_gt.2 (by omega)
  · rw [Nat.compare_eq_eq.2 h]; exact Nat.compare_eq_eq.2 (by omega)
  · rw [Nat.compare_eq_gt.2 h]; exact Nat.compare_eq_lt.2 (by omega)

def Rep (f : Format) (s : Sign) (u : UnpackedFloat) (g : Nat) : Prop :=
  (u = .infinity s ∧ g = infN f) ∨ (u = .zero s ∧ g = 0) ∨
  (∃ (t m : Nat) (h : 0 < m), u = .finite s m (f.minExponent + t) h ∧
    g = t * 2 ^ f.mantissaBitsWithoutImplicit + m ∧ m < 2 * 2 ^ f.mantissaBitsWithoutImplicit ∧
    (0 < t → 2 ^ f.mantissaBitsWithoutImplicit ≤ m) ∧ g < infN f)

def kv (s : Sign) (g : Nat) : Nat := if s = .negative then 2 ^ 63 - g else 2 ^ 63 + g

theorem compare_rep {f : Format} {s₁ s₂ : Sign} {u₁ u₂ : UnpackedFloat} {g₁ g₂ : Nat}
    (hI : infN f < 2 ^ 63) (r₁ : Rep f s₁ u₁ g₁) (r₂ : Rep f s₂ u₂ g₂) :
    UnpackedFloat.compare u₁ u₂ = some (compare (kv s₁ g₁) (kv s₂ g₂)) := by
  have hI0 : 0 < infN f := Nat.mul_pos (by have := two_le_pow_eb f; omega) (Nat.two_pow_pos _)
  rcases r₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨t₁, m₁, h₁, rfl, rfl, a₁, b₁, c₁⟩ <;>
    rcases r₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨t₂, m₂, h₂, rfl, rfl, a₂, b₂, c₂⟩ <;>
  cases s₁ <;> cases s₂ <;>
  simp only [UnpackedFloat.compare, kv, Option.some.injEq, reduceCtorEq, ite_true, ite_false, Nat.sub_zero, Nat.add_zero] <;>
  first
  | exact (cmp_of _ _ _ (fun _ => by first | rfl | (exfalso; omega))
      (fun _ => by first | rfl | (exfalso; omega)) (fun _ => by first | rfl | (exfalso; omega))).symm
  | rw [lex _ _ _ _ _ _ a₁ a₂ b₁ b₂, cmp_sub _ _ _ (by omega) (by omega)]
  | (rw [lex _ _ _ _ _ _ a₁ a₂ b₁ b₂]
     exact cmp_of _ _ _ (fun _ => Nat.compare_eq_lt.2 (by omega)) (fun _ => Nat.compare_eq_eq.2 (by omega))
       (fun _ => Nat.compare_eq_gt.2 (by omega)))

def isNaNU : UnpackedFloat → Bool | .notANumber => true | _ => false

section pattern
variable {k : FKind} (hk : Fits k) (b : UInt64) (hb : b.toNat < 2 ^ k.bits)
include hk hb

theorem rep_of (hn : isNaN k b = false) :
    Rep (fmt k) (fS (fmt k) b.toNat) (FloatSpec.unpack k b) (b &&& absMask k).toNat := by
  obtain ⟨-, -, hA, -⟩ := fields hk b
  have hx : b.toNat < 2 ^ (fmt k).numBits := by rw [← hk.bits]; exact hb
  have hcl := classify hk b hb; have hd := unpack_decode (fmt k) b.toNat hx
  rw [FloatSpec.unpack, hd]; rw [FloatSpec.unpack, hd] at hcl; rw [hA]; generalize fmt k = f at hcl ⊢
  have hE := Nat.mod_lt (b.toNat >>> f.mantissaBitsWithoutImplicit) (Nat.two_pow_pos f.exponentBits)
  have hM := Nat.mod_lt b.toNat (Nat.two_pow_pos f.mantissaBitsWithoutImplicit)
  have h4 := two_le_pow_eb f; have hB := Nat.two_pow_pos f.mantissaBitsWithoutImplicit
  have hE' : fE f b.toNat < 2 ^ f.exponentBits := hE
  have hM' : fM f b.toNat < 2 ^ f.mantissaBitsWithoutImplicit := hM
  unfold Rep; simp only [decode] at hcl ⊢
  by_cases h1 : fE f b.toNat = 2 ^ f.exponentBits - 1
  · by_cases h2 : fM f b.toNat = 0
    · left; simp [h1, h2, infN]
    · exfalso; simp [h1, h2, hn] at hcl
  · by_cases h2 : fE f b.toNat = 0
    · by_cases h3 : fM f b.toNat = 0
      · right; left; simp [h2, h3, show ¬ (0 = 2 ^ f.exponentBits - 1) by omega]
      · right; right; simp only [h2, h3, show ¬ (0 = 2 ^ f.exponentBits - 1) by omega, ite_false, dite_true, dite_false]
        have : 2 ^ f.mantissaBitsWithoutImplicit ≤ infN f := Nat.le_mul_of_pos_left _ (by omega)
        exact ⟨0, fM f b.toNat, Nat.pos_of_ne_zero h3, by simp, by simp, by omega, by simp, by omega⟩
    · right; right; simp only [h1, h2, ite_false, dite_false]
      have := Nat.mul_le_mul_right (2 ^ f.mantissaBitsWithoutImplicit) (show fE f b.toNat + 1 ≤ 2 ^ f.exponentBits - 1 by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      have := Nat.le_mul_of_pos_left (2 ^ f.mantissaBitsWithoutImplicit) (show 1 ≤ fE f b.toNat by omega)
      refine ⟨fE f b.toNat - 1, 2 ^ f.mantissaBitsWithoutImplicit + fM f b.toNat, by omega,
        by simp only [UnpackedFloat.finite.injEq, true_and]; omega, by rw [Nat.sub_mul, Nat.one_mul]; omega,
        by omega, by omega, by simp only [infN]; omega⟩

omit hb in
theorem key_toNat : (key k b).toNat = kv (fS (fmt k) b.toNat) (b &&& absMask k).toNat := by
  have hA : (b &&& absMask k).toNat < 2 ^ 63 := by
    have h1 : (b &&& absMask k).toNat ≤ (absMask k).toNat := by rw [UInt64.toNat_and]; exact Nat.and_le_right
    have ⟨hp, heb⟩ := hk.small; rw [hk.abs, Nat.shiftLeft_zero] at h1
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show (fmt k).mantissaBitsWithoutImplicit + (fmt k).exponentBits ≤ 63 by simp [Format.mantissaBits] at hp; omega); omega
  simp only [key, neg_eq hk b, kv]; generalize b &&& absMask k = m at hA ⊢
  cases fS (fmt k) b.toNat
  · simp only [decide_true, ite_true]; rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; simp
  · simp only [reduceCtorEq, decide_false, Bool.false_eq_true, ite_false]; rw [UInt64.toNat_add]; simp; omega

theorem isNaN_eq : isNaN k b = isNaNU (FloatSpec.unpack k b) := by
  rcases classify hk b hb with ⟨hu, hn, -⟩ | ⟨hu, hn, -⟩ | ⟨hu, hn, -⟩ | ⟨_, _, _, hu, hn, -⟩ <;> rw [hu, hn] <;> rfl
end pattern

theorem key_compare {k : FKind} (hk : Fits k) (a b : UInt64) (ha : a.toNat < 2 ^ k.bits)
    (hb : b.toNat < 2 ^ k.bits) (na : isNaN k a = false) (nb : isNaN k b = false) :
    UnpackedFloat.compare (FloatSpec.unpack k a) (FloatSpec.unpack k b) =
      some (compare (key k a).toNat (key k b).toNat) := by
  rw [key_toNat hk, key_toNat hk]; exact compare_rep (bounds hk).2.1 (rep_of hk a ha na) (rep_of hk b hb nb)

def flushU (f : Format) : UnpackedFloat → UnpackedFloat
  | .finite s m e h => if m < 2 ^ f.mantissaBitsWithoutImplicit then .zero s else .finite s m e h | u => u

section flush
variable {k : FKind} (hk : Fits k) (b : UInt64) (hb : b.toNat < 2 ^ k.bits)
include hk hb

theorem unpack_flush : FloatSpec.unpack k (flush k b) = flushU (fmt k) (FloatSpec.unpack k b) := by
  obtain ⟨hF, -, -, -⟩ := fields hk b
  have hx : b.toNat < 2 ^ (fmt k).numBits := by rw [← hk.bits]; exact hb
  have hB := Nat.two_pow_pos (fmt k).mantissaBitsWithoutImplicit
  have pSub : isSub k b = decide (fE (fmt k) b.toNat = 0 ∧ fM (fmt k) b.toNat ≠ 0) := by
    simp only [isSub, pInfz hk b, show (b &&& fracMask k != 0) = decide (fM (fmt k) b.toNat ≠ 0) by simp [bne, u64_eq_zero_iff, hF], Bool.decide_and]
  have h4 := two_le_pow_eb (fmt k)
  unfold flush; rw [pSub]; simp only [FloatSpec.unpack]; rw [unpack_decode _ _ hx]
  by_cases hs : fE (fmt k) b.toNat = 0 ∧ fM (fmt k) b.toNat ≠ 0
  · simp only [decide_eq_true hs, ite_true]
    have hsb := uand_mask b (signBit k) _ _ hk.sign
    generalize hn : (fmt k).mantissaBitsWithoutImplicit + (fmt k).exponentBits = n at hsb
    have hc := Nat.mod_lt (b.toNat >>> n) (show 0 < 2 ^ 1 by decide); generalize hcd : b.toNat >>> n % 2 ^ 1 = c at hsb hc
    rw [unpack_decode _ _ (by rw [UInt64.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_left hx), hsb]
    have hP : 2 ^ n = 2 ^ (fmt k).mantissaBitsWithoutImplicit * 2 ^ (fmt k).exponentBits := by rw [← hn, Nat.pow_add]
    have e1 : fM (fmt k) (c <<< n) = 0 := by simp only [fM, Nat.shiftLeft_eq, hP, ← Nat.mul_assoc]; rw [Nat.mul_right_comm]; exact Nat.mul_mod_left _ _
    have e2 : fE (fmt k) (c <<< n) = 0 := by
      simp only [fE, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, hP]
      rw [← Nat.mul_assoc, Nat.mul_right_comm, Nat.mul_div_cancel _ hB]; exact Nat.mul_mod_left _ _
    have e3 : fS (fmt k) (c <<< n) = fS (fmt k) b.toNat := by
      simp only [fS, hn, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (Nat.two_pow_pos n)]
      rw [Nat.mod_eq_of_lt hc, ← hcd, Nat.shiftRight_eq_div_pow]
    simp only [decode, e1, e2, e3, show ¬ (0 = 2 ^ (fmt k).exponentBits - 1) by omega, hs.1, hs.2, ite_false, dite_true, dite_false, flushU, ite_true, Nat.mod_lt _ hB]
  · simp only [decide_eq_false hs, Bool.false_eq_true, ite_false]; rw [unpack_decode _ _ hx]; simp only [decode]
    split; · split <;> rfl
    · split; · simp [show fM (fmt k) b.toNat = 0 by omega, flushU]
      · simp only [flushU]; exact (ite_eq_right_iff.2 fun h => by omega).symm
end flush

theorem isNaN_fz32 {k : FKind} (hk : Fits k) (ftz : Bool) (b : UInt64) (hb : b.toNat < 2 ^ k.bits) :
    isNaN k (fz32 k ftz b) = isNaN k b := by
  rw [isNaN_eq hk _ (fz32_lt ftz b hb), isNaN_eq hk b hb]; unfold fz32; split
  · rw [unpack_flush hk b hb]; cases FloatSpec.unpack k b with | finite _ _ _ _ => simp only [flushU]; split <;> rfl | _ => rfl
  · rfl

def cmpF (k : FKind) (ftz : Bool) (a b : UInt64) : Option Ordering :=
  UnpackedFloat.compare (FloatSpec.unpack k (fz32 k ftz a)) (FloatSpec.unpack k (fz32 k ftz b))

theorem cmpF_key {k : FKind} (hk : Fits k) (ftz : Bool) (a b : UInt64) (ha : a.toNat < 2 ^ k.bits)
    (hb : b.toNat < 2 ^ k.bits) (na : isNaN k a = false) (nb : isNaN k b = false) :
    cmpF k ftz a b = some (compare (key k (fz32 k ftz a)).toNat (key k (fz32 k ftz b)).toNat) :=
  key_compare hk _ _ (fz32_lt ftz a ha) (fz32_lt ftz b hb) (by rw [isNaN_fz32 hk ftz a ha, na]) (by rw [isNaN_fz32 hk ftz b hb, nb])

def minmaxSpec (isMax tieFirst : Bool) (k : FKind) (ftz : Bool) (a b : UInt64) : UInt64 :=
  if isNaNU (FloatSpec.unpack k a) then b else if isNaNU (FloatSpec.unpack k b) then a else
  match cmpF k ftz a b with
  | some .eq => if tieFirst then a else b
  | some .gt => if isMax then a else b
  | _ => if isMax then b else a

private theorem cmp_toNat_eq (x y : UInt64) : compare x.toNat y.toNat = if x < y then .lt else if x = y then .eq else .gt := by
  rcases Nat.lt_trichotomy x.toNat y.toNat with h | h | h
  · simp [Nat.compare_eq_lt.2 h, UInt64.lt_iff_toNat_lt, h]
  · simp [UInt64.lt_iff_toNat_lt, h, ← UInt64.toNat_inj]
  · simp [Nat.compare_eq_gt.2 h, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj, Nat.not_lt_of_gt h, Nat.ne_of_gt h]

private theorem unpack_eq_nan_of_isNaN {k : FKind} (hk : Fits k) (ftz : Bool) (a : UInt64)
    (ha : a.toNat < 2 ^ k.bits) (na : isNaN k a = true) : FloatSpec.unpack k (fz32 k ftz a) = .notANumber := by
  have h := isNaN_eq hk _ (fz32_lt ftz a ha); rw [isNaN_fz32 hk ftz a ha, na] at h
  revert h; cases FloatSpec.unpack k (fz32 k ftz a) <;> simp [isNaNU]

theorem minmax_eq (isMax tieFirst : Bool) {k : FKind} (hk : Fits k) (ftz : Bool) (a b : UInt64)
    (ha : a.toNat < 2 ^ k.bits) (hb : b.toNat < 2 ^ k.bits) :
    minmax isMax tieFirst k ftz a b = minmaxSpec isMax tieFirst k ftz a b := by
  unfold minmax minmaxSpec; rw [← isNaN_eq hk a ha, ← isNaN_eq hk b hb]
  cases na : isNaN k a
  · cases nb : isNaN k b
    · simp only [Bool.false_eq_true, ite_false]; rw [cmpF_key hk ftz a b ha hb na nb, cmp_toNat_eq]
      generalize key k (fz32 k ftz a) = x; generalize key k (fz32 k ftz b) = y
      by_cases h1 : x < y
      · simp [h1, show ¬ x = y from fun e => by subst e; exact Nat.lt_irrefl _ (UInt64.lt_iff_toNat_lt.1 h1),
          show ¬ y < x from fun h2 => Nat.lt_asymm (UInt64.lt_iff_toNat_lt.1 h1) (UInt64.lt_iff_toNat_lt.1 h2)]
      · by_cases h2 : x = y
        · subst h2; simp [h1]
        · have h3 : y < x := UInt64.lt_iff_toNat_lt.2 (by
            have : ¬ x.toNat < y.toNat := fun h => h1 (UInt64.lt_iff_toNat_lt.2 h)
            have : x.toNat ≠ y.toNat := fun h => h2 (UInt64.toNat_inj.1 h); omega)
          simp [h1, h2, h3]
    · simp
  · simp

theorem minmax_lt (isMax tieFirst : Bool) (k : FKind) (ftz : Bool) (a b : UInt64) (n : Nat)
    (ha : a.toNat < n) (hb : b.toNat < n) : (minmax isMax tieFirst k ftz a b).toNat < n := by
  unfold minmax; dsimp only; repeat' (first | assumption | split)

def fmax3Spec (isMax : Bool) (k : FKind) (ftz : Bool) (a b c : UInt64) : UInt64 :=
  minmaxSpec isMax false k ftz (minmaxSpec isMax false k ftz a b) c
def fmedian3Spec (k : FKind) (ftz : Bool) (a b c : UInt64) : UInt64 :=
  minmaxSpec false true k ftz (minmaxSpec true false k ftz a b) (minmaxSpec true true k ftz (minmaxSpec false false k ftz a b) c)
def clampSpec (k : FKind) (ftz : Bool) (x lo hi : UInt64) : UInt64 :=
  minmaxSpec false false k ftz (minmaxSpec true false k ftz x lo) hi

section three
variable {k : FKind} (hk : Fits k) (ftz : Bool) (a b c : UInt64) (ha : a.toNat < 2 ^ k.bits) (hb : b.toNat < 2 ^ k.bits) (hc : c.toNat < 2 ^ k.bits)
include hk ha hb hc
theorem fmax3_eq (isMax : Bool) : fmax3 isMax k ftz a b c = fmax3Spec isMax k ftz a b c := by
  unfold fmax3 fmax3Spec; rw [← minmax_eq _ _ hk _ _ _ ha hb, ← minmax_eq _ _ hk _ _ _ (minmax_lt _ _ _ _ _ _ _ ha hb) hc]
theorem fmedian3_eq : fmedian3 k ftz a b c = fmedian3Spec k ftz a b c := by
  unfold fmedian3 fmedian3Spec
  rw [← minmax_eq _ _ hk _ _ _ ha hb, ← minmax_eq _ _ hk _ _ _ ha hb, ← minmax_eq _ _ hk _ _ _ (minmax_lt _ _ _ _ _ _ _ ha hb) hc,
    ← minmax_eq _ _ hk _ _ _ (minmax_lt _ _ _ _ _ _ _ ha hb) (minmax_lt _ _ _ _ _ _ _ (minmax_lt _ _ _ _ _ _ _ ha hb) hc)]
theorem clamp_eq : clamp k ftz a b c = clampSpec k ftz a b c := by
  unfold clamp clampSpec; rw [← minmax_eq _ _ hk _ _ _ ha hb, ← minmax_eq _ _ hk _ _ _ (minmax_lt _ _ _ _ _ _ _ ha hb) hc]
end three

def fcmpSpec (p : FCmp) (k : FKind) (ftz : Bool) (a b : UInt64) : Bool :=
  let x := FloatSpec.unpack k (fz32 k ftz a); let y := FloatSpec.unpack k (fz32 k ftz b)
  let un := isNaNU x || isNaNU y
  match p with
  | .false => false | .true => true | .oeq => x.beq y | .ogt => y.lt x | .oge => y.le x
  | .olt => x.lt y | .ole => x.le y | .one => x.lt y || y.lt x | .ord => !un
  | .ueq => un || x.beq y | .ugt => un || y.lt x | .uge => un || y.le x
  | .ult => un || x.lt y | .ule => un || x.le y | .une => un || !x.beq y | .uno => un

theorem compare_nan_left (y : UnpackedFloat) : UnpackedFloat.compare .notANumber y = none := rfl
theorem compare_nan_right (x : UnpackedFloat) : UnpackedFloat.compare x .notANumber = none := by cases x <;> rfl

theorem fcmp_eq (p : FCmp) {k : FKind} (hk : Fits k) (ftz : Bool) (a b : UInt64)
    (ha : a.toNat < 2 ^ k.bits) (hb : b.toNat < 2 ^ k.bits) : fcmp p k ftz a b = fcmpSpec p k ftz a b := by
  have ha' := fz32_lt ftz a ha; have hb' := fz32_lt ftz b hb
  unfold fcmp fcmpSpec; simp only
  have hc := cmpF_key hk ftz a b ha hb; unfold cmpF at hc
  rw [← isNaN_eq hk _ ha', ← isNaN_eq hk _ hb', isNaN_fz32 hk ftz a ha, isNaN_fz32 hk ftz b hb] at *
  unfold UnpackedFloat.lt UnpackedFloat.le UnpackedFloat.beq
  cases na : isNaN k a
  · cases nb : isNaN k b
    · rw [hc na nb, key_compare hk _ _ hb' ha' (by rw [isNaN_fz32 hk ftz b hb, nb]) (by rw [isNaN_fz32 hk ftz a ha, na])]
      generalize key k (fz32 k ftz a) = x; generalize key k (fz32 k ftz b) = y
      rcases Nat.lt_trichotomy x.toNat y.toNat with h | h | h
      · cases p <;> simp [Nat.compare_eq_lt.2 h, Nat.compare_eq_gt.2 h, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, h, ← UInt64.toNat_inj, Nat.ne_of_lt h, Nat.not_lt_of_gt h, Nat.le_of_lt h, Nat.not_le_of_gt h]
      · cases p <;> simp [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, h, ← UInt64.toNat_inj]
      · cases p <;> simp [Nat.compare_eq_lt.2 h, Nat.compare_eq_gt.2 h, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, h, ← UInt64.toNat_inj, Nat.ne_of_gt h, Nat.not_lt_of_gt h, Nat.le_of_lt h, Nat.not_le_of_gt h]
    · rw [unpack_eq_nan_of_isNaN hk ftz b hb nb]; cases p <;> simp [compare_nan_left, compare_nan_right]
  · rw [unpack_eq_nan_of_isNaN hk ftz a ha na]; cases p <;> simp [compare_nan_left, compare_nan_right]

def saturateSpec (k : FKind) (ftz : Bool) (x : UInt64) : UInt64 :=
  if isNaNU (FloatSpec.unpack k x) then 0 else
  let z := fz32 k ftz x
  if (FloatSpec.unpack k z).le (.zero .positive) then 0
  else if (FloatSpec.unpack k (one k)).lt (FloatSpec.unpack k z) then one k else z

theorem one_ok (k : FKind) : (one k).toNat < 2 ^ k.bits ∧ isNaN k (one k) = false := by cases k <;> decide

theorem saturate_eq {k : FKind} (hk : Fits k) (ftz : Bool) (x : UInt64) (hx : x.toNat < 2 ^ k.bits) :
    saturate k ftz x = saturateSpec k ftz x := by
  unfold saturate saturateSpec; rw [← isNaN_eq hk x hx]
  cases nx : isNaN k x
  · simp only [Bool.false_eq_true, ite_false]
    have hz := fz32_lt ftz x hx; have nz : isNaN k (fz32 k ftz x) = false := by rw [isNaN_fz32 hk ftz x hx, nx]
    have hle : (neg k (fz32 k ftz x) || isZero k (fz32 k ftz x)) = (FloatSpec.unpack k (fz32 k ftz x)).le (.zero .positive) := by
      rw [neg_eq hk]; rcases classify hk _ hz with ⟨-, hn, -⟩ | ⟨hu, -, -, hz0⟩ | ⟨hu, -, -, hz0, -⟩ | ⟨_, _, _, hu, -, -, hz0, -⟩
      · rw [nz] at hn; cases hn
      all_goals (rw [hu, hz0]; cases fS (fmt k) (fz32 k ftz x).toNat <;> rfl)
    have hlt : (key k (one k) < key k (fz32 k ftz x)) = (FloatSpec.unpack k (one k)).lt (FloatSpec.unpack k (fz32 k ftz x)) := by
      unfold UnpackedFloat.lt; rw [key_compare hk _ _ (one_ok k).1 hz (one_ok k).2 nz, cmp_toNat_eq]
      by_cases h1 : key k (one k) < key k (fz32 k ftz x) <;> simp [h1]; split <;> decide
    simp only [hle, hlt]
  · simp

theorem roundG_sgn (p : Nat) (em : Int) (inf sb : UInt64) (ng : Bool) (m : UInt64) (e : Int) (st : Bool) :
    ∃ X : UInt64, X.toNat ≤ inf.toNat ∧ roundG p em inf sb ng m e st = (if ng then sb else 0) + X := by
  unfold roundG; dsimp only
  split; · exact ⟨0, by simp, by simp⟩
  split; · exact ⟨0, by simp, by simp⟩
  split; · exact ⟨inf, Nat.le_refl _, rfl⟩
  split; · exact ⟨inf, Nat.le_refl _, rfl⟩
  · rename_i h; exact ⟨_, by rw [GE.ge, UInt64.le_iff_toNat_le] at h; omega, rfl⟩

theorem zeroOf_bf (ng : Bool) (m : UInt64) (e : Int) (st : Bool) :
    (roundE .float ng m e st >>> 16) &&& 0x8000 = zeroOf .bfloat ng := by
  obtain ⟨X, hX, h⟩ := roundG_sgn (prec .float) (emin .float) (infBits .float) (signBit .float) ng m e st
  rw [roundE, h]; have hX' : X.toNat ≤ 0x7F800000 := hX
  apply UInt64.toNat_inj.1
  rw [UInt64.toNat_and, show (0x8000 : UInt64).toNat = (2 ^ 1 - 1) <<< 15 from rfl, and_mask]
  simp only [UInt64.toNat_shiftRight, UInt64.toNat_add, zeroOf, signBit]
  cases ng <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;>
    simp only [UInt64.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow] <;> omega

theorem roundBf_bfOf (ng : Bool) (m : UInt64) (e : Int) (st : Bool) :
    roundBf ng m e st = bfOf (roundE .float ng m e st) (roundE .bfloat ng m e st) := by
  unfold roundBf bfOf; rw [zeroOf_bf]

def cvtS (k ko : FKind) (a : UInt64) : UInt64 :=
  if ko = .bfloat then bfOf (FloatSpec.cvt k .float a) (FloatSpec.cvt k .bfloat a) else FloatSpec.cvt k ko a

theorem cvtR_bf (k : FKind) (a : UInt64) (ha : a.toNat < 2 ^ k.bits) :
    cvtR k .bfloat roundBf a = bfOf (FloatSpec.cvt k .float a) (FloatSpec.cvt k .bfloat a) := by
  rw [← cvt_eq k _ a ha, ← cvt_eq k _ a ha]; unfold cvtR
  split; · decide
  split; · cases neg k a <;> decide
  · exact roundBf_bfOf _ _ _ _

theorem cvtR_rndFor (k ko : FKind) (a : UInt64) (ha : a.toNat < 2 ^ k.bits) : cvtR k ko (rndFor ko) a = cvtS k ko a := by
  cases ko <;> first | exact cvt_eq k _ a ha | exact cvtR_bf k a ha

theorem fcvt_eq (k ko : FKind) (fzi fzo : Bool) (a : UInt64) (ha : a.toNat < 2 ^ k.bits) :
    fcvt k ko fzi fzo a = (let r := cvtS k ko (if fzi then flush k a else a); if fzo then flush ko r else r) := by
  unfold fcvt; dsimp only; rw [cvtR_rndFor k ko _ (by split; exact flush_lt a ha; exact ha)]
theorem fpext_eq (k ko : FKind) (ftz : Bool) (a : UInt64) (ha : a.toNat < 2 ^ k.bits) :
    fpext k ko ftz a = cvtS k ko (if ftz && k == .float then flush k a else a) := by
  unfold fpext; rw [fcvt_eq k ko _ _ a ha]; rfl
theorem fptrunc_eq (k ko : FKind) (ftz : Bool) (a : UInt64) (ha : a.toNat < 2 ^ k.bits) :
    fptrunc k ko ftz a = (let r := cvtS k ko (if ftz && k == .float then flush k a else a); if ftz && ko == .float then flush ko r else r) := by
  unfold fptrunc; rw [fcvt_eq k ko _ _ a ha]
theorem convertF_eq (k ko : FKind) (ftz : Bool) (a : UInt64) (ha : a.toNat < 2 ^ k.bits) :
    convertF k ko ftz a = ⟨(let r := cvtS k ko (if ftz && k == .float then flush k a else a); if ftz && ko == .float then flush ko r else r), ko == .double && isNaN k a⟩ := by
  unfold convertF; rw [fptrunc_eq k ko ftz a ha]

theorem ofIntR_all (k : FKind) (ng : Bool) (mag : UInt64) :
    ofIntR (roundE k) ng mag = FloatSpec.ofInt k (if ng then -(mag.toNat : Int) else mag.toNat) := by
  by_cases hm : mag.toNat < 2 ^ 63; · exact ofInt_eq k ng mag hm
  have hk := fits k; obtain ⟨-, -, hp, heb⟩ := bounds hk
  have hge : mag ≥ 0x8000000000000000 := by rw [GE.ge, UInt64.le_iff_toNat_le]; simp; omega
  have hlt := mag.toNat_lt
  have hh : (mag >>> 1).toNat = mag.toNat / 2 := by simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have hodd : (mag &&& 1 != 0) = decide (mag.toNat % 2 = 1) := by
    rw [Bool.eq_iff_iff, bne_iff_ne, ne_eq, decide_eq_true_iff, ← UInt64.toNat_inj, UInt64.toNat_and, UInt64.toNat_one, Nat.and_one_is_mod]; simp
  have hspec : FloatSpec.ofInt k (if ng then -(mag.toNat : Int) else mag.toNat) = (rneN (fmt k) (sOf ng) mag.toNat 0).toUInt64 := by
    simp only [FloatSpec.ofInt, UnpackedFloat.ofInt, normalize, FloatSpec.pack]
    cases ng
    · simp only [Bool.false_eq_true, ite_false, show compare (mag.toNat : Int) 0 = .gt by rw [Int.compare_eq_gt]; omega, Int.toNat_natCast]
      rw [round_pack _ _ _ _ (by omega)]; rfl
    · simp only [ite_true, show compare (-(mag.toNat : Int)) 0 = .lt by rw [Int.compare_eq_lt]; omega, Int.neg_neg, Int.toNat_natCast]
      rw [round_pack _ _ _ _ (by omega)]; rfl
  rw [hspec]; apply eq_of_toNat; simp only [ofIntR, ite_eq_left hge, hodd]
  have h62 : 62 ≤ (mag >>> 1).toNat.log2 := (Nat.le_log2 (by omega)).2 (by rw [hh]; omega)
  by_cases h1 : mag.toNat % 2 = 1
  · simp only [h1, decide_true]; rw [roundE_sticky hk ng _ 1 (by omega) (by omega) (by unfold qN; omega), hh]; congr 1 <;> omega
  · simp only [h1, decide_false]; rw [roundE_eq hk, roundG_toNat _ _ _ _ (by omega) hp heb, hh, ← rneN_scale (fmt k) _ (mag.toNat / 2) 1 1]; congr 1 <;> omega

def ofS (ko : FKind) (n : Int) : UInt64 :=
  if ko = .bfloat then bfOf (FloatSpec.ofInt .float n) (FloatSpec.ofInt .bfloat n) else FloatSpec.ofInt ko n

theorem ofIntR_rndFor (ko : FKind) (ng : Bool) (mag : UInt64) :
    ofIntR (rndFor ko) ng mag = ofS ko (if ng then -(mag.toNat : Int) else mag.toNat) := by
  cases ko
  · exact ofIntR_all _ ng mag
  · simp only [ofS, ↓reduceIte]; rw [← ofIntR_all, ← ofIntR_all]
    show ofIntR roundBf ng mag = _; unfold ofIntR; split <;> exact roundBf_bfOf _ _ _ _
  · exact ofIntR_all _ ng mag
  · exact ofIntR_all _ ng mag

theorem itof_eq (signed : Bool) (w : Nat) (ko : FKind) (x : UInt64) :
    itof signed w ko x =
      (let ng := signed && (x >>> (w - 1).toUInt64) &&& 1 == 1
       let mag := if ng then (0 - x) &&& mask w else x
       if signed && w == 64 && ko == .half && 65504 < mag && mag < 65520 then ⟨infOf .half ng, true⟩
       else ⟨ofS ko (if ng then -(mag.toNat : Int) else mag.toNat), false⟩) := by
  unfold itof; simp only [ofIntR_rndFor]

def upS (mode : RMode) (s : Sign) (I r h : Nat) : Bool :=
  match mode with
  | .trunc => false | .floor => decide (s = .negative) && decide (r ≠ 0)
  | .ceil => !decide (s = .negative) && decide (r ≠ 0)
  | .rint => decide (r > h) || (decide (r = h) && decide (I % 2 = 1)) | .away => decide (r ≥ h)

def roundIntS (mode : RMode) (k : FKind) (a : UInt64) : UInt64 :=
  match FloatSpec.unpack k a with
  | .finite s m e _ =>
    if 0 ≤ e then a else
    let n := (-e).toNat; let I := m / 2 ^ n
    let R := if upS mode s I (m % 2 ^ n) (2 ^ (n - 1)) then I + 1 else I
    if R = 0 then (if mode == .away then 0 else FloatSpec.pack k (.zero s))
    else FloatSpec.ofInt k (if s = .negative then -(R : Int) else R)
  | .zero _ => if mode == .away then 0 else a | _ => a

theorem zeroOf_eq {k : FKind} (hk : Fits k) (s : Sign) : zeroOf k (decide (s = .negative)) = FloatSpec.pack k (.zero s) := by
  have := sgn_toNat hk s; simp only [FloatSpec.pack, UnpackedFloat.pack, packedZero_toNat, zeroOf, hk.sgnN]; cases s <;> simp [sgnN]
theorem emin_neg (k : FKind) : emin k < 0 := by cases k <;> decide
theorem pow_toNat (j : Nat) (hj : j < 64) : ((1 : UInt64) <<< j.toUInt64).toNat = 2 ^ j := by
  simpa using u64_shl_toNat 1 j hj (by simpa using Nat.pow_lt_pow_right (by decide) hj)

theorem int_parts (M : UInt64) (n : Nat) (hm : M.toNat < 2 ^ 53) :
    (if n ≥ 64 then 0 else M >>> n.toUInt64).toNat = M.toNat / 2 ^ n ∧
    (if n ≥ 64 then M else M &&& ((1 <<< n.toUInt64) - 1)).toNat = M.toNat % 2 ^ n := by
  by_cases h64 : n ≥ 64
  · have h1 := Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide : 0 < 2) (show 53 ≤ n by omega))
    simp [h64, Nat.div_eq_of_lt h1, Nat.mod_eq_of_lt h1]
  · simp only [h64, ite_false]; exact ⟨u64_shr_toNat M n (by omega), u64_mask_toNat M n (by omega)⟩

theorem zero_self {k : FKind} (hk : Fits k) (a : UInt64) (ha : a.toNat < 2 ^ k.bits) (hz : isZero k a = true) :
    a = zeroOf k (decide (fS (fmt k) a.toNat = .negative)) := by
  have hx : a.toNat < 2 ^ (fmt k).numBits := by rw [← hk.bits]; exact ha
  obtain ⟨-, -, hA, -⟩ := fields hk a
  simp only [isZero, beq_iff_eq, ← UInt64.toNat_inj, hA, UInt64.toNat_zero] at hz
  have h2 := bits_decomp _ _ hx; rw [hz, Nat.add_zero] at h2
  rw [zeroOf_eq hk]; simp only [FloatSpec.pack, UnpackedFloat.pack, packedZero_toNat, ← h2]; simp

theorem roundInt_tail {k : FKind} (s : Sign) (c up : Bool) (Iu : UInt64) (I : Nat) (hI : Iu.toNat = I) (h53 : I < 2 ^ 53) :
    (if (if up then Iu + 1 else Iu) == 0 then (if c then 0 else zeroOf k (decide (s = .negative)))
      else roundE k (decide (s = .negative)) (if up then Iu + 1 else Iu) 0 false) =
    (if (if up then I + 1 else I) = 0 then (if c then 0 else FloatSpec.pack k (.zero s))
      else FloatSpec.ofInt k (if s = .negative then -(((if up then I + 1 else I) : Nat) : Int) else (((if up then I + 1 else I) : Nat) : Int))) := by
  have hR : (if up then Iu + 1 else Iu).toNat = (if up then I + 1 else I) := by
    cases up
    · simp [hI]
    · simp only [ite_true, UInt64.toNat_add, UInt64.toNat_one, hI, Nat.mod_eq_of_lt (by omega : I + 1 < 2 ^ 64)]
  have hN : (if up then I + 1 else I) < 2 ^ 63 := by split <;> omega
  generalize (if up then Iu + 1 else Iu) = R at hR ⊢; generalize (if up then I + 1 else I) = N at hR hN ⊢
  by_cases h0 : N = 0
  · simp only [UInt64.toNat_inj.1 (by rw [hR, h0]; rfl : R.toNat = (0 : UInt64).toNat), h0, beq_self_eq_true, ite_true, zeroOf_eq (fits k)]
  · have hne : (R == 0) = false := by rw [Bool.eq_false_iff, ne_eq, beq_iff_eq, ← UInt64.toNat_inj, hR]; simpa using h0
    simp only [hne, h0, Bool.false_eq_true, ite_false]
    have h := ofInt_eq k (decide (s = .negative)) R (by omega)
    simp only [ofIntR, show ¬ (R ≥ 0x8000000000000000) by rw [GE.ge, UInt64.le_iff_toNat_le]; simp; omega,
      ite_false, show (R != 0) = true by simpa using hne, Bool.and_true] at h
    rw [h, hR]; cases s <;> rfl

private theorem upS_bits (mode : RMode) (ng : Bool) (s : Sign) (hng : ng = decide (s = .negative))
    (M : UInt64) (n : Nat) (hm : M.toNat < 2 ^ 53) (hn : 0 < n) :
    let Iu := if n ≥ 64 then 0 else M >>> n.toUInt64
    let Ru := if n ≥ 64 then M else M &&& ((1 <<< n.toUInt64) - 1)
    let Hu : UInt64 := if n ≥ 64 then 0xFFFFFFFFFFFFFFFF else 1 <<< (n - 1).toUInt64
    (match mode with
      | .trunc => false | .floor => ng && Ru != 0 | .ceil => !ng && Ru != 0
      | .rint => Ru > Hu || (Ru == Hu && Iu &&& 1 == 1) | .away => Ru ≥ Hu) =
      upS mode s (M.toNat / 2 ^ n) (M.toNat % 2 ^ n) (2 ^ (n - 1)) := by
  dsimp only; obtain ⟨hI, hR⟩ := int_parts M n hm
  generalize (if n ≥ 64 then 0 else M >>> n.toUInt64) = Iu at hI ⊢
  generalize (if n ≥ 64 then M else M &&& ((1 <<< n.toUInt64) - 1)) = Ru at hR ⊢
  have hH : (if n ≥ 64 then (0xFFFFFFFFFFFFFFFF : UInt64) else 1 <<< (n - 1).toUInt64).toNat =
      if n ≥ 64 then 2 ^ 64 - 1 else 2 ^ (n - 1) := by
    split
    · rfl
    · exact pow_toNat _ (by omega)
  generalize (if n ≥ 64 then (0xFFFFFFFFFFFFFFFF : UInt64) else 1 <<< (n - 1).toUInt64) = Hu at hH ⊢
  have hcmp : (Ru.toNat < Hu.toNat ↔ M.toNat % 2 ^ n < 2 ^ (n - 1)) ∧ (Ru.toNat = Hu.toNat ↔ M.toNat % 2 ^ n = 2 ^ (n - 1)) := by
    rw [hR, hH]; split
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 63 ≤ n - 1 by omega); have := Nat.mod_le M.toNat (2 ^ n); omega
    · exact ⟨Iff.rfl, Iff.rfl⟩
  cases mode <;> simp only [upS, hng,
    show (Ru != 0) = decide (M.toNat % 2 ^ n ≠ 0) by simp [bne, u64_eq_zero_iff, hR],
    show decide (Ru > Hu) = decide (M.toNat % 2 ^ n > 2 ^ (n - 1)) by apply Bool.eq_iff_iff.2; simp only [decide_eq_true_eq, GT.gt, UInt64.lt_iff_toNat_lt]; omega,
    show (Ru == Hu) = decide (M.toNat % 2 ^ n = 2 ^ (n - 1)) by apply Bool.eq_iff_iff.2; simp only [beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj]; exact hcmp.2,
    show decide (Ru ≥ Hu) = decide (M.toNat % 2 ^ n ≥ 2 ^ (n - 1)) by apply Bool.eq_iff_iff.2; simp only [decide_eq_true_eq, GE.ge, UInt64.le_iff_toNat_le]; omega,
    show (Iu &&& 1 == 1) = decide (M.toNat / 2 ^ n % 2 = 1) by apply Bool.eq_iff_iff.2; simp only [beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, UInt64.toNat_and, UInt64.toNat_one, Nat.and_one_is_mod, hI]]

theorem roundInt_eq (mode : RMode) {k : FKind} (hk : Fits k) (a : UInt64)
    (ha : a.toNat < 2 ^ k.bits) (hn : isNaN k a = false) (hi : isInf k a = false) :
    roundInt mode k a = roundIntS mode k a := by
  have hp := (bounds hk).2.2.1; unfold roundInt roundIntS
  rcases classify hk a ha with ⟨-, hn', -⟩ | ⟨-, -, hi', -⟩ | ⟨hu, -, -, hz, hm⟩ | ⟨m, e, _, hu, -, -, -, hm, he, hc, -⟩
  · rw [hn] at hn'; cases hn'
  · rw [hi] at hi'; cases hi'
  · have ha0 := zero_self hk a ha hz
    have he : expo k a = emin k := by
      obtain ⟨-, hI, hA, -⟩ := fields hk a
      simp only [isZero, beq_iff_eq, ← UInt64.toNat_inj, hA, UInt64.toNat_zero] at hz
      simp [expo, show ((a &&& infBits k) >>> (prec k - 1).toUInt64).toNat = 0 by
        rw [UInt64.toNat_shiftRight, hI, show fE (fmt k) a.toNat * 2 ^ (fmt k).mantissaBitsWithoutImplicit = 0 by omega]; simp]
    rw [hu, he]; dsimp only; rw [show mant k a = 0 from UInt64.toNat_inj.1 hm]
    have hneg := emin_neg k; simp only [show (emin k ≥ 0) = False by simp; omega, ite_false]
    have hup := upS_bits mode (neg k a) (fS (fmt k) a.toNat) (neg_eq hk a) 0 (-emin k).toNat (by simp) (by omega)
    dsimp only at hup
    have hI0 : (if (-emin k).toNat ≥ 64 then (0 : UInt64) else 0 >>> (-emin k).toNat.toUInt64) = 0 := UInt64.toNat_inj.1 (by simp)
    have hup0 : upS mode (fS (fmt k) a.toNat) 0 0 (2 ^ ((-emin k).toNat - 1)) = false := by
      have := Nat.two_pow_pos ((-emin k).toNat - 1); cases mode <;> simp [upS] <;> try omega
    rw [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_div, Nat.zero_mod, hup0] at hup
    cases mode <;> (dsimp only at hup ⊢; (try rw [hup]); rw [hI0, neg_eq hk a, ← ha0]; simp)
  · have hm53 := canon_lt hp hc; rw [hu]; dsimp only; rw [he]
    by_cases h0 : 0 ≤ e; · simp only [show (e ≥ 0) = True by simp; omega, ite_true]
    simp only [show (e ≥ 0) = False by simp; omega, ite_false]
    have hup := upS_bits mode (neg k a) (fS (fmt k) a.toNat) (neg_eq hk a) (mant k a) (-e).toNat (by omega) (by omega)
    dsimp only at hup; rw [hm] at hup
    cases mode <;>
      (dsimp only [upS] at hup ⊢
       try rw [hup]
       rw [neg_eq hk a]
       exact roundInt_tail _ _ _ _ _ (by rw [← hm]; exact (int_parts (mant k a) (-e).toNat (by omega)).1) (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hm53))

def isInfU : UnpackedFloat → Bool | .infinity _ => true | _ => false
theorem isInf_eq {k : FKind} (hk : Fits k) (b : UInt64) (hb : b.toNat < 2 ^ k.bits) :
    isInf k b = isInfU (FloatSpec.unpack k b) := by
  rcases classify hk b hb with ⟨hu, -, hi, -⟩ | ⟨hu, -, hi, -⟩ | ⟨hu, -, hi, -⟩ | ⟨_, _, _, hu, -, hi, -⟩ <;> rw [hu, hi] <;> rfl

def roundOpS (mode : RMode) (keepNaN : Bool) (k : FKind) (ftz : Bool) (a : UInt64) : FRes :=
  if isNaNU (FloatSpec.unpack k a) then ⟨if keepNaN then a else FloatSpec.pack k .notANumber, k == .double && !keepNaN⟩ else
  let z := fz32 k ftz a
  if isInfU (FloatSpec.unpack k z) then ⟨z, false⟩ else ⟨roundIntS mode k z, false⟩

theorem roundOp_eq (mode : RMode) (keepNaN : Bool) {k : FKind} (hk : Fits k) (ftz : Bool)
    (a : UInt64) (ha : a.toNat < 2 ^ k.bits) : roundOp mode keepNaN k ftz a = roundOpS mode keepNaN k ftz a := by
  have hz := fz32_lt ftz a ha; unfold roundOp roundOpS; dsimp only
  rw [← isNaN_eq hk a ha, ← isInf_eq hk _ hz, ← qnan_eq hk]
  cases na : isNaN k a
  · simp only [Bool.false_eq_true, ite_false]
    cases ni : isInf k (fz32 k ftz a)
    · simp only [Bool.false_eq_true, ite_false]; rw [roundInt_eq mode hk _ hz (by rw [isNaN_fz32 hk ftz a ha, na]) ni]
    · rfl
  · rfl

end AIRLean.Sem.FloatProof.Apple
