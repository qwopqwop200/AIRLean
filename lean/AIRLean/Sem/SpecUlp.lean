import AIRLean.Sem.SpecUlpDefs

/-!
# Spec-ULP interval evaluation for approximate Metal math functions

Metal Shading Language §7.4 specifies maximum ULP error bounds for transcendental and fast-math
intrinsics (`atan2`, `fast_pow`, `fast_log`, `log2`, `exp`, `sin`, `cos`, ...). Rather than
requiring a per-chip measured table for every function, this module encloses each supported
intrinsic's output in a closed IEEE-754 float interval `[lo, hi]` computed from a certified
rational (`Rat`) interval oracle (`Fuzz.Num`, `Fuzz.Series`, `Fuzz.OpsExt`) widened by the MSL
§7.4 ULP bound (no host `libm` dependency in `evalCall`), propagates intervals soundly through
arithmetic (`fneg`, `fadd`, `fsub`, `fmul`, `fdiv`), and collapses an interval to an exact value
**only** when every float in `[lo, hi]` yields the exact same comparison (`fcmp`) or integer
truncation (`fptosi` / `fptoui`).

When an interval straddles a comparison threshold or integer boundary, or flows into an
unsupported operation, collapse returns `none` and the caller keeps the value unknown/approximate
(never collapses an ambiguous interval).

Proved:
* `ordKey_stepDown_le`, `ordKey_le_stepUp`: stepping down/up moves monotonically in `ordKey`.
* `enclose_mem`: the center lies inside `enclose k center u`.
* `decodeRat_ordKey_mono`: `ordKey` respects exact rational value order on finite floats.
* `encloseRat_sound`, `encloseRat_mem_rat`: certified rational-interval enclosure is finite,
  ordered, and contains every finite float whose exact rational value lies in `[lo, hi]`.
* `fcmpIv_olt_sound`, `fcmpIv_ogt_sound`, `fcmpIv_ole_sound`, `fcmpIv_oge_sound`: whenever
  `fcmpIv` returns `some true` on intervals `a` and `b`, the comparison holds for every pair of
  finite floats `x ∈ a` and `y ∈ b`.
* `fcmpIv_overlap_none`: strict comparisons (`olt`, `ogt`) never return `some true` when two
  intervals share a point.
-/

namespace AIRLean.Sem.SpecUlp
open AIRLean.IR AIRLean.Sem
open AIRLean.Fuzz (pow2 flog2)
open AIRLean.ErrorBounds (ab)

/-! ## Soundness theorems -/

private theorem fkind_eq_of_bne_false {a b : FKind} (h : (a != b) = false) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem ordKey_ofOrdKey (k : FKind) (hk : (widthBits k).isSome) (key : Nat)
    (h : key ≤ 2 * maxFinMag k) : ordKey k (ofOrdKey k key) = key := by
  by_cases hlt : key < maxFinMag k <;>
  cases k with
  | double => simp [widthBits] at hk
  | half | bfloat | float =>
    simp only [ordKey, ofOrdKey, signMask, maxFinMag] at h hlt ⊢
    simp only [hlt, ↓reduceIte, UInt64.toNat_ofNat']
    repeat rw [Nat.mod_eq_of_lt (by omega)]
    split <;> simp_all <;> omega

theorem ordKey_le_top (k : FKind) (b : UInt64) : ordKey k b ≤ 2 * maxFinMag k := by
  dsimp only [ordKey]
  split <;> omega

theorem ordKey_stepDown_le (k : FKind) (hk : (widthBits k).isSome) (b : UInt64) (u : Nat) :
    ordKey k (stepDown k b u) ≤ ordKey k b := by
  unfold stepDown
  have hle : ordKey k b - u ≤ 2 * maxFinMag k :=
    Nat.le_trans (Nat.sub_le _ _) (ordKey_le_top k b)
  rw [ordKey_ofOrdKey k hk _ hle]
  omega

theorem ordKey_le_stepUp (k : FKind) (hk : (widthBits k).isSome) (b : UInt64) (u : Nat) :
    ordKey k b ≤ ordKey k (stepUp k b u) := by
  unfold stepUp
  have hle : min (2 * maxFinMag k) (ordKey k b + u) ≤ 2 * maxFinMag k := Nat.min_le_left _ _
  rw [ordKey_ofOrdKey k hk _ hle]
  have hb := ordKey_le_top k b
  omega

theorem enclose_mem {k : FKind} {center : UInt64} {u : Nat} {iv : Interval}
    (h : enclose k center u = some iv) : mem iv center := by
  unfold enclose at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hok
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hok
    have hk : (widthBits k).isSome = true := by
      cases hw : widthBits k <;> simp_all
    split at h
    · cases h
    · cases h
      exact ⟨ordKey_stepDown_le k hk center u, ordKey_le_stepUp k hk center u⟩

private theorem fcmpIv_true_guard {a b : Interval} {c d : Prop} [Decidable c] [Decidable d]
    (h : (if (a.k != b.k) = true then none else if c then some true else if d then some false else none) = some true) :
    a.k = b.k ∧ c := by
  split at h; · cases h
  next hne =>
    split at h; · exact ⟨fkind_eq_of_bne_false (by simpa using hne), ‹c›⟩
    · split at h <;> cases h

theorem fcmpIv_olt_sound {a b : Interval} (h : fcmpIv .olt a b = some true)
    {x y : UInt64} (hx : mem a x) (hy : mem b y) :
    ordKey a.k x < ordKey a.k y := by
  obtain ⟨hk, hlt⟩ := fcmpIv_true_guard h; have := hx.2; have := hy.1; rw [← hk] at this; omega

theorem fcmpIv_ogt_sound {a b : Interval} (h : fcmpIv .ogt a b = some true)
    {x y : UInt64} (hx : mem a x) (hy : mem b y) :
    ordKey a.k y < ordKey a.k x := by
  obtain ⟨hk, hlt⟩ := fcmpIv_true_guard h; have := hx.1; have := hy.2; rw [← hk] at this; omega

theorem fcmpIv_ole_sound {a b : Interval} (h : fcmpIv .ole a b = some true)
    {x y : UInt64} (hx : mem a x) (hy : mem b y) :
    ordKey a.k x ≤ ordKey a.k y := by
  obtain ⟨hk, hle⟩ := fcmpIv_true_guard h; have := hx.2; have := hy.1; rw [← hk] at this; omega

theorem fcmpIv_oge_sound {a b : Interval} (h : fcmpIv .oge a b = some true)
    {x y : UInt64} (hx : mem a x) (hy : mem b y) :
    ordKey a.k y ≤ ordKey a.k x := by
  obtain ⟨hk, hle⟩ := fcmpIv_true_guard h; have := hx.1; have := hy.2; rw [← hk] at this; omega

theorem fcmpIv_overlap_none {a b : Interval}
    {z : UInt64} (ha : mem a z) (hb : mem b z) :
    fcmpIv .olt a b ≠ some true ∧ fcmpIv .ogt a b ≠ some true := by
  constructor
  · intro h
    have := fcmpIv_olt_sound h ha hb
    omega
  · intro h
    have := fcmpIv_ogt_sound h ha hb
    omega

/-! ### Interval arithmetic and conversion soundness (`fnegIv`, `fbinIv`, `fptoiIv`) -/

private theorem xor_pow2_mod_div (x n : Nat) :
    (x ^^^ 2 ^ n) % 2 ^ n = x % 2 ^ n ∧
    ((x ^^^ 2 ^ n) / 2 ^ n) % 2 = 1 - (x / 2 ^ n) % 2 := by
  constructor
  · apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_two_pow]; grind
  · have htb : ∀ y : Nat, (y / 2 ^ n) % 2 = if y.testBit n then 1 else 0 := fun y => by
      rw [Nat.testBit_eq_decide_div_mod_eq]; have := Nat.mod_lt (y / 2 ^ n) (show 0 < 2 by omega)
      by_cases h : (y / 2 ^ n) % 2 = 1 <;> simp [h] <;> omega
    rw [htb, htb, Nat.testBit_xor, Nat.testBit_two_pow]; cases x.testBit n <;> simp

private theorem signMask_eq_pow2 {k : FKind} (hk : (widthBits k).isSome) :
    ∃ n, n < 64 ∧ signMask k = 2 ^ n := by
  cases k with
  | double => simp [widthBits] at hk
  | half | bfloat => exact ⟨15, by decide, by decide⟩
  | float => exact ⟨31, by decide, by decide⟩

private theorem isFiniteBits_xor_sign {k : FKind} (hk : (widthBits k).isSome) (x : UInt64) :
    isFiniteBits k (x ^^^ UInt64.ofNat (signMask k)) = isFiniteBits k x := by
  obtain ⟨n, hn, hs⟩ := signMask_eq_pow2 hk
  have hlt : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hn
  unfold isFiniteBits; cases hw : widthBits k
  · rfl
  · simp only [UInt64.toNat_xor, UInt64.toNat_ofNat', hs, Nat.mod_eq_of_lt hlt, (xor_pow2_mod_div x.toNat n).1]

theorem ordKey_neg {k : FKind} (hk : (widthBits k).isSome) {x : UInt64}
    (hfin : isFiniteBits k x = true) :
    ordKey k (x ^^^ UInt64.ofNat (signMask k)) = 2 * maxFinMag k - ordKey k x := by
  obtain ⟨n, hn, hs⟩ := signMask_eq_pow2 hk
  have hlt : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hn
  have hfin' : x.toNat % signMask k ≤ maxFinMag k := by
    unfold isFiniteBits at hfin; cases hw : widthBits k <;> simp_all
  have ⟨hm, hd⟩ := xor_pow2_mod_div x.toNat n
  simp only [ordKey, UInt64.toNat_xor, UInt64.toNat_ofNat', hs, Nat.mod_eq_of_lt hlt, hm, hd] at hfin' ⊢
  rw [Nat.min_eq_left hfin']
  have h2 := Nat.mod_lt (x.toNat / 2 ^ n) (show 0 < 2 by omega)
  by_cases h0 : (x.toNat / 2 ^ n) % 2 = 0
  · simp [h0]; omega
  · have h1 : (x.toNat / 2 ^ n) % 2 = 1 := by omega
    simp [h1]; omega

/-- `fnegIv` soundly encloses exact IEEE negation of every finite float in `a`. -/
theorem fnegIv_sound {a iv : Interval} (h : fnegIv a = some iv) {x : UInt64}
    (hfin : isFiniteBits a.k x = true) (hx : mem a x) :
    mem iv (x ^^^ UInt64.ofNat (signMask a.k)) := by
  unfold fnegIv at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hne
    have hk : (widthBits a.k).isSome = true := by
      cases hw : widthBits a.k <;> simp_all
    split at h
    · rename_i hok
      cases h
      simp only [Bool.and_eq_true] at hok
      have hhi : isFiniteBits a.k a.hi = true := by
        have := isFiniteBits_xor_sign hk a.hi; simpa [this] using hok.1
      have hlo : isFiniteBits a.k a.lo = true := by
        have := isFiniteBits_xor_sign hk a.lo; simpa [this] using hok.2
      unfold mem at hx ⊢
      dsimp only
      rw [ordKey_neg hk hhi, ordKey_neg hk hlo, ordKey_neg hk hfin]
      have h1 := ordKey_le_top a.k a.lo
      have h2 := ordKey_le_top a.k x
      have h3 := ordKey_le_top a.k a.hi
      omega
    · cases h

private theorem foldl_bound (op : Nat → Nat → Nat) (le : Nat → Nat → Prop)
    (hrefl : ∀ x, le x x) (htrans : ∀ {x y z}, le x y → le y z → le x z)
    (h1 : ∀ a b, le (op a b) a) (h2 : ∀ a b, le (op a b) b) :
    ∀ (l : List Nat) (acc : Nat), le (l.foldl op acc) acc ∧ ∀ x ∈ l, le (l.foldl op acc) x
  | [], acc => ⟨hrefl _, fun _ h => nomatch h⟩
  | a :: t, acc => by
    obtain ⟨hacc, hmem⟩ := foldl_bound op le hrefl htrans h1 h2 t (op acc a)
    refine ⟨htrans hacc (h1 _ _), fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact htrans hacc (h2 _ _)
    · exact hmem x hxt

private theorem foldl_min_le (l : List Nat) (acc : Nat) :
    l.foldl min acc ≤ acc ∧ ∀ x ∈ l, l.foldl min acc ≤ x :=
  foldl_bound min (· ≤ ·) Nat.le_refl Nat.le_trans Nat.min_le_left Nat.min_le_right l acc

private theorem foldl_max_ge (l : List Nat) (acc : Nat) :
    acc ≤ l.foldl max acc ∧ ∀ x ∈ l, x ≤ l.foldl max acc :=
  foldl_bound max (fun x y => y ≤ x) Nat.le_refl (fun h1 h2 => Nat.le_trans h2 h1)
    Nat.le_max_left Nat.le_max_right l acc

/-- `combineCorners` encloses every corner value in `cs`. -/
theorem combineCorners_mem {k : FKind} {cs : List UInt64} {iv : Interval}
    (h : combineCorners k cs = some iv) {c : UInt64} (hc : c ∈ cs) : mem iv c := by
  unfold combineCorners at h
  dsimp only [bind, Option.bind] at h
  split at h
  · cases h
  · rename_i hne
    simp only [Bool.or_eq_true, not_or] at hne
    have hk : (widthBits k).isSome = true := by
      cases hw : widthBits k <;> simp_all
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i hbd
        cases h
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hbd
        have hmem : ordKey k c ∈ cs.map (ordKey k) := List.mem_map.mpr ⟨c, hc, rfl⟩
        have hlo_le : (cs.map (ordKey k)).foldl min ((cs.map (ordKey k)).head!) ≤ ordKey k c :=
          (foldl_min_le _ _).2 _ hmem
        have hhi_ge : ordKey k c ≤ (cs.map (ordKey k)).foldl max ((cs.map (ordKey k)).head!) :=
          (foldl_max_ge _ _).2 _ hmem
        unfold mem
        dsimp only
        have hlo_top : (cs.map (ordKey k)).foldl min ((cs.map (ordKey k)).head!) - 2 ≤ 2 * maxFinMag k := by
          have := ordKey_le_top k c; omega
        have hhi_top : (cs.map (ordKey k)).foldl max ((cs.map (ordKey k)).head!) + 2 ≤ 2 * maxFinMag k := hbd.2
        rw [ordKey_ofOrdKey k hk _ hlo_top, ordKey_ofOrdKey k hk _ hhi_top]
        omega

/-- Every corner result of `fbinIv` lies inside its returned interval. -/
theorem fbinIv_corners_sound {op : BinOp} {ftz : Bool} {a b iv : Interval} {fl : Flags}
    (h : fbinIv op ftz a b fl = some iv) :
    ∃ fop : Float.FBin,
      mem iv (Float.binop fop a.k ftz a.lo b.lo).bits ∧
      mem iv (Float.binop fop a.k ftz a.lo b.hi).bits ∧
      mem iv (Float.binop fop a.k ftz a.hi b.lo).bits ∧
      mem iv (Float.binop fop a.k ftz a.hi b.hi).bits := by
  unfold fbinIv at h; dsimp only [bind, Option.bind] at h
  repeat (split at h; · cases h)
  have finish : ∀ fop : Float.FBin,
      let cs := [(Float.binop fop a.k ftz a.lo b.lo).bits, (Float.binop fop a.k ftz a.lo b.hi).bits,
                 (Float.binop fop a.k ftz a.hi b.lo).bits, (Float.binop fop a.k ftz a.hi b.hi).bits]
      (combineCorners a.k cs >>= fun iv0 =>
        if (ftz && (isSubnormalBits a.k iv0.lo || isSubnormalBits a.k iv0.hi)) = true then none else some iv0) = some iv →
      ∃ fop : Float.FBin,
        mem iv (Float.binop fop a.k ftz a.lo b.lo).bits ∧ mem iv (Float.binop fop a.k ftz a.lo b.hi).bits ∧
        mem iv (Float.binop fop a.k ftz a.hi b.lo).bits ∧ mem iv (Float.binop fop a.k ftz a.hi b.hi).bits := by
    intro fop cs hm
    obtain ⟨iv0, hc, hftz⟩ := Option.bind_eq_some_iff.mp hm
    split at hftz; · cases hftz
    cases hftz
    exact ⟨fop, combineCorners_mem hc (by simp [cs]), combineCorners_mem hc (by simp [cs]),
      combineCorners_mem hc (by simp [cs]), combineCorners_mem hc (by simp [cs])⟩
  cases op with
  | fadd => exact finish .add h
  | fsub => exact finish .sub h
  | fmul => exact finish .mul h
  | fdiv =>
    dsimp only at h
    split at h
    · cases h
    · exact finish .div h
  | _ => cases h

/-- `fbinIv` refuses `reassoc`/`afn`/`fast` fast-math flags and `arcp` on `fdiv`. -/
theorem fbinIv_rejects_fast {op : BinOp} {ftz : Bool} {a b : Interval} {fl : Flags}
    (h : fl.contains "reassoc" = true ∨ fl.contains "afn" = true ∨ fl.contains "fast" = true ∨
         (op == .fdiv && fl.contains "arcp") = true) :
    fbinIv op ftz a b fl = none := by
  unfold fbinIv
  dsimp only [bind, Option.bind]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · rename_i h1 h2 h3
        rcases h with hr | ha | hf | hd
        · simp only [hr, Bool.true_or, not_true_eq_false] at h2
        · simp only [ha, Bool.true_or, Bool.or_true, not_true_eq_false] at h2
        · simp only [hf, Bool.or_true, not_true_eq_false] at h2
        · exact absurd hd h3

private def sft (m : Nat) (e : Int) : Nat :=
  if e ≥ 0 then m <<< e.toNat else m >>> (-e).toNat

private theorem sft_mono_m {m₁ m₂ : Nat} (e : Int) (hm : m₁ ≤ m₂) : sft m₁ e ≤ sft m₂ e := by
  unfold sft; split
  · simp only [Nat.shiftLeft_eq]; exact Nat.mul_le_mul_right _ hm
  · simp only [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_div_right hm

private theorem sft_double (m : Nat) (e : Int) : sft (2 * m) e = sft m (e + 1) := by
  unfold sft; by_cases h0 : e ≥ 0
  · simp only [h0, show e + 1 ≥ 0 by omega, ↓reduceIte, Nat.shiftLeft_eq]
    rw [show (e + 1).toNat = e.toNat + 1 by omega, Nat.pow_succ]; grind
  · by_cases h1 : e + 1 ≥ 0
    · obtain rfl : e = -1 := by omega
      simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    · simp only [h0, h1, ↓reduceIte, Nat.shiftRight_eq_div_pow]
      rw [show (-e).toNat = (-(e + 1)).toNat + 1 by omega, Nat.pow_succ, Nat.mul_comm _ 2,
        Nat.mul_div_mul_left _ _ (by omega)]

private theorem sft_mono_e (m : Nat) {e₁ e₂ : Int} (he : e₁ ≤ e₂) : sft m e₁ ≤ sft m e₂ := by
  obtain ⟨k, rfl⟩ : ∃ k : Nat, e₂ = e₁ + k := ⟨(e₂ - e₁).toNat, by omega⟩
  clear he
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show e₁ + ((k + 1 : Nat) : Int) = (e₁ + k) + 1 by omega, ← sft_double]
    exact Nat.le_trans ih (sft_mono_m _ (by omega))

private def magTrunc (p : Nat) (em : Int) (mag : Nat) : Nat :=
  let f := mag / 2 ^ (p - 1)
  let frac := mag % 2 ^ (p - 1)
  let m := if f == 0 then frac else frac + 2 ^ (p - 1)
  let e : Int := if f == 0 then em else (f - 1 : Int) + em
  sft m e

private theorem magTrunc_mono (p : Nat) (_hp : 2 ≤ p) (em : Int) {a b : Nat} (hab : a ≤ b) :
    magTrunc p em a ≤ magTrunc p em b := by
  unfold magTrunc; dsimp only
  have hP : 0 < 2 ^ (p - 1) := Nat.pow_pos (by omega)
  have hfa_le : a / 2 ^ (p - 1) ≤ b / 2 ^ (p - 1) := Nat.div_le_div_right hab
  have hfrA_lt : a % 2 ^ (p - 1) < 2 ^ (p - 1) := Nat.mod_lt _ hP
  by_cases hfeq : a / 2 ^ (p - 1) = b / 2 ^ (p - 1)
  · have hfr_le : a % 2 ^ (p - 1) ≤ b % 2 ^ (p - 1) := by
      have ha := Nat.div_add_mod a (2 ^ (p - 1)); have hb := Nat.div_add_mod b (2 ^ (p - 1))
      rw [hfeq] at ha; omega
    rw [hfeq]; exact sft_mono_m _ (by split <;> omega)
  · have hfb0 : ((b / 2 ^ (p - 1)) == 0) = false := by
      simp only [beq_eq_false_iff_ne]; have := Nat.zero_le (a / 2 ^ (p - 1)); omega
    simp only [hfb0, Bool.false_eq_true, ↓reduceIte]
    by_cases hfa0 : a / 2 ^ (p - 1) = 0
    · simp only [hfa0, beq_self_eq_true, ↓reduceIte]
      exact Nat.le_trans (sft_mono_m _ (by omega)) (sft_mono_e _ (by omega))
    · simp only [beq_false_of_ne hfa0, Bool.false_eq_true, ↓reduceIte]
      calc sft (a % 2 ^ (p - 1) + 2 ^ (p - 1)) (((a / 2 ^ (p - 1) : Nat) : Int) - 1 + em)
          ≤ sft (2 * (b % 2 ^ (p - 1) + 2 ^ (p - 1))) (((a / 2 ^ (p - 1) : Nat) : Int) - 1 + em) := sft_mono_m _ (by omega)
        _ = sft (b % 2 ^ (p - 1) + 2 ^ (p - 1)) (((a / 2 ^ (p - 1) : Nat) : Int) - 1 + em + 1) := sft_double _ _
        _ ≤ sft (b % 2 ^ (p - 1) + 2 ^ (p - 1)) (((b / 2 ^ (p - 1) : Nat) : Int) - 1 + em) := sft_mono_e _ (by omega)

private theorem and_pow2_ne_zero_iff (n k : Nat) :
    (n &&& 2 ^ k ≠ 0) ↔ ((n / 2 ^ k) % 2 ≠ 0) := by
  have h1 : (n &&& 2 ^ k = 0) ↔ n.testBit k = false := by
    constructor
    · intro h; have := congrArg (·.testBit k) h
      simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit, decide_true, Bool.and_true] at this; exact this
    · intro h; apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]; grind
  have h2 : n.testBit k = decide ((n / 2 ^ k) % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
  have : (n / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
  grind

private theorem band_exp_mask (n f e : Nat) :
    n &&& ((2 ^ e - 1) * 2 ^ f) = ((n % 2 ^ (f + e)) / 2 ^ f) * 2 ^ f := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, ← Nat.shiftLeft_eq (2 ^ e - 1) f, Nat.testBit_shiftLeft]
  rw [← Nat.shiftLeft_eq _ f, ← Nat.shiftRight_eq_div_pow _ f, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
  by_cases h1 : f ≤ i
  · have hadd : f + (i - f) = i := by omega
    rw [Nat.testBit_two_pow_sub_one, hadd]
    by_cases h2 : i < f + e
    · have h3 : i - f < e := by omega
      simp [h1, h2, h3]
    · have h3 : ¬(i - f < e) := by omega
      simp [h1, h2, h3]
  · simp [h1]

private theorem truncI_eq_magTrunc_fmt (k : FKind) (f e : Nat)
    (he : 1 ≤ e) (hfe : f + e < 64)
    (hprec : Float.prec k = f + 1)
    (hsign : signMask k = 2 ^ (f + e))
    (hsb : (Float.signBit k).toNat = 2 ^ (f + e))
    (habs : (Float.absMask k).toNat = 2 ^ (f + e) - 1)
    (hfrac : (Float.fracMask k).toNat = 2 ^ f - 1)
    (hinf : (Float.infBits k).toNat = (2 ^ e - 1) * 2 ^ f)
    (hmax : maxFinMag k < (Float.infBits k).toNat)
    (x : UInt64) (hmag : x.toNat % signMask k ≤ maxFinMag k) :
    Float.truncI k x =
      some (if (x.toNat / signMask k) % 2 != 0
            then -(magTrunc (Float.prec k) (Float.emin k) (x.toNat % signMask k) : Int)
            else (magTrunc (Float.prec k) (Float.emin k) (x.toNat % signMask k) : Int)) := by
  have h2f : 0 < 2 ^ f := Nat.pow_pos (by omega)
  have h2fe : 2 ^ f ∣ 2 ^ (f + e) := ⟨2 ^ e, by rw [Nat.pow_add]⟩
  have h_abs : (x &&& Float.absMask k).toNat = x.toNat % 2 ^ (f + e) := by
    rw [UInt64.toNat_and, habs, Nat.and_two_pow_sub_one_eq_mod]
  have h_not_nan : Float.isNaN k x = false := by
    unfold Float.isNaN
    simp only [decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt, h_abs]
    rw [hsign] at hmag; omega
  have h_not_inf : Float.isInf k x = false := by
    unfold Float.isInf
    simp only [beq_eq_false_iff_ne]
    intro heq
    have := congrArg UInt64.toNat heq
    rw [h_abs] at this; rw [hsign] at hmag; omega
  have h_neg : Float.neg k x = ((x.toNat / signMask k) % 2 != 0) := by
    unfold Float.neg
    rw [hsign]
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne]
    have h0 : ((x &&& Float.signBit k) ≠ 0) ↔ ((x &&& Float.signBit k).toNat ≠ 0) := by
      constructor
      · intro h heq; apply h; exact UInt64.toNat_inj.mp heq
      · intro h heq; apply h; exact congrArg UInt64.toNat heq
    rw [h0, UInt64.toNat_and, hsb, and_pow2_ne_zero_iff]
  have h_exp_band : (x &&& Float.infBits k).toNat = ((x.toNat % 2 ^ (f + e)) / 2 ^ f) * 2 ^ f := by
    rw [UInt64.toNat_and, hinf, band_exp_mask]
  have h_exp : (((x &&& Float.infBits k) >>> (Float.prec k - 1).toUInt64).toNat) =
      (x.toNat % 2 ^ (f + e)) / 2 ^ f := by
    have hsh : ((Float.prec k - 1).toUInt64.toNat % 64) = f := by
      rw [hprec, Nat.add_sub_cancel, UInt64.toNat_ofNat']
      have : f < 2 ^ 64 := by
        have : f < 64 := by omega
        omega
      rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (by omega)]
    rw [UInt64.toNat_shiftRight, hsh, Nat.shiftRight_eq_div_pow, h_exp_band, Nat.mul_div_cancel _ h2f]
  have h_exp0 : (x &&& Float.infBits k == 0) = ((x.toNat % 2 ^ (f + e)) / 2 ^ f == 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    constructor
    · intro h
      have := congrArg UInt64.toNat h
      rw [h_exp_band] at this
      exact (Nat.mul_eq_zero.mp this).resolve_right (by omega)
    · intro h
      apply UInt64.toNat_inj.mp
      rw [h_exp_band, h, Nat.zero_mul]; rfl
  have h_frac : (x &&& Float.fracMask k).toNat = (x.toNat % 2 ^ (f + e)) % 2 ^ f := by
    rw [UInt64.toNat_and, hfrac, Nat.and_two_pow_sub_one_eq_mod]
    obtain ⟨m, hm⟩ := h2fe
    rw [hm, Nat.mod_mul_right_mod]
  have h_mant : (Float.mant k x).toNat =
      if (x.toNat % 2 ^ (f + e)) / 2 ^ f == 0 then (x.toNat % 2 ^ (f + e)) % 2 ^ f
      else (x.toNat % 2 ^ (f + e)) % 2 ^ f + 2 ^ f := by
    unfold Float.mant
    rw [h_exp0]
    split
    · exact h_frac
    · have hlt_f : (x.toNat % 2 ^ (f + e)) % 2 ^ f < 2 ^ f := Nat.mod_lt _ h2f
      have h2f_64 : 2 * 2 ^ f < 2 ^ 64 := by
        have : f + 1 ≤ 63 := by omega
        calc 2 * 2 ^ f = 2 ^ (f + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          _ ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) this
          _ < 2 ^ 64 := by decide
      rw [UInt64.toNat_add, UInt64.toNat_add, h_frac, hfrac]
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [h1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  unfold Float.truncI
  rw [h_not_nan, h_not_inf]
  simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, h_neg, Float.expo, h_exp, h_mant]
  simp only [magTrunc, sft, hsign, hprec, Nat.add_sub_cancel]

private theorem truncI_eq_magTrunc (k : FKind) (hk : (widthBits k).isSome) (x : UInt64)
    (hfin : isFiniteBits k x = true) :
    Float.truncI k x =
      some (if (x.toNat / signMask k) % 2 != 0 then -(magTrunc (Float.prec k) (Float.emin k) (x.toNat % signMask k) : Int)
            else (magTrunc (Float.prec k) (Float.emin k) (x.toNat % signMask k) : Int)) := by
  have hmag : x.toNat % signMask k ≤ maxFinMag k := by
    unfold isFiniteBits at hfin; cases hw : widthBits k <;> simp_all
  cases k with
  | double => simp [widthBits] at hk
  | half =>
    exact truncI_eq_magTrunc_fmt .half 10 5 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) x hmag
  | bfloat =>
    exact truncI_eq_magTrunc_fmt .bfloat 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) x hmag
  | float =>
    exact truncI_eq_magTrunc_fmt .float 23 8 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) x hmag

/-- `Float.truncI` is monotone with respect to `ordKey` on finite floats of format `k`. -/
theorem truncI_mono {k : FKind} (hk : (widthBits k).isSome) {x y : UInt64}
    (hx : isFiniteBits k x = true) (hy : isFiniteBits k y = true)
    (hle : ordKey k x ≤ ordKey k y) :
    ∃ vx vy, Float.truncI k x = some vx ∧ Float.truncI k y = some vy ∧ vx ≤ vy := by
  have hp : 2 ≤ Float.prec k := by cases k <;> simp [Float.prec] at hk ⊢
  rw [truncI_eq_magTrunc k hk x hx, truncI_eq_magTrunc k hk y hy]
  refine ⟨_, _, rfl, rfl, ?_⟩
  have hxm : x.toNat % signMask k ≤ maxFinMag k := by
    unfold isFiniteBits at hx; cases hw : widthBits k <;> simp_all
  have hym : y.toNat % signMask k ≤ maxFinMag k := by
    unfold isFiniteBits at hy; cases hw : widthBits k <;> simp_all
  unfold ordKey at hle
  dsimp only at hle
  rw [Nat.min_eq_left hxm, Nat.min_eq_left hym] at hle
  by_cases hnx : (x.toNat / signMask k) % 2 = 0 <;> by_cases hny : (y.toNat / signMask k) % 2 = 0
  · simp only [hnx, hny, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hle ⊢
    have hmt := magTrunc_mono (Float.prec k) hp (Float.emin k) (show x.toNat % signMask k ≤ y.toNat % signMask k by omega)
    omega
  · have hny' : ((y.toNat / signMask k) % 2 != 0) = true := bne_iff_ne.mpr hny
    simp only [hnx, hny', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hle ⊢
    have hx0 : x.toNat % signMask k = 0 := by omega
    have hy0 : y.toNat % signMask k = 0 := by omega
    have hm0 : magTrunc (Float.prec k) (Float.emin k) 0 = 0 := by simp [magTrunc, sft]
    rw [hx0, hy0, hm0]; omega
  · have hnx' : ((x.toNat / signMask k) % 2 != 0) = true := bne_iff_ne.mpr hnx
    simp only [hnx', hny, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hle ⊢
    omega
  · have hnx' : ((x.toNat / signMask k) % 2 != 0) = true := bne_iff_ne.mpr hnx
    have hny' : ((y.toNat / signMask k) % 2 != 0) = true := bne_iff_ne.mpr hny
    simp only [hnx', hny', ↓reduceIte] at hle ⊢
    have hmt := magTrunc_mono (Float.prec k) hp (Float.emin k) (show y.toNat % signMask k ≤ x.toNat % signMask k by omega)
    omega

private theorem intBits_inj {signed : Bool} {w : Nat} (hw1 : 1 ≤ w) (hw2 : w ≤ 64) {v1 v2 : Int}
    (h1 : (if signed then -(2 ^ (w - 1) : Int) ≤ v1 ∧ v1 < 2 ^ (w - 1) else 0 ≤ v1 ∧ v1 < 2 ^ w))
    (h2 : (if signed then -(2 ^ (w - 1) : Int) ≤ v2 ∧ v2 < 2 ^ (w - 1) else 0 ≤ v2 ∧ v2 < 2 ^ w))
    (heq : Float.intBits w v1 = Float.intBits w v2) : v1 = v2 := by
  have hpow : (2 ^ w : Nat) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hw2
  have heqN := congrArg UInt64.toNat heq
  simp only [Float.intBits, UInt64.toNat_ofNat'] at heqN
  have h2w_cast : ((2 ^ w : Nat) : Int) = (2 ^ w : Int) := by simp
  have h2w_pos : (0 : Int) < (2 ^ w : Int) := Int.pow_pos (by omega)
  have hmod_lt : ∀ z : Int, (z % (2 ^ w : Int)).toNat < 2 ^ w := fun z => by
    have hnn := Int.emod_nonneg z (Int.ne_of_gt h2w_pos)
    have hlt := Int.emod_lt_of_pos z h2w_pos
    rw [← h2w_cast] at hlt; omega
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (hmod_lt v1) hpow),
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (hmod_lt v2) hpow)] at heqN
  have hmod : v1 % (2 ^ w : Int) = v2 % (2 ^ w : Int) := by
    have := Int.emod_nonneg v1 (Int.ne_of_gt h2w_pos); have := Int.emod_nonneg v2 (Int.ne_of_gt h2w_pos); omega
  cases signed
  · simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
    rw [Int.emod_eq_of_lt h1.1 h1.2, Int.emod_eq_of_lt h2.1 h2.2] at hmod; exact hmod
  · simp only [↓reduceIte] at h1 h2
    have h2w : (2 ^ w : Int) = 2 * (2 ^ (w - 1) : Int) := by
      cases w with | zero => omega | succ m => simp [Int.pow_succ, Int.mul_comm]
    have hmod_eq : ∀ z : Int, -(2 ^ w : Int) ≤ z → z < (2 ^ w : Int) →
        z % (2 ^ w : Int) = if 0 ≤ z then z else z + (2 ^ w : Int) := fun z hz1 hz2 => by
      split
      · exact Int.emod_eq_of_lt ‹_› hz2
      · rw [← Int.add_emod_right z (2 ^ w : Int), Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hmod_eq v1 (by omega) (by omega), hmod_eq v2 (by omega) (by omega)] at hmod
    split at hmod <;> split at hmod <;> omega

/-- `fptoiIv` soundness: if both endpoints of finite interval `a` convert without overflow to `v`,
then EVERY finite float `x ∈ a` converts without overflow to the exact same `w`-bit integer `v`. -/
theorem fptoiIv_sound {signed : Bool} {w : Nat} {a : Interval} {v : UInt64}
    (h : fptoiIv signed w a = some v) {x : UInt64}
    (hxfin : isFiniteBits a.k x = true) (hx : mem a x) :
    Float.fptoi signed w a.k x = some v := by
  unfold fptoiIv at h; split at h; · simp at h
  rename_i hne
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true', not_or] at hne
  have hk : (widthBits a.k).isSome = true := by cases hw : widthBits a.k <;> simp_all
  have hlo_fin : isFiniteBits a.k a.lo = true := by cases hf : isFiniteBits a.k a.lo <;> simp_all
  have hhi_fin : isFiniteBits a.k a.hi = true := by cases hf : isFiniteBits a.k a.hi <;> simp_all
  cases h1 : Float.fptoi signed w a.k a.lo with
  | none => simp [h1] at h
  | some v1 =>
    cases h2 : Float.fptoi signed w a.k a.hi with
    | none => simp [h1, h2] at h
    | some v2 =>
      rw [h1, h2] at h; dsimp only at h
      split at h
      · rename_i hv12; obtain rfl : v1 = v := by cases h; rfl
        obtain ⟨tlo, tx, htlo, htx, hle1⟩ := truncI_mono hk hlo_fin hxfin hx.1
        obtain ⟨tx', thi, htx', hthi, hle2⟩ := truncI_mono hk hxfin hhi_fin hx.2
        rw [htx] at htx'; injection htx' with htx_eq; subst htx_eq
        let inRange (t : Int) : Bool :=
          if signed then decide (-(2 ^ (w - 1) : Int) ≤ t) && decide (t < 2 ^ (w - 1))
          else decide (0 ≤ t) && decide (t < 2 ^ w)
        have hin : ∀ t, inRange t = true →
            (if signed then -(2 ^ (w - 1) : Int) ≤ t ∧ t < 2 ^ (w - 1) else 0 ≤ t ∧ t < 2 ^ w) :=
          fun t ht => by cases signed <;> simp_all [inRange]
        unfold Float.fptoi at h1 h2 ⊢; rw [htlo] at h1; rw [hthi] at h2; rw [htx]
        change (if inRange tlo = true then some (Float.intBits w tlo) else none) = some v1 at h1
        change (if inRange thi = true then some (Float.intBits w thi) else none) = some v2 at h2
        split at h1
        · split at h2
          · injection h1 with h1'; injection h2 with h2'
            have hinj := intBits_inj (by omega) (by omega) (hin tlo ‹_›) (hin thi ‹_›) (by rw [h1', h2', beq_iff_eq.mp hv12])
            have htx_eq : tx = tlo := by omega
            subst htx_eq; change (if inRange tx = true then some (Float.intBits w tx) else none) = some v1
            simp [‹inRange tx = true›, h1']
          · cases h2
        · cases h1
      · cases h

/-! ### Certified rational interval enclosure soundness (`encloseRat`, `decodeRat`) -/

private theorem pow2_pos (e : Int) : (0 : Rat) < pow2 e := by
  unfold pow2
  split
  · have : (0 : Nat) < 2 ^ e.toNat := Nat.pow_pos (by omega)
    exact_mod_cast this
  · have hpos : (0 : Rat) < ((2 ^ (-e).toNat : Nat) : Rat) := by
      exact_mod_cast (Nat.pow_pos (by omega) : 0 < 2 ^ (-e).toNat)
    rw [Rat.mkRat_eq_div, Rat.div_def]; push_cast; rw [Rat.one_mul]
    exact Rat.inv_pos.mpr hpos

private theorem pow2_succ (e : Int) : pow2 (e + 1) = 2 * pow2 e := by
  unfold pow2
  by_cases h0 : 0 ≤ e
  · have h1 : 0 ≤ e + 1 := by omega
    simp only [h0, h1, ↓reduceIte]
    have ht : (e + 1).toNat = e.toNat + 1 := by omega
    rw [ht, Nat.pow_succ, Nat.mul_comm]
    push_cast; rfl
  · by_cases h1 : 0 ≤ e + 1
    · have he : e = -1 := by omega
      subst he
      simp [Rat.mkRat_eq_div]; grind
    · simp only [h0, h1, ↓reduceIte]
      have ht : (-e).toNat = (-(e + 1)).toNat + 1 := by omega
      rw [ht, Nat.pow_succ, Rat.mkRat_eq_div, Rat.mkRat_eq_div]
      have hp : (0 : Rat) < ((2 ^ (-(e + 1)).toNat : Nat) : Rat) := by
        exact_mod_cast (Nat.pow_pos (by omega) : 0 < 2 ^ (-(e + 1)).toNat)
      push_cast
      have hne : ((2 ^ (-(e + 1)).toNat : Nat) : Rat) ≠ 0 := by grind
      have hprodne : ((2 ^ (-(e + 1)).toNat : Nat) : Rat) * 2 ≠ 0 := by grind
      have hcancel1 := Rat.div_mul_cancel (a := (1 : Rat)) hne
      have hcancel2 := Rat.div_mul_cancel (a := (1 : Rat)) hprodne
      have : (1 / ((2 ^ (-(e + 1)).toNat : Nat) : Rat)) * ((2 ^ (-(e + 1)).toNat : Nat) : Rat) =
          (2 * (1 / (((2 ^ (-(e + 1)).toNat : Nat) : Rat) * 2))) * ((2 ^ (-(e + 1)).toNat : Nat) : Rat) := by
        grind
      grind

private theorem pow2_add_nat (e : Int) (n : Nat) : pow2 (e + n) = (2 ^ n : Nat) * pow2 e := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : e + ((n + 1 : Nat) : Int) = (e + (n : Int)) + 1 := by omega
    rw [he, pow2_succ, ih, Nat.pow_succ, Nat.mul_comm (2 ^ n) 2]
    push_cast; grind

private theorem pow2_le_pow2 {a b : Int} (h : a ≤ b) : pow2 a ≤ pow2 b := by
  obtain ⟨k, hk⟩ : ∃ k : Nat, b = a + k := ⟨(b - a).toNat, by omega⟩
  subst hk
  rw [pow2_add_nat]
  have h1 : (1 : Rat) ≤ (2 ^ k : Nat) := by
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    exact_mod_cast this
  have hp := pow2_pos a
  have := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hp)
  simpa using this

private theorem magRat_nonneg (mb : Nat) (bias : Int) (mag : Nat) : 0 ≤ magRat mb bias mag := by
  unfold magRat
  dsimp only
  split
  · exact Rat.mul_nonneg (Rat.natCast_nonneg) (Rat.le_of_lt (pow2_pos _))
  · exact Rat.mul_nonneg (Rat.natCast_nonneg) (Rat.le_of_lt (pow2_pos _))

private theorem magRat_pos_of_ne_zero (mb : Nat) (bias : Int) {mag : Nat} (h : mag ≠ 0) :
    0 < magRat mb bias mag := by
  unfold magRat
  dsimp only
  by_cases he : mag / 2 ^ mb = 0
  · simp only [he, beq_self_eq_true, ↓reduceIte]
    have hm : 0 < mag % 2 ^ mb := by
      have hdm := Nat.div_add_mod mag (2 ^ mb)
      rw [he, Nat.mul_zero, Nat.zero_add] at hdm
      omega
    exact Rat.mul_pos (by exact_mod_cast hm) (pow2_pos _)
  · have hbe : (mag / 2 ^ mb == 0) = false := beq_false_of_ne he
    simp only [hbe, Bool.false_eq_true, ↓reduceIte]
    have hm : 0 < mag % 2 ^ mb + 2 ^ mb := by
      have : 0 < 2 ^ mb := Nat.pow_pos (by omega)
      omega
    exact Rat.mul_pos (by exact_mod_cast hm) (pow2_pos _)

private theorem magRat_strict_mono (mb : Nat) (bias : Int) {a b : Nat} (hab : a < b) :
    magRat mb bias a < magRat mb bias b := by
  have hP : 0 < 2 ^ mb := Nat.pow_pos (by omega)
  have hfa : a / 2 ^ mb ≤ b / 2 ^ mb := Nat.div_le_div_right (Nat.le_of_lt hab)
  have hma_lt : a % 2 ^ mb < 2 ^ mb := Nat.mod_lt _ hP
  have hmb_lt : b % 2 ^ mb < 2 ^ mb := Nat.mod_lt _ hP
  unfold magRat
  dsimp only
  by_cases hfeq : a / 2 ^ mb = b / 2 ^ mb
  · have hmlt : a % 2 ^ mb < b % 2 ^ mb := by
      have ha_eq := Nat.div_add_mod a (2 ^ mb)
      have hb_eq := Nat.div_add_mod b (2 ^ mb)
      rw [hfeq] at ha_eq
      omega
    rw [hfeq]
    split
    · exact Rat.mul_lt_mul_of_pos_right (by exact_mod_cast hmlt) (pow2_pos _)
    · exact Rat.mul_lt_mul_of_pos_right (by exact_mod_cast (Nat.add_lt_add_right hmlt (2 ^ mb))) (pow2_pos _)
  · have hflt : a / 2 ^ mb < b / 2 ^ mb := by omega
    have hfb : (b / 2 ^ mb == 0) = false := by
      simp only [beq_eq_false_iff_ne]
      exact Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hflt)
    simp only [hfb, Bool.false_eq_true, ↓reduceIte]
    have hloB : (2 ^ mb : Nat) * pow2 (((b / 2 ^ mb : Nat) : Int) - bias - mb) ≤
        ((b % 2 ^ mb + 2 ^ mb : Nat) : Rat) * pow2 (((b / 2 ^ mb : Nat) : Int) - bias - mb) :=
      Rat.mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 ^ mb ≤ b % 2 ^ mb + 2 ^ mb by omega)) (Rat.le_of_lt (pow2_pos _))
    have hhiA : (if (a / 2 ^ mb == 0) = true then ((a % 2 ^ mb : Nat) : Rat) * pow2 (1 - bias - mb)
        else ((a % 2 ^ mb + 2 ^ mb : Nat) : Rat) * pow2 (((a / 2 ^ mb : Nat) : Int) - bias - mb)) <
        ((2 ^ mb : Nat) : Rat) * pow2 (((a / 2 ^ mb : Nat) : Int) + 1 - bias - mb) := by
      by_cases hfa0 : a / 2 ^ mb = 0
      · simp only [hfa0, beq_self_eq_true, ↓reduceIte, Int.natCast_zero, Int.zero_add]
        exact Rat.mul_lt_mul_of_pos_right (by exact_mod_cast hma_lt) (pow2_pos _)
      · simp only [beq_false_of_ne hfa0, Bool.false_eq_true, ↓reduceIte]
        have h1 : ((a % 2 ^ mb + 2 ^ mb : Nat) : Rat) * pow2 (((a / 2 ^ mb : Nat) : Int) - bias - mb) <
            ((2 * 2 ^ mb : Nat) : Rat) * pow2 (((a / 2 ^ mb : Nat) : Int) - bias - mb) :=
          Rat.mul_lt_mul_of_pos_right (by exact_mod_cast (show a % 2 ^ mb + 2 ^ mb < 2 * 2 ^ mb by omega)) (pow2_pos _)
        have h2 : ((2 * 2 ^ mb : Nat) : Rat) * pow2 (((a / 2 ^ mb : Nat) : Int) - bias - mb) =
            ((2 ^ mb : Nat) : Rat) * pow2 (((a / 2 ^ mb : Nat) : Int) + 1 - bias - mb) := by
          rw [show ((a / 2 ^ mb : Nat) : Int) + 1 - bias - mb = (((a / 2 ^ mb : Nat) : Int) - bias - mb) + 1 by omega,
            pow2_succ]; push_cast; grind
        rw [← h2]; exact h1
    have hmid : ((2 ^ mb : Nat) : Rat) * pow2 (((a / 2 ^ mb : Nat) : Int) + 1 - bias - mb) ≤
        ((2 ^ mb : Nat) : Rat) * pow2 (((b / 2 ^ mb : Nat) : Int) - bias - mb) :=
      Rat.mul_le_mul_of_nonneg_left (pow2_le_pow2 (by omega)) Rat.natCast_nonneg
    grind

private theorem magRat_le_of_le (mb : Nat) (bias : Int) {a b : Nat}
    (h : magRat mb bias a ≤ magRat mb bias b) : a ≤ b :=
  Nat.le_of_not_lt fun hlt => by have := magRat_strict_mono mb bias hlt; grind

theorem isFiniteBits_ofOrdKey (k : FKind) (hk : (widthBits k).isSome) (key : Nat)
    (h : key ≤ 2 * maxFinMag k) : isFiniteBits k (ofOrdKey k key) = true := by
  by_cases hlt : key < maxFinMag k <;>
  cases k with
  | double => simp [widthBits] at hk
  | half | bfloat | float =>
    simp only [isFiniteBits, widthBits, ofOrdKey, signMask, maxFinMag] at h hlt ⊢
    simp only [hlt, ↓reduceIte, UInt64.toNat_ofNat']
    repeat rw [Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_true (by omega)

/-- Exact rational order on finite floats agrees with `ordKey`: if `decodeRat k x = some qx`,
`decodeRat k y = some qy`, and `qx ≤ qy`, then `ordKey k x ≤ ordKey k y`. -/
theorem decodeRat_ordKey_mono {k : FKind} {x y : UInt64} {qx qy : Rat}
    (hx : decodeRat k x = some qx) (hy : decodeRat k y = some qy) (hle : qx ≤ qy) :
    ordKey k x ≤ ordKey k y := by
  unfold decodeRat at hx hy
  split at hx; · cases hx
  split at hy; · cases hy
  rename_i hxfin hyfin
  have hxfin' : isFiniteBits k x = true := by simpa using hxfin
  have hyfin' : isFiniteBits k y = true := by simpa using hyfin
  cases hf : fmtParams k with
  | none => rw [hf] at hx; cases hx
  | some p =>
    obtain ⟨eb, mb, emin, emax⟩ := p
    rw [hf] at hx hy
    simp only [Option.some.injEq] at hx hy
    have hxm : x.toNat % signMask k ≤ maxFinMag k := by
      unfold isFiniteBits at hxfin'; cases hw : widthBits k <;> simp_all
    have hym : y.toNat % signMask k ≤ maxFinMag k := by
      unfold isFiniteBits at hyfin'; cases hw : widthBits k <;> simp_all
    unfold ordKey
    dsimp only
    rw [Nat.min_eq_left hxm, Nat.min_eq_left hym]
    let bias : Int := 2 ^ (eb - 1) - 1
    let vx := magRat mb bias (x.toNat % signMask k)
    let vy := magRat mb bias (y.toNat % signMask k)
    have hvx : 0 ≤ vx := magRat_nonneg mb bias _
    have hvy : 0 ≤ vy := magRat_nonneg mb bias _
    by_cases hnx : ((x.toNat / signMask k) % 2 != 0) = true <;>
    by_cases hny : ((y.toNat / signMask k) % 2 != 0) = true
    · simp only [hnx, hny, ↓reduceIte] at hx hy ⊢
      have := magRat_le_of_le mb bias (show vy ≤ vx by grind); omega
    · simp only [hnx, hny, Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [hnx, hny, Bool.false_eq_true, ↓reduceIte] at hx hy ⊢
      have hx0 : x.toNat % signMask k = 0 := Classical.byContradiction fun h0 => by
        have := magRat_pos_of_ne_zero mb bias h0; grind
      have hy0 : y.toNat % signMask k = 0 := Classical.byContradiction fun h0 => by
        have := magRat_pos_of_ne_zero mb bias h0; grind
      omega
    · simp only [hnx, hny, Bool.false_eq_true, ↓reduceIte] at hx hy ⊢
      have := magRat_le_of_le mb bias (show vx ≤ vy by grind); omega

private theorem encloseRat_unpack {k : FKind} {lo hi : Rat} {u : Nat} {iv : Interval}
    (h : encloseRat k lo hi u = some iv) :
    iv.k = k ∧ (widthBits k).isSome ∧ isFiniteBits k iv.lo = true ∧ isFiniteBits k iv.hi = true ∧
    ordKey k iv.lo ≤ ordKey k iv.hi ∧
    ∃ bLo bHi qLo qHi,
      isFiniteBits k bLo = true ∧ isFiniteBits k bHi = true ∧
      decodeRat k bLo = some qLo ∧ decodeRat k bHi = some qHi ∧
      qLo ≤ lo ∧ hi ≤ qHi ∧
      mem iv bLo ∧ mem iv bHi ∧
      ordKey k iv.lo + u = ordKey k bLo ∧ ordKey k bHi + u = ordKey k iv.hi := by
  unfold encloseRat at h; dsimp only [bind, Option.bind] at h
  split at h; · cases h
  rename_i hok1; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hok1
  have hk : (widthBits k).isSome = true := by cases hw : widthBits k <;> simp_all
  obtain ⟨bLo, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨bHi, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h; · cases h
  rename_i hfin; simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hfin
  have hbLoFin : isFiniteBits k bLo = true := by cases hf : isFiniteBits k bLo <;> simp_all
  have hbHiFin : isFiniteBits k bHi = true := by cases hf : isFiniteBits k bHi <;> simp_all
  obtain ⟨qLo, hqLo, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨qHi, hqHi, h⟩ := Option.bind_eq_some_iff.mp h
  split at h; · cases h
  rename_i hordq; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hordq
  split at h; · cases h
  rename_i hbd; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hbd
  cases h
  have hloTop : ordKey k bLo - u ≤ 2 * maxFinMag k := Nat.le_trans (Nat.sub_le _ _) (ordKey_le_top k bLo)
  have hloKey := ordKey_ofOrdKey k hk (ordKey k bLo - u) hloTop
  have hhiKey := ordKey_ofOrdKey k hk (ordKey k bHi + u) hbd.2
  refine ⟨rfl, hk, isFiniteBits_ofOrdKey k hk _ hloTop, isFiniteBits_ofOrdKey k hk _ hbd.2,
    by dsimp only; rw [hloKey, hhiKey]; omega, bLo, bHi, qLo, qHi, hbLoFin, hbHiFin, hqLo, hqHi,
    by grind, by grind, ?_, ?_, by dsimp only; rw [hloKey]; omega, by dsimp only; rw [hhiKey]⟩
  · unfold mem; dsimp only; rw [hloKey, hhiKey]; omega
  · unfold mem; dsimp only; rw [hloKey, hhiKey]; omega

/-- **Certified rational enclosure soundness (`encloseRat`):** whenever `encloseRat k lo hi u`
returns `some iv`, `iv` is a valid finite float interval bracketing certified float endpoints
`bLo, bHi` with `decodeRat k bLo ≤ lo ≤ hi ≤ decodeRat k bHi`, widened outward by `u` ULPs on
both sides. -/
theorem encloseRat_sound {k : FKind} {lo hi : Rat} {u : Nat} {iv : Interval}
    (h : encloseRat k lo hi u = some iv) :
    (widthBits k).isSome ∧ isFiniteBits k iv.lo = true ∧ isFiniteBits k iv.hi = true ∧
    ordKey k iv.lo ≤ ordKey k iv.hi ∧
    ∃ bLo bHi qLo qHi,
      isFiniteBits k bLo = true ∧ isFiniteBits k bHi = true ∧
      decodeRat k bLo = some qLo ∧ decodeRat k bHi = some qHi ∧
      qLo ≤ lo ∧ hi ≤ qHi ∧
      mem iv bLo ∧ mem iv bHi ∧
      ordKey k iv.lo + u = ordKey k bLo ∧ ordKey k bHi + u = ordKey k iv.hi :=
  (encloseRat_unpack h).2

/-- Every finite float `x` whose exact rational value lies in `[lo, hi]` lies inside `encloseRat k lo hi u`. -/
theorem encloseRat_mem_rat {k : FKind} {lo hi q : Rat} {u : Nat} {iv : Interval} {x : UInt64}
    (h : encloseRat k lo hi u = some iv) (hx : decodeRat k x = some q)
    (hlo : lo ≤ q) (hhi : q ≤ hi) : mem iv x := by
  obtain ⟨hk, _, _, _, _, bLo, bHi, qLo, qHi, _, _, hqLo, hqHi, hqLo_le, hhi_le, hmLo, hmHi, _, _⟩ :=
    encloseRat_unpack h
  have hle1 : ordKey k bLo ≤ ordKey k x := decodeRat_ordKey_mono hqLo hx (Rat.le_trans hqLo_le hlo)
  have hle2 : ordKey k x ≤ ordKey k bHi := decodeRat_ordKey_mono hx hqHi (Rat.le_trans hhi hhi_le)
  unfold mem at hmLo hmHi ⊢; rw [hk] at hmLo hmHi ⊢
  exact ⟨Nat.le_trans hmLo.1 hle1, Nat.le_trans hle2 hmHi.2⟩

end AIRLean.Sem.SpecUlp
