import AIRLean.Overflow.KnownBitsDefs

/-!
# Known-bits abstract domain (`V44b`/`V45`)

A pure-Lean `KnownBits` abstract domain over `w`-bit bitvectors (`zeroMask`, `oneMask`) with
kernel-checked soundness theorems for every transfer function (`top`, `const`, `not`, `and`, `or`,
`xor`, `shl`, `lshr`, `add`, `sub`, `mulPow2`, `zext`, `trunc`, `sext`, `extract`, `concat`,
`concatW`, `join`, `ofRange`) and unsigned interval extraction (`uMin`, `uMax`).

Wired into `AIRLean.Overflow.Check` (`aav`) to sharpen bit-level bounds on bitwise and shift
operations without sacrificing soundness (zero false positives) and into `AIRLean.Symb.KnownBits`
for bit-level invariant analysis of `Symb.Prog` formulas.
-/

namespace AIRLean
namespace KnownBits

/-- Concrete `x : BitVec w` conforms to `kb`. -/
def Sound {w : Nat} (kb : KnownBits w) (x : BitVec w) : Prop :=
  (x &&& kb.zeroMask) = 0#w ∧ (x &&& kb.oneMask) = kb.oneMask

theorem sound_iff_bits {w : Nat} (kb : KnownBits w) (x : BitVec w) :
    Sound kb x ↔
      (∀ i < w, kb.zeroMask.getLsbD i = true → x.getLsbD i = false) ∧
      (∀ i < w, kb.oneMask.getLsbD i = true → x.getLsbD i = true) := by
  constructor
  · rintro ⟨hz, ho⟩
    refine ⟨fun i _ h => ?_, fun i _ h => ?_⟩
    · simpa [BitVec.getLsbD_and, BitVec.getLsbD_zero, h] using congrArg (·.getLsbD i) hz
    · simpa [BitVec.getLsbD_and, h] using congrArg (·.getLsbD i) ho
  · rintro ⟨hz, ho⟩
    refine ⟨BitVec.eq_of_getLsbD_eq fun i hi => ?_, BitVec.eq_of_getLsbD_eq fun i hi => ?_⟩
    · simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]; cases h : kb.zeroMask.getLsbD i <;> simp [hz i hi, h]
    · simp only [BitVec.getLsbD_and]; cases h : kb.oneMask.getLsbD i <;> simp [ho i hi, h]

/-! ## Soundness theorems -/

theorem sound_top {w : Nat} (x : BitVec w) : Sound (top w) x := by simp [Sound, top]

theorem sound_const {w : Nat} (c : BitVec w) : Sound (const c) c := by
  rw [sound_iff_bits]; exact ⟨fun i hi h => by simpa [const, hi] using h, fun i _ h => h⟩

theorem sound_not {w : Nat} {a : KnownBits w} {x : BitVec w} (ha : Sound a x) :
    Sound (not a) (~~~x) := by
  rw [sound_iff_bits] at ha ⊢
  refine ⟨fun i hi h => ?_, fun i hi h => ?_⟩ <;> simp only [not] at h
  · rw [BitVec.getLsbD_not, decide_eq_true hi, Bool.true_and, ha.2 i hi h]; rfl
  · rw [BitVec.getLsbD_not, decide_eq_true hi, Bool.true_and, ha.1 i hi h]; rfl

theorem sound_and {w : Nat} {a b : KnownBits w} {x y : BitVec w}
    (ha : Sound a x) (hb : Sound b y) :
    Sound (and a b) (x &&& y) := by
  rw [sound_iff_bits] at ha hb ⊢
  refine ⟨fun i hi h => ?_, fun i hi h => ?_⟩
  · simp only [and, BitVec.getLsbD_or, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [BitVec.getLsbD_and, ha.1 i hi h]
    · simp [BitVec.getLsbD_and, hb.1 i hi h]
  · simp only [and, BitVec.getLsbD_and, Bool.and_eq_true] at h
    simp [BitVec.getLsbD_and, ha.2 i hi h.1, hb.2 i hi h.2]

theorem sound_or {w : Nat} {a b : KnownBits w} {x y : BitVec w}
    (ha : Sound a x) (hb : Sound b y) :
    Sound (or a b) (x ||| y) := by
  rw [sound_iff_bits] at ha hb ⊢
  refine ⟨fun i hi h => ?_, fun i hi h => ?_⟩
  · simp only [or, BitVec.getLsbD_and, Bool.and_eq_true] at h
    simp [BitVec.getLsbD_or, ha.1 i hi h.1, hb.1 i hi h.2]
  · simp only [or, BitVec.getLsbD_or, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [BitVec.getLsbD_or, ha.2 i hi h]
    · simp [BitVec.getLsbD_or, hb.2 i hi h]

theorem sound_xor {w : Nat} {a b : KnownBits w} {x y : BitVec w}
    (ha : Sound a x) (hb : Sound b y) :
    Sound (xor a b) (x ^^^ y) := by
  rw [sound_iff_bits] at ha hb ⊢
  refine ⟨fun i hi h => ?_, fun i hi h => ?_⟩ <;>
    simp only [xor, BitVec.getLsbD_or, BitVec.getLsbD_and, Bool.or_eq_true, Bool.and_eq_true] at h
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [BitVec.getLsbD_xor, ha.1 i hi h1, hb.1 i hi h2]
    · simp [BitVec.getLsbD_xor, ha.2 i hi h1, hb.2 i hi h2]
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [BitVec.getLsbD_xor, ha.1 i hi h1, hb.2 i hi h2]
    · simp [BitVec.getLsbD_xor, ha.2 i hi h1, hb.1 i hi h2]

private theorem sound_remap {w w' : Nat} {a : KnownBits w} {b : KnownBits w'}
    {x : BitVec w} {y : BitVec w'} (p : Nat → Prop) [DecidablePred p] (f : Nat → Nat)
    (ha : Sound a x)
    (hf : ∀ i < w', p i → f i < w)
    (hy : ∀ i < w', y.getLsbD i = if p i then x.getLsbD (f i) else false)
    (hz : ∀ i < w', p i → b.zeroMask.getLsbD i = true → a.zeroMask.getLsbD (f i) = true)
    (ho : ∀ i < w', b.oneMask.getLsbD i = true → p i ∧ a.oneMask.getLsbD (f i) = true) :
    Sound b y := by
  rw [sound_iff_bits] at ha ⊢
  refine ⟨fun i hi h => ?_, fun i hi h => ?_⟩
  · rw [hy i hi]; split
    · exact ha.1 (f i) (hf i hi ‹_›) (hz i hi ‹_› h)
    · rfl
  · obtain ⟨hp, ho'⟩ := ho i hi h; rw [hy i hi, ite_eq_left hp]; exact ha.2 (f i) (hf i hi hp) ho'

theorem sound_shl {w : Nat} {a : KnownBits w} {x : BitVec w} (k : Nat) (ha : Sound a x) :
    Sound (shl a k) (x <<< k) :=
  sound_remap (fun i => ¬ i < k) (· - k) ha (fun _ hi hp => by omega)
    (fun i hi => by
      simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
      by_cases hlt : i < k <;> simp only [hlt, not_true_eq_false, not_false_eq_true, decide_true,
        decide_false, Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and, ite_true, ite_false])
    (fun i hi hp h => by
      have hsub : i - k < w := by omega
      simp only [shl, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_not,
        BitVec.getLsbD_allOnes, hi, hsub, decide_true, Bool.true_and, hp, decide_false,
        Bool.not_false, Bool.not_true, Bool.or_eq_true, Bool.false_eq_true, or_false] at h
      exact h)
    (fun i hi h => by
      simp only [shl, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not] at h
      exact h)

theorem sound_lshr {w : Nat} {a : KnownBits w} {x : BitVec w} (k : Nat) (ha : Sound a x) :
    Sound (lshr a k) (x >>> k) :=
  sound_remap (fun i => k + i < w) (k + ·) ha (fun _ _ hp => hp)
    (fun i _ => by
      simp only [BitVec.getLsbD_ushiftRight]; split
      · rfl
      · exact BitVec.getLsbD_of_ge x (k + i) (by omega))
    (fun i hi hp h => by
      simpa [lshr, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_not,
        BitVec.getLsbD_allOnes, hi, hp] using h)
    (fun i _ h => by
      simp only [lshr, BitVec.getLsbD_ushiftRight] at h
      by_cases hp : k + i < w
      · exact ⟨hp, h⟩
      · rw [BitVec.getLsbD_of_ge a.oneMask (k + i) (by omega)] at h; cases h)

private theorem carry_mono {w : Nat} {u v u' v' : BitVec w}
    (hu : ∀ j < w, u.getLsbD j = true → u'.getLsbD j = true)
    (hv : ∀ j < w, v.getLsbD j = true → v'.getLsbD j = true) :
    ∀ i ≤ w, BitVec.carry i u v false = true → BitVec.carry i u' v' false = true := by
  intro i hi; induction i with
  | zero => simp [BitVec.carry_zero]
  | succ j ih =>
    intro hc; rw [BitVec.carry_succ] at hc ⊢; unfold Bool.atLeastTwo at hc ⊢
    have hj : j < w := by omega
    have hcu := ih (by omega)
    cases h1 : u.getLsbD j <;> cases h2 : v.getLsbD j <;> cases h3 : BitVec.carry j u v false <;>
      simp [h1, h2, h3] at hc
    all_goals simp [hu j hj, hv j hj, hcu, h1, h2, h3]

private theorem xor_add_eq_carry {w : Nat} (u v : BitVec w) (i : Nat) (hi : i < w) :
    ((u + v) ^^^ u ^^^ v).getLsbD i = BitVec.carry i u v false := by
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_add hi]
  cases u.getLsbD i <;> cases v.getLsbD i <;> cases BitVec.carry i u v false <;> rfl

theorem sound_add {w : Nat} {a b : KnownBits w} {x y : BitVec w}
    (ha : Sound a x) (hb : Sound b y) :
    Sound (add a b) (x + y) := by
  have ha' := (sound_iff_bits a x).mp ha; have hb' := (sound_iff_bits b y).mp hb
  let cVec : BitVec w := (x + y) ^^^ x ^^^ y
  have hxy : x + y = (x ^^^ y) ^^^ cVec := BitVec.eq_of_getLsbD_eq fun i hi => by
    simp only [cVec, BitVec.getLsbD_xor]
    cases (x + y).getLsbD i <;> cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
  let aMax := ~~~a.zeroMask; let bMax := ~~~b.zeroMask
  have leMax : ∀ (m v : BitVec w), (∀ j < w, m.getLsbD j = true → v.getLsbD j = false) →
      ∀ j < w, v.getLsbD j = true → (~~~m).getLsbD j = true := fun m v hm j hj hv => by
    simp only [BitVec.getLsbD_not, hj, decide_true, Bool.true_and, Bool.not_eq_true']
    cases h : m.getLsbD j <;> simp_all
  have hcarrySound : Sound ⟨~~~((aMax + bMax) ^^^ aMax ^^^ bMax),
      (a.oneMask + b.oneMask) ^^^ a.oneMask ^^^ b.oneMask⟩ cVec := by
    rw [sound_iff_bits]
    refine ⟨fun i hi h => ?_, fun i hi h => ?_⟩
    · simp only [BitVec.getLsbD_not, hi, decide_true, Bool.true_and, Bool.not_eq_true'] at h
      rw [xor_add_eq_carry aMax bMax i hi] at h; rw [xor_add_eq_carry x y i hi]
      cases hcx : BitVec.carry i x y false
      · rfl
      · have hle := carry_mono (leMax a.zeroMask x ha'.1) (leMax b.zeroMask y hb'.1) i (by omega) hcx
        rw [hle] at h; cases h
    · rw [xor_add_eq_carry a.oneMask b.oneMask i hi] at h
      rw [xor_add_eq_carry x y i hi]; exact carry_mono ha'.2 hb'.2 i (by omega) h
  rw [hxy]; exact sound_xor (sound_xor ha hb) hcarrySound

theorem sound_sub {w : Nat} {a b : KnownBits w} {x y : BitVec w}
    (ha : Sound a x) (hb : Sound b y) :
    Sound (sub a b) (x - y) := by
  rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  exact sound_add ha (sound_add (sound_not hb) (sound_const 1#w))

theorem sound_mulPow2 {w : Nat} {a : KnownBits w} {x : BitVec w} (k : Nat) (ha : Sound a x) :
    Sound (mulPow2 a k) (x * BitVec.ofNat w (2 ^ k)) := by
  have hmul : x * BitVec.ofNat w (2 ^ k) = x <<< k := BitVec.eq_of_toNat_eq (by
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq, Nat.mul_mod_mod])
  rw [hmul]; exact sound_shl k ha

theorem sound_zext {w w' : Nat} {a : KnownBits w} {x : BitVec w} (_hw : w ≤ w') (ha : Sound a x) :
    Sound (zext a w') (x.setWidth w') :=
  sound_remap (· < w) id ha (fun _ _ hp => hp)
    (fun i hi => by
      simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]; split
      · rfl
      · exact BitVec.getLsbD_of_ge x i (by omega))
    (fun i hi hp h => by
      simpa [zext, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_not,
        BitVec.getLsbD_allOnes, hi, hp] using h)
    (fun i hi h => by
      simp only [zext, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and] at h
      by_cases hp : i < w
      · exact ⟨hp, h⟩
      · rw [BitVec.getLsbD_of_ge a.oneMask i (by omega)] at h; cases h)

theorem sound_trunc {w w' : Nat} {a : KnownBits w} {x : BitVec w} (hw : w' ≤ w) (ha : Sound a x) :
    Sound (trunc a w') (x.setWidth w') :=
  sound_remap (fun _ => True) (fun i => i) ha (fun _ hi _ => by omega)
    (fun i hi => by simp [BitVec.getLsbD_setWidth, hi])
    (fun i hi _ h => by simpa [trunc, BitVec.getLsbD_setWidth, hi] using h)
    (fun i hi h => ⟨trivial, by simpa [trunc, BitVec.getLsbD_setWidth, hi] using h⟩)

private theorem sext_mask_sound {aw w : Nat} (haw : 0 < aw) {m x : BitVec aw} {b : Bool}
    (hm : ∀ i < aw, m.getLsbD i = true → x.getLsbD i = b) :
    ∀ i < w, ((m.setWidth w) ||| if m.msb then (~~~((BitVec.allOnes aw).setWidth w)) else 0#w).getLsbD i = true →
      (x.signExtend w).getLsbD i = b := by
  intro i hi h
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    Bool.or_eq_true] at h
  simp only [BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and]
  by_cases hlt : i < aw
  · simp only [hlt, ↓reduceIte]
    rcases h with h1 | h2
    · exact hm i hlt h1
    · split at h2 <;> simp [hi, hlt] at h2
  · simp only [hlt, ↓reduceIte]
    rcases h with h1 | h2
    · rw [BitVec.getLsbD_of_ge m i (by omega)] at h1; cases h1
    · split at h2
      · next hmsb =>
        rw [BitVec.msb_eq_getLsbD_last] at hmsb ⊢
        exact hm (aw - 1) (by omega) hmsb
      · simp at h2

theorem sound_sext {aw w : Nat} {a : KnownBits aw} {x : BitVec aw} (ha : Sound a x) :
    Sound (sext a w) (x.signExtend w) := by
  unfold sext
  by_cases haw : aw = 0
  · subst haw; simp only [beq_self_eq_true, ↓reduceIte]
    have hx0 : x.signExtend w = 0#w := BitVec.eq_of_getLsbD_eq fun i hi => by
      simp only [BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and, Nat.not_lt_zero,
        ↓reduceIte, BitVec.getLsbD_zero, BitVec.msb_eq_getLsbD_last]
      exact BitVec.getLsbD_of_ge x 0 (Nat.zero_le 0)
    rw [hx0]; exact sound_const 0#w
  · simp only [beq_iff_eq, haw, ↓reduceIte]; rw [sound_iff_bits] at ha ⊢
    exact ⟨sext_mask_sound (Nat.pos_of_ne_zero haw) ha.1,
           sext_mask_sound (Nat.pos_of_ne_zero haw) ha.2⟩

theorem sound_extract {aw : Nat} {a : KnownBits aw} {x : BitVec aw} (lo w : Nat)
    (ha : Sound a x) :
    Sound (extract a lo w) (x.extractLsb' lo w) :=
  sound_remap (fun i => lo + i < aw) (lo + ·) ha (fun _ _ hp => hp)
    (fun i hi => by
      simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]; split
      · rfl
      · exact BitVec.getLsbD_of_ge x (lo + i) (by omega))
    (fun i hi hp h => by
      simpa [extract, BitVec.getLsbD_or, BitVec.getLsbD_extractLsb', BitVec.getLsbD_not,
        BitVec.getLsbD_allOnes, hi, hp] using h)
    (fun i hi h => by
      simp only [extract, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and] at h
      by_cases hp : lo + i < aw
      · exact ⟨hp, h⟩
      · rw [BitVec.getLsbD_of_ge a.oneMask (lo + i) (by omega)] at h; cases h)

theorem sound_concat {hw lw : Nat} {hi : KnownBits hw} {lo : KnownBits lw}
    {x : BitVec hw} {y : BitVec lw} (hhi : Sound hi x) (hlo : Sound lo y) :
    Sound (concat hi lo) (x ++ y) := by
  rw [sound_iff_bits] at hhi hlo ⊢
  refine ⟨fun i hlt h => ?_, fun i hlt h => ?_⟩
  · simp only [concat, BitVec.getLsbD_append] at h ⊢
    split at h <;> (rename_i h1; simp only [h1, ↓reduceIte])
    · exact hlo.1 i h1 h
    · exact hhi.1 (i - lw) (by omega) h
  · simp only [concat, BitVec.getLsbD_append] at h ⊢
    split at h <;> (rename_i h1; simp only [h1, ↓reduceIte])
    · exact hlo.2 i h1 h
    · exact hhi.2 (i - lw) (by omega) h

theorem sound_concatW {hw w : Nat} {hi : KnownBits hw} {lo : KnownBits (w - hw)}
    {x : BitVec hw} {y : BitVec (w - hw)} (hhi : Sound hi x) (hlo : Sound lo y) :
    Sound (concatW hw w hi lo) ((x ++ y).setWidth w) :=
  sound_trunc (by omega) (sound_concat hhi hlo)

private theorem or_allOnes_cases {w : Nat} {u v : BitVec w} (h : (u ||| v) = BitVec.allOnes w)
    {i : Nat} (hi : i < w) : u.getLsbD i = true ∨ v.getLsbD i = true := by
  simpa [BitVec.getLsbD_or, BitVec.getLsbD_allOnes, hi, Bool.or_eq_true] using congrArg (·.getLsbD i) h

/-- Disjoint known-bits operands (`a.zeroMask ||| b.zeroMask = allOnes w`) have no overlapping
`1` bits, so bitwise OR equals addition with zero carry. -/
theorem disjoint_or_eq_add {w : Nat} {a b : KnownBits w} {x y : BitVec w}
    (hdisj : (a.zeroMask ||| b.zeroMask) = BitVec.allOnes w)
    (ha : Sound a x) (hb : Sound b y) :
    (x ||| y) = (x + y) := by
  have ha' := (sound_iff_bits a x).mp ha; have hb' := (sound_iff_bits b y).mp hb
  have hzero : ∀ i < w, x.getLsbD i = false ∨ y.getLsbD i = false := fun i hi =>
    (or_allOnes_cases hdisj hi).imp (ha'.1 i hi) (hb'.1 i hi)
  have hcarry : ∀ i ≤ w, BitVec.carry i x y false = false := fun i hi => by
    induction i with
    | zero => simp [BitVec.carry_zero]
    | succ j ih =>
      rw [BitVec.carry_succ, ih (by omega)]; unfold Bool.atLeastTwo
      rcases hzero j (by omega) with h | h <;> simp [h]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_add hi, hcarry i (by omega), Bool.bne_false]
  rcases hzero i hi with h | h <;> simp [h]

/-- When every bit not known `0` in `a` is known `1` in `b`, `x &&& y = x`. -/
theorem and_redundant_right {w : Nat} {a b : KnownBits w} {x y : BitVec w}
    (hcov : (a.zeroMask ||| b.oneMask) = BitVec.allOnes w)
    (ha : Sound a x) (hb : Sound b y) :
    (x &&& y) = x := by
  have ha' := (sound_iff_bits a x).mp ha; have hb' := (sound_iff_bits b y).mp hb
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases or_allOnes_cases hcov hi with hza | hob
  · simp [BitVec.getLsbD_and, ha'.1 i hi hza]
  · simp [BitVec.getLsbD_and, hb'.2 i hi hob]

/-- Redundant constant mask elimination: if `a.zeroMask ||| mask = allOnes w`, then `x &&& mask = x`. -/
theorem and_mask_eq_self {w : Nat} {a : KnownBits w} {x mask : BitVec w}
    (hcov : (a.zeroMask ||| mask) = BitVec.allOnes w) (ha : Sound a x) :
    (x &&& mask) = x :=
  and_redundant_right (b := const mask) hcov ha (sound_const mask)

theorem sound_join_left {w : Nat} {a b : KnownBits w} {x : BitVec w} (ha : Sound a x) :
    Sound (join a b) x := by
  rw [sound_iff_bits] at ha ⊢
  exact ⟨fun i hi h => ha.1 i hi (by simp only [join, BitVec.getLsbD_and, Bool.and_eq_true] at h; exact h.1),
         fun i hi h => ha.2 i hi (by simp only [join, BitVec.getLsbD_and, Bool.and_eq_true] at h; exact h.1)⟩

theorem sound_join_right {w : Nat} {a b : KnownBits w} {x : BitVec w} (hb : Sound b x) :
    Sound (join a b) x := by
  have : join a b = join b a := by simp only [join, BitVec.and_comm]
  rw [this]; exact sound_join_left hb

/-! ## Interval extraction and range lifting -/

private theorem toNat_le_of_and_eq {w : Nat} {u v : BitVec w} (h : (u &&& v) = v) :
    v.toNat ≤ u.toNat := by
  have h1 := congrArg BitVec.toNat h; rw [BitVec.toNat_and] at h1
  have := Nat.and_le_left (n := u.toNat) (m := v.toNat); omega

theorem sound_uMin {w : Nat} {kb : KnownBits w} {x : BitVec w} (h : Sound kb x) :
    kb.uMin ≤ x.toNat :=
  toNat_le_of_and_eq h.2

theorem sound_uMax {w : Nat} {kb : KnownBits w} {x : BitVec w} (h : Sound kb x) :
    x.toNat ≤ kb.uMax := by
  refine toNat_le_of_and_eq (BitVec.eq_of_getLsbD_eq fun i hi => ?_)
  have h0 := (sound_iff_bits kb x).mp h |>.1 i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases hz : kb.zeroMask.getLsbD i <;> simp [h0, hz]

theorem sound_isConst {w : Nat} {kb : KnownBits w} {x : BitVec w}
    (hs : Sound kb x) (hc : kb.isConst = true) : x = kb.oneMask := by
  have hbits := (sound_iff_bits kb x).mp hs
  simp only [isConst, beq_iff_eq] at hc
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases or_allOnes_cases hc hi with hz | ho
  · have hx0 := hbits.1 i hi hz
    cases hoi : kb.oneMask.getLsbD i
    · exact hx0
    · have hx1 := hbits.2 i hi hoi; rw [hx0] at hx1; cases hx1
  · rw [ho, hbits.2 i hi ho]

private theorem nat_testBit_eq_of_range {lo hi x k : Nat}
    (hlo : lo ≤ x) (hhi : x ≤ hi) (hdiff : (lo ^^^ hi) < 2 ^ k) :
    ∀ i, k ≤ i → x.testBit i = lo.testBit i := by
  have hdivXor : (lo / 2 ^ k) ^^^ (hi / 2 ^ k) = 0 := by
    have hsh : (lo ^^^ hi) >>> k = (lo >>> k) ^^^ (hi >>> k) := Nat.shiftRight_xor_distrib
    simp only [Nat.shiftRight_eq_div_pow] at hsh; rw [← hsh, Nat.div_eq_of_lt hdiff]
  have hdivEq : lo / 2 ^ k = hi / 2 ^ k := Nat.eq_of_testBit_eq fun j => by
    have h := congrArg (·.testBit j) hdivXor; simp only [Nat.testBit_xor, Nat.zero_testBit] at h
    cases h1 : (lo / 2 ^ k).testBit j <;> cases h2 : (hi / 2 ^ k).testBit j <;> simp_all
  have hxdiv : x / 2 ^ k = lo / 2 ^ k := by
    have h1 := Nat.div_le_div_right (c := 2 ^ k) hlo; have h2 := Nat.div_le_div_right (c := 2 ^ k) hhi; omega
  intro i hi_ge
  rw [show i = k + (i - k) by omega, ← Nat.testBit_shiftRight, ← Nat.testBit_shiftRight,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hxdiv]

theorem sound_ofRange {w : Nat} {lo hi : Nat} {x : BitVec w}
    (hhi : hi < 2 ^ w) (hlo : lo ≤ x.toNat) (hxhi : x.toNat ≤ hi) :
    Sound (ofRange w lo hi) x := by
  unfold ofRange; simp only [hhi, show lo ≤ hi by omega, and_self, ite_true]
  let diff := lo ^^^ hi; let k := if diff == 0 then 0 else Nat.log2 diff + 1
  have hdiff : diff < 2 ^ k := by
    by_cases hd : diff = 0
    · simp [k, hd]
    · simp only [k, beq_iff_eq, hd, ite_false]; exact (Nat.log2_lt hd).mp (Nat.lt_succ_self _)
  have htb := nat_testBit_eq_of_range hlo hxhi hdiff
  have hbit : ∀ (b : Bool) (i : Nat), i < w →
      ((if b then BitVec.ofNat w lo else ~~~BitVec.ofNat w lo) &&& (BitVec.allOnes w <<< k)).getLsbD i = true →
      x.getLsbD i = b := by
    intro b i hiw h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes, hiw,
      decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    have hloB : lo.testBit i = b := by
      have h1 := h.1
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at h1
        rw [BitVec.getLsbD_not, BitVec.getLsbD_ofNat] at h1
        simp only [hiw, decide_true, Bool.true_and, Bool.not_eq_true'] at h1; exact h1
      · simp only [↓reduceIte] at h1
        rw [BitVec.getLsbD_ofNat] at h1
        simp only [hiw, decide_true, Bool.true_and] at h1; exact h1
    change x.toNat.testBit i = b; rw [htb i (Nat.le_of_not_lt h.2.1), hloB]
  rw [sound_iff_bits]
  exact ⟨fun i hiw h => hbit false i hiw h, fun i hiw h => hbit true i hiw h⟩

end KnownBits
end AIRLean
