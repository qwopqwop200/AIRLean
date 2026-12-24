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

/-- Abstract bit-level knowledge about a `w`-bit value:
* bit `i` of `zeroMask` is `1` when bit `i` is known to be `0`;
* bit `i` of `oneMask` is `1` when bit `i` is known to be `1`. -/
structure KnownBits (w : Nat) where
  zeroMask : BitVec w
  oneMask : BitVec w
  deriving Repr, DecidableEq, Inhabited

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
    constructor
    · intro i hi hzi
      have h := congrArg (fun v => v.getLsbD i) hz
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hzi, Bool.and_true] at h
      exact h
    · intro i hi hoi
      have h := congrArg (fun v => v.getLsbD i) ho
      simp only [BitVec.getLsbD_and, hoi, Bool.and_true] at h
      exact h
  · rintro ⟨hz, ho⟩
    constructor
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      cases hzi : kb.zeroMask.getLsbD i
      · simp
      · simp [hz i hi hzi]
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and]
      cases hoi : kb.oneMask.getLsbD i
      · simp
      · simp [ho i hi hoi]

/-! ## Constructors and transfer functions -/

def top (w : Nat) : KnownBits w := ⟨0#w, 0#w⟩

def const {w : Nat} (c : BitVec w) : KnownBits w := ⟨~~~c, c⟩

def not {w : Nat} (a : KnownBits w) : KnownBits w := ⟨a.oneMask, a.zeroMask⟩

def and {w : Nat} (a b : KnownBits w) : KnownBits w :=
  ⟨a.zeroMask ||| b.zeroMask, a.oneMask &&& b.oneMask⟩

def or {w : Nat} (a b : KnownBits w) : KnownBits w :=
  ⟨a.zeroMask &&& b.zeroMask, a.oneMask ||| b.oneMask⟩

def xor {w : Nat} (a b : KnownBits w) : KnownBits w :=
  ⟨(a.zeroMask &&& b.zeroMask) ||| (a.oneMask &&& b.oneMask),
   (a.zeroMask &&& b.oneMask) ||| (a.oneMask &&& b.zeroMask)⟩

def shl {w : Nat} (a : KnownBits w) (k : Nat) : KnownBits w :=
  ⟨(a.zeroMask <<< k) ||| ~~~(BitVec.allOnes w <<< k), a.oneMask <<< k⟩

def lshr {w : Nat} (a : KnownBits w) (k : Nat) : KnownBits w :=
  ⟨(a.zeroMask >>> k) ||| ~~~(BitVec.allOnes w >>> k), a.oneMask >>> k⟩

/-- Exact O(1) ripple-carry known-bits addition (matching LLVM `KnownBits::computeForAddSub`). -/
def add {w : Nat} (a b : KnownBits w) : KnownBits w :=
  let aMax := ~~~a.zeroMask
  let bMax := ~~~b.zeroMask
  let minCarry := (a.oneMask + b.oneMask) ^^^ a.oneMask ^^^ b.oneMask
  let maxCarry := (aMax + bMax) ^^^ aMax ^^^ bMax
  xor (xor a b) ⟨~~~maxCarry, minCarry⟩

/-- Subtraction via two's complement `x - y = x + (~~~y + 1)`. -/
def sub {w : Nat} (a b : KnownBits w) : KnownBits w :=
  add a (add (not b) (const 1#w))

/-- Multiplication by `2 ^ k` (`x * 2^k = x <<< k` in `BitVec w`). -/
def mulPow2 {w : Nat} (a : KnownBits w) (k : Nat) : KnownBits w :=
  shl a k

/-- Zero-extension from `w` to `w'` bits (`w ≤ w'` sets bits `≥ w` to known `0`). -/
def zext {w : Nat} (a : KnownBits w) (w' : Nat) : KnownBits w' :=
  ⟨a.zeroMask.setWidth w' ||| ~~~((BitVec.allOnes w).setWidth w'), a.oneMask.setWidth w'⟩

/-- Truncation from `w` to `w'` bits. -/
def trunc {w : Nat} (a : KnownBits w) (w' : Nat) : KnownBits w' :=
  ⟨a.zeroMask.setWidth w', a.oneMask.setWidth w'⟩

/-- Sign-extension (or truncation) from `aw` to `w` bits. -/
def sext {aw : Nat} (a : KnownBits aw) (w : Nat) : KnownBits w :=
  if aw == 0 then const 0#w
  else
    let extMask := ~~~((BitVec.allOnes aw).setWidth w)
    ⟨a.zeroMask.setWidth w ||| (if a.zeroMask.msb then extMask else 0#w),
     a.oneMask.setWidth w ||| (if a.oneMask.msb then extMask else 0#w)⟩

/-- Extract `w` bits starting at bit position `lo` (bits beyond `aw` are known `0`). -/
def extract {aw : Nat} (a : KnownBits aw) (lo w : Nat) : KnownBits w :=
  ⟨a.zeroMask.extractLsb' lo w ||| ~~~((BitVec.allOnes aw).extractLsb' lo w),
   a.oneMask.extractLsb' lo w⟩

/-- Bit-vector concatenation `hi ++ lo`. -/
def concat {hw lw : Nat} (hi : KnownBits hw) (lo : KnownBits lw) : KnownBits (hw + lw) :=
  ⟨hi.zeroMask ++ lo.zeroMask, hi.oneMask ++ lo.oneMask⟩

/-- Concatenation resized to width `w`, matching `Symb.Op.concat` (`(hi ++ lo).setWidth w`). -/
def concatW (hw w : Nat) (hi : KnownBits hw) (lo : KnownBits (w - hw)) : KnownBits w :=
  trunc (concat hi lo) w

/-- Lattice join (least upper bound) of two `KnownBits` elements. -/
def join {w : Nat} (a b : KnownBits w) : KnownBits w :=
  ⟨a.zeroMask &&& b.zeroMask, a.oneMask &&& b.oneMask⟩

/-- Unsigned lower bound implied by known `1` bits. -/
def uMin {w : Nat} (kb : KnownBits w) : Nat := kb.oneMask.toNat

/-- Unsigned upper bound implied by known `0` bits. -/
def uMax {w : Nat} (kb : KnownBits w) : Nat := (~~~kb.zeroMask).toNat

/-- Known bits implied by an unsigned interval `[lo, hi]` (common high prefix). -/
def ofRange (w : Nat) (lo hi : Nat) : KnownBits w :=
  if hi < 2 ^ w ∧ lo ≤ hi then
    let diff := lo ^^^ hi
    let k := if diff == 0 then 0 else Nat.log2 diff + 1
    let mask := BitVec.allOnes w <<< k
    let loBV := BitVec.ofNat w lo
    ⟨(~~~loBV) &&& mask, loBV &&& mask⟩
  else top w

/-- Whether every bit of `kb` is known (`zeroMask ||| oneMask == allOnes`). -/
def isConst {w : Nat} (kb : KnownBits w) : Bool :=
  (kb.zeroMask ||| kb.oneMask) == BitVec.allOnes w

/-! ## Soundness theorems -/

theorem sound_top {w : Nat} (x : BitVec w) : Sound (top w) x := by
  simp [Sound, top]

theorem sound_const {w : Nat} (c : BitVec w) : Sound (const c) c := by
  rw [sound_iff_bits]
  refine ⟨fun i hi h => ?_, fun i hi h => ?_⟩
  · simp [const, hi] at h; exact h
  · simp [const] at h; exact h

theorem sound_not {w : Nat} {a : KnownBits w} {x : BitVec w} (ha : Sound a x) :
    Sound (not a) (~~~x) := by
  rw [sound_iff_bits] at ha ⊢
  refine ⟨fun i hi h => ?_, fun i hi h => ?_⟩
  · simp only [not] at h
    rw [BitVec.getLsbD_not, decide_eq_true hi, Bool.true_and, ha.2 i hi h]; rfl
  · simp only [not] at h
    rw [BitVec.getLsbD_not, decide_eq_true hi, Bool.true_and, ha.1 i hi h]; rfl

theorem sound_and {w : Nat} {a b : KnownBits w} {x y : BitVec w}
    (ha : Sound a x) (hb : Sound b y) :
    Sound (and a b) (x &&& y) := by
  rw [sound_iff_bits] at ha hb ⊢
  refine ⟨fun i hi h => ?_, fun i hi h => ?_⟩
  · simp only [and, BitVec.getLsbD_or, Bool.or_eq_true] at h
    simp only [BitVec.getLsbD_and]
    rcases h with h | h
    · simp [ha.1 i hi h]
    · simp [hb.1 i hi h]
  · simp only [and, BitVec.getLsbD_and, Bool.and_eq_true] at h
    simp only [BitVec.getLsbD_and, ha.2 i hi h.1, hb.2 i hi h.2, Bool.and_true]

theorem sound_or {w : Nat} {a b : KnownBits w} {x y : BitVec w}
    (ha : Sound a x) (hb : Sound b y) :
    Sound (or a b) (x ||| y) := by
  rw [sound_iff_bits] at ha hb ⊢
  refine ⟨fun i hi h => ?_, fun i hi h => ?_⟩
  · simp only [or, BitVec.getLsbD_and, Bool.and_eq_true] at h
    simp only [BitVec.getLsbD_or, ha.1 i hi h.1, hb.1 i hi h.2, Bool.or_false]
  · simp only [or, BitVec.getLsbD_or, Bool.or_eq_true] at h
    simp only [BitVec.getLsbD_or]
    rcases h with h | h
    · simp [ha.2 i hi h]
    · simp [hb.2 i hi h]

theorem sound_xor {w : Nat} {a b : KnownBits w} {x y : BitVec w}
    (ha : Sound a x) (hb : Sound b y) :
    Sound (xor a b) (x ^^^ y) := by
  rw [sound_iff_bits] at ha hb ⊢
  refine ⟨fun i hi h => ?_, fun i hi h => ?_⟩
  · simp only [xor, BitVec.getLsbD_or, BitVec.getLsbD_and, Bool.or_eq_true,
      Bool.and_eq_true] at h
    simp only [BitVec.getLsbD_xor]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [ha.1 i hi h1, hb.1 i hi h2]
    · simp [ha.2 i hi h1, hb.2 i hi h2]
  · simp only [xor, BitVec.getLsbD_or, BitVec.getLsbD_and, Bool.or_eq_true,
      Bool.and_eq_true] at h
    simp only [BitVec.getLsbD_xor]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [ha.1 i hi h1, hb.2 i hi h2]
    · simp [ha.2 i hi h1, hb.1 i hi h2]

theorem sound_shl {w : Nat} {a : KnownBits w} {x : BitVec w} (k : Nat) (ha : Sound a x) :
    Sound (shl a k) (x <<< k) := by
  rw [sound_iff_bits] at ha ⊢
  refine ⟨fun i hi h => ?_, fun i hi h => ?_⟩
  · simp only [shl, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_not,
      BitVec.getLsbD_allOnes, Bool.or_eq_true] at h
    simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
    by_cases hk : i < k
    · simp [hk]
    · have hsub : i - k < w := by omega
      simp only [hk, decide_false, Bool.not_false, Bool.true_and, hi, decide_true,
        hsub, Bool.not_true, Bool.false_eq_true, or_false] at h
      simp only [hk, decide_false, Bool.not_false, Bool.true_and]
      exact ha.1 (i - k) hsub h
  · simp only [shl, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    exact ⟨h.1, ha.2 (i - k) (by omega) h.2⟩

theorem sound_lshr {w : Nat} {a : KnownBits w} {x : BitVec w} (k : Nat) (ha : Sound a x) :
    Sound (lshr a k) (x >>> k) := by
  rw [sound_iff_bits] at ha ⊢
  refine ⟨fun i hi h => ?_, fun i hi h => ?_⟩
  · simp only [lshr, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_not,
      BitVec.getLsbD_allOnes, Bool.or_eq_true] at h
    simp only [BitVec.getLsbD_ushiftRight]
    by_cases hk : k + i < w
    · simp only [hi, decide_true, hk, Bool.true_and, Bool.not_true, Bool.false_eq_true, or_false] at h
      exact ha.1 (k + i) hk h
    · exact BitVec.getLsbD_of_ge x (k + i) (Nat.le_of_not_lt hk)
  · simp only [lshr, BitVec.getLsbD_ushiftRight] at h
    simp only [BitVec.getLsbD_ushiftRight]
    rcases Nat.lt_or_ge (k + i) w with hk | hge
    · exact ha.2 (k + i) hk h
    · have h0 := BitVec.getLsbD_of_ge a.oneMask (k + i) hge
      rw [h0] at h; cases h

private theorem carry_mono {w : Nat} {u v u' v' : BitVec w}
    (hu : ∀ j < w, u.getLsbD j = true → u'.getLsbD j = true)
    (hv : ∀ j < w, v.getLsbD j = true → v'.getLsbD j = true) :
    ∀ i ≤ w, BitVec.carry i u v false = true → BitVec.carry i u' v' false = true := by
  intro i hi
  induction i with
  | zero => simp [BitVec.carry_zero]
  | succ j ih =>
    intro hc
    rw [BitVec.carry_succ] at hc ⊢
    unfold Bool.atLeastTwo at hc ⊢
    have hj : j < w := by omega
    have hcarry : BitVec.carry j u v false = true → BitVec.carry j u' v' false = true := ih (by omega)
    cases h1 : u.getLsbD j <;> cases h2 : v.getLsbD j <;> cases h3 : BitVec.carry j u v false <;>
      simp [h1, h2, h3] at hc
    · simp [hv j hj h2, hcarry h3]
    · simp [hu j hj h1, hcarry h3]
    · simp [hu j hj h1, hv j hj h2]
    · simp [hu j hj h1, hv j hj h2, hcarry h3]

private theorem xor_add_eq_carry {w : Nat} (u v : BitVec w) (i : Nat) (hi : i < w) :
    ((u + v) ^^^ u ^^^ v).getLsbD i = BitVec.carry i u v false := by
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_add hi]
  cases u.getLsbD i <;> cases v.getLsbD i <;> cases BitVec.carry i u v false <;> rfl

theorem sound_add {w : Nat} {a b : KnownBits w} {x y : BitVec w}
    (ha : Sound a x) (hb : Sound b y) :
    Sound (add a b) (x + y) := by
  have ha' := (sound_iff_bits a x).mp ha
  have hb' := (sound_iff_bits b y).mp hb
  let cVec : BitVec w := (x + y) ^^^ x ^^^ y
  have hxy : x + y = (x ^^^ y) ^^^ cVec := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [cVec, BitVec.getLsbD_xor]
    cases (x + y).getLsbD i <;> cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
  let aMax := ~~~a.zeroMask
  let bMax := ~~~b.zeroMask
  let minCarry := (a.oneMask + b.oneMask) ^^^ a.oneMask ^^^ b.oneMask
  let maxCarry := (aMax + bMax) ^^^ aMax ^^^ bMax
  have hcarrySound : Sound ⟨~~~maxCarry, minCarry⟩ cVec := by
    rw [sound_iff_bits]
    refine ⟨fun i hi h => ?_, fun i hi h => ?_⟩
    · simp only [BitVec.getLsbD_not, hi, decide_true, Bool.true_and, Bool.not_eq_true'] at h
      have hmx : BitVec.carry i aMax bMax false = false := by
        rw [← xor_add_eq_carry aMax bMax i hi]; exact h
      rw [xor_add_eq_carry x y i hi]
      cases hcx : BitVec.carry i x y false
      · rfl
      · have hle := carry_mono
          (u := x) (v := y) (u' := aMax) (v' := bMax)
          (fun j hj hxj => by
            simp only [aMax, BitVec.getLsbD_not, hj, decide_true, Bool.true_and, Bool.not_eq_true']
            cases hzj : a.zeroMask.getLsbD j
            · rfl
            · have := ha'.1 j hj hzj; rw [this] at hxj; cases hxj)
          (fun j hj hyj => by
            simp only [bMax, BitVec.getLsbD_not, hj, decide_true, Bool.true_and, Bool.not_eq_true']
            cases hzj : b.zeroMask.getLsbD j
            · rfl
            · have := hb'.1 j hj hzj; rw [this] at hyj; cases hyj)
          i (by omega) hcx
        rw [hle] at hmx; cases hmx
    · rw [xor_add_eq_carry x y i hi]
      have hmn : BitVec.carry i a.oneMask b.oneMask false = true := by
        rw [← xor_add_eq_carry a.oneMask b.oneMask i hi]; exact h
      exact carry_mono ha'.2 hb'.2 i (by omega) hmn
  rw [hxy]
  exact sound_xor (sound_xor ha hb) hcarrySound

theorem sound_sub {w : Nat} {a b : KnownBits w} {x y : BitVec w}
    (ha : Sound a x) (hb : Sound b y) :
    Sound (sub a b) (x - y) := by
  have hsub : x - y = x + (~~~y + 1#w) := by
    rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  rw [hsub]
  exact sound_add ha (sound_add (sound_not hb) (sound_const 1#w))

theorem sound_mulPow2 {w : Nat} {a : KnownBits w} {x : BitVec w} (k : Nat) (ha : Sound a x) :
    Sound (mulPow2 a k) (x * BitVec.ofNat w (2 ^ k)) := by
  have hmul : x * BitVec.ofNat w (2 ^ k) = x <<< k := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq, Nat.mul_mod_mod]
  rw [hmul]
  exact sound_shl k ha

theorem sound_zext {w w' : Nat} {a : KnownBits w} {x : BitVec w} (_hw : w ≤ w') (ha : Sound a x) :
    Sound (zext a w') (x.setWidth w') := by
  rw [sound_iff_bits] at ha ⊢
  refine ⟨fun i hi h => ?_, fun i hi h => ?_⟩
  · simp only [zext, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_not,
      BitVec.getLsbD_allOnes, Bool.or_eq_true] at h
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases hlt : i < w
    · simp only [hi, decide_true, hlt, Bool.true_and, Bool.not_true, Bool.false_eq_true, or_false] at h
      exact ha.1 i hlt h
    · exact BitVec.getLsbD_of_ge x i (Nat.le_of_not_lt hlt)
  · simp only [zext, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and] at h
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    rcases Nat.lt_or_ge i w with hlt | hge
    · exact ha.2 i hlt h
    · have h0 := BitVec.getLsbD_of_ge a.oneMask i hge
      rw [h0] at h; cases h

theorem sound_trunc {w w' : Nat} {a : KnownBits w} {x : BitVec w} (hw : w' ≤ w) (ha : Sound a x) :
    Sound (trunc a w') (x.setWidth w') := by
  rw [sound_iff_bits] at ha ⊢
  refine ⟨fun i hi h => ?_, fun i hi h => ?_⟩
  · simp only [trunc, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and] at h ⊢
    exact ha.1 i (by omega) h
  · simp only [trunc, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and] at h ⊢
    exact ha.2 i (by omega) h

theorem sound_sext {aw w : Nat} {a : KnownBits aw} {x : BitVec aw} (ha : Sound a x) :
    Sound (sext a w) (x.signExtend w) := by
  unfold sext
  by_cases haw : aw = 0
  · subst haw
    simp only [beq_self_eq_true, ↓reduceIte]
    have hx0 : x.signExtend w = 0#w := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and, Nat.not_lt_zero,
        ↓reduceIte, BitVec.getLsbD_zero, BitVec.msb_eq_getLsbD_last]
      exact BitVec.getLsbD_of_ge x 0 (Nat.zero_le 0)
    rw [hx0]
    exact sound_const 0#w
  · simp only [beq_iff_eq, haw, ↓reduceIte]
    rw [sound_iff_bits] at ha ⊢
    have hawPos : 0 < aw := Nat.pos_of_ne_zero haw
    refine ⟨fun i hi h => ?_, fun i hi h => ?_⟩
    · simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
        Bool.or_eq_true] at h
      simp only [BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and]
      by_cases hlt : i < aw
      · simp only [hlt, ↓reduceIte]
        rcases h with h1 | h2
        · exact ha.1 i hlt h1
        · split at h2
          · simp [hi, hlt] at h2
          · simp at h2
      · simp only [hlt, ↓reduceIte]
        rcases h with h1 | h2
        · have h0 := BitVec.getLsbD_of_ge a.zeroMask i (Nat.le_of_not_lt hlt)
          rw [h0] at h1; cases h1
        · split at h2
          · next hmsb =>
            rw [BitVec.msb_eq_getLsbD_last] at hmsb ⊢
            exact ha.1 (aw - 1) (by omega) hmsb
          · simp at h2
    · simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
        Bool.or_eq_true] at h
      simp only [BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and]
      by_cases hlt : i < aw
      · simp only [hlt, ↓reduceIte]
        rcases h with h1 | h2
        · exact ha.2 i hlt h1
        · split at h2
          · simp [hi, hlt] at h2
          · simp at h2
      · simp only [hlt, ↓reduceIte]
        rcases h with h1 | h2
        · have h0 := BitVec.getLsbD_of_ge a.oneMask i (Nat.le_of_not_lt hlt)
          rw [h0] at h1; cases h1
        · split at h2
          · next hmsb =>
            rw [BitVec.msb_eq_getLsbD_last] at hmsb ⊢
            exact ha.2 (aw - 1) (by omega) hmsb
          · simp at h2

theorem sound_extract {aw : Nat} {a : KnownBits aw} {x : BitVec aw} (lo w : Nat)
    (ha : Sound a x) :
    Sound (extract a lo w) (x.extractLsb' lo w) := by
  rw [sound_iff_bits] at ha ⊢
  refine ⟨fun i hi h => ?_, fun i hi h => ?_⟩
  · simp only [extract, BitVec.getLsbD_or, BitVec.getLsbD_extractLsb', BitVec.getLsbD_not,
      BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and, Bool.or_eq_true] at h
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    by_cases hlt : lo + i < aw
    · simp only [hlt, decide_true, Bool.not_true, Bool.false_eq_true, or_false] at h
      exact ha.1 (lo + i) hlt h
    · exact BitVec.getLsbD_of_ge x (lo + i) (Nat.le_of_not_lt hlt)
  · simp only [extract, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and] at h ⊢
    rcases Nat.lt_or_ge (lo + i) aw with hlt | hge
    · exact ha.2 (lo + i) hlt h
    · have h0 := BitVec.getLsbD_of_ge a.oneMask (lo + i) hge
      rw [h0] at h; cases h

theorem sound_concat {hw lw : Nat} {hi : KnownBits hw} {lo : KnownBits lw}
    {x : BitVec hw} {y : BitVec lw} (hhi : Sound hi x) (hlo : Sound lo y) :
    Sound (concat hi lo) (x ++ y) := by
  rw [sound_iff_bits] at hhi hlo ⊢
  refine ⟨fun i hlt h => ?_, fun i hlt h => ?_⟩
  · simp only [concat, BitVec.getLsbD_append] at h ⊢
    split at h
    · next h1 => simp only [h1, ↓reduceIte]; exact hlo.1 i h1 h
    · next h1 => simp only [h1, ↓reduceIte]; exact hhi.1 (i - lw) (by omega) h
  · simp only [concat, BitVec.getLsbD_append] at h ⊢
    split at h
    · next h1 => simp only [h1, ↓reduceIte]; exact hlo.2 i h1 h
    · next h1 => simp only [h1, ↓reduceIte]; exact hhi.2 (i - lw) (by omega) h

theorem sound_concatW {hw w : Nat} {hi : KnownBits hw} {lo : KnownBits (w - hw)}
    {x : BitVec hw} {y : BitVec (w - hw)} (hhi : Sound hi x) (hlo : Sound lo y) :
    Sound (concatW hw w hi lo) ((x ++ y).setWidth w) :=
  sound_trunc (by omega) (sound_concat hhi hlo)

/-- Disjoint known-bits operands (`a.zeroMask ||| b.zeroMask = allOnes w`) have no overlapping
`1` bits, so bitwise OR equals addition with zero carry. -/
theorem disjoint_or_eq_add {w : Nat} {a b : KnownBits w} {x y : BitVec w}
    (hdisj : (a.zeroMask ||| b.zeroMask) = BitVec.allOnes w)
    (ha : Sound a x) (hb : Sound b y) :
    (x ||| y) = (x + y) := by
  have ha' := (sound_iff_bits a x).mp ha
  have hb' := (sound_iff_bits b y).mp hb
  have hzero : ∀ i < w, x.getLsbD i = false ∨ y.getLsbD i = false := by
    intro i hi
    have h := congrArg (fun v => v.getLsbD i) hdisj
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_allOnes, hi, decide_true, Bool.or_eq_true] at h
    rcases h with hza | hzb
    · exact Or.inl (ha'.1 i hi hza)
    · exact Or.inr (hb'.1 i hi hzb)
  have hcarry : ∀ i ≤ w, BitVec.carry i x y false = false := by
    intro i hi
    induction i with
    | zero => simp [BitVec.carry_zero]
    | succ j ih =>
      rw [BitVec.carry_succ, ih (by omega)]
      unfold Bool.atLeastTwo
      rcases hzero j (by omega) with hx | hy
      · simp [hx]
      · simp [hy]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_add hi, hcarry i (by omega), Bool.bne_false]
  rcases hzero i hi with hx | hy
  · simp [hx]
  · simp [hy]

/-- When every bit not known `0` in `a` is known `1` in `b`, `x &&& y = x`. -/
theorem and_redundant_right {w : Nat} {a b : KnownBits w} {x y : BitVec w}
    (hcov : (a.zeroMask ||| b.oneMask) = BitVec.allOnes w)
    (ha : Sound a x) (hb : Sound b y) :
    (x &&& y) = x := by
  have ha' := (sound_iff_bits a x).mp ha
  have hb' := (sound_iff_bits b y).mp hb
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h := congrArg (fun v => v.getLsbD i) hcov
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_allOnes, hi, decide_true, Bool.or_eq_true] at h
  simp only [BitVec.getLsbD_and]
  rcases h with hza | hob
  · simp [ha'.1 i hi hza]
  · simp [hb'.2 i hi hob]

/-- Redundant constant mask elimination: if `a.zeroMask ||| mask = allOnes w`, then `x &&& mask = x`. -/
theorem and_mask_eq_self {w : Nat} {a : KnownBits w} {x mask : BitVec w}
    (hcov : (a.zeroMask ||| mask) = BitVec.allOnes w) (ha : Sound a x) :
    (x &&& mask) = x :=
  and_redundant_right (b := const mask) hcov ha (sound_const mask)

theorem sound_join_left {w : Nat} {a b : KnownBits w} {x : BitVec w} (ha : Sound a x) :
    Sound (join a b) x := by
  rw [sound_iff_bits] at ha ⊢
  refine ⟨fun i hi h => ?_, fun i hi h => ?_⟩
  · simp only [join, BitVec.getLsbD_and, Bool.and_eq_true] at h
    exact ha.1 i hi h.1
  · simp only [join, BitVec.getLsbD_and, Bool.and_eq_true] at h
    exact ha.2 i hi h.1

theorem sound_join_right {w : Nat} {a b : KnownBits w} {x : BitVec w} (hb : Sound b x) :
    Sound (join a b) x := by
  rw [sound_iff_bits] at hb ⊢
  refine ⟨fun i hi h => ?_, fun i hi h => ?_⟩
  · simp only [join, BitVec.getLsbD_and, Bool.and_eq_true] at h
    exact hb.1 i hi h.2
  · simp only [join, BitVec.getLsbD_and, Bool.and_eq_true] at h
    exact hb.2 i hi h.2

/-! ## Interval extraction and range lifting -/

private theorem toNat_le_of_and_eq {w : Nat} {u v : BitVec w} (h : (u &&& v) = v) :
    v.toNat ≤ u.toNat := by
  have h1 : (u &&& v).toNat = v.toNat := congrArg BitVec.toNat h
  rw [BitVec.toNat_and] at h1
  have hle : u.toNat &&& v.toNat ≤ u.toNat := Nat.and_le_left
  omega

theorem sound_uMin {w : Nat} {kb : KnownBits w} {x : BitVec w} (h : Sound kb x) :
    kb.uMin ≤ x.toNat :=
  toNat_le_of_and_eq h.2

theorem sound_uMax {w : Nat} {kb : KnownBits w} {x : BitVec w} (h : Sound kb x) :
    x.toNat ≤ kb.uMax := by
  unfold uMax
  have hEq : (~~~kb.zeroMask &&& x) = x := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h0 := (sound_iff_bits kb x).mp h |>.1 i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases hz : kb.zeroMask.getLsbD i
    · simp
    · simp [h0 hz]
  exact toNat_le_of_and_eq hEq

theorem sound_isConst {w : Nat} {kb : KnownBits w} {x : BitVec w}
    (hs : Sound kb x) (hc : kb.isConst = true) : x = kb.oneMask := by
  have hbits := (sound_iff_bits kb x).mp hs
  simp only [isConst, beq_iff_eq] at hc
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hall := congrArg (fun v => v.getLsbD i) hc
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_allOnes, hi, decide_true, Bool.or_eq_true] at hall
  rcases hall with hz | ho
  · have hx0 := hbits.1 i hi hz
    cases hoi : kb.oneMask.getLsbD i
    · exact hx0
    · have hx1 := hbits.2 i hi hoi
      rw [hx0] at hx1; cases hx1
  · rw [ho, hbits.2 i hi ho]

private theorem nat_testBit_eq_of_range {lo hi x k : Nat}
    (hlo : lo ≤ x) (hhi : x ≤ hi) (hdiff : (lo ^^^ hi) < 2 ^ k) :
    ∀ i, k ≤ i → x.testBit i = lo.testBit i := by
  have hdiv0 : (lo ^^^ hi) / 2 ^ k = 0 := Nat.div_eq_of_lt hdiff
  have hdivXor : (lo / 2 ^ k) ^^^ (hi / 2 ^ k) = 0 := by
    have hsh : (lo ^^^ hi) >>> k = (lo >>> k) ^^^ (hi >>> k) := Nat.shiftRight_xor_distrib
    simp only [Nat.shiftRight_eq_div_pow] at hsh
    rw [← hsh, hdiv0]
  have hdivEq : lo / 2 ^ k = hi / 2 ^ k := by
    apply Nat.eq_of_testBit_eq
    intro j
    have h := congrArg (fun n => n.testBit j) hdivXor
    simp only [Nat.testBit_xor, Nat.zero_testBit] at h
    cases h1 : (lo / 2 ^ k).testBit j <;> cases h2 : (hi / 2 ^ k).testBit j <;> simp_all
  have hxdiv : x / 2 ^ k = lo / 2 ^ k := by
    have h1 : lo / 2 ^ k ≤ x / 2 ^ k := Nat.div_le_div_right hlo
    have h2 : x / 2 ^ k ≤ hi / 2 ^ k := Nat.div_le_div_right hhi
    omega
  intro i hi_ge
  have hksub : i = k + (i - k) := by omega
  rw [hksub, ← Nat.testBit_shiftRight, ← Nat.testBit_shiftRight,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hxdiv]

theorem sound_ofRange {w : Nat} {lo hi : Nat} {x : BitVec w}
    (hhi : hi < 2 ^ w) (hlo : lo ≤ x.toNat) (hxhi : x.toNat ≤ hi) :
    Sound (ofRange w lo hi) x := by
  unfold ofRange
  have hcond : hi < 2 ^ w ∧ lo ≤ hi := ⟨hhi, by omega⟩
  simp only [hcond, and_self, ite_true]
  let diff := lo ^^^ hi
  let k := if diff == 0 then 0 else Nat.log2 diff + 1
  have hdiff : diff < 2 ^ k := by
    by_cases hd : diff = 0
    · simp [k, hd]
    · simp only [k, beq_iff_eq, hd, ite_false]
      exact (Nat.log2_lt hd).mp (Nat.lt_succ_self _)
  have htb := nat_testBit_eq_of_range hlo hxhi hdiff
  rw [sound_iff_bits]
  refine ⟨fun i hiw h => ?_, fun i hiw h => ?_⟩
  · simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_allOnes, hiw, decide_true, Bool.true_and, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not] at h
    have hge : k ≤ i := Nat.le_of_not_lt h.2.1
    have hloB : lo.testBit i = false := by
      have h1 := h.1
      rw [BitVec.getLsbD_ofNat] at h1
      simp only [hiw, decide_true, Bool.true_and] at h1
      exact h1
    change x.toNat.testBit i = false
    rw [htb i hge, hloB]
  · simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes,
      hiw, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at h
    have hge : k ≤ i := Nat.le_of_not_lt h.2.1
    have hloB : lo.testBit i = true := by
      have h1 := h.1
      rw [BitVec.getLsbD_ofNat] at h1
      simp only [hiw, decide_true, Bool.true_and] at h1
      exact h1
    change x.toNat.testBit i = true
    rw [htb i hge, hloB]

end KnownBits
end AIRLean
