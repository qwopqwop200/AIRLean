import AIRLean.Overflow.Model
import AIRLean.Overflow.KnownBits

/-!
# Interval invariants and the overflow checker

An abstract state gives each register an interval of its `ir` value (`none`: unbounded). An
invariant is one abstract state per block entry. `checkProg` checks that an invariant is
inductive: the entry state holds initially, and the state at the end of each block, refined by
an edge's condition and moved through its phis, fits the target's state. The invariant itself
comes from an untrusted fixpoint (`Overflow.Analyze`); only this check is trusted.

* `inv_sound`: if `checkProg` accepts, every reachable state satisfies the invariant at its
  program point.
* `clean_sound`: for a set `C` of registers that `cleanOK` accepts (every definition of a
  register of `C` reads only registers of `C`, and every `sext`/`zext` among them has an
  operand interval inside its type's range), `ir = ex` for every register of `C` in every
  reachable state: no narrow value on their computation was widened after it wrapped.
* `acc_exact`: at an access whose offset register is in `C` and whose offset interval fits in
  64 signed bits, the 64-bit offset the IR uses is the exact offset, in every execution.
-/

namespace AIRLean.Overflow

structure Itv where
  lo : Int
  hi : Int
  deriving Repr, Inhabited, BEq

abbrev AV := Option Itv

def AV.mem (x : Int) : AV → Prop
  | none => True
  | some I => I.lo ≤ x ∧ x ≤ I.hi

abbrev AS := Array AV

def AS.get (A : AS) (i : Nat) : AV := A[i]?.getD none
def AS.put (A : AS) (i : Nat) (v : AV) : AS := A.setIfInBounds i v

/-- The registers `s` satisfy the abstract state `A`. -/
def Sat (s : Regs) (A : AS) : Prop := A.size = s.size ∧ ∀ i, AV.mem (s.get i).1 (A.get i)

def Opnd.av (A : AS) : Opnd → AV
  | .r i => A.get i
  | .k v => some ⟨v, v⟩

/-! ### Arrays -/

theorem Regs.get_put (s : Regs) (i j : Nat) (v : Int × Int) :
    (s.put i v).get j = if i = j ∧ i < s.size then v else s.get j := by
  unfold Regs.get Regs.put
  rw [Array.getElem?_setIfInBounds]
  by_cases h1 : i = j
  · subst h1; by_cases h2 : i < s.size <;> simp [h2]
  · simp [h1]

theorem AS.get_put (A : AS) (i j : Nat) (v : AV) :
    (A.put i v).get j = if i = j ∧ i < A.size then v else A.get j := by
  unfold AS.get AS.put
  rw [Array.getElem?_setIfInBounds]
  by_cases h1 : i = j
  · subst h1; by_cases h2 : i < A.size <;> simp [h2]
  · simp [h1]

@[simp] theorem Regs.size_put (s : Regs) (i : Nat) (v : Int × Int) : (s.put i v).size = s.size :=
  Array.size_setIfInBounds

@[simp] theorem AS.size_put (A : AS) (i : Nat) (v : AV) : (A.put i v).size = A.size :=
  Array.size_setIfInBounds

theorem AS.get_ge (A : AS) (i : Nat) (h : A.size ≤ i) : A.get i = none := by
  unfold AS.get; rw [Array.getElem?_eq_none h]; rfl

theorem sat_put {s : Regs} {A : AS} {i : Nat} {v : Int × Int} {X : AV} (hs : Sat s A)
    (hv : AV.mem v.1 X) : Sat (s.put i v) (A.put i X) := by
  refine ⟨by simp [hs.1], fun j => ?_⟩
  rw [Regs.get_put, AS.get_put, hs.1]
  split
  · exact hv
  · exact hs.2 j

/-- Narrowing what is known about a register that keeps its value. -/
theorem sat_put_same {s : Regs} {A : AS} {i : Nat} {X : AV} (hs : Sat s A)
    (hv : AV.mem (s.get i).1 X) : Sat s (A.put i X) := by
  refine ⟨by simp [hs.1], fun j => ?_⟩
  rw [AS.get_put]
  split
  · next h => rw [← h.1]; exact hv
  · exact hs.2 j

theorem opnd_mem {s : Regs} {A : AS} (hs : Sat s A) (a : Opnd) : AV.mem (a.ir s) (a.av A) := by
  cases a with
  | r i => exact hs.2 i
  | k v => exact ⟨Int.le_refl v, Int.le_refl v⟩

/-! ### Interval operations -/

def mulI (a b : Itv) : AV :=
  if 0 ≤ a.lo ∧ 0 ≤ b.lo then some ⟨a.lo * b.lo, a.hi * b.hi⟩
  else if a.lo = a.hi ∧ 0 ≤ a.lo then some ⟨a.lo * b.lo, a.lo * b.hi⟩
  else if b.lo = b.hi ∧ 0 ≤ b.lo then some ⟨a.lo * b.lo, a.hi * b.lo⟩
  else none

def rav : ROp → AV → AV → AV
  | .add, some a, some b => some ⟨a.lo + b.lo, a.hi + b.hi⟩
  | .sub, some a, some b => some ⟨a.lo - b.hi, a.hi - b.lo⟩
  | .mul, some a, some b => mulI a b
  | _, _, _ => none

theorem mulI_mem {x y : Int} {a b : Itv} (hx : AV.mem x (some a)) (hy : AV.mem y (some b)) :
    AV.mem (x * y) (mulI a b) := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  unfold mulI
  split
  · next h => exact ⟨Int.mul_le_mul hx1 hy1 h.2 (by omega), Int.mul_le_mul hx2 hy2 (by omega) (by omega)⟩
  · split
    · next h =>
      have : x = a.lo := by omega
      subst this
      exact ⟨Int.mul_le_mul_of_nonneg_left hy1 h.2, Int.mul_le_mul_of_nonneg_left hy2 h.2⟩
    · split
      · next h =>
        have : y = b.lo := by omega
        subst this
        exact ⟨Int.mul_le_mul_of_nonneg_right hx1 h.2, Int.mul_le_mul_of_nonneg_right hx2 h.2⟩
      · trivial

theorem rav_mem (op : ROp) {x y : Int} {a b : AV} (hx : AV.mem x a) (hy : AV.mem y b) :
    AV.mem (op.f x y) (rav op a b) := by
  cases op <;> cases a <;> cases b <;> simp only [rav, ROp.f] <;> try trivial
  · simp only [AV.mem] at hx hy ⊢; omega
  · simp only [AV.mem] at hx hy ⊢; omega
  · exact mulI_mem hx hy

def AV.join : AV → AV → AV
  | some a, some b => some ⟨min a.lo b.lo, max a.hi b.hi⟩
  | _, _ => none

theorem join_mem_l {x : Int} {a : AV} (b : AV) (h : AV.mem x a) : AV.mem x (AV.join a b) := by
  cases a <;> cases b <;> simp only [AV.join] <;> try trivial
  simp only [AV.mem] at h ⊢; omega

theorem join_mem_r {x : Int} (a : AV) {b : AV} (h : AV.mem x b) : AV.mem x (AV.join a b) := by
  cases a <;> cases b <;> simp only [AV.join] <;> try trivial
  simp only [AV.mem] at h ⊢; omega

/-- Unsigned range of `w` bits. -/
def urange (w : Nat) : AV := some ⟨0, pw w - 1⟩
/-- Signed range of `w` bits (`w ≥ 1`). -/
def srange (w : Nat) : AV := if 0 < w then some ⟨-pw (w - 1), pw (w - 1) - 1⟩ else none

def fitsU (w : Nat) : AV → Bool
  | some I => decide (0 ≤ I.lo) && decide (I.hi < pw w)
  | none => false

def fitsS (w : Nat) : AV → Bool
  | some I => decide (0 < w) && decide (-pw (w - 1) ≤ I.lo) && decide (I.hi < pw (w - 1))
  | none => false

theorem fitsU_eq {w : Nat} {x : Int} {X : AV} (hf : fitsU w X = true) (hx : AV.mem x X) :
    canonU w x = x := by
  cases X with
  | none => simp [fitsU] at hf
  | some I =>
    simp [fitsU] at hf
    exact canonU_eq (by have := hx.1; omega) (by have := hx.2; omega)

theorem fitsS_eq {w : Nat} {x : Int} {X : AV} (hf : fitsS w X = true) (hx : AV.mem x X) :
    canonS w x = x := by
  cases X with
  | none => simp [fitsS] at hf
  | some I =>
    simp [fitsS] at hf
    exact canonS_eq hf.1.1 (by have := hx.1; omega) (by have := hx.2; omega)

theorem urange_mem (w : Nat) (x : Int) : AV.mem (canonU w x) (urange w) := by
  have := canonU_range w x
  simp only [urange, AV.mem]; omega

theorem srange_mem (w : Nat) (x : Int) : AV.mem (canonS w x) (srange w) := by
  unfold srange
  split
  · next h => have := canonS_range w h x; simp only [AV.mem]; omega
  · trivial

/-! ### Operations that read numbers -/

def abase (op : AOp) (w : Nat) : AV := if op.signedRes then srange w else urange w

/-- Lift an unsigned-fitting interval `AV` to `KnownBits w` (`V44b`/`V45`). -/
def avToKB (w : Nat) : AV → AIRLean.KnownBits w
  | some I =>
    if 0 ≤ I.lo ∧ I.lo ≤ I.hi ∧ I.hi < pw w then
      AIRLean.KnownBits.ofRange w I.lo.toNat I.hi.toNat
    else AIRLean.KnownBits.top w
  | none => AIRLean.KnownBits.top w

/-- Project `KnownBits w` back to a sound unsigned interval `[uMin, uMax]`. -/
def kbToAV {w : Nat} (kb : AIRLean.KnownBits w) : AV :=
  some ⟨Int.ofNat kb.uMin, Int.ofNat kb.uMax⟩

private theorem pw_eq_natCast (w : Nat) : pw w = ((2 ^ w : Nat) : Int) := by
  unfold pw
  induction w with
  | zero => rfl
  | succ n ih =>
    rw [Int.pow_succ, Nat.pow_succ, ih]
    rfl

private theorem canonU_ofNat_lt (w n : Nat) (h : n < 2 ^ w) : canonU w (Int.ofNat n) = Int.ofNat n := by
  change canonU w (n : Int) = (n : Int)
  apply canonU_eq (Int.natCast_nonneg n)
  rw [pw_eq_natCast]
  exact Int.ofNat_lt.mpr h

theorem avToKB_sound (w : Nat) {x : Int} {a : AV} (hx : AV.mem x a) :
    (avToKB w a).Sound (BitVec.ofNat w (canonU w x).toNat) := by
  cases a with
  | none => exact AIRLean.KnownBits.sound_top _
  | some I =>
    simp only [avToKB]
    split
    · next hc =>
      obtain ⟨hI0, hIle, hIhi⟩ := hc
      obtain ⟨hx1, hx2⟩ := hx
      have hx0 : 0 ≤ x := Int.le_trans hI0 hx1
      have hxp : x < pw w := Int.lt_of_le_of_lt hx2 hIhi
      have hcu : canonU w x = x := canonU_eq hx0 hxp
      have hpw := pw_eq_natCast w
      have hhi : I.hi.toNat < 2 ^ w := by
        have hlt : (I.hi.toNat : Int) < ((2 ^ w : Nat) : Int) := by
          rw [Int.toNat_of_nonneg (Int.le_trans hI0 hIle), ← hpw]; exact hIhi
        exact Int.ofNat_lt.mp hlt
      have hxlt : x.toNat < 2 ^ w := by
        have hlt : (x.toNat : Int) < ((2 ^ w : Nat) : Int) := by
          rw [Int.toNat_of_nonneg hx0, ← hpw]; exact hxp
        exact Int.ofNat_lt.mp hlt
      have hbv : (BitVec.ofNat w (canonU w x).toNat).toNat = x.toNat := by
        rw [BitVec.toNat_ofNat, hcu, Nat.mod_eq_of_lt hxlt]
      exact AIRLean.KnownBits.sound_ofRange hhi (by rw [hbv]; omega) (by rw [hbv]; omega)
    · exact AIRLean.KnownBits.sound_top _

theorem kbToAV_mem {w : Nat} {kb : AIRLean.KnownBits w} {bv : BitVec w}
    (h : kb.Sound bv) : AV.mem (Int.ofNat bv.toNat) (kbToAV kb) :=
  ⟨Int.ofNat_le.mpr (AIRLean.KnownBits.sound_uMin h),
   Int.ofNat_le.mpr (AIRLean.KnownBits.sound_uMax h)⟩

private theorem canonU_bitvec_eq (w : Nat) (x : Int) :
    (BitVec.ofNat w (canonU w x).toNat).toNat = (canonU w x).toNat := by
  have hr := canonU_range w x
  have hlt : (canonU w x).toNat < 2 ^ w := by
    have h1 : ((canonU w x).toNat : Int) < ((2 ^ w : Nat) : Int) := by
      rw [Int.toNat_of_nonneg hr.1, ← pw_eq_natCast]; exact hr.2
    exact Int.ofNat_lt.mp h1
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

theorem kb_and_mem (w : Nat) {x y h : Int} {a b : AV} (hx : AV.mem x a) (hy : AV.mem y b) :
    AV.mem (AOp.and.f w x y h) (kbToAV (AIRLean.KnownBits.and (avToKB w a) (avToKB w b))) := by
  have hs := AIRLean.KnownBits.sound_and (avToKB_sound w hx) (avToKB_sound w hy)
  have hm := kbToAV_mem hs
  have hbv : (BitVec.ofNat w (canonU w x).toNat &&& BitVec.ofNat w (canonU w y).toNat).toNat =
      (canonU w x).toNat &&& (canonU w y).toNat := by
    rw [BitVec.toNat_and, canonU_bitvec_eq, canonU_bitvec_eq]
  have hlt : (canonU w x).toNat &&& (canonU w y).toNat < 2 ^ w := by
    rw [← hbv]; exact BitVec.isLt _
  simp only [AOp.f]
  rw [canonU_ofNat_lt w _ hlt, ← hbv]
  exact hm

theorem kb_or_mem (w : Nat) {x y h : Int} {a b : AV} (hx : AV.mem x a) (hy : AV.mem y b) :
    AV.mem (AOp.or.f w x y h) (kbToAV (AIRLean.KnownBits.or (avToKB w a) (avToKB w b))) := by
  have hs := AIRLean.KnownBits.sound_or (avToKB_sound w hx) (avToKB_sound w hy)
  have hm := kbToAV_mem hs
  have hbv : (BitVec.ofNat w (canonU w x).toNat ||| BitVec.ofNat w (canonU w y).toNat).toNat =
      (canonU w x).toNat ||| (canonU w y).toNat := by
    rw [BitVec.toNat_or, canonU_bitvec_eq, canonU_bitvec_eq]
  have hlt : (canonU w x).toNat ||| (canonU w y).toNat < 2 ^ w := by
    rw [← hbv]; exact BitVec.isLt _
  simp only [AOp.f]
  rw [canonU_ofNat_lt w _ hlt, ← hbv]
  exact hm

theorem kb_xor_mem (w : Nat) {x y h : Int} {a b : AV} (hx : AV.mem x a) (hy : AV.mem y b) :
    AV.mem (AOp.xor.f w x y h) (kbToAV (AIRLean.KnownBits.xor (avToKB w a) (avToKB w b))) := by
  have hs := AIRLean.KnownBits.sound_xor (avToKB_sound w hx) (avToKB_sound w hy)
  have hm := kbToAV_mem hs
  have hbv : (BitVec.ofNat w (canonU w x).toNat ^^^ BitVec.ofNat w (canonU w y).toNat).toNat =
      (canonU w x).toNat ^^^ (canonU w y).toNat := by
    rw [BitVec.toNat_xor, canonU_bitvec_eq, canonU_bitvec_eq]
  have hlt : (canonU w x).toNat ^^^ (canonU w y).toNat < 2 ^ w := by
    rw [← hbv]; exact BitVec.isLt _
  simp only [AOp.f]
  rw [canonU_ofNat_lt w _ hlt, ← hbv]
  exact hm

def aav (op : AOp) (w : Nat) (a b : AV) : AV :=
  match op, a, b with
  | .urem, _, some J =>
    if J.lo = J.hi ∧ 0 < J.lo ∧ J.lo < pw w then some ⟨0, J.lo - 1⟩ else abase .urem w
  | .udiv, some I, some J =>
    if J.lo = J.hi ∧ 0 < J.lo ∧ J.lo < pw w ∧ fitsU w (some I) = true
    then some ⟨I.lo / J.lo, I.hi / J.lo⟩ else abase .udiv w
  | .and, a, b => kbToAV (AIRLean.KnownBits.and (avToKB w a) (avToKB w b))
  | .or, a, b => kbToAV (AIRLean.KnownBits.or (avToKB w a) (avToKB w b))
  | .xor, a, b => kbToAV (AIRLean.KnownBits.xor (avToKB w a) (avToKB w b))
  | .lshr, a, some J =>
    if J.lo = J.hi ∧ 0 ≤ J.lo ∧ J.lo < (w : Int)
    then kbToAV (AIRLean.KnownBits.lshr (avToKB w a) J.lo.toNat)
    else abase .lshr w
  | .umin, some I, some J =>
    if fitsU w (some I) = true ∧ fitsU w (some J) = true
    then some ⟨min I.lo J.lo, min I.hi J.hi⟩ else abase .umin w
  | .umax, some I, some J =>
    if fitsU w (some I) = true ∧ fitsU w (some J) = true
    then some ⟨max I.lo J.lo, max I.hi J.hi⟩ else abase .umax w
  | .smin, some I, some J =>
    if fitsS w (some I) = true ∧ fitsS w (some J) = true
    then some ⟨min I.lo J.lo, min I.hi J.hi⟩ else abase .smin w
  | .smax, some I, some J =>
    if fitsS w (some I) = true ∧ fitsS w (some J) = true
    then some ⟨max I.lo J.lo, max I.hi J.hi⟩ else abase .smax w
  | .shl, some I, some J =>
    if 0 ≤ I.lo ∧ 0 ≤ J.lo ∧ J.hi < (w : Int) ∧ I.hi < pw w ∧
       I.hi * pw J.hi.toNat < pw w
    then some ⟨I.lo * pw J.lo.toNat, I.hi * pw J.hi.toNat⟩ else abase .shl w
  | op, _, _ => abase op w

theorem aop_base (op : AOp) (w : Nat) (x y h : Int) : AV.mem (op.f w x y h) (abase op w) := by
  cases op <;> simp only [AOp.f, AOp.signedRes, abase] <;>
    first | exact urange_mem _ _ | exact srange_mem _ _ | simp

theorem urem_c {w : Nat} {x y h : Int} {J : Itv} (hy : AV.mem y (some J))
    (hc : J.lo = J.hi ∧ 0 < J.lo ∧ J.lo < pw w) :
    AV.mem (AOp.urem.f w x y h) (some ⟨0, J.lo - 1⟩) := by
  simp only [AV.mem] at hy ⊢
  have hy' : y = J.lo := by omega
  have hb : canonU w y = J.lo := by rw [hy']; exact canonU_eq (by omega) hc.2.2
  have ha := canonU_range w x
  simp only [AOp.f, hb, show ¬ J.lo = 0 by omega, ite_false]
  have h1 := Int.emod_nonneg (canonU w x) (show J.lo ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos (canonU w x) hc.2.1
  rw [canonU_eq h1 (by omega)]
  omega

theorem udiv_c {w : Nat} {x y h : Int} {I J : Itv} (hx : AV.mem x (some I))
    (hy : AV.mem y (some J)) (hc : J.lo = J.hi ∧ 0 < J.lo ∧ J.lo < pw w ∧ fitsU w (some I) = true) :
    AV.mem (AOp.udiv.f w x y h) (some ⟨I.lo / J.lo, I.hi / J.lo⟩) := by
  have ha : canonU w x = x := fitsU_eq hc.2.2.2 hx
  simp only [AV.mem] at hx hy ⊢
  have hy' : y = J.lo := by omega
  have hb : canonU w y = J.lo := by rw [hy']; exact canonU_eq (by omega) hc.2.2.1
  simp only [fitsU, Bool.and_eq_true, decide_eq_true_eq] at hc
  simp only [AOp.f, hb, ha, show ¬ J.lo = 0 by omega, ite_false]
  have h0 : 0 ≤ x := by omega
  have hq0 := Int.ediv_nonneg h0 (show 0 ≤ J.lo by omega)
  have hq1 : x / J.lo ≤ x := Int.ediv_le_self _ h0
  rw [canonU_eq hq0 (by omega)]
  exact ⟨Int.ediv_le_ediv hc.2.1 hx.1, Int.ediv_le_ediv hc.2.1 hx.2⟩

theorem and_c {w : Nat} {x y h : Int} {J : Itv} (hy : AV.mem y (some J))
    (hc : J.lo = J.hi ∧ 0 ≤ J.lo ∧ J.lo < pw w) :
    AV.mem (AOp.and.f w x y h) (some ⟨0, J.lo⟩) := by
  simp only [AV.mem] at hy ⊢
  have hy' : y = J.lo := by omega
  have hb : canonU w y = J.lo := by rw [hy']; exact canonU_eq hc.2.1 hc.2.2
  simp only [AOp.f, hb]
  have hm : (Int.ofNat ((canonU w x).toNat &&& J.lo.toNat)) ≤ J.lo := by
    have h1 := @Nat.and_le_right (canonU w x).toNat J.lo.toNat
    have h2 : (Int.ofNat ((canonU w x).toNat &&& J.lo.toNat)) ≤ Int.ofNat J.lo.toNat :=
      Int.ofNat_le.mpr h1
    have h3 : Int.ofNat J.lo.toNat = J.lo := Int.toNat_of_nonneg hc.2.1
    exact Int.le_trans h2 (Int.le_of_eq h3)
  have hn : (0 : Int) ≤ Int.ofNat ((canonU w x).toNat &&& J.lo.toNat) := Int.natCast_nonneg _
  rw [canonU_eq hn (by have := hc.2.2; omega)]
  omega

theorem uminmax_c {w : Nat} {x y h : Int} {I J : Itv} (hx : AV.mem x (some I))
    (hy : AV.mem y (some J)) (hc : fitsU w (some I) = true ∧ fitsU w (some J) = true) :
    AV.mem (AOp.umin.f w x y h) (some ⟨min I.lo J.lo, min I.hi J.hi⟩) ∧
    AV.mem (AOp.umax.f w x y h) (some ⟨max I.lo J.lo, max I.hi J.hi⟩) := by
  have ha := fitsU_eq hc.1 hx
  have hb := fitsU_eq hc.2 hy
  simp only [fitsU, Bool.and_eq_true, decide_eq_true_eq] at hc
  simp only [AV.mem] at hx hy
  simp only [AOp.f, ha, hb, AV.mem]
  rw [canonU_eq (by omega) (by omega), canonU_eq (by omega) (by omega)]
  omega

theorem sminmax_c {w : Nat} {x y h : Int} {I J : Itv} (hx : AV.mem x (some I))
    (hy : AV.mem y (some J)) (hc : fitsS w (some I) = true ∧ fitsS w (some J) = true) :
    AV.mem (AOp.smin.f w x y h) (some ⟨min I.lo J.lo, min I.hi J.hi⟩) ∧
    AV.mem (AOp.smax.f w x y h) (some ⟨max I.lo J.lo, max I.hi J.hi⟩) := by
  have ha := fitsS_eq hc.1 hx
  have hb := fitsS_eq hc.2 hy
  simp only [fitsS, Bool.and_eq_true, decide_eq_true_eq] at hc
  simp only [AV.mem] at hx hy
  simp only [AOp.f, ha, hb, AV.mem]
  rw [canonS_eq hc.1.1.1 (by omega) (by omega), canonS_eq hc.1.1.1 (by omega) (by omega)]
  omega

theorem pw_mono {a b : Nat} (h : a ≤ b) : pw a ≤ pw b := by
  unfold pw
  have : ((2 ^ a : Nat) : Int) ≤ ((2 ^ b : Nat) : Int) :=
    Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) h)
  simpa using this

theorem nat_lt_pw_self (w : Nat) : (w : Int) < pw w := by
  induction w with
  | zero => decide
  | succ n ih =>
    have := pw_succ n
    have := pw_pos n
    omega

theorem shl_c {w : Nat} {x y h : Int} {I J : Itv} (hx : AV.mem x (some I))
    (hy : AV.mem y (some J))
    (hc : 0 ≤ I.lo ∧ 0 ≤ J.lo ∧ J.hi < (w : Int) ∧ I.hi < pw w ∧
      I.hi * pw J.hi.toNat < pw w) :
    AV.mem (AOp.shl.f w x y h) (some ⟨I.lo * pw J.lo.toNat, I.hi * pw J.hi.toNat⟩) := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  obtain ⟨hI0, hJ0, hJw, hIw, hmul⟩ := hc
  have ha : canonU w x = x := canonU_eq (by omega) (by omega)
  have hltw : y < (w : Int) := by omega
  have hw_pw : (w : Int) < pw w := nat_lt_pw_self w
  have hb : canonU w y = y := canonU_eq (by omega) (by omega)
  simp only [AOp.f, ha, hb, hltw, ite_true, AV.mem]
  have hp_lo : pw J.lo.toNat ≤ pw y.toNat := pw_mono (by omega)
  have hp_hi : pw y.toNat ≤ pw J.hi.toNat := pw_mono (by omega)
  have hp0 : (0 : Int) ≤ pw y.toNat := Int.le_of_lt (pw_pos _)
  have hp_lo0 : (0 : Int) ≤ pw J.lo.toNat := Int.le_of_lt (pw_pos _)
  have hlo : I.lo * pw J.lo.toNat ≤ x * pw y.toNat :=
    Int.mul_le_mul hx1 hp_lo hp_lo0 (by omega)
  have hhi : x * pw y.toNat ≤ I.hi * pw J.hi.toNat :=
    Int.mul_le_mul hx2 hp_hi hp0 (by omega)
  have hpow : (2 : Int) ^ y.toNat = pw y.toNat := rfl
  rw [hpow, canonU_eq (Int.mul_nonneg (by omega) hp0) (by omega)]
  exact ⟨hlo, hhi⟩

theorem kb_lshr_mem {w : Nat} {x y h : Int} {a : AV} {J : Itv}
    (hx : AV.mem x a) (hy : AV.mem y (some J))
    (hc : J.lo = J.hi ∧ 0 ≤ J.lo ∧ J.lo < (w : Int)) :
    AV.mem (AOp.lshr.f w x y h) (kbToAV (AIRLean.KnownBits.lshr (avToKB w a) J.lo.toNat)) := by
  have hs := AIRLean.KnownBits.sound_lshr J.lo.toNat (avToKB_sound w hx)
  have hm := kbToAV_mem hs
  have hy' : y = J.lo := by have := hy.1; have := hy.2; omega
  have hw_pw : (w : Int) < pw w := nat_lt_pw_self w
  have hb : canonU w y = J.lo := by rw [hy']; exact canonU_eq hc.2.1 (by omega)
  have hbv : (BitVec.ofNat w (canonU w x).toNat >>> J.lo.toNat).toNat =
      (canonU w x).toNat / 2 ^ J.lo.toNat := by
    rw [BitVec.toNat_ushiftRight, canonU_bitvec_eq, Nat.shiftRight_eq_div_pow]
  have hr := canonU_range w x
  have hdiv : canonU w x / (2 : Int) ^ J.lo.toNat = Int.ofNat ((canonU w x).toNat / 2 ^ J.lo.toNat) := by
    have hnn : 0 ≤ canonU w x := hr.1
    have hpow : ((2 : Int) ^ J.lo.toNat) = Int.ofNat (2 ^ J.lo.toNat) := rfl
    rw [hpow, ← Int.toNat_of_nonneg hnn]
    rfl
  have hlt : (canonU w x).toNat / 2 ^ J.lo.toNat < 2 ^ w := by
    rw [← hbv]; exact BitVec.isLt _
  simp only [AOp.f, hb, hc.2.2, ite_true]
  rw [hdiv, canonU_ofNat_lt w _ hlt, ← hbv]
  exact hm

theorem aav_mem (op : AOp) (w : Nat) {x y : Int} {a b : AV} (h : Int) (hx : AV.mem x a)
    (hy : AV.mem y b) : AV.mem (op.f w x y h) (aav op w a b) := by
  have base := aop_base op w x y h
  cases op <;> cases a <;> cases b <;> simp only [aav] <;>
    first
    | exact base
    | exact kb_and_mem w hx hy
    | exact kb_or_mem w hx hy
    | exact kb_xor_mem w hx hy
    | (split <;>
        first
        | exact base
        | exact urem_c hy (by assumption)
        | exact udiv_c hx hy (by assumption)
        | exact kb_lshr_mem hx hy (by assumption)
        | exact (uminmax_c hx hy (by assumption)).1
        | exact (uminmax_c hx hy (by assumption)).2
        | exact (sminmax_c hx hy (by assumption)).1
        | exact (sminmax_c hx hy (by assumption)).2
        | exact shl_c hx hy (by assumption))

/-! ### Conditions -/

def Pred.neg : Pred → Pred
  | .eq => .ne | .ne => .eq | .ult => .uge | .uge => .ult | .ule => .ugt | .ugt => .ule
  | .slt => .sge | .sge => .slt | .sle => .sgt | .sgt => .sle

theorem Pred.neg_holds (p : Pred) (x y : Int) : p.neg.holds x y = !p.holds x y := by
  cases p <;> simp only [Pred.neg, Pred.holds] <;>
    by_cases h1 : x < y <;> by_cases h2 : y < x <;> by_cases h3 : x = y <;>
    simp [h1, h2, h3, bne] <;> omega

theorem Pred.neg_read (p : Pred) : p.neg.read = p.read := by
  cases p <;> rfl

/-- What `x p y` says about intervals of `x` and `y`. -/
def box (p : Pred) (I J : Itv) : Itv × Itv :=
  match p with
  | .eq => (⟨max I.lo J.lo, min I.hi J.hi⟩, ⟨max I.lo J.lo, min I.hi J.hi⟩)
  | .ne =>
    if J.lo = J.hi then
      (⟨if I.lo = J.lo then I.lo + 1 else I.lo, if I.hi = J.lo then I.hi - 1 else I.hi⟩, J)
    else (I, J)
  | .ult | .slt => (⟨I.lo, min I.hi (J.hi - 1)⟩, ⟨max J.lo (I.lo + 1), J.hi⟩)
  | .ule | .sle => (⟨I.lo, min I.hi J.hi⟩, ⟨max J.lo I.lo, J.hi⟩)
  | .ugt | .sgt => (⟨max I.lo (J.lo + 1), I.hi⟩, ⟨J.lo, min J.hi (I.hi - 1)⟩)
  | .uge | .sge => (⟨max I.lo J.lo, I.hi⟩, ⟨J.lo, min J.hi I.hi⟩)

theorem box_mem (p : Pred) {x y : Int} {I J : Itv} (hp : p.holds x y = true)
    (hx : AV.mem x (some I)) (hy : AV.mem y (some J)) :
    AV.mem x (some (box p I J).1) ∧ AV.mem y (some (box p I J).2) := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  cases p <;> simp only [box, Pred.holds, AV.mem, decide_eq_true_eq, beq_iff_eq, bne_iff_ne,
    ne_eq] at hp ⊢
  all_goals (repeat' split) <;> simp_all <;> omega

/-- Narrow `a` to `I`; `none` when that is empty or contradicts a constant. -/
def upd (A : AS) (a : Opnd) (I : Itv) : Option AS :=
  if I.hi < I.lo then none
  else match a with
    | .r i => some (A.put i (some I))
    | .k v => if I.lo ≤ v ∧ v ≤ I.hi then some A else none

theorem upd_sat {s : Regs} {A : AS} {a : Opnd} {I : Itv} (hs : Sat s A)
    (hx : AV.mem (a.ir s) (some I)) : ∃ A', upd A a I = some A' ∧ Sat s A' := by
  obtain ⟨h1, h2⟩ := hx
  unfold upd
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  cases a with
  | r i => exact ⟨_, rfl, sat_put_same hs ⟨h1, h2⟩⟩
  | k v => exact ⟨A, by simp only [Opnd.ir] at h1 h2; simp [h1, h2], hs⟩

def fitsP (p : Pred) (w : Nat) (X : AV) : Bool := if p.signed then fitsS w X else fitsU w X

theorem fitsP_eq {p : Pred} {w : Nat} {x : Int} {X : AV} (hf : fitsP p w X = true)
    (hx : AV.mem x X) : p.read w x = x := by
  unfold fitsP at hf
  unfold Pred.read
  split
  · next h => simp only [h, ite_true] at hf; exact fitsS_eq hf hx
  · next h => simp only [h, ite_false, Bool.false_eq_true] at hf; exact fitsU_eq hf hx

def refineCmp (A : AS) (p : Pred) (w : Nat) (a b : Opnd) : Option AS :=
  match a.av A, b.av A with
  | some I, some J =>
    if fitsP p w (some I) && fitsP p w (some J) then
      let r := box p I J
      (upd A a r.1).bind fun A1 => upd A1 b r.2
    else some A
  | _, _ => some A

/-- What holds when `c` evaluates to `pos`; `none` when it cannot. -/
def refine (A : AS) : Cond → Bool → Option AS
  | .cmp p w a b, pos => refineCmp A (if pos then p else p.neg) w a b
  | .and c d, true => (refine A c true).bind fun A1 => refine A1 d true
  | .and _ _, false => some A
  | .or c d, false => (refine A c false).bind fun A1 => refine A1 d false
  | .or _ _, true => some A
  | .not c, pos => refine A c !pos
  | .lit b, pos => if b == pos then some A else none
  | .rng a lo hi, true => match a.av A with
    | some I => upd A a ⟨max I.lo lo, min I.hi hi⟩
    | none => upd A a ⟨lo, hi⟩
  | .rng _ _ _, false => some A

theorem refineCmp_sat {s : Regs} {A : AS} {p : Pred} {w : Nat} {a b : Opnd} (hs : Sat s A)
    (he : p.holds (p.read w (a.ir s)) (p.read w (b.ir s)) = true) :
    ∃ A', refineCmp A p w a b = some A' ∧ Sat s A' := by
  unfold refineCmp
  have hx := opnd_mem hs a
  have hy := opnd_mem hs b
  split
  · next I J hI hJ =>
    rw [hI] at hx; rw [hJ] at hy
    split
    · next hf =>
      simp only [Bool.and_eq_true] at hf
      rw [fitsP_eq hf.1 hx, fitsP_eq hf.2 hy] at he
      have hb := box_mem p he hx hy
      obtain ⟨A1, e1, s1⟩ := upd_sat hs hb.1
      obtain ⟨A2, e2, s2⟩ := upd_sat s1 hb.2
      exact ⟨A2, by simp [e1, e2], s2⟩
    · exact ⟨A, rfl, hs⟩
  · exact ⟨A, rfl, hs⟩

theorem refine_sat {s : Regs} (c : Cond) : ∀ {A : AS} {pos : Bool}, Sat s A →
    c.eval s = pos → ∃ A', refine A c pos = some A' ∧ Sat s A' := by
  induction c with
  | cmp p w a b =>
    intro A pos hs he
    simp only [refine]
    apply refineCmp_sat hs
    cases pos
    · simp only [Cond.eval] at he
      simp [Pred.neg_holds, Pred.neg_read, he]
    · simpa [Cond.eval] using he
  | and c d ihc ihd =>
    intro A pos hs he
    cases pos
    · exact ⟨A, rfl, hs⟩
    · simp only [Cond.eval, Bool.and_eq_true] at he
      obtain ⟨A1, e1, s1⟩ := ihc hs he.1
      obtain ⟨A2, e2, s2⟩ := ihd s1 he.2
      exact ⟨A2, by simp [refine, e1, e2], s2⟩
  | or c d ihc ihd =>
    intro A pos hs he
    cases pos
    · simp only [Cond.eval, Bool.or_eq_false_iff] at he
      obtain ⟨A1, e1, s1⟩ := ihc hs he.1
      obtain ⟨A2, e2, s2⟩ := ihd s1 he.2
      exact ⟨A2, by simp [refine, e1, e2], s2⟩
    · exact ⟨A, rfl, hs⟩
  | not c ih =>
    intro A pos hs he
    simp only [Cond.eval] at he
    exact ih hs (by cases pos <;> simp_all)
  | lit b =>
    intro A pos hs he
    simp only [Cond.eval] at he
    exact ⟨A, by simp [refine, he], hs⟩
  | rng a lo hi =>
    intro A pos hs he
    cases pos
    · exact ⟨A, rfl, hs⟩
    · simp only [Cond.eval, decide_eq_true_eq] at he
      have hx := opnd_mem hs a
      simp only [refine]
      split
      · next I hI =>
        rw [hI] at hx
        simp only [AV.mem] at hx
        exact upd_sat hs (by simp only [AV.mem]; omega)
      · exact upd_sat hs (by simp only [AV.mem]; omega)

/-! ### Instructions, blocks, edges -/

def xfer (A : AS) : Ins → AS
  | .ring op d a b => A.put d (rav op (a.av A) (b.av A))
  | .sext d w a => A.put d (if fitsS w (a.av A) then a.av A else srange w)
  | .zext d w a => A.put d (if fitsU w (a.av A) then a.av A else urange w)
  | .anch op d w a b => A.put d (aav op w (a.av A) (b.av A))
  | .copy d a => A.put d (a.av A)
  | .setc d _ => A.put d (some ⟨0, 1⟩)
  | .select d _ a b => A.put d (AV.join (a.av A) (b.av A))
  | .havoc d lo hi => A.put d (some ⟨lo, hi⟩)
  | .assume c => (refine A c true).getD A
  | .acc _ _ => A

theorem xfer_sat {s s' : Regs} {A : AS} {h : Int} (i : Ins) (hs : Sat s A)
    (he : execIns s h i = some s') : Sat s' (xfer A i) := by
  cases i with
  | ring op d a b =>
    simp only [execIns, Option.some.injEq] at he; subst he
    exact sat_put hs (rav_mem op (opnd_mem hs a) (opnd_mem hs b))
  | sext d w a =>
    simp only [execIns, Option.some.injEq] at he; subst he
    apply sat_put hs
    split
    · next hf => rw [fitsS_eq hf (opnd_mem hs a)]; exact opnd_mem hs a
    · exact srange_mem w _
  | zext d w a =>
    simp only [execIns, Option.some.injEq] at he; subst he
    apply sat_put hs
    split
    · next hf => rw [fitsU_eq hf (opnd_mem hs a)]; exact opnd_mem hs a
    · exact urange_mem w _
  | anch op d w a b =>
    simp only [execIns, Option.some.injEq] at he; subst he
    exact sat_put hs (aav_mem op w h (opnd_mem hs a) (opnd_mem hs b))
  | copy d a =>
    simp only [execIns, Option.some.injEq] at he; subst he
    exact sat_put hs (opnd_mem hs a)
  | setc d c =>
    simp only [execIns, Option.some.injEq] at he; subst he
    apply sat_put hs
    simp only [AV.mem, bit]; split <;> omega
  | select d c a b =>
    simp only [execIns, Option.some.injEq] at he; subst he
    apply sat_put hs
    split
    · exact join_mem_l _ (opnd_mem hs a)
    · exact join_mem_r _ (opnd_mem hs b)
  | havoc d lo hi =>
    simp only [execIns] at he
    split at he
    · next hr => simp only [Option.some.injEq] at he; subst he; exact sat_put hs hr
    · simp at he
  | assume c =>
    simp only [execIns] at he
    split at he
    · next hc =>
      simp only [Option.some.injEq] at he; subst he
      obtain ⟨A', e, s1⟩ := refine_sat c hs hc
      simp only [xfer, e, Option.getD_some]; exact s1
    · simp at he
  | acc id a =>
    simp only [execIns, Option.some.injEq] at he; subst he; exact hs

/-- The abstract state before instruction `pc` of a block entered in state `A`. -/
def absAt (A : AS) (ins : Array Ins) (pc : Nat) : AS := (ins.toList.take pc).foldl xfer A

theorem absAt_zero (A : AS) (ins : Array Ins) : absAt A ins 0 = A := by simp [absAt]

theorem absAt_succ (A : AS) (ins : Array Ins) (pc : Nat) (i : Ins) (h : ins[pc]? = some i) :
    absAt A ins (pc + 1) = xfer (absAt A ins pc) i := by
  unfold absAt
  have : ins.toList[pc]? = some i := by simpa using h
  rw [List.take_add_one, List.foldl_append, this]
  rfl

def moveAbs (A : AS) (ms : List (Nat × Opnd)) : AS :=
  ms.foldl (fun acc m => acc.put m.1 (m.2.av A)) A

theorem moves_sat {s : Regs} {A : AS} (hs : Sat s A) (ms : List (Nat × Opnd)) :
    ∀ {acc : Regs} {Acc : AS}, Sat acc Acc →
      Sat (ms.foldl (fun acc m => acc.put m.1 (m.2.ir s, m.2.ex s)) acc)
        (ms.foldl (fun acc m => acc.put m.1 (m.2.av A)) Acc) := by
  induction ms with
  | nil => intro acc Acc h; exact h
  | cons m ms ih =>
    intro acc Acc h
    exact ih (sat_put h (opnd_mem hs m.2))

/-- `Y` is at least as precise as `X`. -/
def AV.le : AV → AV → Bool
  | _, none => true
  | some I, some J => decide (J.lo ≤ I.lo) && decide (I.hi ≤ J.hi)
  | none, some _ => false

def AV.empty : AV → Bool
  | some I => decide (I.hi < I.lo)
  | none => false

/-- `X` holds wherever `Y` does (`Y` with an empty interval holds nowhere). -/
def leqAS (X Y : AS) : Bool :=
  X.size == Y.size && ((List.range Y.size).any (fun i => AV.empty (Y.get i)) ||
    (List.range X.size).all fun i => AV.le (Y.get i) (X.get i))

theorem leq_sat {s : Regs} {X Y : AS} (hs : Sat s Y) (hl : leqAS X Y = true) : Sat s X := by
  simp only [leqAS, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.all_eq_true,
    List.any_eq_true, List.mem_range] at hl
  refine ⟨by rw [hl.1, hs.1], fun i => ?_⟩
  rcases hl.2 with ⟨j, _, hj⟩ | hall
  · exfalso
    have hm := hs.2 j
    revert hj hm
    cases Y.get j <;> simp [AV.empty, AV.mem] <;> omega
  by_cases hi : i < X.size
  · have hle := hall i hi
    have hm := hs.2 i
    revert hle hm
    cases Y.get i <;> cases X.get i <;> simp [AV.le, AV.mem] <;> omega
  · rw [AS.get_ge X i (by omega)]; trivial

def AV.memB (x : Int) : AV → Bool
  | none => true
  | some I => decide (I.lo ≤ x) && decide (x ≤ I.hi)

def edgeOK (inv : Array AS) (A : AS) (ce : Cond × Edge) : Bool :=
  match refine A ce.1 true with
  | none => true
  | some A' => leqAS (inv.getD ce.2.tgt #[]) (moveAbs A' ce.2.moves)

def Prog.termOf (p : Prog) (b : Nat) : List (Cond × Edge) := (p.blocks[b]?.map (·.term)).getD []

/-- `inv` is an inductive invariant of `p`. -/
def checkProg (p : Prog) (inv : Array AS) : Bool :=
  let A0 := inv.getD 0 #[]
  A0.size == p.nregs && (List.range p.nregs).all (fun i => AV.memB 0 (A0.get i)) &&
  (List.range p.blocks.size).all fun b =>
    let ins := p.insOf b
    (p.termOf b).all (edgeOK inv (absAt (inv.getD b #[]) ins ins.size))

def invAt (p : Prog) (inv : Array AS) (s : St) : AS :=
  absAt (inv.getD s.blk #[]) (p.insOf s.blk) s.pc

theorem init_sat {p : Prog} {inv : Array AS} (hc : checkProg p inv = true) :
    Sat p.init.regs (invAt p inv p.init) := by
  simp only [checkProg, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨hsz, h0⟩, _⟩ := hc
  simp only [invAt, Prog.init, absAt_zero]
  refine ⟨by rw [Array.size_replicate]; exact hsz, fun i => ?_⟩
  have hg : (Regs.get (Array.replicate p.nregs ((0 : Int), (0 : Int))) i).1 = 0 := by
    unfold Regs.get
    by_cases hi : i < p.nregs <;> simp [hi]
  rw [hg]
  by_cases hi : i < p.nregs
  · have := h0 i hi
    revert this
    cases (inv.getD 0 #[]).get i <;> simp [AV.memB, AV.mem]
  · rw [AS.get_ge _ i (by omega)]; trivial

/-- Every reachable state satisfies the checked invariant at its program point. -/
theorem inv_sound {p : Prog} {inv : Array AS} (hc : checkProg p inv = true) {s : St}
    (hr : Reach p s) : Sat s.regs (invAt p inv s) := by
  induction hr with
  | init => exact init_sat hc
  | @step s t h k _ hst ih =>
    unfold Prog.step at hst
    split at hst
    · simp at hst
    · next b hb =>
      have hins : p.insOf s.blk = b.ins := by simp [Prog.insOf, hb]
      split at hst
      · next i hi =>
        cases he : execIns s.regs h i with
        | none => simp [he] at hst
        | some r =>
          simp only [he, Option.map_some, Option.some.injEq] at hst
          subst hst
          simp only [invAt] at ih ⊢
          rw [hins] at ih ⊢
          rw [absAt_succ _ _ _ i hi]
          exact xfer_sat i ih he
      · next hpc =>
        split at hst
        · next c e hk =>
          split at hst
          · next hcond =>
            simp only [Option.some.injEq] at hst
            subst hst
            simp only [invAt] at ih ⊢
            rw [hins, hcond.1] at ih
            simp only [checkProg, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
            have hbl : s.blk < p.blocks.size := by
              rcases Nat.lt_or_ge s.blk p.blocks.size with h | h
              · exact h
              · rw [Array.getElem?_eq_none h] at hb; simp at hb
            have hmem : (c, e) ∈ p.termOf s.blk := by
              simp only [Prog.termOf, hb, Option.map_some, Option.getD_some]
              exact List.mem_of_getElem? hk
            have hok := hc.2 s.blk hbl (c, e) hmem
            rw [hins] at hok
            obtain ⟨A', e1, s1⟩ := refine_sat c ih hcond.2
            simp only [edgeOK, e1] at hok
            rw [absAt_zero]
            have hm : Sat (applyMoves s.regs e.moves) (moveAbs A' e.moves) :=
              moves_sat s1 e.moves s1
            exact leq_sat hm hok
          · simp at hst
        · simp at hst


/-! ### Exact anchored operations -/

/-- When an anchored operation computes its exact value: its operands are read without a wrap
(in the range of the operation's reading) and the operation itself cannot wrap (`shl` when both
operands are non-negative, the shift amount is below `w`, and `I.hi * 2^J.hi < 2^w`; `sdiv`, `srem`
and `ashr` only on non-negative operands). -/
def anchFits (op : AOp) (w : Nat) (X Y : AV) : Bool :=
  match op with
  | .shl =>
    match X, Y with
    | some I, some J =>
      decide (0 ≤ I.lo) && decide (0 ≤ J.lo) && decide (J.hi < (w : Int)) &&
        decide (I.hi < pw w) && decide (I.hi * pw J.hi.toNat < pw w)
    | _, _ => false
  | .smin | .smax => fitsS w X && fitsS w Y
  | .ashr | .sdiv | .srem => decide (0 < w) && fitsU (w - 1) X && fitsU (w - 1) Y
  | _ => fitsU w X && fitsU w Y

theorem fitsU_range {w : Nat} {x : Int} {X : AV} (hf : fitsU w X = true) (hx : AV.mem x X) :
    0 ≤ x ∧ x < pw w := by
  cases X with
  | none => simp [fitsU] at hf
  | some I => simp [fitsU] at hf; simp only [AV.mem] at hx; omega

theorem fitsS_range {w : Nat} {x : Int} {X : AV} (hf : fitsS w X = true) (hx : AV.mem x X) :
    -pw (w - 1) ≤ x ∧ x < pw (w - 1) := by
  cases X with
  | none => simp [fitsS] at hf
  | some I => simp [fitsS] at hf; simp only [AV.mem] at hx; omega

theorem pw_pred_le {w : Nat} (hw : 0 < w) : pw (w - 1) ≤ pw w := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  have := pw_succ v; have := pw_pos v
  simp only [Nat.add_sub_cancel]; omega

theorem pw_nat (w : Nat) : pw w = ((2 ^ w : Nat) : Int) := by unfold pw; simp

theorem nat_lt_pw {w : Nat} {x : Int} (h0 : 0 ≤ x) (h1 : x < pw w) : x.toNat < 2 ^ w :=
  (Int.toNat_lt h0).mpr (by rw [← pw_nat]; exact h1)

theorem fx_eq {op : AOp} {w : Nat} {x y h : Int} {X Y : AV} (hf : anchFits op w X Y = true)
    (hx : AV.mem x X) (hy : AV.mem y Y) : op.f w x y h = op.fx w x y h := by
  cases op with
  | shl =>
    cases X with
    | none => simp [anchFits] at hf
    | some I =>
      cases Y with
      | none => simp [anchFits] at hf
      | some J =>
        simp only [anchFits, Bool.and_eq_true, decide_eq_true_eq] at hf
        obtain ⟨⟨⟨⟨hI0, hJ0⟩, hJw⟩, hIw⟩, hmul⟩ := hf
        obtain ⟨hx1, hx2⟩ := hx
        obtain ⟨hy1, hy2⟩ := hy
        have ha : canonU w x = x := canonU_eq (by omega) (by omega)
        have hltw : y < (w : Int) := by omega
        have hw_pw : (w : Int) < pw w := nat_lt_pw_self w
        have hb : canonU w y = y := canonU_eq (by omega) (by omega)
        have hp_hi : pw y.toNat ≤ pw J.hi.toNat := pw_mono (by omega)
        have hp0 : (0 : Int) ≤ pw y.toNat := Int.le_of_lt (pw_pos _)
        have hhi : x * pw y.toNat ≤ I.hi * pw J.hi.toNat :=
          Int.mul_le_mul hx2 hp_hi hp0 (by omega)
        have hy0 : 0 ≤ y := by omega
        simp only [AOp.f, AOp.fx, ha, hb, hltw, hy0, and_self, ite_true]
        have hpow : (2 : Int) ^ y.toNat = pw y.toNat := rfl
        rw [hpow]
        exact canonU_eq (Int.mul_nonneg (by omega) hp0) (by omega)
  | udiv | urem | lshr | and | or | xor | umin | umax =>
    simp only [anchFits, Bool.and_eq_true] at hf
    have rx := fitsU_range hf.1 hx
    have ry := fitsU_range hf.2 hy
    simp only [AOp.f, AOp.fx, fitsU_eq hf.1 hx, fitsU_eq hf.2 hy,
      Int.not_lt.mpr rx.1, Int.not_lt.mpr ry.1, ite_false]
    first
    | (split
       · rfl
       · next hy0 =>
         first
         | exact canonU_eq (Int.ediv_nonneg rx.1 ry.1)
             (Int.lt_of_le_of_lt (Int.ediv_le_self y rx.1) rx.2)
         | exact canonU_eq (Int.emod_nonneg x hy0)
             (Int.lt_of_lt_of_le (Int.emod_lt_of_pos x (by omega)) (Int.le_of_lt ry.2)))
    | (by_cases hlt : y < (w : Int)
       · simp only [hlt, ry.1, true_and, ite_true]
         exact canonU_eq (Int.ediv_nonneg rx.1 (Int.pow_nonneg (by decide)))
           (Int.lt_of_le_of_lt (Int.ediv_le_self _ rx.1) rx.2)
       · simp only [hlt, and_false, ite_false])
    | (simp only [rx.1, ry.1, and_self, ite_true]
       apply canonU_eq (Int.natCast_nonneg _)
       first
       | exact Int.lt_of_le_of_lt (Int.ofNat_le.mpr Nat.and_le_left)
           (by rw [Int.toNat_of_nonneg rx.1]; exact rx.2)
       | (rw [pw_nat]; exact Int.ofNat_lt.mpr (Nat.or_lt_two_pow (nat_lt_pw rx.1 rx.2) (nat_lt_pw ry.1 ry.2)))
       | (rw [pw_nat]; exact Int.ofNat_lt.mpr (Nat.xor_lt_two_pow (nat_lt_pw rx.1 rx.2) (nat_lt_pw ry.1 ry.2))))
    | exact canonU_eq (by omega) (by omega)
  | smin | smax =>
    simp only [anchFits, Bool.and_eq_true] at hf
    have rx := fitsS_range hf.1 hx
    have ry := fitsS_range hf.2 hy
    have hw : 0 < w := by cases X <;> simp_all [fitsS]
    simp only [AOp.f, AOp.fx, fitsS_eq hf.1 hx, fitsS_eq hf.2 hy]
    exact canonS_eq hw (by omega) (by omega)
  | sdiv | srem | ashr =>
    simp only [anchFits, Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨⟨hw, fx'⟩, fy'⟩ := hf
    have rx := fitsU_range fx' hx
    have ry := fitsU_range fy' hy
    have hle := pw_pred_le hw
    have hp := pw_pos (w - 1)
    have sx : canonS w x = x := canonS_eq hw (by omega) rx.2
    have sy : canonS w y = y := canonS_eq hw (by omega) ry.2
    have uy : canonU w y = y := canonU_eq ry.1 (by omega)
    simp only [AOp.f, AOp.fx, sx, sy, uy]
    first
    | (split
       · rfl
       · next hy0 =>
         first
         | (rw [Int.tdiv_eq_ediv_of_nonneg rx.1]
            exact canonS_eq hw (by have := Int.ediv_nonneg rx.1 ry.1; omega)
              (Int.lt_of_le_of_lt (Int.ediv_le_self y rx.1) rx.2))
         | (rw [Int.tmod_eq_emod_of_nonneg rx.1]
            have hyne : y ≠ 0 := fun h => hy0 (.inl h)
            have := Int.emod_nonneg x hyne
            have := Int.emod_lt_of_pos x (show 0 < y by omega)
            exact canonS_eq hw (by omega) (by omega)))
    | (by_cases hlt : y < (w : Int)
       · simp only [hlt, ry.1, true_and, ite_true]
         have := Int.ediv_nonneg (b := (2 : Int) ^ y.toNat) rx.1 (Int.pow_nonneg (by decide))
         exact canonS_eq hw (by omega) (Int.lt_of_le_of_lt (Int.ediv_le_self _ rx.1) rx.2)
       · simp only [hlt, and_false, ite_false])

/-! ### Exact registers -/

def inC (C : Array Bool) : Opnd → Bool
  | .r i => C.getD i false
  | .k _ => true

def cleanIns (A : AS) (C : Array Bool) : Ins → Bool
  | .ring _ d a b | .select d _ a b => !C.getD d false || (inC C a && inC C b)
  | .anch op d w a b => !C.getD d false || (inC C a && inC C b && anchFits op w (a.av A) (b.av A))
  | .sext d w a => !C.getD d false || (inC C a && fitsS w (a.av A))
  | .zext d w a => !C.getD d false || (inC C a && fitsU w (a.av A))
  | .copy d a => !C.getD d false || inC C a
  | _ => true

/-- `cleanIns` along a block, in one pass. -/
def cleanScan (C : Array Bool) : AS → List Ins → Bool
  | _, [] => true
  | A, i :: is => cleanIns A C i && cleanScan C (xfer A i) is

theorem cleanScan_at (C : Array Bool) : ∀ (l : List Ins) (A : AS) (pc : Nat) (i : Ins),
    cleanScan C A l = true → l[pc]? = some i → cleanIns ((l.take pc).foldl xfer A) C i = true := by
  intro l
  induction l with
  | nil => intro A pc i _ h; simp at h
  | cons j l ih =>
    intro A pc i hs h
    simp only [cleanScan, Bool.and_eq_true] at hs
    cases pc with
    | zero => simp at h; subst h; simpa using hs.1
    | succ pc => simpa using ih (xfer A j) pc i hs.2 (by simpa using h)

/-- `C` is a set of registers that never hold a wrapped-then-widened value. -/
def cleanOK (p : Prog) (inv : Array AS) (C : Array Bool) : Bool :=
  (List.range p.blocks.size).all fun b =>
    cleanScan C (inv.getD b #[]) (p.insOf b).toList &&
    (p.termOf b).all fun ce => ce.2.moves.all fun m => !C.getD m.1 false || inC C m.2

def Exact (C : Array Bool) (s : Regs) : Prop :=
  ∀ r, C.getD r false = true → (s.get r).1 = (s.get r).2

theorem inC_exact {C : Array Bool} {s : Regs} (hx : Exact C s) {a : Opnd} (h : inC C a = true) :
    a.ir s = a.ex s := by
  cases a with
  | r i => exact hx i h
  | k v => rfl

theorem exact_put {C : Array Bool} {s : Regs} (hx : Exact C s) (d : Nat) (v : Int × Int)
    (hv : C.getD d false = true → v.1 = v.2) : Exact C (s.put d v) := by
  intro r hr
  rw [Regs.get_put]
  split
  · next h => rw [h.1] at hv; exact hv hr
  · exact hx r hr

theorem exact_moves {C : Array Bool} {s : Regs} (hx : Exact C s) (ms : List (Nat × Opnd))
    (hm : ms.all (fun m => !C.getD m.1 false || inC C m.2) = true) :
    ∀ {acc : Regs}, Exact C acc →
      Exact C (ms.foldl (fun acc m => acc.put m.1 (m.2.ir s, m.2.ex s)) acc) := by
  induction ms with
  | nil => intro acc h; exact h
  | cons m ms ih =>
    intro acc h
    simp only [List.all_cons, Bool.and_eq_true] at hm
    apply ih hm.2
    apply exact_put h
    intro hd
    simp only [hd, Bool.not_true, Bool.false_or] at hm
    exact inC_exact hx hm.1

theorem exact_step {C : Array Bool} {s s' : Regs} {A : AS} {h : Int} (i : Ins) (hs : Sat s A)
    (hx : Exact C s) (hk : cleanIns A C i = true) (he : execIns s h i = some s') :
    Exact C s' := by
  cases i with
  | ring op d a b =>
    simp only [execIns, Option.some.injEq] at he; subst he
    apply exact_put hx; intro hd
    simp only [cleanIns, hd, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hk
    simp [inC_exact hx hk.1, inC_exact hx hk.2]
  | anch op d w a b =>
    simp only [execIns, Option.some.injEq] at he; subst he
    apply exact_put hx; intro hd
    simp only [cleanIns, hd, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hk
    simp only
    rw [fx_eq hk.2 (opnd_mem hs a) (opnd_mem hs b), inC_exact hx hk.1.1, inC_exact hx hk.1.2]
  | select d c a b =>
    simp only [execIns, Option.some.injEq] at he; subst he
    apply exact_put hx; intro hd
    simp only [cleanIns, hd, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hk
    split
    · exact inC_exact hx hk.1
    · exact inC_exact hx hk.2
  | sext d w a =>
    simp only [execIns, Option.some.injEq] at he; subst he
    apply exact_put hx; intro hd
    simp only [cleanIns, hd, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hk
    simp only
    rw [fitsS_eq hk.2 (opnd_mem hs a), inC_exact hx hk.1]
  | zext d w a =>
    simp only [execIns, Option.some.injEq] at he; subst he
    apply exact_put hx; intro hd
    simp only [cleanIns, hd, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hk
    simp only
    rw [fitsU_eq hk.2 (opnd_mem hs a), inC_exact hx hk.1]
  | copy d a =>
    simp only [execIns, Option.some.injEq] at he; subst he
    apply exact_put hx; intro hd
    simp only [cleanIns, hd, Bool.not_true, Bool.false_or] at hk
    exact inC_exact hx hk
  | setc d c =>
    simp only [execIns, Option.some.injEq] at he; subst he
    exact exact_put hx _ _ (fun _ => rfl)
  | havoc d lo hi =>
    simp only [execIns] at he
    split at he
    · simp only [Option.some.injEq] at he; subst he; exact exact_put hx _ _ (fun _ => rfl)
    · simp at he
  | assume c =>
    simp only [execIns] at he
    split at he
    · simp only [Option.some.injEq] at he; subst he; exact hx
    · simp at he
  | acc id a =>
    simp only [execIns, Option.some.injEq] at he; subst he; exact hx

/-- The registers of a checked clean set hold their exact values in every reachable state. -/
theorem clean_sound {p : Prog} {inv : Array AS} {C : Array Bool} (hc : checkProg p inv = true)
    (hk : cleanOK p inv C = true) {s : St} (hr : Reach p s) : Exact C s.regs := by
  induction hr with
  | init =>
    intro r _
    simp only [Prog.init, Regs.get]
    by_cases hi : r < p.nregs <;> simp [hi]
  | @step s t h k hr0 hst ih =>
    have hsat := inv_sound hc hr0
    unfold Prog.step at hst
    split at hst
    · simp at hst
    · next b hb =>
      have hins : p.insOf s.blk = b.ins := by simp [Prog.insOf, hb]
      have hbl : s.blk < p.blocks.size := by
        rcases Nat.lt_or_ge s.blk p.blocks.size with h | h
        · exact h
        · rw [Array.getElem?_eq_none h] at hb; simp at hb
      simp only [cleanOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hk
      have hkb := hk s.blk hbl
      rw [hins] at hkb
      split at hst
      · next i hi =>
        cases he : execIns s.regs h i with
        | none => simp [he] at hst
        | some r =>
          simp only [he, Option.map_some, Option.some.injEq] at hst
          subst hst
          have hpc : s.pc < b.ins.size := by
            rcases Nat.lt_or_ge s.pc b.ins.size with h | h
            · exact h
            · rw [Array.getElem?_eq_none h] at hi; simp at hi
          have hci := cleanScan_at C _ _ s.pc i hkb.1 (by simpa using hi)
          simp only [invAt, hins] at hsat
          exact exact_step i hsat ih hci he
      · next hpc =>
        split at hst
        · next c e hk' =>
          split at hst
          · simp only [Option.some.injEq] at hst
            subst hst
            have hmem : (c, e) ∈ p.termOf s.blk := by
              simp only [Prog.termOf, hb, Option.map_some, Option.getD_some]
              exact List.mem_of_getElem? hk'
            exact exact_moves ih e.moves (List.all_eq_true.mpr (hkb.2 (c, e) hmem)) ih
          · simp at hst
        · simp at hst

def accClean (A : AS) (C : Array Bool) (a : Opnd) : Bool := inC C a && fitsS 64 (a.av A)

/-- At an access the checker calls clean, the 64-bit offset the IR uses is the exact offset in
every execution: no narrow index on its computation wrapped. -/
theorem acc_exact {p : Prog} {inv : Array AS} {C : Array Bool} (hc : checkProg p inv = true)
    (hk : cleanOK p inv C = true) {s : St} (hr : Reach p s) {a : Opnd}
    (ha : accClean (invAt p inv s) C a = true) :
    canonS 64 (a.ir s.regs) = a.ex s.regs := by
  simp only [accClean, Bool.and_eq_true] at ha
  rw [fitsS_eq ha.2 (opnd_mem (inv_sound hc hr) a)]
  exact inC_exact (clean_sound hc hk hr) ha.1

end AIRLean.Overflow
