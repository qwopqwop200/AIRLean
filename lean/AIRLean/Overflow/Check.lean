import AIRLean.Overflow.CheckDefs
import AIRLean.Overflow.KnownBits
import AIRLean.IR.ProofUtil

/-!
# Interval invariants and the overflow checker

Soundness proofs for `Overflow/CheckDefs`:
* `inv_sound`: if `checkProg` accepts, every reachable state satisfies the invariant at its
  program point.
* `clean_sound`: for a checked clean register set `C`, `ir = ex` for every register of `C` in
  every reachable state.
* `acc_exact`: at a clean access whose offset fits in 64 signed bits, the 64-bit IR offset equals
  the exact offset in every execution.
-/

namespace AIRLean.Overflow

def AV.mem (x : Int) : AV → Prop
  | none => True
  | some I => I.lo ≤ x ∧ x ≤ I.hi

/-- The registers `s` satisfy the abstract state `A`. -/
def Sat (s : Regs) (A : AS) : Prop := A.size = s.size ∧ ∀ i, AV.mem (s.get i).1 (A.get i)

/-! ### Arrays -/

private theorem arr_getD_set {α : Type} (a : Array α) (d : α) (i j : Nat) (v : α) :
    (a.setIfInBounds i v)[j]?.getD d = if i = j ∧ i < a.size then v else a[j]?.getD d := by
  rw [Array.getElem?_setIfInBounds]
  by_cases h1 : i = j
  · subst h1; by_cases h2 : i < a.size <;> simp [h2]
  · simp [h1]

theorem Regs.get_put (s : Regs) (i j : Nat) (v : Int × Int) :
    (s.put i v).get j = if i = j ∧ i < s.size then v else s.get j := arr_getD_set s (0, 0) i j v

theorem AS.get_put (A : AS) (i j : Nat) (v : AV) :
    (A.put i v).get j = if i = j ∧ i < A.size then v else A.get j := arr_getD_set A none i j v

@[simp] theorem Regs.size_put (s : Regs) (i : Nat) (v : Int × Int) : (s.put i v).size = s.size :=
  Array.size_setIfInBounds

@[simp] theorem AS.size_put (A : AS) (i : Nat) (v : AV) : (A.put i v).size = A.size :=
  Array.size_setIfInBounds

theorem AS.get_ge (A : AS) (i : Nat) (h : A.size ≤ i) : A.get i = none := by
  unfold AS.get; rw [Array.getElem?_eq_none h]; rfl

theorem sat_put {s : Regs} {A : AS} {i : Nat} {v : Int × Int} {X : AV} (hs : Sat s A)
    (hv : AV.mem v.1 X) : Sat (s.put i v) (A.put i X) := by
  refine ⟨by simp [hs.1], fun j => ?_⟩
  rw [Regs.get_put, AS.get_put, hs.1]; split; exact hv; exact hs.2 j

/-- Narrowing what is known about a register that keeps its value. -/
theorem sat_put_same {s : Regs} {A : AS} {i : Nat} {X : AV} (hs : Sat s A)
    (hv : AV.mem (s.get i).1 X) : Sat s (A.put i X) := by
  refine ⟨by simp [hs.1], fun j => ?_⟩
  rw [AS.get_put]
  split
  · next h => exact h.1 ▸ hv
  · exact hs.2 j

theorem opnd_mem {s : Regs} {A : AS} (hs : Sat s A) (a : Opnd) : AV.mem (a.ir s) (a.av A) := by
  cases a with | r i => exact hs.2 i | k v => exact ⟨Int.le_refl v, Int.le_refl v⟩

/-! ### Interval operations -/

theorem mulI_mem {x y : Int} {a b : Itv} (hx : AV.mem x (some a)) (hy : AV.mem y (some b)) :
    AV.mem (x * y) (mulI a b) := by
  obtain ⟨hx1, hx2⟩ := hx; obtain ⟨hy1, hy2⟩ := hy; unfold mulI
  split
  · next h => exact ⟨Int.mul_le_mul hx1 hy1 h.2 (by omega), Int.mul_le_mul hx2 hy2 (by omega) (by omega)⟩
  · split
    · next h =>
      have : x = a.lo := by omega
      subst this; exact ⟨Int.mul_le_mul_of_nonneg_left hy1 h.2, Int.mul_le_mul_of_nonneg_left hy2 h.2⟩
    · split
      · next h =>
        have : y = b.lo := by omega
        subst this; exact ⟨Int.mul_le_mul_of_nonneg_right hx1 h.2, Int.mul_le_mul_of_nonneg_right hx2 h.2⟩
      · trivial

theorem rav_mem (op : ROp) {x y : Int} {a b : AV} (hx : AV.mem x a) (hy : AV.mem y b) :
    AV.mem (op.f x y) (rav op a b) := by
  cases op <;> cases a <;> cases b <;> simp only [rav, ROp.f] <;> try trivial
  · simp only [AV.mem] at hx hy ⊢; omega
  · simp only [AV.mem] at hx hy ⊢; omega
  · exact mulI_mem hx hy

theorem join_mem_l {x : Int} {a : AV} (b : AV) (h : AV.mem x a) : AV.mem x (AV.join a b) := by
  cases a <;> cases b <;> simp only [AV.join, AV.mem] at h ⊢ <;> first | trivial | omega

theorem join_mem_r {x : Int} (a : AV) {b : AV} (h : AV.mem x b) : AV.mem x (AV.join a b) := by
  cases a <;> cases b <;> simp only [AV.join, AV.mem] at h ⊢ <;> first | trivial | omega

theorem fitsU_range {w : Nat} {x : Int} {X : AV} (hf : fitsU w X = true) (hx : AV.mem x X) :
    0 ≤ x ∧ x < pw w := by
  cases X with | none => cases hf | some I => simp only [fitsU, AV.mem] at hf hx; ir_omega

theorem fitsS_range {w : Nat} {x : Int} {X : AV} (hf : fitsS w X = true) (hx : AV.mem x X) :
    -pw (w - 1) ≤ x ∧ x < pw (w - 1) := by
  cases X with | none => cases hf | some I => simp only [fitsS, AV.mem] at hf hx; ir_omega

theorem fitsU_eq {w : Nat} {x : Int} {X : AV} (hf : fitsU w X = true) (hx : AV.mem x X) :
    canonU w x = x := let ⟨h0, h1⟩ := fitsU_range hf hx; canonU_eq h0 h1

theorem fitsS_eq {w : Nat} {x : Int} {X : AV} (hf : fitsS w X = true) (hx : AV.mem x X) :
    canonS w x = x := by
  have hw : 0 < w := by cases X with | none => cases hf | some _ => simp only [fitsS] at hf; ir_omega
  let ⟨h0, h1⟩ := fitsS_range hf hx; exact canonS_eq hw h0 h1

theorem urange_mem (w : Nat) (x : Int) : AV.mem (canonU w x) (urange w) := by
  have := canonU_range w x; simp only [urange, AV.mem]; omega

theorem srange_mem (w : Nat) (x : Int) : AV.mem (canonS w x) (srange w) := by
  unfold srange; split
  · next h => have := canonS_range w h x; simp only [AV.mem]; omega
  · trivial

/-! ### Operations that read numbers -/

theorem pw_nat (w : Nat) : pw w = ((2 ^ w : Nat) : Int) := by unfold pw; simp

theorem nat_lt_pw {w : Nat} {x : Int} (h0 : 0 ≤ x) (h1 : x < pw w) : x.toNat < 2 ^ w :=
  (Int.toNat_lt h0).mpr (by rw [← pw_nat]; exact h1)

private theorem canonU_ofNat_lt (w n : Nat) (h : n < 2 ^ w) : canonU w (Int.ofNat n) = Int.ofNat n :=
  canonU_eq (Int.natCast_nonneg n) (by rw [pw_nat]; exact Int.ofNat_lt.mpr h)

theorem avToKB_sound (w : Nat) {x : Int} {a : AV} (hx : AV.mem x a) :
    (avToKB w a).Sound (BitVec.ofNat w (canonU w x).toNat) := by
  cases a with
  | none => exact AIRLean.KnownBits.sound_top _
  | some I =>
    simp only [avToKB]; split
    · next hc =>
      obtain ⟨hI0, hIle, hIhi⟩ := hc; obtain ⟨hx1, hx2⟩ := hx
      have hcu : canonU w x = x := canonU_eq (by omega) (by omega)
      have hbv : (BitVec.ofNat w (canonU w x).toNat).toNat = x.toNat := by
        rw [BitVec.toNat_ofNat, hcu, Nat.mod_eq_of_lt (nat_lt_pw (by omega) (by omega))]
      exact AIRLean.KnownBits.sound_ofRange (nat_lt_pw (by omega) hIhi) (by rw [hbv]; omega) (by rw [hbv]; omega)
    · exact AIRLean.KnownBits.sound_top _

theorem kbToAV_mem {w : Nat} {kb : AIRLean.KnownBits w} {bv : BitVec w}
    (h : kb.Sound bv) : AV.mem (Int.ofNat bv.toNat) (kbToAV kb) :=
  ⟨Int.ofNat_le.mpr (AIRLean.KnownBits.sound_uMin h), Int.ofNat_le.mpr (AIRLean.KnownBits.sound_uMax h)⟩

private theorem canonU_bitvec_eq (w : Nat) (x : Int) :
    (BitVec.ofNat w (canonU w x).toNat).toNat = (canonU w x).toNat := by
  have hr := canonU_range w x; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (nat_lt_pw hr.1 hr.2)]

private theorem kb_canonU_mem {w : Nat} {kb : AIRLean.KnownBits w} {bv : BitVec w} {n : Nat}
    (hs : kb.Sound bv) (hn : bv.toNat = n) : AV.mem (canonU w (Int.ofNat n)) (kbToAV kb) := by
  rw [canonU_ofNat_lt w n (hn ▸ BitVec.isLt bv), ← hn]; exact kbToAV_mem hs

private theorem kb_bin_mem (w : Nat) {x y : Int} {a b : AV}
    (bvOp : BitVec w → BitVec w → BitVec w) (natOp : Nat → Nat → Nat)
    (kbOp : AIRLean.KnownBits w → AIRLean.KnownBits w → AIRLean.KnownBits w)
    (hToNat : ∀ u v : BitVec w, (bvOp u v).toNat = natOp u.toNat v.toNat)
    (hSound : ∀ {ka kb : AIRLean.KnownBits w} {u v : BitVec w},
      ka.Sound u → kb.Sound v → (kbOp ka kb).Sound (bvOp u v))
    (hx : AV.mem x a) (hy : AV.mem y b) :
    AV.mem (canonU w (Int.ofNat (natOp (canonU w x).toNat (canonU w y).toNat)))
      (kbToAV (kbOp (avToKB w a) (avToKB w b))) :=
  kb_canonU_mem (hSound (avToKB_sound w hx) (avToKB_sound w hy))
    (by rw [hToNat, canonU_bitvec_eq, canonU_bitvec_eq])

theorem kb_and_mem (w : Nat) {x y h : Int} {a b : AV} (hx : AV.mem x a) (hy : AV.mem y b) :
    AV.mem (AOp.and.f w x y h) (kbToAV (AIRLean.KnownBits.and (avToKB w a) (avToKB w b))) :=
  kb_bin_mem w (· &&& ·) (· &&& ·) AIRLean.KnownBits.and BitVec.toNat_and AIRLean.KnownBits.sound_and hx hy

theorem kb_or_mem (w : Nat) {x y h : Int} {a b : AV} (hx : AV.mem x a) (hy : AV.mem y b) :
    AV.mem (AOp.or.f w x y h) (kbToAV (AIRLean.KnownBits.or (avToKB w a) (avToKB w b))) :=
  kb_bin_mem w (· ||| ·) (· ||| ·) AIRLean.KnownBits.or BitVec.toNat_or AIRLean.KnownBits.sound_or hx hy

theorem kb_xor_mem (w : Nat) {x y h : Int} {a b : AV} (hx : AV.mem x a) (hy : AV.mem y b) :
    AV.mem (AOp.xor.f w x y h) (kbToAV (AIRLean.KnownBits.xor (avToKB w a) (avToKB w b))) :=
  kb_bin_mem w (· ^^^ ·) (· ^^^ ·) AIRLean.KnownBits.xor BitVec.toNat_xor AIRLean.KnownBits.sound_xor hx hy

theorem aop_base (op : AOp) (w : Nat) (x y h : Int) : AV.mem (op.f w x y h) (abase op w) := by
  cases op <;> simp only [AOp.f, AOp.signedRes, abase] <;>
    first | exact urange_mem _ _ | exact srange_mem _ _

theorem urem_c {w : Nat} {x y h : Int} {J : Itv} (hy : AV.mem y (some J))
    (hc : J.lo = J.hi ∧ 0 < J.lo ∧ J.lo < pw w) :
    AV.mem (AOp.urem.f w x y h) (some ⟨0, J.lo - 1⟩) := by
  simp only [AV.mem] at hy ⊢
  have hb : canonU w y = J.lo := by rw [show y = J.lo by omega]; exact canonU_eq (by omega) hc.2.2
  simp only [AOp.f, hb, show ¬ J.lo = 0 by omega, ite_false]
  have h1 := Int.emod_nonneg (canonU w x) (show J.lo ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos (canonU w x) hc.2.1
  rw [canonU_eq h1 (by omega)]; omega

theorem udiv_c {w : Nat} {x y h : Int} {I J : Itv} (hx : AV.mem x (some I))
    (hy : AV.mem y (some J)) (hc : J.lo = J.hi ∧ 0 < J.lo ∧ J.lo < pw w ∧ fitsU w (some I) = true) :
    AV.mem (AOp.udiv.f w x y h) (some ⟨I.lo / J.lo, I.hi / J.lo⟩) := by
  have ha := fitsU_eq hc.2.2.2 hx; have rx := fitsU_range hc.2.2.2 hx
  simp only [AV.mem] at hx hy ⊢
  have hb : canonU w y = J.lo := by rw [show y = J.lo by omega]; exact canonU_eq (by omega) hc.2.2.1
  simp only [AOp.f, hb, ha, show ¬ J.lo = 0 by omega, ite_false]
  have hq1 : x / J.lo ≤ x := Int.ediv_le_self _ rx.1
  rw [canonU_eq (Int.ediv_nonneg rx.1 (by omega)) (by omega)]
  exact ⟨Int.ediv_le_ediv hc.2.1 hx.1, Int.ediv_le_ediv hc.2.1 hx.2⟩

theorem uminmax_c {w : Nat} {x y h : Int} {I J : Itv} (hx : AV.mem x (some I))
    (hy : AV.mem y (some J)) (hc : fitsU w (some I) = true ∧ fitsU w (some J) = true) :
    AV.mem (AOp.umin.f w x y h) (some ⟨min I.lo J.lo, min I.hi J.hi⟩) ∧
    AV.mem (AOp.umax.f w x y h) (some ⟨max I.lo J.lo, max I.hi J.hi⟩) := by
  have ha := fitsU_eq hc.1 hx; have hb := fitsU_eq hc.2 hy
  have rx := fitsU_range hc.1 hx; have ry := fitsU_range hc.2 hy
  simp only [AOp.f, ha, hb, AV.mem] at hx hy ⊢
  rw [canonU_eq (by omega) (by omega), canonU_eq (by omega) (by omega)]; omega

theorem sminmax_c {w : Nat} {x y h : Int} {I J : Itv} (hx : AV.mem x (some I))
    (hy : AV.mem y (some J)) (hc : fitsS w (some I) = true ∧ fitsS w (some J) = true) :
    AV.mem (AOp.smin.f w x y h) (some ⟨min I.lo J.lo, min I.hi J.hi⟩) ∧
    AV.mem (AOp.smax.f w x y h) (some ⟨max I.lo J.lo, max I.hi J.hi⟩) := by
  have ha := fitsS_eq hc.1 hx; have hb := fitsS_eq hc.2 hy
  have rx := fitsS_range hc.1 hx; have ry := fitsS_range hc.2 hy
  have hw : 0 < w := by simp only [fitsS] at hc; ir_omega
  simp only [AOp.f, ha, hb, AV.mem] at hx hy ⊢
  rw [canonS_eq hw (by omega) (by omega), canonS_eq hw (by omega) (by omega)]; omega

theorem pw_mono {a b : Nat} (h : a ≤ b) : pw a ≤ pw b := by
  rw [pw_nat, pw_nat]; exact Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) h)

theorem nat_lt_pw_self (w : Nat) : (w : Int) < pw w := by
  rw [pw_nat]; exact Int.ofNat_lt.mpr Nat.lt_two_pow_self

private theorem shl_exact_bound {w : Nat} {x y : Int} {I J : Itv} (hx : AV.mem x (some I))
    (hy : AV.mem y (some J)) (hc : shlFits w I J = true) :
    canonU w x = x ∧ canonU w y = y ∧ 0 ≤ y ∧ y < (w : Int) ∧
      I.lo * pw J.lo.toNat ≤ x * pw y.toNat ∧ x * pw y.toNat ≤ I.hi * pw J.hi.toNat ∧
      canonU w (x * (2 : Int) ^ y.toNat) = x * (2 : Int) ^ y.toNat := by
  simp only [shlFits] at hc; ir_norm at hc
  obtain ⟨⟨⟨⟨hI0, hJ0⟩, hJw⟩, hIw⟩, hmul⟩ := hc
  obtain ⟨hx1, hx2⟩ := hx; obtain ⟨hy1, hy2⟩ := hy
  have hw_pw := nat_lt_pw_self w
  have hp0 : (0 : Int) ≤ pw y.toNat := Int.le_of_lt (pw_pos _)
  have hlo : I.lo * pw J.lo.toNat ≤ x * pw y.toNat :=
    Int.mul_le_mul hx1 (pw_mono (by omega)) (Int.le_of_lt (pw_pos _)) (by omega)
  have hhi : x * pw y.toNat ≤ I.hi * pw J.hi.toNat :=
    Int.mul_le_mul hx2 (pw_mono (by omega)) hp0 (by omega)
  exact ⟨canonU_eq (by omega) (by omega), canonU_eq (by omega) (by omega), by omega, by omega,
    hlo, hhi, by change canonU w (x * pw y.toNat) = x * pw y.toNat; exact canonU_eq (Int.mul_nonneg (by omega) hp0) (by omega)⟩

theorem kb_lshr_mem {w : Nat} {x y h : Int} {a : AV} {J : Itv}
    (hx : AV.mem x a) (hy : AV.mem y (some J))
    (hc : J.lo = J.hi ∧ 0 ≤ J.lo ∧ J.lo < (w : Int)) :
    AV.mem (AOp.lshr.f w x y h) (kbToAV (AIRLean.KnownBits.lshr (avToKB w a) J.lo.toNat)) := by
  have hy' : y = J.lo := by obtain ⟨_, _⟩ := hy; omega
  have hw_pw := nat_lt_pw_self w
  have hb : canonU w y = J.lo := by rw [hy']; exact canonU_eq hc.2.1 (by omega)
  have hdiv : canonU w x / (2 : Int) ^ J.lo.toNat = Int.ofNat ((canonU w x).toNat / 2 ^ J.lo.toNat) := by
    have hpow : ((2 : Int) ^ J.lo.toNat) = Int.ofNat (2 ^ J.lo.toNat) := rfl
    rw [hpow, ← Int.toNat_of_nonneg (canonU_range w x).1]; rfl
  simp only [AOp.f, hb, hc.2.2, ite_true, hdiv]
  exact kb_canonU_mem (AIRLean.KnownBits.sound_lshr J.lo.toNat (avToKB_sound w hx))
    (by rw [BitVec.toNat_ushiftRight, canonU_bitvec_eq, Nat.shiftRight_eq_div_pow])

theorem aav_mem (op : AOp) (w : Nat) {x y : Int} {a b : AV} (h : Int) (hx : AV.mem x a)
    (hy : AV.mem y b) : AV.mem (op.f w x y h) (aav op w a b) := by
  have base := aop_base op w x y h
  cases op with
  | and => exact kb_and_mem w hx hy
  | or => exact kb_or_mem w hx hy
  | xor => exact kb_xor_mem w hx hy
  | sdiv | srem | ashr => exact base
  | urem => cases b with | none => exact base | some J => simp only [aav]; split; exact urem_c hy ‹_›; exact base
  | udiv => cases a <;> cases b <;> try exact base
            simp only [aav]; split; exact udiv_c hx hy ‹_›; exact base
  | lshr => cases b with | none => exact base | some J => simp only [aav]; split; exact kb_lshr_mem hx hy ‹_›; exact base
  | shl => cases a <;> cases b <;> try exact base
           simp only [aav]; split
           · next hsf => obtain ⟨ha, hb, _, hltw, hlo, hhi, hcu⟩ := shl_exact_bound hx hy hsf
                         simp only [AOp.f, ha, hb, hltw, ite_true, AV.mem, hcu]; exact ⟨hlo, hhi⟩
           · exact base
  | umin => cases a <;> cases b <;> try exact base
            simp only [aav, minmaxAV, Bool.false_eq_true, ↓reduceIte]; split
            · next hc => exact (uminmax_c hx hy ((Bool.and_eq_true _ _).mp hc)).1
            · exact base
  | umax => cases a <;> cases b <;> try exact base
            simp only [aav, minmaxAV, Bool.false_eq_true, ↓reduceIte]; split
            · next hc => exact (uminmax_c hx hy ((Bool.and_eq_true _ _).mp hc)).2
            · exact base
  | smin => cases a <;> cases b <;> try exact base
            simp only [aav, minmaxAV, ↓reduceIte]; split
            · next hc => exact (sminmax_c hx hy ((Bool.and_eq_true _ _).mp hc)).1
            · exact base
  | smax => cases a <;> cases b <;> try exact base
            simp only [aav, minmaxAV, ↓reduceIte]; split
            · next hc => exact (sminmax_c hx hy ((Bool.and_eq_true _ _).mp hc)).2
            · exact base

/-! ### Conditions -/

theorem Pred.neg_holds (p : Pred) (x y : Int) : p.neg.holds x y = !p.holds x y := by
  cases p <;> simp only [Pred.neg, Pred.holds] <;>
    by_cases h1 : x < y <;> by_cases h2 : y < x <;> by_cases h3 : x = y <;>
    simp [h1, h2, h3, bne] <;> omega

theorem Pred.neg_read (p : Pred) : p.neg.read = p.read := by cases p <;> rfl

theorem box_mem (p : Pred) {x y : Int} {I J : Itv} (hp : p.holds x y = true)
    (hx : AV.mem x (some I)) (hy : AV.mem y (some J)) :
    AV.mem x (some (box p I J).1) ∧ AV.mem y (some (box p I J).2) := by
  obtain ⟨hx1, hx2⟩ := hx; obtain ⟨hy1, hy2⟩ := hy
  cases p with
  | ne =>
    simp only [box, Pred.holds, AV.mem, bne_iff_ne] at hp ⊢
    by_cases hJ : J.lo = J.hi
    · simp only [hJ, ↓reduceIte]; split <;> split <;> omega
    · simp only [hJ, ↓reduceIte]; exact ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  | eq | ult | slt | ule | sle | ugt | sgt | uge | sge =>
    simp only [box, Pred.holds, AV.mem] at hp ⊢; ir_omega

theorem upd_sat {s : Regs} {A : AS} {a : Opnd} {I : Itv} (hs : Sat s A)
    (hx : AV.mem (a.ir s) (some I)) : ∃ A', upd A a I = some A' ∧ Sat s A' := by
  obtain ⟨h1, h2⟩ := hx; unfold upd
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  cases a with
  | r i => exact ⟨_, rfl, sat_put_same hs ⟨h1, h2⟩⟩
  | k v => exact ⟨A, by simp only [Opnd.ir] at h1 h2; simp [h1, h2], hs⟩

theorem fitsP_eq {p : Pred} {w : Nat} {x : Int} {X : AV} (hf : fitsP p w X = true)
    (hx : AV.mem x X) : p.read w x = x := by
  unfold fitsP at hf; unfold Pred.read
  cases hs : p.signed
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hf ⊢; exact fitsU_eq hf hx
  · simp only [hs, ↓reduceIte] at hf ⊢; exact fitsS_eq hf hx

theorem refineCmp_sat {s : Regs} {A : AS} {p : Pred} {w : Nat} {a b : Opnd} (hs : Sat s A)
    (he : p.holds (p.read w (a.ir s)) (p.read w (b.ir s)) = true) :
    ∃ A', refineCmp A p w a b = some A' ∧ Sat s A' := by
  unfold refineCmp; have hx := opnd_mem hs a; have hy := opnd_mem hs b
  split
  · next I J hI hJ =>
    rw [hI] at hx; rw [hJ] at hy; split
    · next hf =>
      ir_norm at hf; rw [fitsP_eq hf.1 hx, fitsP_eq hf.2 hy] at he
      have hb := box_mem p he hx hy
      obtain ⟨A1, e1, s1⟩ := upd_sat hs hb.1; obtain ⟨A2, e2, s2⟩ := upd_sat s1 hb.2
      exact ⟨A2, by simp [e1, e2], s2⟩
    · exact ⟨A, rfl, hs⟩
  · exact ⟨A, rfl, hs⟩

theorem refine_sat {s : Regs} (c : Cond) : ∀ {A : AS} {pos : Bool}, Sat s A →
    c.eval s = pos → ∃ A', refine A c pos = some A' ∧ Sat s A' := by
  induction c with
  | cmp p w a b =>
    intro A pos hs he; apply refineCmp_sat hs
    cases pos <;> simp only [Cond.eval] at he
    · simp [Pred.neg_holds, Pred.neg_read, he]
    · exact he
  | and c d ihc ihd =>
    intro A pos hs he; cases pos
    · exact ⟨A, rfl, hs⟩
    · simp only [Cond.eval] at he; ir_norm at he
      obtain ⟨A1, e1, s1⟩ := ihc hs he.1; obtain ⟨A2, e2, s2⟩ := ihd s1 he.2
      exact ⟨A2, by simp [refine, e1, e2], s2⟩
  | or c d ihc ihd =>
    intro A pos hs he; cases pos
    · simp only [Cond.eval] at he; ir_norm at he
      obtain ⟨A1, e1, s1⟩ := ihc hs he.1; obtain ⟨A2, e2, s2⟩ := ihd s1 he.2
      exact ⟨A2, by simp [refine, e1, e2], s2⟩
    · exact ⟨A, rfl, hs⟩
  | not c ih => intro A pos hs he; simp only [Cond.eval] at he; exact ih hs (by cases pos <;> simp_all)
  | lit b => intro A pos hs he; simp only [Cond.eval] at he; exact ⟨A, by simp [refine, he], hs⟩
  | rng a lo hi =>
    intro A pos hs he; cases pos
    · exact ⟨A, rfl, hs⟩
    · simp only [Cond.eval] at he; ir_norm at he; have hx := opnd_mem hs a; simp only [refine]
      split
      · next I hI => rw [hI] at hx; simp only [AV.mem] at hx; exact upd_sat hs (by simp only [AV.mem]; omega)
      · exact upd_sat hs (by simp only [AV.mem]; omega)

/-! ### Instructions, blocks, edges -/

theorem xfer_sat {s s' : Regs} {A : AS} {h : Int} (i : Ins) (hs : Sat s A)
    (he : execIns s h i = some s') : Sat s' (xfer A i) := by
  cases i <;> simp only [execIns] at he
  case havoc =>
    split at he
    · cases he; exact sat_put hs ‹_›
    · cases he
  case assume =>
    split at he
    · cases he; obtain ⟨A', e, s1⟩ := refine_sat _ hs ‹_›; simp only [xfer, e, Option.getD_some]; exact s1
    · cases he
  all_goals (simp only [Option.some.injEq] at he; subst he)
  · exact sat_put hs (rav_mem _ (opnd_mem hs _) (opnd_mem hs _))
  · apply sat_put hs; split
    · rw [fitsS_eq ‹_› (opnd_mem hs _)]; exact opnd_mem hs _
    · exact srange_mem _ _
  · apply sat_put hs; split
    · rw [fitsU_eq ‹_› (opnd_mem hs _)]; exact opnd_mem hs _
    · exact urange_mem _ _
  · exact sat_put hs (aav_mem _ _ h (opnd_mem hs _) (opnd_mem hs _))
  · exact sat_put hs (opnd_mem hs _)
  · apply sat_put hs; simp only [AV.mem, bit]; split <;> omega
  · apply sat_put hs; split
    · exact join_mem_l _ (opnd_mem hs _)
    · exact join_mem_r _ (opnd_mem hs _)
  · exact hs

theorem absAt_zero (A : AS) (ins : Array Ins) : absAt A ins 0 = A := by simp [absAt]

theorem absAt_succ (A : AS) (ins : Array Ins) (pc : Nat) (i : Ins) (h : ins[pc]? = some i) :
    absAt A ins (pc + 1) = xfer (absAt A ins pc) i := by
  unfold absAt; have : ins.toList[pc]? = some i := by simpa using h
  rw [List.take_add_one, List.foldl_append, this]; rfl

theorem moves_sat {s : Regs} {A : AS} (hs : Sat s A) (ms : List (Nat × Opnd)) :
    ∀ {acc : Regs} {Acc : AS}, Sat acc Acc →
      Sat (ms.foldl (fun acc m => acc.put m.1 (m.2.ir s, m.2.ex s)) acc)
        (ms.foldl (fun acc m => acc.put m.1 (m.2.av A)) Acc) := by
  induction ms with
  | nil => exact fun h => h
  | cons m ms ih => exact fun h => ih (sat_put h (opnd_mem hs m.2))

theorem leq_sat {s : Regs} {X Y : AS} (hs : Sat s Y) (hl : leqAS X Y = true) : Sat s X := by
  simp only [leqAS] at hl; ir_norm [List.mem_range] at hl
  refine ⟨by rw [hl.1, hs.1], fun i => ?_⟩
  rcases hl.2 with ⟨j, _, hj⟩ | hall
  · exfalso; have hm := hs.2 j; revert hj hm; cases Y.get j <;> simp [AV.empty, AV.mem] <;> omega
  by_cases hi : i < X.size
  · have hle := hall i hi; have hm := hs.2 i; revert hle hm
    cases Y.get i <;> cases X.get i <;> simp [AV.le, AV.mem] <;> omega
  · rw [AS.get_ge X i (by omega)]; trivial

theorem init_sat {p : Prog} {inv : Array AS} (hc : checkProg p inv = true) :
    Sat p.init.regs (invAt p inv p.init) := by
  simp only [checkProg] at hc; ir_norm [List.mem_range] at hc
  obtain ⟨⟨hsz, h0⟩, _⟩ := hc; simp only [invAt, Prog.init, absAt_zero]
  refine ⟨by rw [Array.size_replicate]; exact hsz, fun i => ?_⟩
  have hg : (Regs.get (Array.replicate p.nregs ((0 : Int), (0 : Int))) i).1 = 0 := by
    unfold Regs.get; by_cases hi : i < p.nregs <;> simp [hi]
  rw [hg]
  by_cases hi : i < p.nregs
  · have := h0 i hi; revert this; cases (inv.getD 0 #[]).get i <;> simp [AV.memB, AV.mem]
  · rw [AS.get_ge _ i (by omega)]; trivial

private theorem step_cases {p : Prog} {s t : St} {h : Int} {k : Nat} (hst : p.step s h k = some t) :
    ∃ b : Blk, s.blk < p.blocks.size ∧ p.insOf s.blk = b.ins ∧
      ((∃ i r, b.ins[s.pc]? = some i ∧ execIns s.regs h i = some r ∧
          t = { s with pc := s.pc + 1, regs := r }) ∨
       (∃ c e, (c, e) ∈ p.termOf s.blk ∧ s.pc = b.ins.size ∧ c.eval s.regs = true ∧
          t = ⟨e.tgt, 0, applyMoves s.regs e.moves⟩)) := by
  unfold Prog.step at hst; split at hst
  · cases hst
  · next b hb =>
    refine ⟨b, (Array.getElem?_eq_some_iff.mp hb).1, by simp [Prog.insOf, hb], ?_⟩
    split at hst
    · next i hi =>
      cases he : execIns s.regs h i with
      | none => simp [he] at hst
      | some r => simp only [he, Option.map_some, Option.some.injEq] at hst; exact .inl ⟨i, r, hi, he, hst.symm⟩
    · split at hst
      · next c e hk =>
        split at hst
        · next hcond =>
          cases hst
          exact .inr ⟨c, e, by simp only [Prog.termOf, hb, Option.map_some, Option.getD_some]; exact List.mem_of_getElem? hk,
            hcond.1, hcond.2, rfl⟩
        · cases hst
      · cases hst

private theorem reach_ind_sound {p : Prog} (P : St → Prop) (h0 : P p.init)
    (hIns : ∀ (s : St) (b : Blk) (i : Ins) (r : Regs) (h : Int),
      Reach p s → P s → s.blk < p.blocks.size → p.insOf s.blk = b.ins →
      b.ins[s.pc]? = some i → execIns s.regs h i = some r → P { s with pc := s.pc + 1, regs := r })
    (hTerm : ∀ (s : St) (b : Blk) (c : Cond) (e : Edge),
      Reach p s → P s → s.blk < p.blocks.size → p.insOf s.blk = b.ins →
      (c, e) ∈ p.termOf s.blk → s.pc = b.ins.size → c.eval s.regs = true →
      P ⟨e.tgt, 0, applyMoves s.regs e.moves⟩) :
    ∀ {s : St}, Reach p s → P s := by
  intro s hr; induction hr with
  | init => exact h0
  | @step s t h k hr0 hst ih =>
    obtain ⟨b, hbl, hins, ⟨i, r, hi, he, rfl⟩ | ⟨c, e, hmem, hpc, hcond, rfl⟩⟩ := step_cases hst
    · exact hIns s b i r h hr0 ih hbl hins hi he
    · exact hTerm s b c e hr0 ih hbl hins hmem hpc hcond

/-- Every reachable state satisfies the checked invariant at its program point. -/
theorem inv_sound {p : Prog} {inv : Array AS} (hc : checkProg p inv = true) {s : St}
    (hr : Reach p s) : Sat s.regs (invAt p inv s) :=
  reach_ind_sound (fun s => Sat s.regs (invAt p inv s)) (init_sat hc)
    (fun s b i r _ _ ih _ hins hi he => by
      simp only [invAt, hins] at ih ⊢; rw [absAt_succ _ _ _ i hi]; exact xfer_sat i ih he)
    (fun s b c e _ ih hbl hins hmem hpc hcond => by
      simp only [invAt, hins, hpc] at ih ⊢; simp only [checkProg] at hc; ir_norm [List.mem_range] at hc
      have hok := hc.2 s.blk hbl (c, e) hmem; rw [hins] at hok
      obtain ⟨A', e1, s1⟩ := refine_sat c ih hcond
      simp only [edgeOK, e1] at hok; rw [absAt_zero]; exact leq_sat (moves_sat s1 e.moves s1) hok)
    hr

/-! ### Exact anchored operations -/

theorem pw_pred_le {w : Nat} (hw : 0 < w) : pw (w - 1) ≤ pw w := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  have := pw_succ v; have := pw_pos v; simp only [Nat.add_sub_cancel]; omega

theorem fx_eq {op : AOp} {w : Nat} {x y h : Int} {X Y : AV} (hf : anchFits op w X Y = true)
    (hx : AV.mem x X) (hy : AV.mem y Y) : op.f w x y h = op.fx w x y h := by
  cases op with
  | shl =>
    cases X <;> cases Y <;> try (simp [anchFits] at hf)
    obtain ⟨ha, hb, hy0, hltw, _, _, hcu⟩ := shl_exact_bound hx hy hf
    simp only [AOp.f, AOp.fx, ha, hb, hltw, hy0, and_self, ite_true, hcu]
  | udiv | urem | lshr | and | or | xor | umin | umax =>
    simp only [anchFits] at hf; ir_norm at hf
    have rx := fitsU_range hf.1 hx; have ry := fitsU_range hf.2 hy
    simp only [AOp.f, AOp.fx, fitsU_eq hf.1 hx, fitsU_eq hf.2 hy, Int.not_lt.mpr rx.1, Int.not_lt.mpr ry.1, ite_false]
    first
    | (split
       · rfl
       · next hy0 => first
         | exact canonU_eq (Int.ediv_nonneg rx.1 ry.1) (Int.lt_of_le_of_lt (Int.ediv_le_self y rx.1) rx.2)
         | exact canonU_eq (Int.emod_nonneg x hy0) (Int.lt_of_lt_of_le (Int.emod_lt_of_pos x (by omega)) (Int.le_of_lt ry.2)))
    | (by_cases hlt : y < (w : Int)
       · simp only [hlt, ry.1, true_and, ite_true]
         exact canonU_eq (Int.ediv_nonneg rx.1 (Int.pow_nonneg (by decide))) (Int.lt_of_le_of_lt (Int.ediv_le_self _ rx.1) rx.2)
       · simp only [hlt, and_false, ite_false])
    | (simp only [rx.1, ry.1, and_self, ite_true]; apply canonU_eq (Int.natCast_nonneg _)
       first
       | exact Int.lt_of_le_of_lt (Int.ofNat_le.mpr Nat.and_le_left) (by rw [Int.toNat_of_nonneg rx.1]; exact rx.2)
       | (rw [pw_nat]; exact Int.ofNat_lt.mpr (Nat.or_lt_two_pow (nat_lt_pw rx.1 rx.2) (nat_lt_pw ry.1 ry.2)))
       | (rw [pw_nat]; exact Int.ofNat_lt.mpr (Nat.xor_lt_two_pow (nat_lt_pw rx.1 rx.2) (nat_lt_pw ry.1 ry.2))))
    | exact canonU_eq (w := w) (by omega) (by omega)
  | smin | smax =>
    simp only [anchFits] at hf; ir_norm at hf
    have rx := fitsS_range hf.1 hx; have ry := fitsS_range hf.2 hy
    have hw : 0 < w := by cases X <;> simp_all [fitsS]
    simp only [AOp.f, AOp.fx, fitsS_eq hf.1 hx, fitsS_eq hf.2 hy]
    exact canonS_eq hw (by omega) (by omega)
  | sdiv | srem | ashr =>
    simp only [anchFits] at hf; ir_norm at hf; obtain ⟨⟨hw, fx'⟩, fy'⟩ := hf
    have rx := fitsU_range fx' hx; have ry := fitsU_range fy' hy
    have hle := pw_pred_le hw; have hp := pw_pos (w - 1)
    have sx : canonS w x = x := canonS_eq hw (by omega) rx.2
    have sy : canonS w y = y := canonS_eq hw (by omega) ry.2
    have uy : canonU w y = y := canonU_eq ry.1 (by omega)
    simp only [AOp.f, AOp.fx, sx, sy, uy]
    first
    | (split
       · rfl
       · next hy0 => first
         | (rw [Int.tdiv_eq_ediv_of_nonneg rx.1]
            exact canonS_eq hw (by have := Int.ediv_nonneg rx.1 ry.1; omega) (Int.lt_of_le_of_lt (Int.ediv_le_self y rx.1) rx.2))
         | (rw [Int.tmod_eq_emod_of_nonneg rx.1]
            have := Int.emod_nonneg x (fun h => hy0 (.inl h))
            have := Int.emod_lt_of_pos x (show 0 < y by omega); exact canonS_eq hw (by omega) (by omega)))
    | (by_cases hlt : y < (w : Int)
       · simp only [hlt, ry.1, true_and, ite_true]
         have := Int.ediv_nonneg (b := (2 : Int) ^ y.toNat) rx.1 (Int.pow_nonneg (by decide))
         exact canonS_eq hw (by omega) (Int.lt_of_le_of_lt (Int.ediv_le_self _ rx.1) rx.2)
       · simp only [hlt, and_false, ite_false])

/-! ### Exact registers -/

theorem cleanScan_at (C : Array Bool) : ∀ (l : List Ins) (A : AS) (pc : Nat) (i : Ins),
    cleanScan C A l = true → l[pc]? = some i → cleanIns ((l.take pc).foldl xfer A) C i = true
  | [], _, _, _, _, h => by simp at h
  | j :: l, A, 0, i, hs, h => by simp only [cleanScan, Bool.and_eq_true] at hs; simp at h; subst h; simpa using hs.1
  | j :: l, A, pc + 1, i, hs, h => by
    simp only [cleanScan, Bool.and_eq_true] at hs
    simpa using cleanScan_at C l (xfer A j) pc i hs.2 (by simpa using h)

def Exact (C : Array Bool) (s : Regs) : Prop :=
  ∀ r, C.getD r false = true → (s.get r).1 = (s.get r).2

theorem inC_exact {C : Array Bool} {s : Regs} (hx : Exact C s) {a : Opnd} (h : inC C a = true) :
    a.ir s = a.ex s := by cases a with | r i => exact hx i h | k _ => rfl

theorem exact_put {C : Array Bool} {s : Regs} (hx : Exact C s) (d : Nat) (v : Int × Int)
    (hv : C.getD d false = true → v.1 = v.2) : Exact C (s.put d v) := by
  intro r hr; rw [Regs.get_put]
  split
  · next h => exact hv (h.1 ▸ hr)
  · exact hx r hr

theorem exact_moves {C : Array Bool} {s : Regs} (hx : Exact C s) (ms : List (Nat × Opnd))
    (hm : ms.all (fun m => !C.getD m.1 false || inC C m.2) = true) :
    ∀ {acc : Regs}, Exact C acc →
      Exact C (ms.foldl (fun acc m => acc.put m.1 (m.2.ir s, m.2.ex s)) acc) := by
  intro acc hacc
  exact AIRLean.IR.ProofUtil.foldl_inv hacc fun cur m hmem hcur =>
    exact_put hcur m.1 _ fun hd => by
      have hm' := List.all_eq_true.mp hm m hmem
      simp only [hd, Bool.not_true, Bool.false_or] at hm'
      exact inC_exact hx hm'

theorem exact_step {C : Array Bool} {s s' : Regs} {A : AS} {h : Int} (i : Ins) (hs : Sat s A)
    (hx : Exact C s) (hk : cleanIns A C i = true) (he : execIns s h i = some s') : Exact C s' := by
  cases i <;> simp only [execIns, cleanIns] at he hk <;> (try split at he) <;>
    (try simp at he) <;> (try simp only [Option.some.injEq] at he) <;> subst he
  all_goals first
    | exact hx
    | exact exact_put hx _ _ fun _ => rfl
    | (apply exact_put hx; intro hd
       simp only [hd, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hk
       first
       | simp [inC_exact hx hk.1, inC_exact hx hk.2]
       | (simp only; rw [fx_eq hk.2 (opnd_mem hs _) (opnd_mem hs _), inC_exact hx hk.1.1, inC_exact hx hk.1.2])
       | (split; exact inC_exact hx hk.1; exact inC_exact hx hk.2)
       | (simp only; rw [fitsS_eq hk.2 (opnd_mem hs _), inC_exact hx hk.1])
       | (simp only; rw [fitsU_eq hk.2 (opnd_mem hs _), inC_exact hx hk.1])
       | exact inC_exact hx hk)

/-- The registers of a checked clean set hold their exact values in every reachable state. -/
theorem clean_sound {p : Prog} {inv : Array AS} {C : Array Bool} (hc : checkProg p inv = true)
    (hk : cleanOK p inv C = true) {s : St} (hr : Reach p s) : Exact C s.regs :=
  reach_ind_sound (fun s => Exact C s.regs)
    (fun r _ => by simp only [Prog.init, Regs.get]; by_cases hi : r < p.nregs <;> simp [hi])
    (fun s b i r _ hr0 ih hbl hins hi he => by
      have hsat := inv_sound hc hr0; simp only [invAt, hins] at hsat
      simp only [cleanOK] at hk; ir_norm [List.mem_range] at hk
      have hkb := hk s.blk hbl; rw [hins] at hkb
      exact exact_step i hsat ih (cleanScan_at C _ _ s.pc i hkb.1 (by simpa using hi)) he)
    (fun s b c e _ ih hbl hins hmem _ _ => by
      simp only [cleanOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hk
      have hkb := hk s.blk hbl; rw [hins] at hkb
      exact exact_moves ih e.moves (List.all_eq_true.mpr (hkb.2 (c, e) hmem)) ih)
    hr

/-- At an access the checker calls clean, the 64-bit offset the IR uses is the exact offset in
every execution: no narrow index on its computation wrapped. -/
theorem acc_exact {p : Prog} {inv : Array AS} {C : Array Bool} (hc : checkProg p inv = true)
    (hk : cleanOK p inv C = true) {s : St} (hr : Reach p s) {a : Opnd}
    (ha : accClean (invAt p inv s) C a = true) :
    canonS 64 (a.ir s.regs) = a.ex s.regs := by
  ir_norm [accClean] at ha
  rw [fitsS_eq ha.2 (opnd_mem (inv_sound hc hr) a)]
  exact inC_exact (clean_sound hc hk hr) ha.1

end AIRLean.Overflow
