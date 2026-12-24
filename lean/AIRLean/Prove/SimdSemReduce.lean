import AIRLean.Prove.SimdSemBase

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem AIRLean.Sem.Group


/-! ## Scalar helpers: `identInt`, `symRedInt`, `symFop` -/

private theorem mask_toNat {w : Nat} (hw : w ≤ 64) : (mask w).toNat = 2 ^ w - 1 := by
  have h := Sem.toNat_and_mask (UInt64.ofNat (2 ^ 64 - 1)) w hw
  have h1 : (UInt64.ofNat (2 ^ 64 - 1) &&& mask w) = mask w := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and]
    have hlt : (mask w).toNat < 2 ^ 64 := (mask w).toNat_lt
    have hm : (UInt64.ofNat (2 ^ 64 - 1)).toNat = 2 ^ 64 - 1 := by
      rw [UInt64.toNat_ofNat']
    rw [hm, Nat.and_comm]
    have hbv : BitVec.ofNat 64 (mask w).toNat &&& BitVec.allOnes 64 = BitVec.ofNat 64 (mask w).toNat :=
      BitVec.and_allOnes
    have hnat := congrArg BitVec.toNat hbv
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_allOnes,
      Nat.mod_eq_of_lt hlt] at hnat
    exact hnat
  rw [h1] at h
  have hm : (UInt64.ofNat (2 ^ 64 - 1)).toNat = 2 ^ 64 - 1 := by
    rw [UInt64.toNat_ofNat']
  rw [hm] at h
  rw [h]
  have hpow : 2 ^ w ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hw
  obtain ⟨k, hk⟩ := hpow
  have hk0 : 0 < k := by
    cases k with
    | zero => simp at hk
    | succ _ => exact Nat.zero_lt_succ _
  have hpw0 : 0 < 2 ^ w := Nat.two_pow_pos w
  rw [hk, show 2 ^ w * k - 1 = (2 ^ w - 1) + 2 ^ w * (k - 1) by
    cases k with | zero => omega | succ k' => simp only [Nat.mul_succ, Nat.add_sub_cancel]; omega]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private theorem identInt_lt (op : RedOp) (s : Bool) {w : Nat} (hw0 : 0 < w) (hw64 : w ≤ 64) :
    (identInt op s w).toNat < 2 ^ w := by
  have h2w : 1 < 2 ^ w := by
    have : 2 ^ 1 ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw0
    omega
  cases op with
  | sum | or | xor => simp [identInt]; omega
  | product => simp [identInt]; omega
  | and => simp [identInt, mask_toNat hw64]; omega
  | min =>
    cases s with
    | false =>
      simp only [identInt, Bool.false_eq_true, ↓reduceIte]
      rw [mask_toNat hw64]; omega
    | true =>
      simp only [identInt, ↓reduceIte]
      rw [UInt64.toNat_shiftRight, show (1 : UInt64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by decide : 1 < 64), mask_toNat hw64, Nat.shiftRight_eq_div_pow]
      omega
  | max =>
    cases s with
    | false => simp [identInt]; omega
    | true =>
      simp only [identInt, ↓reduceIte]
      rw [UInt64.toNat_shiftLeft, show (1 : UInt64).toNat = 1 from rfl,
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : w - 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : w - 1 < 64), Nat.shiftLeft_eq, Nat.one_mul]
      have hlt64 : 2 ^ (w - 1) < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
      rw [Nat.mod_eq_of_lt hlt64]
      exact Nat.pow_lt_pow_right (by omega) (by omega)

private theorem u64_of_imm_lt {w : Nat} (hw64 : w ≤ 64) (x : UInt64) (hlt : x.toNat < 2 ^ w) (V : Nat → PBV) :
    Int.u64 ((Arg.imm x.toNat).val V w) = x := by
  apply UInt64.toNat_inj.mp
  rw [u64_toNat hw64]
  simp only [Arg.val, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hlt

private theorem le_eq_bv {s : Bool} {w : Nat} (hw0 : 0 < w) (hw64 : w ≤ 64) (a b : BitVec w) :
    Group.le s w (Int.u64 a) (Int.u64 b) = (if s then a.sle b else a.ule b) := by
  cases s with
  | false =>
    simp only [Group.le, Bool.false_eq_true, ↓reduceIte, BitVec.ule]
    change decide ((Int.u64 a).toNat ≤ (Int.u64 b).toNat) = decide (a.toNat ≤ b.toNat)
    rw [u64_toNat hw64, u64_toNat hw64]
  | true =>
    simp only [Group.le, ↓reduceIte]
    have hsb : ((1 : UInt64) <<< (w - 1).toUInt64).toNat = 2 ^ (w - 1) := by
      rw [UInt64.toNat_shiftLeft, show (1 : UInt64).toNat = 1 from rfl,
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : w - 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : w - 1 < 64), Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))
    have hxor : ∀ x : BitVec w, (Int.u64 x ^^^ ((1 : UInt64) <<< (w - 1).toUInt64)).toNat =
        if x.msb then x.toNat - 2 ^ (w - 1) else x.toNat + 2 ^ (w - 1) := by
      intro x
      rw [UInt64.toNat_xor, u64_toNat hw64, hsb]
      have hbw : x.toNat < 2 ^ w := x.isLt
      have hpow : 2 ^ w = 2 ^ (w - 1) + 2 ^ (w - 1) := by
        have := Nat.pow_succ 2 (w - 1); rw [show (w - 1).succ = w by omega] at this; omega
      have hbit : x.toNat.testBit (w - 1) = x.msb := by
        rw [BitVec.msb_eq_getLsbD_last]; rfl
      have h1 : (x.toNat ^^^ 2 ^ (w - 1)) =
          if x.toNat.testBit (w - 1) then x.toNat - 2 ^ (w - 1) else x.toNat + 2 ^ (w - 1) := by
        have hmsb_iff := BitVec.msb_eq_false_iff_two_mul_lt (x := x)
        by_cases hm : x.msb = true
        · have hge : 2 ^ (w - 1) ≤ x.toNat := by
            have : ¬ x.msb = false := by simp [hm]
            rw [hmsb_iff] at this; omega
          have hsub_lt : x.toNat - 2 ^ (w - 1) < 2 ^ (w - 1) := by omega
          have heq_sum : x.toNat = 2 ^ (w - 1) + (x.toNat - 2 ^ (w - 1)) := by omega
          have htb : x.toNat.testBit (w - 1) = true := by rw [hbit, hm]
          rw [ite_eq_left (by simp [htb])]
          apply Nat.eq_of_testBit_eq
          intro i
          rw [Nat.testBit_xor, Nat.testBit_two_pow]
          by_cases hi : i = w - 1
          · subst hi; simp [htb, Nat.testBit_lt_two_pow hsub_lt]
          · have hdec : decide (w - 1 = i) = false := by simp [Ne.symm hi]
            rw [hdec, Bool.xor_false]
            have hor : 2 ^ (w - 1) + (x.toNat - 2 ^ (w - 1)) = 2 ^ (w - 1) ||| (x.toNat - 2 ^ (w - 1)) := by
              simpa [Nat.shiftLeft_eq] using
                Nat.shiftLeft_add_eq_or_of_lt (a := 1) hsub_lt
            have htmp : (2 ^ (w - 1) + (x.toNat - 2 ^ (w - 1))).testBit i = (x.toNat - 2 ^ (w - 1)).testBit i := by
              rw [hor, Nat.testBit_or, Nat.testBit_two_pow]
              simp [Ne.symm hi]
            exact (congrArg (fun n => n.testBit i) heq_sum).trans htmp
        · have hmf : x.msb = false := by
            cases hx : x.msb with | true => exact absurd hx hm | false => rfl
          have hlt : x.toNat < 2 ^ (w - 1) := by
            have := hmsb_iff.mp hmf; omega
          have htb : x.toNat.testBit (w - 1) = false := by rw [hbit, hmf]
          rw [ite_eq_right (by simp [htb])]
          apply Nat.eq_of_testBit_eq
          intro i
          rw [Nat.testBit_xor, Nat.testBit_two_pow]
          have hor : 2 ^ (w - 1) + x.toNat = 2 ^ (w - 1) ||| x.toNat := by
            simpa [Nat.shiftLeft_eq] using
              Nat.shiftLeft_add_eq_or_of_lt (a := 1) hlt
          rw [Nat.add_comm x.toNat (2 ^ (w - 1)), hor, Nat.testBit_or, Nat.testBit_two_pow]
          by_cases hi : i = w - 1
          · subst hi; simp [htb]
          · have hdec : decide (w - 1 = i) = false := by simp [Ne.symm hi]
            rw [hdec, Bool.xor_false, Bool.false_or]
      rw [h1, hbit]
    change decide ((Int.u64 a ^^^ _).toNat ≤ (Int.u64 b ^^^ _).toNat) = a.sle b
    rw [hxor a, hxor b, BitVec.sle, BitVec.toInt_eq_msb_cond, BitVec.toInt_eq_msb_cond]
    have hpow : (2 : Nat) ^ w = 2 ^ (w - 1) + 2 ^ (w - 1) := by
      have := Nat.pow_succ 2 (w - 1); rw [show (w - 1).succ = w by omega] at this; omega
    have ha := a.isLt
    have hb := b.isLt
    cases hma : a.msb <;> cases hmb : b.msb <;> simp only [↓reduceIte, Bool.false_eq_true]
    · simp
    · have hlt_a : a.toNat < 2 ^ (w - 1) := by
        have := (BitVec.msb_eq_false_iff_two_mul_lt (x := a)).mp hma; omega
      have hge_b : 2 ^ (w - 1) ≤ b.toNat := by
        have : ¬ b.msb = false := by simp [hmb]
        rw [BitVec.msb_eq_false_iff_two_mul_lt] at this; omega
      have h1 : ¬ (a.toNat + 2 ^ (w - 1) ≤ b.toNat - 2 ^ (w - 1)) := by omega
      have h2 : ¬ ((a.toNat : Int) ≤ (b.toNat : Int) - (2 : Int) ^ w) := by
        have hb' : (b.toNat : Int) < (2 : Int) ^ w := by exact_mod_cast hb
        omega
      simp [h1, h2]
    · have hge_a : 2 ^ (w - 1) ≤ a.toNat := by
        have : ¬ a.msb = false := by simp [hma]
        rw [BitVec.msb_eq_false_iff_two_mul_lt] at this; omega
      have hlt_b : b.toNat < 2 ^ (w - 1) := by
        have := (BitVec.msb_eq_false_iff_two_mul_lt (x := b)).mp hmb; omega
      have h1 : a.toNat - 2 ^ (w - 1) ≤ b.toNat + 2 ^ (w - 1) := by omega
      have h2 : (a.toNat : Int) - (2 : Int) ^ w ≤ (b.toNat : Int) := by
        have ha' : (a.toNat : Int) < (2 : Int) ^ w := by exact_mod_cast ha
        omega
      simp [h1, h2]
    · have hge_a : 2 ^ (w - 1) ≤ a.toNat := by
        have : ¬ a.msb = false := by simp [hma]
        rw [BitVec.msb_eq_false_iff_two_mul_lt] at this; omega
      have hge_b : 2 ^ (w - 1) ≤ b.toNat := by
        have : ¬ b.msb = false := by simp [hmb]
        rw [BitVec.msb_eq_false_iff_two_mul_lt] at this; omega
      have hiff : (a.toNat - 2 ^ (w - 1) ≤ b.toNat - 2 ^ (w - 1)) ↔
          ((a.toNat : Int) - (2 : Int) ^ w ≤ (b.toNat : Int) - (2 : Int) ^ w) := by omega
      simp [hiff]

theorem symRedInt_ok {op : RedOp} {s : Bool} {w : Nat} (hw0 : 0 < w) (hw64 : w ≤ 64)
    {a b r : Arg} {ss ss' : SS} (h : (symRedInt op s w a b).run ss = .ok (r, ss')) :
    SLe ss ss' ∧ ∀ e, Good e ss' →
      Int.u64 (r.val e.V w) = redInt op s w (Int.u64 (a.val e.V w)) (Int.u64 (b.val e.V w)) := by
  unfold symRedInt at h
  cases op with
  | sum =>
    obtain ⟨hf, hob⟩ := sm_liftD_ok h
    obtain ⟨hs, hv⟩ := bin_val (by simp) hf
    refine ⟨⟨hs, fun x hx => hob ▸ hx⟩, fun e hg => ?_⟩
    apply UInt64.toNat_inj.mp
    rw [u64_toNat hw64, hv e.V e.m0 e.mf hg.1, Node.sem, redInt, Sem.toNat_and_mask _ _ hw64,
      UInt64.toNat_add, u64_toNat hw64, u64_toNat hw64, BitVec.toNat_add]
    exact (Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hw64)).symm
  | product =>
    obtain ⟨hf, hob⟩ := sm_liftD_ok h
    obtain ⟨hs, hv⟩ := bin_val (by simp) hf
    refine ⟨⟨hs, fun x hx => hob ▸ hx⟩, fun e hg => ?_⟩
    apply UInt64.toNat_inj.mp
    rw [u64_toNat hw64, hv e.V e.m0 e.mf hg.1, Node.sem, redInt, Sem.toNat_and_mask _ _ hw64,
      UInt64.toNat_mul, u64_toNat hw64, u64_toNat hw64, BitVec.toNat_mul]
    exact (Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hw64)).symm
  | and =>
    obtain ⟨hf, hob⟩ := sm_liftD_ok h
    obtain ⟨hs, hv⟩ := bin_val (by simp) hf
    refine ⟨⟨hs, fun x hx => hob ▸ hx⟩, fun e hg => ?_⟩
    apply UInt64.toNat_inj.mp
    rw [u64_toNat hw64, hv e.V e.m0 e.mf hg.1, Node.sem, redInt, UInt64.toNat_and,
      u64_toNat hw64, u64_toNat hw64, BitVec.toNat_and]
  | or =>
    obtain ⟨hf, hob⟩ := sm_liftD_ok h
    obtain ⟨hs, hv⟩ := bin_val (by simp) hf
    refine ⟨⟨hs, fun x hx => hob ▸ hx⟩, fun e hg => ?_⟩
    apply UInt64.toNat_inj.mp
    rw [u64_toNat hw64, hv e.V e.m0 e.mf hg.1, Node.sem, redInt, UInt64.toNat_or,
      u64_toNat hw64, u64_toNat hw64, BitVec.toNat_or]
  | xor =>
    obtain ⟨hf, hob⟩ := sm_liftD_ok h
    obtain ⟨hs, hv⟩ := bin_val (by simp) hf
    refine ⟨⟨hs, fun x hx => hob ▸ hx⟩, fun e hg => ?_⟩
    apply UInt64.toNat_inj.mp
    rw [u64_toNat hw64, hv e.V e.m0 e.mf hg.1, Node.sem, redInt, UInt64.toNat_xor,
      u64_toNat hw64, u64_toNat hw64, BitVec.toNat_xor]
  | min =>
    obtain ⟨leA, s1, h1, h2⟩ := sm_bind_ok h
    obtain ⟨hf1, hob1⟩ := sm_liftD_ok h1
    obtain ⟨hf2, hob2⟩ := sm_liftD_ok h2
    obtain ⟨hs1, hv1⟩ := cmp_val (by cases s <;> simp) hf1
    obtain ⟨hs2, hv2⟩ := ite_val hf2
    refine ⟨⟨hs1.trans hs2, fun x hx => hob2 ▸ hob1 ▸ hx⟩, fun e hg => ?_⟩
    have hc1 := hv1 e.V e.m0 e.mf (hg.1.mono hs2)
    have hc2 := hv2 e.V e.m0 e.mf hg.1
    rw [hc2, redInt, le_eq_bv hw0 hw64]
    have hbit : (leA.val e.V 1).getLsbD 0 = (if s then (a.val e.V w).sle (b.val e.V w)
        else (a.val e.V w).ule (b.val e.V w)) := by
      rw [hc1]
      cases s <;> simp [Node.sem, BitVec.getLsbD_ofBool]
    rw [hbit]
    cases (if s then (a.val e.V w).sle (b.val e.V w) else (a.val e.V w).ule (b.val e.V w)) <;> rfl
  | max =>
    obtain ⟨leA, s1, h1, h2⟩ := sm_bind_ok h
    obtain ⟨hf1, hob1⟩ := sm_liftD_ok h1
    obtain ⟨hf2, hob2⟩ := sm_liftD_ok h2
    obtain ⟨hs1, hv1⟩ := cmp_val (by cases s <;> simp) hf1
    obtain ⟨hs2, hv2⟩ := ite_val hf2
    refine ⟨⟨hs1.trans hs2, fun x hx => hob2 ▸ hob1 ▸ hx⟩, fun e hg => ?_⟩
    have hc1 := hv1 e.V e.m0 e.mf (hg.1.mono hs2)
    have hc2 := hv2 e.V e.m0 e.mf hg.1
    rw [hc2, redInt, le_eq_bv hw0 hw64]
    have hbit : (leA.val e.V 1).getLsbD 0 = (if s then (b.val e.V w).sle (a.val e.V w)
        else (b.val e.V w).ule (a.val e.V w)) := by
      rw [hc1]
      cases s <;> simp [Node.sem, BitVec.getLsbD_ofBool]
    rw [hbit]
    cases (if s then (b.val e.V w).sle (a.val e.V w) else (b.val e.V w).ule (a.val e.V w)) <;> rfl

private theorem fbin_approx_false (op : Float.FBin) {k : FKind} (hk : k ≠ .double) (ftz : Bool)
    (a b : UInt64) : (Float.binop op k ftz a b).approx = false := by
  cases k with
  | half => rfl
  | bfloat => rfl
  | float => cases ftz <;> rfl
  | double => exact absurd rfl hk

private theorem symFop_ok {op : RedOp} {k : FKind} (hk : k ≠ .double) {ftz : Bool}
    {gs : Arg → Arg → SM Arg} {idn : UInt64}
    (h : symFop op k ftz = some (gs, idn)) :
    idn.toNat < 2 ^ k.bits ∧
    ∃ gc : UInt64 → UInt64 → Float.FRes,
      fop op k ftz = some (gc, idn) ∧
      (∀ x y, (gc x y).approx = false) ∧
      ∀ a b ss r ss', (gs a b).run ss = .ok (r, ss') →
        SLe ss ss' ∧ ∀ e, Good e ss' →
          Int.u64 (r.val e.V k.bits) =
            (gc (Int.u64 (a.val e.V k.bits)) (Int.u64 (b.val e.V k.bits))).bits := by
  unfold symFop at h; dsimp only at h
  have hk64 : k.bits ≤ 64 := fkind_bits_le k
  have hkd : (k == .double) = false := by cases k <;> simp_all
  cases op with
  | sum =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by cases k <;> simp_all [Float.signBit, FKind.bits], Float.binop .add k ftz,
      by simp [fop], fun x y => fbin_approx_false .add hk ftz x y, fun a b ss r ss' hr => ?_⟩
    obtain ⟨hf, hob⟩ := sm_liftD_ok hr
    obtain ⟨hs, hv⟩ := FloatBV.opq_val hf
    refine ⟨⟨hs, fun x hx => hob ▸ hx⟩, fun e hg => ?_⟩
    have heq := u64_opq_eq (o := .fbin .add k ftz) hk64 hk64 hk64 hk64 (hv e.V e.m0 e.mf hg.1)
    simp only [Opq.width, Opq.evalA, Opq.argWidth, Opq.eval, u64_eq_ofNat_toNat hk64] at heq
    exact heq
  | product =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by cases k <;> simp_all [Float.one, FKind.bits], Float.binop .mul k ftz,
      by simp [fop], fun x y => fbin_approx_false .mul hk ftz x y, fun a b ss r ss' hr => ?_⟩
    obtain ⟨hf, hob⟩ := sm_liftD_ok hr
    obtain ⟨hs, hv⟩ := FloatBV.opq_val hf
    refine ⟨⟨hs, fun x hx => hob ▸ hx⟩, fun e hg => ?_⟩
    have heq := u64_opq_eq (o := .fbin .mul k ftz) hk64 hk64 hk64 hk64 (hv e.V e.m0 e.mf hg.1)
    simp only [Opq.width, Opq.evalA, Opq.argWidth, Opq.eval, u64_eq_ofNat_toNat hk64] at heq
    exact heq
  | min =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by cases k <;> simp_all [Float.qnan, FKind.bits],
      fun x y => ⟨fpick false (ftz && (k == .float || k == .bfloat)) k x y,
        k == .double && Sem.Float.isNaN .double x && Sem.Float.isNaN .double y⟩,
      by simp [fop], fun _ _ => by simp [hkd], fun a b ss r ss' hr => ?_⟩
    obtain ⟨hf, hob⟩ := sm_liftD_ok hr
    obtain ⟨hs, hv⟩ := FloatBV.opq_val hf
    refine ⟨⟨hs, fun x hx => hob ▸ hx⟩, fun e hg => ?_⟩
    have heq := u64_opq_eq (o := .fpick false (ftz && (k == .float || k == .bfloat)) k)
      hk64 hk64 hk64 hk64 (hv e.V e.m0 e.mf hg.1)
    simp only [Opq.width, Opq.evalA, Opq.argWidth, Opq.eval, u64_eq_ofNat_toNat hk64] at heq
    exact heq
  | max =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by cases k <;> simp_all [Float.qnan, FKind.bits],
      fun x y => ⟨fpick true (ftz && (k == .float || k == .bfloat)) k x y,
        k == .double && Sem.Float.isNaN .double x && Sem.Float.isNaN .double y⟩,
      by simp [fop], fun _ _ => by simp [hkd], fun a b ss r ss' hr => ?_⟩
    obtain ⟨hf, hob⟩ := sm_liftD_ok hr
    obtain ⟨hs, hv⟩ := FloatBV.opq_val hf
    refine ⟨⟨hs, fun x hx => hob ▸ hx⟩, fun e hg => ?_⟩
    have heq := u64_opq_eq (o := .fpick true (ftz && (k == .float || k == .bfloat)) k)
      hk64 hk64 hk64 hk64 (hv e.V e.m0 e.mf hg.1)
    simp only [Opq.width, Opq.evalA, Opq.argWidth, Opq.eval, u64_eq_ofNat_toNat hk64] at heq
    exact heq
  | and | or | xor => cases h

/-! ## `sklansky`, `butterfly`, `floatCol` -/

private theorem forIn_range'_yield {α : Type} (f : Nat → α → α) :
    ∀ (l : List Nat) (a : α),
      (forIn (m := Id) l a (fun i acc => (pure (.yield (f i acc)) : Id (ForInStep α)))).run =
        l.foldl (fun acc i => f i acc) a
  | [], _ => rfl
  | x :: l, a => by
    simp only [List.forIn_cons, pure, bind, List.foldl_cons]
    exact forIn_range'_yield f l (f x a)

private theorem forIn_range'_id {α : Type} (n : Nat) (f : Nat → α → α) (a : α) :
    (forIn [0:n] a (fun i acc => (pure (.yield (f i acc)) : Id (ForInStep α)))).run =
      (List.range n).foldl (fun acc i => f i acc) a := by
  have h := Std.Legacy.Range.forIn_eq_forIn_range' (m := Id) (r := [0:n]) (init := a)
    (f := fun i acc => (pure (.yield (f i acc)) : Id (ForInStep α)))
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] at h
  have hrg : List.range' 0 n 1 = List.range n := (List.range_eq_range').symm
  rw [h, hrg]
  exact forIn_range'_yield f (List.range n) a

private theorem symSklanskyStep_ok {k : FKind} {gs : Arg → Arg → SM Arg}
    {gc : UInt64 → UInt64 → Float.FRes}
    (hgc_ap : ∀ x y, (gc x y).approx = false)
    (hg : ∀ a b ss r ss', (gs a b).run ss = .ok (r, ss') → SLe ss ss' ∧
      ∀ e, Good e ss' → Int.u64 (r.val e.V k.bits) =
        (gc (Int.u64 (a.val e.V k.bits)) (Int.u64 (b.val e.V k.bits))).bits)
    {d : Nat} {v v' : Array Arg} {ss ss' : SS}
    (h : (symSklanskyStep gs d v).run ss = .ok (v', ss')) :
    SLe ss ss' ∧ v'.size = v.size ∧
    ∀ e, Good e ss' → ∀ vC : Array UInt64, vC.size = v.size →
      (∀ i < v.size, Int.u64 (v[i]!.val e.V k.bits) = vC[i]!) →
      let res := (List.range v.size).foldl (fun (p : Array UInt64 × Bool) i =>
        if (i / d) % 2 == 1 then
          let r := gc p.1[i / (2 * d) * (2 * d) + d - 1]! p.1[i]!
          (p.1.set! i r.bits, p.2 || r.approx)
        else p) (vC, false)
      res.1.size = v.size ∧ res.2 = false ∧
      ∀ i < v.size, Int.u64 (v'[i]!.val e.V k.bits) = res.1[i]! := by
  unfold symSklanskyStep at h
  have hfold := sm_foldlM_ok (List.range v.size)
    (fun xs acc s => acc.size = v.size ∧
      ∀ e, Good e s → ∀ vC : Array UInt64, vC.size = v.size →
        (∀ i < v.size, Int.u64 (v[i]!.val e.V k.bits) = vC[i]!) →
        let res := xs.foldl (fun (p : Array UInt64 × Bool) i =>
          if (i / d) % 2 == 1 then
            let r := gc p.1[i / (2 * d) * (2 * d) + d - 1]! p.1[i]!
            (p.1.set! i r.bits, p.2 || r.approx)
          else p) (vC, false)
        res.1.size = v.size ∧ res.2 = false ∧
        ∀ i < v.size, Int.u64 (acc[i]!.val e.V k.bits) = res.1[i]!)
    (fun xs i rest acc s acc1 s1 hxs hinv hst => by
      have hi_eq := range_elem hxs
      have hi_lt : i < v.size := by
        have := congrArg List.length hxs; simp at this; omega
      obtain ⟨hsz, hprev⟩ := hinv
      by_cases hodd : ((i / d) % 2 == 1) = true
      · simp only [hodd, ↓reduceIte] at hst
        obtain ⟨r, s0, hr, hp⟩ := sm_bind_ok hst
        obtain ⟨rfl, rfl⟩ := sm_pure_ok hp
        obtain ⟨hle, hvr⟩ := hg _ _ _ _ _ hr
        refine ⟨hle, by rw [Array.set!, Array.size_setIfInBounds, hsz], fun e hge vC hvSz hvEq => ?_⟩
        obtain ⟨hrSz, hrAp, hrEq⟩ := hprev e (hge.mono hle) vC hvSz hvEq
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, hodd, ↓reduceIte]
        generalize hp0 : xs.foldl _ (vC, false) = p0 at hrSz hrAp hrEq ⊢
        refine ⟨by rw [Array.set!, Array.size_setIfInBounds, hrSz], by simp [hrAp, hgc_ap], fun j hj => ?_⟩
        have hj1 : j < (acc.set! i r).size := by rw [Array.set!, Array.size_setIfInBounds, hsz]; exact hj
        have hj2 : j < (p0.1.set! i (gc p0.1[i / (2 * d) * (2 * d) + d - 1]! p0.1[i]!).bits).size := by
          rw [Array.set!, Array.size_setIfInBounds, hrSz]; exact hj
        rw [getElem!_pos _ j hj1, getElem!_pos _ j hj2]
        by_cases hji : i = j
        · subst hji
          simp only [Array.set!, Array.getElem_setIfInBounds_self]
          rw [hvr e hge]
          have hidx_lt : i / (2 * d) * (2 * d) + d - 1 < v.size := by
            have hd0 : 0 < d := by
              cases d with
              | zero => simp at hodd
              | succ _ => exact Nat.zero_lt_succ _
            have hq : i / (2 * d) * (2 * d) + d ≤ i := by
              have hdiv : i / d = 2 * (i / (2 * d)) + (i / d) % 2 := by
                have hdm := (Nat.div_add_mod (i / d) 2).symm
                rw [Nat.div_div_eq_div_mul, Nat.mul_comm d 2] at hdm
                exact hdm
              have hrem : (i / d) % 2 = 1 := beq_iff_eq.mp hodd
              have hle_i : i / d * d ≤ i := Nat.div_mul_le_self i d
              rw [hdiv, hrem, Nat.add_mul, Nat.one_mul, Nat.mul_comm 2, Nat.mul_assoc] at hle_i
              omega
            omega
          rw [hrEq (i / (2 * d) * (2 * d) + d - 1) hidx_lt, hrEq i hi_lt]
        · rw [show (acc.set! i r)[j]'hj1 = acc[j]'(by omega) by
            simp only [Array.set!, Array.getElem_setIfInBounds_ne (by omega : j < acc.size) hji]]
          rw [show (p0.1.set! i _)[j]'hj2 = p0.1[j]'(by omega) by
            simp only [Array.set!, Array.getElem_setIfInBounds_ne (by omega : j < p0.1.size) hji]]
          rw [← getElem!_pos acc j (by omega), ← getElem!_pos p0.1 j (by omega)]
          exact hrEq j hj
      · have hf : ((i / d) % 2 == 1) = false := by cases hx : ((i / d) % 2 == 1) <;> simp_all
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at hst
        obtain ⟨rfl, rfl⟩ := sm_pure_ok hst
        refine ⟨SLe.refl _, hsz, fun e hge vC hvSz hvEq => ?_⟩
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, hf, Bool.false_eq_true, ↓reduceIte]
        exact hprev e hge vC hvSz hvEq)
    (List.range v.size) [] v ss v' ss' rfl
    ⟨rfl, fun _ _ vC hvSz hvEq => ⟨hvSz, rfl, hvEq⟩⟩ h
  obtain ⟨hle, hsz, hres⟩ := hfold
  exact ⟨hle, hsz, hres⟩

private theorem symSklanskyLoop_ok {k : FKind} {gs : Arg → Arg → SM Arg}
    {gc : UInt64 → UInt64 → Float.FRes}
    (hgc_ap : ∀ x y, (gc x y).approx = false)
    (hg : ∀ a b ss r ss', (gs a b).run ss = .ok (r, ss') → SLe ss ss' ∧
      ∀ e, Good e ss' → Int.u64 (r.val e.V k.bits) =
        (gc (Int.u64 (a.val e.V k.bits)) (Int.u64 (b.val e.V k.bits))).bits) :
    ∀ (fuel d : Nat) (v v' : Array Arg) (ss ss' : SS),
      (symSklanskyLoop gs fuel d v).run ss = .ok (v', ss') →
      SLe ss ss' ∧ v'.size = v.size ∧
      ∀ e, Good e ss' → ∀ (vC : Array UInt64), vC.size = v.size →
        (∀ i < v.size, Int.u64 (v[i]!.val e.V k.bits) = vC[i]!) →
        let res := (forIn (m := Id) (List.range' 0 fuel 1) (vC, false, d) fun _ p =>
          if p.2.2 ≥ v.size then (pure (.done p) : Id _)
          else
            let p' := (List.range v.size).foldl (fun (q : Array UInt64 × Bool) i =>
              if (i / p.2.2) % 2 == 1 then
                let r := gc q.1[i / (2 * p.2.2) * (2 * p.2.2) + p.2.2 - 1]! q.1[i]!
                (q.1.set! i r.bits, q.2 || r.approx)
              else q) (p.1, p.2.1)
            (pure (.yield (p'.1, p'.2, 2 * p.2.2)) : Id _)).run
        res.1.size = v.size ∧ res.2.1 = false ∧
        ∀ i < v.size, Int.u64 (v'[i]!.val e.V k.bits) = res.1[i]!
  | 0, d, v, v', ss, ss', h => by
    unfold symSklanskyLoop at h
    obtain ⟨rfl, rfl⟩ := sm_pure_ok h
    exact ⟨SLe.refl _, rfl, fun _ _ vC hvSz hvEq => ⟨hvSz, rfl, hvEq⟩⟩
  | fuel + 1, d, v, v', ss, ss', h => by
    unfold symSklanskyLoop at h
    by_cases hge : d ≥ v.size
    · simp only [hge, ↓reduceIte] at h
      obtain ⟨rfl, rfl⟩ := sm_pure_ok h
      refine ⟨SLe.refl _, rfl, fun _ _ vC hvSz hvEq => ?_⟩
      simp only [List.range'_succ, List.forIn_cons, hge, ↓reduceIte, pure, Id.run]
      exact ⟨hvSz, rfl, hvEq⟩
    · simp only [hge, ↓reduceIte] at h
      obtain ⟨v1, s1, h1, h2⟩ := sm_bind_ok h
      obtain ⟨le1, hsz1, hst1⟩ := symSklanskyStep_ok hgc_ap hg h1
      obtain ⟨le2, hsz2, hst2⟩ := symSklanskyLoop_ok hgc_ap hg fuel (2 * d) v1 v' s1 ss' h2
      refine ⟨le1.trans le2, hsz2.trans hsz1, fun e hge' vC hvSz hvEq => ?_⟩
      obtain ⟨h1Sz, h1Ap, h1Eq⟩ := hst1 e (hge'.mono le2) vC hvSz hvEq
      generalize hp1 : (List.range v.size).foldl _ (vC, false) = p1 at h1Sz h1Ap h1Eq
      have h2res := hst2 e hge' p1.1 (h1Sz.trans hsz1.symm) (fun i hi => h1Eq i (by omega))
      have hshift : ∀ (l1 l2 : List Nat) (st : Array UInt64 × Bool × Nat),
          l1.length = l2.length →
          (forIn (m := Id) l1 st fun _ p =>
            if p.2.2 ≥ v.size then (pure (.done p) : Id _)
            else
              let p' := (List.range v.size).foldl (fun (q : Array UInt64 × Bool) i =>
                if (i / p.2.2) % 2 == 1 then
                  let r := gc q.1[i / (2 * p.2.2) * (2 * p.2.2) + p.2.2 - 1]! q.1[i]!
                  (q.1.set! i r.bits, q.2 || r.approx)
                else q) (p.1, p.2.1)
              (pure (.yield (p'.1, p'.2, 2 * p.2.2)) : Id _)) =
          (forIn (m := Id) l2 st fun _ p =>
            if p.2.2 ≥ v.size then (pure (.done p) : Id _)
            else
              let p' := (List.range v.size).foldl (fun (q : Array UInt64 × Bool) i =>
                if (i / p.2.2) % 2 == 1 then
                  let r := gc q.1[i / (2 * p.2.2) * (2 * p.2.2) + p.2.2 - 1]! q.1[i]!
                  (q.1.set! i r.bits, q.2 || r.approx)
                else q) (p.1, p.2.1)
              (pure (.yield (p'.1, p'.2, 2 * p.2.2)) : Id _)) := by
        intro l1; induction l1 with
        | nil => intro l2 st hl; cases l2 with | nil => rfl | cons => simp at hl
        | cons _ l1 ih =>
          intro l2 st hl; cases l2 with
          | nil => simp at hl
          | cons _ l2 =>
            simp only [List.forIn_cons]
            split
            · rfl
            · exact ih l2 _ (Nat.succ.inj hl)
      have hstep : (forIn (m := Id) (List.range' 0 (fuel + 1) 1) (vC, false, d) fun _ p =>
          if p.2.2 ≥ v.size then (pure (.done p) : Id _)
          else
            let p' := (List.range v.size).foldl (fun (q : Array UInt64 × Bool) i =>
              if (i / p.2.2) % 2 == 1 then
                let r := gc q.1[i / (2 * p.2.2) * (2 * p.2.2) + p.2.2 - 1]! q.1[i]!
                (q.1.set! i r.bits, q.2 || r.approx)
              else q) (p.1, p.2.1)
            (pure (.yield (p'.1, p'.2, 2 * p.2.2)) : Id _)).run =
        (forIn (m := Id) (List.range' 1 fuel 1) (p1.1, false, 2 * d) fun _ p =>
          if p.2.2 ≥ v.size then (pure (.done p) : Id _)
          else
            let p' := (List.range v.size).foldl (fun (q : Array UInt64 × Bool) i =>
              if (i / p.2.2) % 2 == 1 then
                let r := gc q.1[i / (2 * p.2.2) * (2 * p.2.2) + p.2.2 - 1]! q.1[i]!
                (q.1.set! i r.bits, q.2 || r.approx)
              else q) (p.1, p.2.1)
            (pure (.yield (p'.1, p'.2, 2 * p.2.2)) : Id _)).run := by
        rw [List.range'_succ, List.forIn_cons]
        simp only [hge, ↓reduceIte, hp1, h1Ap, Nat.zero_add]; rfl
      have hsh := congrArg Id.run (hshift (List.range' 1 fuel 1) (List.range' 0 fuel 1) (p1.1, false, 2 * d) (by simp))
      dsimp only
      rw [hstep, hsh]
      rw [hsz1] at h2res
      exact h2res

private theorem symSklansky_ok {k : FKind} {gs : Arg → Arg → SM Arg}
    {gc : UInt64 → UInt64 → Float.FRes}
    (hgc_ap : ∀ x y, (gc x y).approx = false)
    (hg : ∀ a b ss r ss', (gs a b).run ss = .ok (r, ss') → SLe ss ss' ∧
      ∀ e, Good e ss' → Int.u64 (r.val e.V k.bits) =
        (gc (Int.u64 (a.val e.V k.bits)) (Int.u64 (b.val e.V k.bits))).bits)
    {xs xs' : Array Arg} {ss ss' : SS}
    (h : (symSklansky gs xs).run ss = .ok (xs', ss')) :
    SLe ss ss' ∧ xs'.size = xs.size ∧
    ∀ e, Good e ss' → ∀ xsC : Array UInt64, xsC.size = xs.size →
      (∀ i < xs.size, Int.u64 (xs[i]!.val e.V k.bits) = xsC[i]!) →
      (sklansky gc xsC).1.size = xs.size ∧ (sklansky gc xsC).2 = false ∧
      ∀ i < xs.size, Int.u64 (xs'[i]!.val e.V k.bits) = (sklansky gc xsC).1[i]! := by
  obtain ⟨hle, hsz, hloop⟩ := symSklanskyLoop_ok hgc_ap hg xs.size 1 xs xs' ss ss' h
  refine ⟨hle, hsz, fun e hge xsC hvSz hvEq => ?_⟩
  have hl := hloop e hge xsC hvSz hvEq
  have hsk : sklansky gc xsC =
      let res := (forIn (m := Id) (List.range' 0 xs.size 1) (xsC, false, 1) fun _ p =>
        if p.2.2 ≥ xs.size then (pure (.done p) : Id _)
        else
          let p' := (List.range xs.size).foldl (fun (q : Array UInt64 × Bool) i =>
            if (i / p.2.2) % 2 == 1 then
              let r := gc q.1[i / (2 * p.2.2) * (2 * p.2.2) + p.2.2 - 1]! q.1[i]!
              (q.1.set! i r.bits, q.2 || r.approx)
            else q) (p.1, p.2.1)
          (pure (.yield (p'.1, p'.2, 2 * p.2.2)) : Id _)).run
      (res.1, res.2.1) := by
    unfold sklansky
    simp only [Id.run, hvSz]
    have houter := Std.Legacy.Range.forIn_eq_forIn_range' (m := Id) (r := [0:xs.size])
      (init := (xsC, false, 1))
      (f := fun _ p =>
        if p.2.2 ≥ xs.size then (pure (.done (p.1, p.2.1, p.2.2)) : Id _)
        else do
          let q ← forIn [0:xs.size] (p.1, p.2.1) fun i q =>
            if (i / p.2.2) % 2 == 1 then
              let r := gc q.1[i / (2 * p.2.2) * (2 * p.2.2) + p.2.2 - 1]! q.1[i]!
              pure (.yield (q.1.set! i r.bits, q.2 || r.approx))
            else pure (.yield q)
          pure (.yield (q.1, q.2, 2 * p.2.2)))
    simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] at houter
    have hinner : ∀ (d : Nat) (q0 : Array UInt64 × Bool),
        (forIn [0:xs.size] q0 fun i q =>
          if (i / d) % 2 == 1 then
            let r := gc q.1[i / (2 * d) * (2 * d) + d - 1]! q.1[i]!
            (pure (.yield (q.1.set! i r.bits, q.2 || r.approx)) : Id _)
          else (pure (.yield q) : Id _)) =
        (List.range xs.size).foldl (fun (q : Array UInt64 × Bool) i =>
          if (i / d) % 2 == 1 then
            let r := gc q.1[i / (2 * d) * (2 * d) + d - 1]! q.1[i]!
            (q.1.set! i r.bits, q.2 || r.approx)
          else q) q0 := by
      intro d q0
      have hi := forIn_range'_id xs.size (fun i (q : Array UInt64 × Bool) =>
        if (i / d) % 2 == 1 then
          let r := gc q.1[i / (2 * d) * (2 * d) + d - 1]! q.1[i]!
          (q.1.set! i r.bits, q.2 || r.approx)
        else q) q0
      rw [← hi]
      change (forIn [0:xs.size] q0 _) = (forIn [0:xs.size] q0 _)
      congr 1; funext i q; split <;> rfl
    have hcongr : ∀ (l : List Nat) (st : Array UInt64 × Bool × Nat),
        (forIn (m := Id) l st fun _ p =>
          if p.2.2 ≥ xs.size then (pure (.done (p.1, p.2.1, p.2.2)) : Id _)
          else do
            let q ← forIn [0:xs.size] (p.1, p.2.1) fun i q =>
              if (i / p.2.2) % 2 == 1 then
                let r := gc q.1[i / (2 * p.2.2) * (2 * p.2.2) + p.2.2 - 1]! q.1[i]!
                pure (.yield (q.1.set! i r.bits, q.2 || r.approx))
              else pure (.yield q)
            pure (.yield (q.1, q.2, 2 * p.2.2))) =
        (forIn (m := Id) l st fun _ p =>
          if p.2.2 ≥ xs.size then (pure (.done p) : Id _)
          else
            let p' := (List.range xs.size).foldl (fun (q : Array UInt64 × Bool) i =>
              if (i / p.2.2) % 2 == 1 then
                let r := gc q.1[i / (2 * p.2.2) * (2 * p.2.2) + p.2.2 - 1]! q.1[i]!
                (q.1.set! i r.bits, q.2 || r.approx)
              else q) (p.1, p.2.1)
            (pure (.yield (p'.1, p'.2, 2 * p.2.2)) : Id _)) := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons _ l ihl =>
        intro st
        simp only [List.forIn_cons]
        split
        · rfl
        · have h1 := hinner st.2.2 (st.1, st.2.1)
          have hstep : (do
              let q ← forIn (m := Id) [0:xs.size] (st.1, st.2.1) fun i q =>
                if (i / st.2.2) % 2 == 1 then
                  let r := gc q.1[i / (2 * st.2.2) * (2 * st.2.2) + st.2.2 - 1]! q.1[i]!
                  (pure (ForInStep.yield (q.1.set! i r.bits, q.2 || r.approx)) : Id _)
                else (pure (ForInStep.yield q) : Id _)
              (pure (ForInStep.yield (q.1, q.2, 2 * st.2.2)) : Id _)) =
            (pure (ForInStep.yield ((List.range xs.size).foldl (fun (q : Array UInt64 × Bool) i =>
              if (i / st.2.2) % 2 == 1 then
                let r := gc q.1[i / (2 * st.2.2) * (2 * st.2.2) + st.2.2 - 1]! q.1[i]!
                (q.1.set! i r.bits, q.2 || r.approx)
              else q) (st.1, st.2.1) |>.1,
              (List.range xs.size).foldl (fun (q : Array UInt64 × Bool) i =>
              if (i / st.2.2) % 2 == 1 then
                let r := gc q.1[i / (2 * st.2.2) * (2 * st.2.2) + st.2.2 - 1]! q.1[i]!
                (q.1.set! i r.bits, q.2 || r.approx)
              else q) (st.1, st.2.1) |>.2, 2 * st.2.2)) : Id _) := by
            rw [h1]; rfl
          rw [hstep]
          exact ihl _
    have hfor : (forIn [0:xs.size] (xsC, false, 1) fun _ p =>
        if p.2.2 ≥ xs.size then (pure (.done (p.1, p.2.1, p.2.2)) : Id _)
        else do
          let q ← forIn [0:xs.size] (p.1, p.2.1) fun i q =>
            if (i / p.2.2) % 2 == 1 then
              let r := gc q.1[i / (2 * p.2.2) * (2 * p.2.2) + p.2.2 - 1]! q.1[i]!
              pure (.yield (q.1.set! i r.bits, q.2 || r.approx))
            else pure (.yield q)
          pure (.yield (q.1, q.2, 2 * p.2.2))) =
      (forIn (m := Id) (List.range' 0 xs.size 1) (xsC, false, 1) fun _ p =>
        if p.2.2 ≥ xs.size then (pure (.done p) : Id _)
        else
          let p' := (List.range xs.size).foldl (fun (q : Array UInt64 × Bool) i =>
            if (i / p.2.2) % 2 == 1 then
              let r := gc q.1[i / (2 * p.2.2) * (2 * p.2.2) + p.2.2 - 1]! q.1[i]!
              (q.1.set! i r.bits, q.2 || r.approx)
            else q) (p.1, p.2.1)
          (pure (.yield (p'.1, p'.2, 2 * p.2.2)) : Id _)) := by
      rw [houter, hcongr]
    exact congrArg (fun r => (r.1, r.2.1)) hfor
  rw [hsk]
  exact hl

private theorem nat_xor_lt_two_pow {m a b : Nat} (ha : a < 2 ^ m) (hb : b < 2 ^ m) : a ^^^ b < 2 ^ m := by
  have h := (BitVec.ofNat m a ^^^ BitVec.ofNat m b).isLt
  rwa [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

private theorem symButterflyStep_ok {k : FKind} {gs : Arg → Arg → SM Arg}
    {gc : UInt64 → UInt64 → Float.FRes}
    (hgc_ap : ∀ x y, (gc x y).approx = false)
    (hg : ∀ a b ss r ss', (gs a b).run ss = .ok (r, ss') → SLe ss ss' ∧
      ∀ e, Good e ss' → Int.u64 (r.val e.V k.bits) =
        (gc (Int.u64 (a.val e.V k.bits)) (Int.u64 (b.val e.V k.bits))).bits)
    {d : Nat} {v w' : Array Arg} {ss ss' : SS}
    (hpow : ∃ m, v.size = 2 ^ m) (hd : d < v.size)
    (h : (symButterflyStep gs d v).run ss = .ok (w', ss')) :
    SLe ss ss' ∧ w'.size = v.size ∧
    ∀ e, Good e ss' → ∀ vC : Array UInt64, vC.size = v.size →
      (∀ i < v.size, Int.u64 (v[i]!.val e.V k.bits) = vC[i]!) →
      let res := (List.range v.size).foldl (fun (p : Array UInt64 × Bool) i =>
        let r := gc vC[i]! vC[i ^^^ d]!
        (p.1.set! i r.bits, p.2 || r.approx)) (vC, false)
      res.1.size = v.size ∧ res.2 = false ∧
      ∀ i < v.size, Int.u64 (w'[i]!.val e.V k.bits) = res.1[i]! := by
  obtain ⟨m, hm⟩ := hpow
  unfold symButterflyStep at h
  have hfold := sm_foldlM_ok (List.range v.size)
    (fun xs acc s => acc.size = v.size ∧
      ∀ e, Good e s → ∀ vC : Array UInt64, vC.size = v.size →
        (∀ i < v.size, Int.u64 (v[i]!.val e.V k.bits) = vC[i]!) →
        let res := xs.foldl (fun (p : Array UInt64 × Bool) i =>
          let r := gc vC[i]! vC[i ^^^ d]!
          (p.1.set! i r.bits, p.2 || r.approx)) (vC, false)
        res.1.size = v.size ∧ res.2 = false ∧
        ∀ i < v.size, Int.u64 (acc[i]!.val e.V k.bits) = res.1[i]!)
    (fun xs i rest acc s acc1 s1 hxs hinv hst => by
      have hi_eq := range_elem hxs
      have hi_lt : i < v.size := by
        have := congrArg List.length hxs; simp at this; omega
      obtain ⟨hsz, hprev⟩ := hinv
      obtain ⟨r, s0, hr, hp⟩ := sm_bind_ok hst
      obtain ⟨rfl, rfl⟩ := sm_pure_ok hp
      obtain ⟨hle, hvr⟩ := hg _ _ _ _ _ hr
      refine ⟨hle, by rw [Array.set!, Array.size_setIfInBounds, hsz], fun e hge vC hvSz hvEq => ?_⟩
      obtain ⟨hrSz, hrAp, hrEq⟩ := hprev e (hge.mono hle) vC hvSz hvEq
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize hp0 : xs.foldl _ (vC, false) = p0 at hrSz hrAp hrEq ⊢
      refine ⟨by rw [Array.set!, Array.size_setIfInBounds, hrSz], by simp [hrAp, hgc_ap], fun j hj => ?_⟩
      have hj1 : j < (acc.set! i r).size := by rw [Array.set!, Array.size_setIfInBounds, hsz]; exact hj
      have hj2 : j < (p0.1.set! i (gc vC[i]! vC[i ^^^ d]!).bits).size := by
        rw [Array.set!, Array.size_setIfInBounds, hrSz]; exact hj
      rw [getElem!_pos _ j hj1, getElem!_pos _ j hj2]
      by_cases hji : i = j
      · subst hji
        simp only [Array.set!, Array.getElem_setIfInBounds_self]
        have hxor_lt : i ^^^ d < v.size := by
          rw [hm]; exact nat_xor_lt_two_pow (hm ▸ hi_lt) (hm ▸ hd)
        rw [hvr e hge, hvEq i hi_lt, hvEq (i ^^^ d) hxor_lt]
      · rw [show (acc.set! i r)[j]'hj1 = acc[j]'(by omega) by
          simp only [Array.set!, Array.getElem_setIfInBounds_ne (by omega : j < acc.size) hji]]
        rw [show (p0.1.set! i _)[j]'hj2 = p0.1[j]'(by omega) by
          simp only [Array.set!, Array.getElem_setIfInBounds_ne (by omega : j < p0.1.size) hji]]
        rw [← getElem!_pos acc j (by omega), ← getElem!_pos p0.1 j (by omega)]
        exact hrEq j hj)
    (List.range v.size) [] v ss w' ss' rfl
    ⟨rfl, fun _ _ vC hvSz hvEq => ⟨hvSz, rfl, hvEq⟩⟩ h
  exact hfold

private theorem symButterflyLoop_ok {k : FKind} {gs : Arg → Arg → SM Arg}
    {gc : UInt64 → UInt64 → Float.FRes}
    (hgc_ap : ∀ x y, (gc x y).approx = false)
    (hg : ∀ a b ss r ss', (gs a b).run ss = .ok (r, ss') → SLe ss ss' ∧
      ∀ e, Good e ss' → Int.u64 (r.val e.V k.bits) =
        (gc (Int.u64 (a.val e.V k.bits)) (Int.u64 (b.val e.V k.bits))).bits) :
    ∀ (fuel d : Nat) (v : Array Arg) (r : Arg) (ss ss' : SS),
      (∃ m, v.size = 2 ^ m) →
      (symButterflyLoop gs fuel d v).run ss = .ok (r, ss') →
      SLe ss ss' ∧
      ∀ e, Good e ss' → ∀ (vC : Array UInt64), vC.size = v.size →
        (∀ i < v.size, Int.u64 (v[i]!.val e.V k.bits) = vC[i]!) →
        let res := (forIn (m := Id) (List.range' 0 fuel 1) (vC, false, d) fun _ p =>
          if p.2.2 ≥ v.size then (pure (.done p) : Id _)
          else
            let p' := (List.range v.size).foldl (fun (q : Array UInt64 × Bool) i =>
              let r := gc p.1[i]! p.1[i ^^^ p.2.2]!
              (q.1.set! i r.bits, q.2 || r.approx)) (p.1, p.2.1)
            (pure (.yield (p'.1, p'.2, 2 * p.2.2)) : Id _)).run
        res.2.1 = false ∧ Int.u64 (r.val e.V k.bits) = res.1[0]!
  | 0, d, v, r, ss, ss', hpow, h => by
    have hpos : 0 < v.size := by obtain ⟨m, hm⟩ := hpow; rw [hm]; exact Nat.two_pow_pos m
    unfold symButterflyLoop at h
    obtain ⟨rfl, rfl⟩ := sm_pure_ok h
    exact ⟨SLe.refl _, fun _ _ vC _ hvEq => ⟨rfl, hvEq 0 hpos⟩⟩
  | fuel + 1, d, v, r, ss, ss', hpow, h => by
    have hpos : 0 < v.size := by obtain ⟨m, hm⟩ := hpow; rw [hm]; exact Nat.two_pow_pos m
    unfold symButterflyLoop at h
    by_cases hge : d ≥ v.size
    · simp only [hge, ↓reduceIte] at h
      obtain ⟨rfl, rfl⟩ := sm_pure_ok h
      refine ⟨SLe.refl _, fun _ _ vC _ hvEq => ?_⟩
      simp only [List.range'_succ, List.forIn_cons, hge, ↓reduceIte, pure, Id.run]
      exact ⟨rfl, hvEq 0 hpos⟩
    · simp only [hge, ↓reduceIte] at h
      obtain ⟨v1, s1, h1, h2⟩ := sm_bind_ok h
      obtain ⟨le1, hsz1, hst1⟩ := symButterflyStep_ok hgc_ap hg hpow (by omega) h1
      obtain ⟨le2, hst2⟩ := symButterflyLoop_ok hgc_ap hg fuel (2 * d) v1 r s1 ss'
        (by obtain ⟨m, hm⟩ := hpow; exact ⟨m, by omega⟩) h2
      refine ⟨le1.trans le2, fun e hge' vC hvSz hvEq => ?_⟩
      obtain ⟨h1Sz, h1Ap, h1Eq⟩ := hst1 e (hge'.mono le2) vC hvSz hvEq
      generalize hp1 : (List.range v.size).foldl _ (vC, false) = p1 at h1Sz h1Ap h1Eq
      have h2res := hst2 e hge' p1.1 (h1Sz.trans hsz1.symm) (fun i hi => h1Eq i (by omega))
      have hshift : ∀ (l1 l2 : List Nat) (st : Array UInt64 × Bool × Nat),
          l1.length = l2.length →
          (forIn (m := Id) l1 st fun _ p =>
            if p.2.2 ≥ v.size then (pure (.done p) : Id _)
            else
              let p' := (List.range v.size).foldl (fun (q : Array UInt64 × Bool) i =>
                let r := gc p.1[i]! p.1[i ^^^ p.2.2]!
                (q.1.set! i r.bits, q.2 || r.approx)) (p.1, p.2.1)
              (pure (.yield (p'.1, p'.2, 2 * p.2.2)) : Id _)) =
          (forIn (m := Id) l2 st fun _ p =>
            if p.2.2 ≥ v.size then (pure (.done p) : Id _)
            else
              let p' := (List.range v.size).foldl (fun (q : Array UInt64 × Bool) i =>
                let r := gc p.1[i]! p.1[i ^^^ p.2.2]!
                (q.1.set! i r.bits, q.2 || r.approx)) (p.1, p.2.1)
              (pure (.yield (p'.1, p'.2, 2 * p.2.2)) : Id _)) := by
        intro l1; induction l1 with
        | nil => intro l2 st hl; cases l2 with | nil => rfl | cons => simp at hl
        | cons _ l1 ih =>
          intro l2 st hl; cases l2 with
          | nil => simp at hl
          | cons _ l2 =>
            simp only [List.forIn_cons]
            split
            · rfl
            · exact ih l2 _ (Nat.succ.inj hl)
      have hstep : (forIn (m := Id) (List.range' 0 (fuel + 1) 1) (vC, false, d) fun _ p =>
          if p.2.2 ≥ v.size then (pure (.done p) : Id _)
          else
            let p' := (List.range v.size).foldl (fun (q : Array UInt64 × Bool) i =>
              let r := gc p.1[i]! p.1[i ^^^ p.2.2]!
              (q.1.set! i r.bits, q.2 || r.approx)) (p.1, p.2.1)
            (pure (.yield (p'.1, p'.2, 2 * p.2.2)) : Id _)).run =
        (forIn (m := Id) (List.range' 1 fuel 1) (p1.1, false, 2 * d) fun _ p =>
          if p.2.2 ≥ v.size then (pure (.done p) : Id _)
          else
            let p' := (List.range v.size).foldl (fun (q : Array UInt64 × Bool) i =>
              let r := gc p.1[i]! p.1[i ^^^ p.2.2]!
              (q.1.set! i r.bits, q.2 || r.approx)) (p.1, p.2.1)
            (pure (.yield (p'.1, p'.2, 2 * p.2.2)) : Id _)).run := by
        rw [List.range'_succ, List.forIn_cons]
        simp only [hge, ↓reduceIte, hp1, h1Ap, Nat.zero_add]; rfl
      have hsh := congrArg Id.run (hshift (List.range' 1 fuel 1) (List.range' 0 fuel 1) (p1.1, false, 2 * d) (by simp))
      dsimp only
      rw [hstep, hsh]
      rw [hsz1] at h2res
      exact h2res

private theorem symButterfly_ok {k : FKind} {gs : Arg → Arg → SM Arg}
    {gc : UInt64 → UInt64 → Float.FRes}
    (hgc_ap : ∀ x y, (gc x y).approx = false)
    (hg : ∀ a b ss r ss', (gs a b).run ss = .ok (r, ss') → SLe ss ss' ∧
      ∀ e, Good e ss' → Int.u64 (r.val e.V k.bits) =
        (gc (Int.u64 (a.val e.V k.bits)) (Int.u64 (b.val e.V k.bits))).bits)
    {xs : Array Arg} (hpow : ∃ m, xs.size = 2 ^ m) {r : Arg} {ss ss' : SS}
    (h : (symButterfly gs xs).run ss = .ok (r, ss')) :
    SLe ss ss' ∧
    ∀ e, Good e ss' → ∀ xsC : Array UInt64, xsC.size = xs.size →
      (∀ i < xs.size, Int.u64 (xs[i]!.val e.V k.bits) = xsC[i]!) →
      (butterfly gc xsC).2 = false ∧ Int.u64 (r.val e.V k.bits) = (butterfly gc xsC).1 := by
  obtain ⟨hle, hloop⟩ := symButterflyLoop_ok hgc_ap hg xs.size 1 xs r ss ss' hpow h
  refine ⟨hle, fun e hge xsC hvSz hvEq => ?_⟩
  have hl := hloop e hge xsC hvSz hvEq
  have hbt : butterfly gc xsC =
      let res := (forIn (m := Id) (List.range' 0 xs.size 1) (xsC, false, 1) fun _ p =>
        if p.2.2 ≥ xs.size then (pure (.done p) : Id _)
        else
          let p' := (List.range xs.size).foldl (fun (q : Array UInt64 × Bool) i =>
            let r := gc p.1[i]! p.1[i ^^^ p.2.2]!
            (q.1.set! i r.bits, q.2 || r.approx)) (p.1, p.2.1)
          (pure (.yield (p'.1, p'.2, 2 * p.2.2)) : Id _)).run
      (res.1[0]!, res.2.1) := by
    unfold butterfly
    simp only [Id.run, hvSz]
    have houter := Std.Legacy.Range.forIn_eq_forIn_range' (m := Id) (r := [0:xs.size])
      (init := (xsC, false, 1))
      (f := fun _ p =>
        if p.2.2 ≥ xs.size then (pure (.done (p.1, p.2.1, p.2.2)) : Id _)
        else do
          let q ← forIn [0:xs.size] (p.2.1, p.1) fun i q =>
            let r := gc p.1[i]! p.1[i ^^^ p.2.2]!
            pure (.yield (q.1 || r.approx, q.2.set! i r.bits))
          pure (.yield (q.2, q.1, 2 * p.2.2)))
    simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] at houter
    have hinner : ∀ (d : Nat) (v0 : Array UInt64) (q0 : Array UInt64 × Bool),
        (forIn (m := Id) [0:xs.size] (q0.2, q0.1) fun i q =>
          let r := gc v0[i]! v0[i ^^^ d]!
          (pure (.yield (q.1 || r.approx, q.2.set! i r.bits)) : Id _)) =
        let res := (List.range xs.size).foldl (fun (q : Array UInt64 × Bool) i =>
          let r := gc v0[i]! v0[i ^^^ d]!
          (q.1.set! i r.bits, q.2 || r.approx)) q0
        (res.2, res.1) := by
      intro d v0 q0
      have hi := forIn_range'_id xs.size (fun i (q : Bool × Array UInt64) =>
        let r := gc v0[i]! v0[i ^^^ d]!
        (q.1 || r.approx, q.2.set! i r.bits)) (q0.2, q0.1)
      have hswap : ∀ (l : List Nat) (st : Array UInt64 × Bool),
          l.foldl (fun (q : Bool × Array UInt64) i =>
            let r := gc v0[i]! v0[i ^^^ d]!
            (q.1 || r.approx, q.2.set! i r.bits)) (st.2, st.1) =
          let res := l.foldl (fun (q : Array UInt64 × Bool) i =>
            let r := gc v0[i]! v0[i ^^^ d]!
            (q.1.set! i r.bits, q.2 || r.approx)) st
          (res.2, res.1) := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons x l ih =>
          intro st
          exact ih (st.1.set! x (gc v0[x]! v0[x ^^^ d]!).bits, st.2 || (gc v0[x]! v0[x ^^^ d]!).approx)
      exact hi.trans (hswap (List.range xs.size) q0)
    have hcongr : ∀ (l : List Nat) (st : Array UInt64 × Bool × Nat),
        (forIn (m := Id) l st fun _ p =>
          if p.2.2 ≥ xs.size then (pure (.done (p.1, p.2.1, p.2.2)) : Id _)
          else do
            let q ← forIn [0:xs.size] (p.2.1, p.1) fun i q =>
              let r := gc p.1[i]! p.1[i ^^^ p.2.2]!
              pure (.yield (q.1 || r.approx, q.2.set! i r.bits))
            pure (.yield (q.2, q.1, 2 * p.2.2))) =
        (forIn (m := Id) l st fun _ p =>
          if p.2.2 ≥ xs.size then (pure (.done p) : Id _)
          else
            let p' := (List.range xs.size).foldl (fun (q : Array UInt64 × Bool) i =>
              let r := gc p.1[i]! p.1[i ^^^ p.2.2]!
              (q.1.set! i r.bits, q.2 || r.approx)) (p.1, p.2.1)
            (pure (.yield (p'.1, p'.2, 2 * p.2.2)) : Id _)) := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons _ l ihl =>
        intro st
        simp only [List.forIn_cons]
        split
        · rfl
        · have h1 := hinner st.2.2 st.1 (st.1, st.2.1)
          have hstep : (do
              let q ← forIn (m := Id) [0:xs.size] (st.2.1, st.1) fun i q =>
                let r := gc st.1[i]! st.1[i ^^^ st.2.2]!
                (pure (ForInStep.yield (q.1 || r.approx, q.2.set! i r.bits)) : Id _)
              (pure (ForInStep.yield (q.2, q.1, 2 * st.2.2)) : Id _)) =
            (pure (ForInStep.yield ((List.range xs.size).foldl (fun (q : Array UInt64 × Bool) i =>
              let r := gc st.1[i]! st.1[i ^^^ st.2.2]!
              (q.1.set! i r.bits, q.2 || r.approx)) (st.1, st.2.1) |>.1,
              (List.range xs.size).foldl (fun (q : Array UInt64 × Bool) i =>
              let r := gc st.1[i]! st.1[i ^^^ st.2.2]!
              (q.1.set! i r.bits, q.2 || r.approx)) (st.1, st.2.1) |>.2, 2 * st.2.2)) : Id _) := by
            rw [h1]; rfl
          rw [hstep]
          exact ihl _
    have hfor : (forIn (m := Id) [0:xs.size] (xsC, false, 1) fun _ p =>
        if p.2.2 ≥ xs.size then (pure (.done (p.1, p.2.1, p.2.2)) : Id _)
        else do
          let q ← forIn [0:xs.size] (p.2.1, p.1) fun i q =>
            let r := gc p.1[i]! p.1[i ^^^ p.2.2]!
            pure (.yield (q.1 || r.approx, q.2.set! i r.bits))
          pure (.yield (q.2, q.1, 2 * p.2.2))) =
      (forIn (m := Id) (List.range' 0 xs.size 1) (xsC, false, 1) fun _ p =>
        if p.2.2 ≥ xs.size then (pure (.done p) : Id _)
        else
          let p' := (List.range xs.size).foldl (fun (q : Array UInt64 × Bool) i =>
            let r := gc p.1[i]! p.1[i ^^^ p.2.2]!
            (q.1.set! i r.bits, q.2 || r.approx)) (p.1, p.2.1)
          (pure (.yield (p'.1, p'.2, 2 * p.2.2)) : Id _)) := by
      rw [houter, hcongr]
    exact congrArg (fun r => (r.1[0]!, r.2.1)) hfor
  rw [hbt]
  exact hl

private theorem symFloatCol_minmax_ok {op : RedOp} {k : FKind} {ftz : Bool}
    {gs : Arg → Arg → SM Arg} {gc : UInt64 → UInt64 → Float.FRes} {idn : UInt64}
    {xs rs : Array Arg} {ss ss' : SS}
    (hk : k ≠ .double) (hkd : (k == .double) = false) (hk64 : k.bits ≤ 64)
    (hidn_lt : idn.toNat < 2 ^ k.bits) (hfopC : fop op k ftz = some (gc, idn))
    (hop : op = .min ∨ op = .max)
    (hgs : ∀ a b ss r ss', (gs a b).run ss = .ok (r, ss') → SLe ss ss' ∧
      ∀ e, Good e ss' → Int.u64 (r.val e.V k.bits) =
        (gc (Int.u64 (a.val e.V k.bits)) (Int.u64 (b.val e.V k.bits))).bits)
    (h : (do let r ← xs.toList.foldlM gs (.imm idn.toNat); pure (Array.replicate xs.size r)).run ss = .ok (rs, ss')) :
    k ≠ .double ∧ SLe ss ss' ∧ rs.size = xs.size ∧
    ∀ e, Good e ss' → ∀ xsC : Array UInt64, xsC.size = xs.size →
      (∀ i < xs.size, Int.u64 (xs[i]!.val e.V k.bits) = xsC[i]!) →
      ∃ rsC : Array UInt64, floatCol op k ftz none xsC = .ok (rsC, false) ∧
        rsC.size = xs.size ∧
        ∀ i < xs.size, Int.u64 (rs[i]!.val e.V k.bits) = rsC[i]! := by
  obtain ⟨r, s1, h1, h2⟩ := sm_bind_ok h
  obtain ⟨rfl, rfl⟩ := sm_pure_ok h2
  have hfold := sm_foldlM_ok xs.toList
    (fun done acc s => ∀ e, Good e s → ∀ xsC : Array UInt64, xsC.size = xs.size →
      (∀ i < xs.size, Int.u64 (xs[i]!.val e.V k.bits) = xsC[i]!) →
      Int.u64 (acc.val e.V k.bits) =
        (xsC.toList.take done.length).foldl (fun a b => (gc a b).bits) idn)
    (fun done x rest acc s acc1 s1 hdone hinv hst => by
      obtain ⟨hle, hvr⟩ := hgs acc x s acc1 s1 hst
      refine ⟨hle, fun e hge xsC hvSz hvEq => ?_⟩
      have hlen : done.length < xs.size := by
        have := congrArg List.length hdone; simp at this; omega
      have hx_eq : x = xs[done.length]! := by
        have := congrArg (fun l => l[done.length]?) hdone
        simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero] at this
        rw [getElem!_pos xs done.length hlen]
        simpa [Array.getElem?_toList, Array.getElem?_eq_getElem hlen] using this
      have htake : xsC.toList.take (done.length + 1) =
          xsC.toList.take done.length ++ [xsC[done.length]!] := by
        rw [List.take_add_one, getElem!_pos xsC done.length (by omega)]
        simp [Array.getElem?_toList, Array.getElem?_eq_getElem (by omega : done.length < xsC.size)]
      simp only [List.length_append, List.length_cons, List.length_nil]
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, hvr e hge,
        hinv e (hge.mono hle) xsC hvSz hvEq, hx_eq, hvEq done.length hlen])
    xs.toList [] (.imm idn.toNat) ss r ss' rfl
    (fun e _ _ _ _ => u64_of_imm_lt hk64 idn hidn_lt e.V) h1
  obtain ⟨hle, hres⟩ := hfold
  refine ⟨hk, hle, by simp, fun e hge xsC hvSz hvEq => ?_⟩
  refine ⟨Array.replicate xsC.size (xsC.foldl (fun a b => (gc a b).bits) idn), ?_,
    by simp [hvSz], fun i hi => ?_⟩
  · rcases hop with rfl | rfl <;> (unfold floatCol; simp only [hfopC, hkd, Bool.false_and]; rfl)
  · have hr := hres e hge xsC hvSz hvEq
    have hfold_eq : (xsC.toList.take xs.toList.length).foldl (fun a b => (gc a b).bits) idn =
        xsC.foldl (fun a b => (gc a b).bits) idn := by
      have htake : xsC.toList.take xs.toList.length = xsC.toList := by
        rw [List.take_of_length_le]; simp [hvSz]
      rw [htake]; rcases xsC with ⟨lC⟩; simp [List.foldl_toArray']
    simp only [List.nil_append] at hr
    rw [hfold_eq] at hr
    rw [getElem!_pos _ i (by simp; exact hi), getElem!_pos _ i (by simp [hvSz]; exact hi)]
    simp [hr]

private theorem symFloatCol_butterfly_ok {op : RedOp} {k : FKind} {ftz : Bool}
    {gs : Arg → Arg → SM Arg} {gc : UInt64 → UInt64 → Float.FRes} {idn : UInt64}
    {xs rs : Array Arg} (hpow : ∃ m, xs.size = 2 ^ m) {ss ss' : SS}
    (hk : k ≠ .double) (hfopC : fop op k ftz = some (gc, idn))
    (hgc_ap : ∀ x y, (gc x y).approx = false)
    (hop : op ≠ .min ∧ op ≠ .max)
    (hgs : ∀ a b ss r ss', (gs a b).run ss = .ok (r, ss') → SLe ss ss' ∧
      ∀ e, Good e ss' → Int.u64 (r.val e.V k.bits) =
        (gc (Int.u64 (a.val e.V k.bits)) (Int.u64 (b.val e.V k.bits))).bits)
    (h : (do let r ← symButterfly gs xs; pure (Array.replicate xs.size r)).run ss = .ok (rs, ss')) :
    k ≠ .double ∧ SLe ss ss' ∧ rs.size = xs.size ∧
    ∀ e, Good e ss' → ∀ xsC : Array UInt64, xsC.size = xs.size →
      (∀ i < xs.size, Int.u64 (xs[i]!.val e.V k.bits) = xsC[i]!) →
      ∃ rsC : Array UInt64, floatCol op k ftz none xsC = .ok (rsC, false) ∧
        rsC.size = xs.size ∧
        ∀ i < xs.size, Int.u64 (rs[i]!.val e.V k.bits) = rsC[i]! := by
  obtain ⟨r, s1, h1, h2⟩ := sm_bind_ok h
  obtain ⟨rfl, rfl⟩ := sm_pure_ok h2
  obtain ⟨hle, hbt⟩ := symButterfly_ok hgc_ap hgs hpow h1
  refine ⟨hk, hle, by simp, fun e hge xsC hvSz hvEq => ?_⟩
  obtain ⟨hap, hval⟩ := hbt e hge xsC hvSz hvEq
  refine ⟨Array.replicate xsC.size (butterfly gc xsC).1, ?_, by simp [hvSz], fun i hi => ?_⟩
  · cases op with
    | min => exact absurd rfl hop.1
    | max => exact absurd rfl hop.2
    | sum | product | and | or | xor => unfold floatCol; simp only [hfopC, hap]; rfl
  · rw [getElem!_pos _ i (by simp; exact hi), getElem!_pos _ i (by simp [hvSz]; exact hi)]
    simp [hval]

private theorem symFloatCol_scan_ok {op : RedOp} {k : FKind} {ftz incl : Bool}
    {gs : Arg → Arg → SM Arg} {gc : UInt64 → UInt64 → Float.FRes} {idn : UInt64}
    {xs rs : Array Arg} {ss ss' : SS}
    (hk : k ≠ .double) (hk64 : k.bits ≤ 64)
    (hidn_lt : idn.toNat < 2 ^ k.bits) (hfopC : fop op k ftz = some (gc, idn))
    (hgc_ap : ∀ x y, (gc x y).approx = false)
    (hgs : ∀ a b ss r ss', (gs a b).run ss = .ok (r, ss') → SLe ss ss' ∧
      ∀ e, Good e ss' → Int.u64 (r.val e.V k.bits) =
        (gc (Int.u64 (a.val e.V k.bits)) (Int.u64 (b.val e.V k.bits))).bits)
    (h : (do
      let sk ← symSklansky gs xs
      let excl ← (List.range xs.size).mapM fun i =>
        if i == 0 then pure (.imm idn.toNat)
        else if ftz && (k == .float || k == .bfloat) then opq (.fflush k) sk[i - 1]!
        else pure sk[i - 1]!
      if !incl then pure excl.toArray
      else do
        let rsL ← (List.range xs.size).mapM fun i => gs excl.toArray[i]! xs[i]!
        pure rsL.toArray : SM (Array Arg)).run ss = .ok (rs, ss')) :
    k ≠ .double ∧ SLe ss ss' ∧ rs.size = xs.size ∧
    ∀ e, Good e ss' → ∀ xsC : Array UInt64, xsC.size = xs.size →
      (∀ i < xs.size, Int.u64 (xs[i]!.val e.V k.bits) = xsC[i]!) →
      ∃ rsC : Array UInt64, floatCol op k ftz (some incl) xsC = .ok (rsC, false) ∧
        rsC.size = xs.size ∧
        ∀ i < xs.size, Int.u64 (rs[i]!.val e.V k.bits) = rsC[i]! := by
  obtain ⟨sk, s1, h1, h2⟩ := sm_bind_ok h
  obtain ⟨excl, s2, h3, h4⟩ := sm_bind_ok h2
  obtain ⟨le1, hskSz, hsk⟩ := symSklansky_ok hgc_ap hgs h1
  let fz := ftz && (k == .float || k == .bfloat)
  obtain ⟨le2, hexclLen, hexcl⟩ := sm_mapM_ok h3
    (fun i a s => ∀ e, Good e s → ∀ xsC : Array UInt64, xsC.size = xs.size →
      (∀ j < xs.size, Int.u64 (xs[j]!.val e.V k.bits) = xsC[j]!) →
      Int.u64 (a.val e.V k.bits) =
        if i == 0 then idn
        else let v := (sklansky gc xsC).1[i - 1]!; if fz then Float.flush k v else v)
    (fun _ _ _ _ hp hle e hge => hp e (hge.mono hle))
    (fun i hi s0 a s' hle0 hm => by
      have hi_lt : i < xs.size := List.mem_range.mp hi
      by_cases hi0 : (i == 0) = true
      · simp only [hi0, ↓reduceIte] at hm
        obtain ⟨rfl, rfl⟩ := sm_pure_ok hm
        exact ⟨SLe.refl _, fun e _ _ _ _ => by simp only [hi0, ↓reduceIte]; exact u64_of_imm_lt hk64 idn hidn_lt e.V⟩
      · have hi0f : (i == 0) = false := by cases h0 : (i == 0) <;> simp_all
        have hi_pos : 0 < i := by cases i with | zero => simp at hi0f | succ _ => exact Nat.zero_lt_succ _
        simp only [hi0f, Bool.false_eq_true, ↓reduceIte] at hm
        by_cases hfz : (ftz && (k == .float || k == .bfloat)) = true
        · simp only [hfz, ↓reduceIte] at hm
          obtain ⟨hf, hob⟩ := sm_liftD_ok hm
          obtain ⟨hs, hv⟩ := FloatBV.opq_val hf
          refine ⟨⟨hs, fun x hx => hob ▸ hx⟩, fun e hge xsC hvSz hvEq => ?_⟩
          have hsk_res := hsk e (hge.mono (hle0.trans ⟨hs, fun x hx => hob ▸ hx⟩)) xsC hvSz hvEq
          have hv' := hv e.V e.m0 e.mf hge.1
          have heq := u64_opq_eq (o := .fflush k) hk64 hk64 hk64 hk64 hv'
          simp only [Opq.width, Opq.evalA, Opq.argWidth, Opq.eval, u64_eq_ofNat_toNat hk64] at heq
          simp only [hi0f, Bool.false_eq_true, ↓reduceIte, fz, hfz]
          rw [heq, hsk_res.2.2 (i - 1) (by omega)]
        · have hfzf : (ftz && (k == .float || k == .bfloat)) = false := by
            cases h0 : (ftz && (k == .float || k == .bfloat)) <;> simp_all
          simp only [hfzf, Bool.false_eq_true, ↓reduceIte] at hm
          obtain ⟨rfl, rfl⟩ := sm_pure_ok hm
          refine ⟨SLe.refl _, fun e hge xsC hvSz hvEq => ?_⟩
          have hsk_res := hsk e (hge.mono hle0) xsC hvSz hvEq
          simp only [hi0f, Bool.false_eq_true, ↓reduceIte, fz, hfzf]
          exact hsk_res.2.2 (i - 1) (by omega))
  have hexclSz : excl.toArray.size = xs.size := by simpa using hexclLen
  cases incl with
  | false =>
    simp only [Bool.not_false, ↓reduceIte] at h4
    obtain ⟨rfl, rfl⟩ := sm_pure_ok h4
    refine ⟨hk, le1.trans le2, hexclSz, fun e hge xsC hvSz hvEq => ?_⟩
    have hsk_res := hsk e (hge.mono le2) xsC hvSz hvEq
    let exclC := (Array.range xsC.size).map fun i =>
      if i == 0 then idn
      else let v := (sklansky gc xsC).1[i - 1]!; if fz then Float.flush k v else v
    refine ⟨exclC, ?_, by simp [exclC, hvSz], fun i hi => ?_⟩
    · unfold floatCol; simp only [hfopC, hsk_res.2.1]; rfl
    · have h1i := hexcl i (by simp at hexclLen; omega) (by simp; exact hi) e hge xsC hvSz hvEq
      simp only [List.getElem_range] at h1i
      rw [getElem!_pos excl.toArray i (by omega), getElem!_pos exclC i (by simp [exclC, hvSz]; exact hi)]
      simpa [exclC, hvSz] using h1i
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h4
    obtain ⟨rsL, s3, h5, h6⟩ := sm_bind_ok h4
    obtain ⟨rfl, rfl⟩ := sm_pure_ok h6
    obtain ⟨le3, hrsLen, hrs⟩ := sm_mapM_ok h5
      (fun i a s => ∀ e, Good e s → ∀ xsC : Array UInt64, xsC.size = xs.size →
        (∀ j < xs.size, Int.u64 (xs[j]!.val e.V k.bits) = xsC[j]!) →
        let excl_i := if i == 0 then idn
          else let v := (sklansky gc xsC).1[i - 1]!; if fz then Float.flush k v else v
        Int.u64 (a.val e.V k.bits) = (gc excl_i xsC[i]!).bits)
      (fun _ _ _ _ hp hle e hge => hp e (hge.mono hle))
      (fun i hi s0 a s' hle0 hm => by
        have hi_lt : i < xs.size := List.mem_range.mp hi
        obtain ⟨hle, hvr⟩ := hgs _ _ _ _ _ hm
        refine ⟨hle, fun e hge xsC hvSz hvEq => ?_⟩
        have h1i := hexcl i (by simp at hexclLen; omega) (by simp; exact hi_lt)
          e (hge.mono (hle0.trans hle)) xsC hvSz hvEq
        simp only [List.getElem_range] at h1i
        rw [hvr e hge, getElem!_pos excl.toArray i (by omega), List.getElem_toArray, h1i, hvEq i hi_lt])
    refine ⟨hk, (le1.trans le2).trans le3, by simpa using hrsLen, fun e hge xsC hvSz hvEq => ?_⟩
    have hsk_res := hsk e (hge.mono (le2.trans le3)) xsC hvSz hvEq
    let exclC := (Array.range xsC.size).map fun i =>
      if i == 0 then idn
      else let v := (sklansky gc xsC).1[i - 1]!; if fz then Float.flush k v else v
    let rsC0 := (Array.range xsC.size).map fun i => gc exclC[i]! xsC[i]!
    have hany : rsC0.any (·.approx) = false := by
      rw [Array.any_eq_false]
      intro i hi
      simp only [rsC0, Array.size_map, Array.size_range] at hi
      simp only [rsC0, Array.getElem_map, Array.getElem_range]
      simp [hgc_ap]
    refine ⟨rsC0.map (·.bits), ?_, by simp [rsC0, hvSz], fun i hi => ?_⟩
    · unfold floatCol
      simp only [hfopC, hsk_res.2.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Bool.false_or, exclC, rsC0, hany, fz, pure, Except.pure]
    · have hri := hrs i (by simp at hrsLen; omega) (by simp; exact hi) e hge xsC hvSz hvEq
      simp only [List.getElem_range] at hri
      rw [getElem!_pos rsL.toArray i (by simp [hrsLen]; exact hi),
        getElem!_pos (rsC0.map (·.bits)) i (by simp [rsC0, hvSz]; exact hi)]
      simp only [List.getElem_toArray, Array.getElem_map, rsC0, Array.getElem_range]
      rw [getElem!_pos exclC i (by simp [exclC, hvSz]; exact hi)]
      simpa [exclC, hvSz] using hri

theorem symFloatCol_ok {op : RedOp} {k : FKind} {ftz : Bool} {scan : Option Bool}
    {xs rs : Array Arg} (hpow : ∃ m, xs.size = 2 ^ m) {ss ss' : SS}
    (h : (symFloatCol op k ftz scan xs).run ss = .ok (rs, ss')) :
    k ≠ .double ∧ SLe ss ss' ∧ rs.size = xs.size ∧
    ∀ e, Good e ss' → ∀ xsC : Array UInt64, xsC.size = xs.size →
      (∀ i < xs.size, Int.u64 (xs[i]!.val e.V k.bits) = xsC[i]!) →
      ∃ rsC : Array UInt64, floatCol op k ftz scan xsC = .ok (rsC, false) ∧
        rsC.size = xs.size ∧
        ∀ i < xs.size, Int.u64 (rs[i]!.val e.V k.bits) = rsC[i]! := by
  unfold symFloatCol at h
  cases hkd : (k == .double) with
  | true =>
    simp only [hkd, ↓reduceIte] at h
    obtain ⟨_, _, h1, _⟩ := sm_bind_ok h
    exact (sm_unsup_ok h1).elim
  | false =>
    simp only [hkd, Bool.false_eq_true, ↓reduceIte] at h
    have hk : k ≠ .double := by intro he; rw [he] at hkd; simp at hkd
    have hk64 : k.bits ≤ 64 := fkind_bits_le k
    cases hfop : symFop op k ftz with
    | none => rw [hfop] at h; exact (sm_unsup_ok h).elim
    | some p =>
      obtain ⟨gs, idn⟩ := p
      rw [hfop] at h; dsimp only at h
      obtain ⟨hidn_lt, gc, hfopC, hgc_ap, hgs⟩ := symFop_ok hk hfop
      cases scan with
      | none =>
        cases op with
        | min => exact symFloatCol_minmax_ok hk hkd hk64 hidn_lt hfopC (.inl rfl) hgs h
        | max => exact symFloatCol_minmax_ok hk hkd hk64 hidn_lt hfopC (.inr rfl) hgs h
        | sum | product | and | or | xor =>
          exact symFloatCol_butterfly_ok hpow hk hfopC hgc_ap ⟨by decide, by decide⟩ hgs h
      | some incl =>
        exact symFloatCol_scan_ok hk hk64 hidn_lt hfopC hgc_ap hgs h

/-! ## `symColumn` and `symReduceGroup` -/

private theorem forIn_range_except {α : Type} (n : Nat) (f : Nat → α → R α) (a : α) :
    (forIn [0:n] a fun i acc => do pure (.yield (← f i acc))) =
      (List.range n).foldlM (fun acc i => f i acc) a := by
  have h := Std.Legacy.Range.forIn_eq_forIn_range' (m := R) (r := [0:n]) (init := a)
    (f := fun i acc => do pure (.yield (← f i acc)))
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] at h
  rw [h, ← List.range_eq_range']
  have aux : ∀ (l : List Nat) (acc : α),
      (forIn (m := R) l acc fun i acc => do pure (.yield (← f i acc))) =
        l.foldlM (fun acc i => f i acc) acc := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons x l ih =>
      intro acc
      simp only [List.forIn_cons, List.foldlM_cons, bind, Except.bind]
      cases f x acc with
      | error e => rfl
      | ok acc' => exact ih acc'
  exact aux (List.range n) a

theorem forIn_range_except_eq {α : Type} (n : Nat)
    (g : Nat → α → R (ForInStep α)) (f : Nat → α → R α) (a : α)
    (h : ∀ i acc, g i acc = (f i acc >>= fun a' => pure (.yield a'))) :
    forIn (m := R) [0:n] a g = (List.range n).foldlM (fun acc i => f i acc) a := by
  rw [← forIn_range_except]
  congr 1; funext i acc; exact h i acc

theorem forIn_list_except {α β : Type} (l : List α) (f : α → β → R β) (b : β) :
    (forIn (m := R) l b fun x acc => do pure (.yield (← f x acc))) =
      l.foldlM (fun acc x => f x acc) b := by
  induction l generalizing b with
  | nil => rfl
  | cons x l ih =>
    simp only [List.forIn_cons, List.foldlM_cons, bind, Except.bind]
    cases f x b with
    | error e => rfl
    | ok b' => exact ih b'

theorem symColumn_ok {op : RedOp} {s ftz : Bool} {scan : Option Bool} {t : Ty}
    {xs : Array (Option SV)} (hpow : ∃ m, xs.size = 2 ^ m) {rs : Array SV} {ss ss' : SS}
    (h : (symColumn op s ftz scan t xs).run ss = .ok (rs, ss')) :
    SLe ss ss' ∧ rs.size = xs.size ∧
    ∀ e, Good e ss' → ∀ xsC : Array (Option Val), xsC.size = xs.size →
      (∀ i < xs.size, OptSVOK e.V xs[i]! xsC[i]!) →
      ∃ resC : Array (Val × Bool), column op s ftz scan t xsC = .ok resC ∧
        resC.size = xs.size ∧
        ∀ i < xs.size, SVOK e.V rs[i]! resC[i]!.1 ∧ resC[i]!.2 = false := by
  have hpos : 0 < xs.size := by obtain ⟨m, hm⟩ := hpow; rw [hm]; exact Nat.two_pow_pos m
  unfold symColumn at h
  cases t with
  | int w =>
    dsimp only at h
    cases hokw : okW w with
    | false =>
      simp only [hokw, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, _, h1, _⟩ := sm_bind_ok h; exact (sm_unsup_ok h1).elim
    | true =>
      simp only [hokw, ↓reduceIte, bind, pure_bind] at h
      have hokw' := hokw
      simp only [okW, Bool.and_eq_true, decide_eq_true_eq] at hokw'
      obtain ⟨hw0, hw64⟩ := hokw'
      let idn := identInt op s w
      have hidn_lt : idn.toNat < 2 ^ w := identInt_lt op s hw0 hw64
      obtain ⟨bs, s1, h1, h2⟩ := sm_bind_ok h
      obtain ⟨le1, hbsLen, hbs⟩ := sm_mapM_ok h1
        (fun opt a _ => ∀ (e : SEnv) (oc : Option Val), OptSVOK e.V opt oc →
          (oc = none ∧ a = .imm idn.toNat) ∨
          (∃ b, oc = some (.int w b) ∧ Int.u64 (a.val e.V w) = b))
        (fun _ _ _ _ hp _ => hp)
        (fun opt _ s0 a s' _ hm => by
          cases opt with
          | none =>
            obtain ⟨rfl, rfl⟩ := sm_pure_ok hm
            refine ⟨SLe.refl _, fun e oc hoc => ?_⟩
            cases oc with | none => exact .inl ⟨rfl, rfl⟩ | some _ => exact hoc.elim
          | some sv =>
            cases sv with
            | int w' a' =>
              dsimp only at hm
              cases hweq : (w' == w) with
              | false =>
                simp only [hweq, Bool.false_eq_true, ↓reduceIte] at hm
                obtain ⟨_, _, h1', _⟩ := sm_bind_ok hm; exact (sm_unsup_ok h1').elim
              | true =>
                simp only [hweq, ↓reduceIte, bind, pure_bind] at hm
                have hw' : w' = w := beq_iff_eq.mp hweq; subst hw'
                obtain ⟨rfl, rfl⟩ := sm_pure_ok hm
                refine ⟨SLe.refl _, fun e oc hoc => ?_⟩
                cases oc with
                | none => exact hoc.elim
                | some vc =>
                  have hvc : vc = .int w' (Int.u64 (Arg.val e.V w' a)) := hoc
                  exact .inr ⟨_, congrArg some hvc, rfl⟩
            | flt _ _ | ptr _ _ _ | vec _ | agg _ | unset => exact (sm_unsup_ok hm).elim)
      have hbsLen' : bs.length = xs.size := by simpa using hbsLen
      -- Prove the concrete column loop fills `bsC` matching `bs` with `poisonAt = none`, `undefAt = none`
      have hcol_loop : ∀ (e : SEnv) (xsC : Array (Option Val)), xsC.size = xs.size →
          (∀ i < xs.size, OptSVOK e.V xs[i]! xsC[i]!) →
          ∃ bsC : Array UInt64,
            (List.range xsC.size).foldlM (fun (st : Array UInt64 × Option Nat × Option Nat) i =>
              match xsC[i]! with
              | none => (pure st : R _)
              | some (.poison _) => pure (st.1, st.2.1 <|> some i, st.2.2)
              | some (.undef _) => pure (st.1.set! i 0, st.2.1, st.2.2 <|> some i)
              | some (.int w' b) =>
                if w' = w then pure (st.1.set! i b, st.2.1, st.2.2)
                else throw (.unsupported "SIMD reduction of mixed widths")
              | some _ => throw (.unsupported "SIMD reduction operand"))
              (Array.replicate xsC.size idn, none, none) =
              Except.ok (bsC, none, none) ∧
            bsC.size = xs.size ∧
            ∀ i < xs.size, Int.u64 (bs[i]!.val e.V w) = bsC[i]! := by
        intro e xsC hxSz hxOK
        have hstep_ok : ∀ i < xs.size,
            (xsC[i]! = none ∧ Int.u64 (bs[i]!.val e.V w) = idn) ∨
            (∃ b, xsC[i]! = some (.int w b) ∧ Int.u64 (bs[i]!.val e.V w) = b) := by
          intro i hi
          have hbi := hbs i (by omega) (by simp; exact hi) e xsC[i]!
            (by rw [Array.getElem_toList, ← getElem!_pos xs i hi]; exact hxOK i hi)
          rw [← getElem!_pos bs i (by omega)] at hbi
          rcases hbi with ⟨hn, ha⟩ | ⟨b, hsc, hb⟩
          · exact .inl ⟨hn, by rw [ha]; exact u64_of_imm_lt hw64 idn hidn_lt e.V⟩
          · exact .inr ⟨b, hsc, hb⟩
        let stepF (i : Nat) (st : Array UInt64 × Option Nat × Option Nat) :
            R (Array UInt64 × Option Nat × Option Nat) :=
          match xsC[i]! with
          | none => pure st
          | some (.poison _) => pure (st.1, st.2.1 <|> some i, st.2.2)
          | some (.undef _) => pure (st.1.set! i 0, st.2.1, st.2.2 <|> some i)
          | some (.int w' b) =>
            if w' = w then pure (st.1.set! i b, st.2.1, st.2.2)
            else throw (.unsupported "SIMD reduction of mixed widths")
          | some _ => throw (.unsupported "SIMD reduction operand")
        have hind : ∀ k0 ≤ xs.size,
            ∃ bsC : Array UInt64,
              (List.range k0).foldlM (fun st i => stepF i st) (Array.replicate xs.size idn, none, none) =
                .ok (bsC, none, none) ∧
              bsC.size = xs.size ∧
              (∀ i < k0, Int.u64 (bs[i]!.val e.V w) = bsC[i]!) ∧
              (∀ i, k0 ≤ i → i < xs.size → bsC[i]! = idn) := by
          intro k0; induction k0 with
          | zero =>
            intro _
            exact ⟨Array.replicate xs.size idn, rfl, by simp,
              fun _ h => absurd h (Nat.not_lt_zero _),
              fun i _ hi => by rw [getElem!_pos _ i (by simp; exact hi)]; simp⟩
          | succ k0 ih =>
            intro hk0
            obtain ⟨bs1, h1', hsz1, heq1, htail1⟩ := ih (by omega)
            rw [List.range_succ, List.foldlM_append, h1']
            simp only [bind, Except.bind, List.foldlM_cons, List.foldlM_nil]
            rcases hstep_ok k0 (by omega) with ⟨hn, hbk⟩ | ⟨b, hsc, hbk⟩
            · refine ⟨bs1, by simp [stepF, hn, pure, Except.pure], hsz1, fun i hi => ?_,
                fun i hge' hi => htail1 i (by omega) hi⟩
              by_cases hik : i = k0
              · rw [hik, htail1 k0 (Nat.le_refl _) (by omega), hbk]
              · exact heq1 i (by omega)
            · refine ⟨bs1.set! k0 b, by simp [stepF, hsc, pure, Except.pure],
                by rw [Array.set!, Array.size_setIfInBounds, hsz1], fun i hi => ?_, fun i hge' hi => ?_⟩
              · have hi' : i < (bs1.set! k0 b).size := by rw [Array.set!, Array.size_setIfInBounds, hsz1]; omega
                rw [getElem!_pos (bs1.set! k0 b) i hi']
                by_cases hik : i = k0
                · subst hik; simp only [Array.set!, Array.getElem_setIfInBounds_self]; exact hbk
                · have hne : k0 ≠ i := fun h => hik h.symm
                  rw [show (bs1.set! k0 b)[i]'hi' = bs1[i]'(by omega) by
                    simp only [Array.set!, Array.getElem_setIfInBounds_ne (by omega : i < bs1.size) hne]]
                  rw [← getElem!_pos bs1 i (by omega)]
                  exact heq1 i (by omega)
              · have hi' : i < (bs1.set! k0 b).size := by rw [Array.set!, Array.size_setIfInBounds, hsz1]; omega
                have hne : k0 ≠ i := by omega
                rw [getElem!_pos (bs1.set! k0 b) i hi',
                  show (bs1.set! k0 b)[i]'hi' = bs1[i]'(by omega) by
                    simp only [Array.set!, Array.getElem_setIfInBounds_ne (by omega : i < bs1.size) hne],
                  ← getElem!_pos bs1 i (by omega)]
                exact htail1 i (by omega) hi
        obtain ⟨bsC, hfoldC, hbsCSz, hbsCEq, _⟩ := hind xs.size (Nat.le_refl _)
        exact ⟨bsC, hxSz ▸ hfoldC, hbsCSz, hbsCEq⟩
      cases scan with
      | none =>
        obtain ⟨r, s0, hr, hp0⟩ := sm_bind_ok h2
        obtain ⟨rsA, s2, hp1, hp2⟩ := sm_bind_ok hp0
        obtain ⟨hrsa, hs2⟩ := sm_pure_ok hp1
        rw [hrsa, hs2] at hp2
        obtain ⟨rfl, rfl⟩ := sm_pure_ok hp2
        have hfold := sm_foldlM_ok (f := symRedInt op s w) bs
          (fun done acc ss0 => ∀ e, Good e ss0 → ∀ bsC : Array UInt64, bsC.size = xs.size →
            (∀ i < xs.size, Int.u64 (bs[i]!.val e.V w) = bsC[i]!) →
            Int.u64 (acc.val e.V w) = (bsC.toList.take done.length).foldl (redInt op s w) idn)
          (fun done x rest acc ss0 acc1 s1 hdone hinv hst => by
            obtain ⟨hle, hvr⟩ := symRedInt_ok hw0 hw64 hst
            refine ⟨hle, fun e hge bsC hbSz hbEq => ?_⟩
            have hlen : done.length < xs.size := by
              have := congrArg List.length hdone; simp at this; omega
            have hx_eq : x = bs[done.length]! := by
              have := congrArg (fun l => l[done.length]?) hdone
              simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                List.getElem?_cons_zero] at this
              rw [List.getElem?_eq_getElem (by omega)] at this
              rw [getElem!_pos bs done.length (by omega)]
              exact Option.some.inj this
            have htake : bsC.toList.take (done.length + 1) = bsC.toList.take done.length ++ [bsC[done.length]!] := by
              rw [List.take_add_one, getElem!_pos bsC done.length (by omega)]
              simp [Array.getElem?_toList, Array.getElem?_eq_getElem (by omega : done.length < bsC.size)]
            simp only [List.length_append, List.length_cons, List.length_nil]
            rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, hvr e hge,
              hinv e (hge.mono hle) bsC hbSz hbEq, hx_eq, hbEq done.length hlen])
          bs [] (.imm idn.toNat) s1 r ss' rfl
          (fun e _ _ _ _ => u64_of_imm_lt hw64 idn hidn_lt e.V) hr
        obtain ⟨le2, hres⟩ := hfold
        refine ⟨le1.trans le2, by simp, fun e hge xsC hxSz hxOK => ?_⟩
        obtain ⟨bsC, hloopC, hbsCSz, hbsCEq⟩ := hcol_loop e xsC hxSz hxOK
        have hr_eq : Int.u64 (r.val e.V w) = bsC.foldl (redInt op s w) idn := by
          have h1' := hres e hge bsC hbsCSz hbsCEq
          simp only [List.nil_append] at h1'
          have htake : bsC.toList.take bs.length = bsC.toList := by
            rw [List.take_of_length_le]; simp [hbsCSz, hbsLen']
          rw [htake] at h1'
          rcases bsC with ⟨lC⟩; simpa [List.foldl_toArray'] using h1'
        let resC := (Array.range xsC.size).map fun i =>
          (Val.int w (Array.replicate xsC.size (bsC.foldl (redInt op s w) idn))[i]!, false)
        refine ⟨resC, ?_, by simp [resC, hxSz], fun i hi => ?_⟩
        · unfold column
          simp only [bind, Except.bind, pure, Except.pure, idn]
          rw [forIn_range_except_eq (f := fun i (st : Array UInt64 × Option Nat × Option Nat) =>
            match xsC[i]! with
            | none => pure st
            | some (.poison _) => pure (st.1, st.2.1 <|> some i, st.2.2)
            | some (.undef _) => pure (st.1.set! i 0, st.2.1, st.2.2 <|> some i)
            | some (.int w' b) =>
              if w' = w then pure (st.1.set! i b, st.2.1, st.2.2)
              else throw (.unsupported "SIMD reduction of mixed widths")
            | some _ => throw (.unsupported "SIMD reduction operand"))]
          · rw [hloopC]
            simp only [bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ↓reduceIte,
              Bool.false_or, resC]
            rfl
          · intro i st; rcases st with ⟨b0, p0, u0⟩
            cases xsC[i]! with
            | none => rfl
            | some v => cases v with
              | int w' b => by_cases hw' : w' = w <;>
                  simp [hw', bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
              | poison _ | undef _ | wide _ _ | flt _ _ | ptr _ _ | vec _ | agg _ =>
                simp [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
        · rw [getElem!_pos _ i (by simp; exact hi), getElem!_pos resC i (by simp [resC, hxSz]; exact hi)]
          simp only [Array.getElem_map, Array.getElem_replicate, resC, Array.getElem_range]
          rw [getElem!_pos _ i (by simp [hxSz]; exact hi)]
          simp only [Array.getElem_replicate]
          exact ⟨congrArg (Val.int w) hr_eq.symm, trivial⟩
      | some incl =>
        obtain ⟨incls, s0, hinc, hp0⟩ := sm_bind_ok h2
        have hfold := sm_foldlM_ok bs
          (fun done acc ss0 => acc.size = done.length ∧
            ∀ e, Good e ss0 → ∀ bsC : Array UInt64, bsC.size = xs.size →
              (∀ i < xs.size, Int.u64 (bs[i]!.val e.V w) = bsC[i]!) →
              let inclC := (bsC.toList.take done.length).foldl
                (fun (a : Array UInt64) b => a.push (redInt op s w (a.back?.getD idn) b)) #[]
              inclC.size = done.length ∧
              ∀ i < done.length, Int.u64 (acc[i]!.val e.V w) = inclC[i]!)
          (fun done x rest acc ss0 acc1 s1 hdone hinv hst => by
            obtain ⟨haccSz, hprev⟩ := hinv
            obtain ⟨gval, s', hg, hpu⟩ := sm_bind_ok hst
            obtain ⟨rfl, rfl⟩ := sm_pure_ok hpu
            obtain ⟨hle, hvr⟩ := symRedInt_ok hw0 hw64 hg
            refine ⟨hle, by simp [haccSz], fun e hge bsC hbSz hbEq => ?_⟩
            have hlen : done.length < xs.size := by
              have := congrArg List.length hdone; simp at this; omega
            have hx_eq : x = bs[done.length]! := by
              have := congrArg (fun l => l[done.length]?) hdone
              simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                List.getElem?_cons_zero] at this
              rw [List.getElem?_eq_getElem (by omega)] at this
              rw [getElem!_pos bs done.length (by omega)]
              exact Option.some.inj this
            have htake : bsC.toList.take (done.length + 1) = bsC.toList.take done.length ++ [bsC[done.length]!] := by
              rw [List.take_add_one, getElem!_pos bsC done.length (by omega)]
              simp [Array.getElem?_toList, Array.getElem?_eq_getElem (by omega : done.length < bsC.size)]
            obtain ⟨hiSz, hiEq⟩ := hprev e (hge.mono hle) bsC hbSz hbEq
            simp only [List.length_append, List.length_cons, List.length_nil]
            rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
            generalize hinclC : (bsC.toList.take done.length).foldl _ #[] = inclC at hiSz hiEq ⊢
            refine ⟨by simp [hiSz], fun i hi => ?_⟩
            have hback : Int.u64 ((acc.back?.getD (.imm idn.toNat)).val e.V w) = inclC.back?.getD idn := by
              cases hdl : done.length with
              | zero =>
                have h1' : acc.size = 0 := by omega
                have h2' : inclC.size = 0 := by omega
                simp [Array.back?, h1', h2']
                exact u64_of_imm_lt hw64 idn hidn_lt e.V
              | succ m =>
                have ha : acc.back? = some acc[m]! := by
                  rw [Array.back?, Array.getElem?_eq_getElem (by omega), getElem!_pos acc m (by omega)]
                  simp [haccSz, hdl]
                have hc : inclC.back? = some inclC[m]! := by
                  rw [Array.back?, Array.getElem?_eq_getElem (by omega), getElem!_pos inclC m (by omega)]
                  simp [hiSz, hdl]
                rw [ha, hc]; simp only [Option.getD_some]
                exact hiEq m (by omega)
            rw [getElem!_pos _ i (by simp [haccSz]; exact hi),
              getElem!_pos _ i (by simp [hiSz]; exact hi)]
            by_cases hik : i = done.length
            · subst hik
              have ha' : (acc.push gval)[done.length]'(by simp [haccSz]) = gval := by
                have := @Array.getElem_push_eq _ acc gval
                simpa [haccSz] using this
              have hc' : (inclC.push (redInt op s w (inclC.back?.getD idn) bsC[done.length]!))[done.length]'(by simp [hiSz]) =
                  redInt op s w (inclC.back?.getD idn) bsC[done.length]! := by
                have := @Array.getElem_push_eq _ inclC (redInt op s w (inclC.back?.getD idn) bsC[done.length]!)
                simpa [hiSz] using this
              rw [ha', hc', hvr e hge, hback, hx_eq, hbEq done.length hlen]
            · have hi_lt : i < done.length := by omega
              rw [Array.getElem_push_lt (by omega), Array.getElem_push_lt (by omega),
                ← getElem!_pos acc i (by omega), ← getElem!_pos inclC i (by omega)]
              exact hiEq i hi_lt)
          bs [] #[] s1 incls s0 rfl
          ⟨rfl, fun _ _ _ _ _ => ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩ hinc
        obtain ⟨le2, hincSz, hincRes⟩ := hfold
        simp only [List.nil_append] at hincSz
        cases incl with
        | true =>
          simp only [↓reduceIte] at hp0
          obtain ⟨rsA, s2, hp1, hp2⟩ := sm_bind_ok hp0
          obtain ⟨hrsa, hs2⟩ := sm_pure_ok hp1
          rw [hrsa, hs2] at hp2
          obtain ⟨rfl, rfl⟩ := sm_pure_ok hp2
          refine ⟨le1.trans le2, by simp [hincSz, hbsLen'], fun e hge xsC hxSz hxOK => ?_⟩
          obtain ⟨bsC, hloopC, hbsCSz, hbsCEq⟩ := hcol_loop e xsC hxSz hxOK
          obtain ⟨hincCSz, hincCEq⟩ := hincRes e hge bsC hbsCSz hbsCEq
          simp only [List.nil_append] at hincCSz hincCEq
          have htake : bsC.toList.take bs.length = bsC.toList := by
            rw [List.take_of_length_le]; simp [hbsCSz, hbsLen']
          rw [htake] at hincCSz hincCEq
          have hfold_arr : bsC.toList.foldl (fun (a : Array UInt64) b => a.push (redInt op s w (a.back?.getD idn) b)) #[] =
              bsC.foldl (fun (a : Array UInt64) b => a.push (redInt op s w (a.back?.getD idn) b)) #[] := by
            rcases bsC with ⟨lC⟩; simp [List.foldl_toArray']
          rw [hfold_arr] at hincCSz hincCEq
          let inclC := bsC.foldl (fun (a : Array UInt64) b => a.push (redInt op s w (a.back?.getD idn) b)) #[]
          let resC := (Array.range xsC.size).map fun i => (Val.int w inclC[i]!, false)
          refine ⟨resC, ?_, by simp [resC, hxSz], fun i hi => ?_⟩
          · unfold column; simp only [bind, Except.bind, pure, Except.pure, idn]
            rw [forIn_range_except_eq (f := fun i (st : Array UInt64 × Option Nat × Option Nat) =>
              match xsC[i]! with
              | none => pure st
              | some (.poison _) => pure (st.1, st.2.1 <|> some i, st.2.2)
              | some (.undef _) => pure (st.1.set! i 0, st.2.1, st.2.2 <|> some i)
              | some (.int w' b) =>
                if w' = w then pure (st.1.set! i b, st.2.1, st.2.2)
                else throw (.unsupported "SIMD reduction of mixed widths")
              | some _ => throw (.unsupported "SIMD reduction operand"))]
            · rw [hloopC]
              simp only [bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ↓reduceIte,
                Bool.false_or, resC, inclC]
              rfl
            · intro i st; rcases st with ⟨b0, p0, u0⟩
              cases xsC[i]! with
              | none => rfl
              | some v => cases v with
                | int w' b => by_cases hw' : w' = w <;>
                    simp [hw', bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
                | poison _ | undef _ | wide _ _ | flt _ _ | ptr _ _ | vec _ | agg _ =>
                  simp [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
          · rw [getElem!_pos _ i (by simp [hincSz, hbsLen']; exact hi),
              getElem!_pos resC i (by simp [resC, hxSz]; exact hi)]
            simp only [Array.getElem_map, resC, Array.getElem_range]
            rw [← getElem!_pos incls i (by omega)]
            exact ⟨congrArg (Val.int w) (hincCEq i (by omega)).symm, trivial⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hp0
          obtain ⟨rsA, s2, hp1, hp2⟩ := sm_bind_ok hp0
          obtain ⟨hrsa, hs2⟩ := sm_pure_ok hp1
          rw [hrsa, hs2] at hp2
          obtain ⟨rfl, rfl⟩ := sm_pure_ok hp2
          refine ⟨le1.trans le2, by simp, fun e hge xsC hxSz hxOK => ?_⟩
          obtain ⟨bsC, hloopC, hbsCSz, hbsCEq⟩ := hcol_loop e xsC hxSz hxOK
          obtain ⟨hincCSz, hincCEq⟩ := hincRes e hge bsC hbsCSz hbsCEq
          simp only [List.nil_append] at hincCSz hincCEq
          have htake : bsC.toList.take bs.length = bsC.toList := by
            rw [List.take_of_length_le]; simp [hbsCSz, hbsLen']
          rw [htake] at hincCSz hincCEq
          have hfold_arr : bsC.toList.foldl (fun (a : Array UInt64) b => a.push (redInt op s w (a.back?.getD idn) b)) #[] =
              bsC.foldl (fun (a : Array UInt64) b => a.push (redInt op s w (a.back?.getD idn) b)) #[] := by
            rcases bsC with ⟨lC⟩; simp [List.foldl_toArray']
          rw [hfold_arr] at hincCSz hincCEq
          let inclC := bsC.foldl (fun (a : Array UInt64) b => a.push (redInt op s w (a.back?.getD idn) b)) #[]
          let exclC := (Array.range xsC.size).map fun i => if i == 0 then idn else inclC[i - 1]!
          let resC := (Array.range xsC.size).map fun i => (Val.int w exclC[i]!, false)
          refine ⟨resC, ?_, by simp [resC, hxSz], fun i hi => ?_⟩
          · unfold column; simp only [bind, Except.bind, pure, Except.pure, idn]
            rw [forIn_range_except_eq (f := fun i (st : Array UInt64 × Option Nat × Option Nat) =>
              match xsC[i]! with
              | none => pure st
              | some (.poison _) => pure (st.1, st.2.1 <|> some i, st.2.2)
              | some (.undef _) => pure (st.1.set! i 0, st.2.1, st.2.2 <|> some i)
              | some (.int w' b) =>
                if w' = w then pure (st.1.set! i b, st.2.1, st.2.2)
                else throw (.unsupported "SIMD reduction of mixed widths")
              | some _ => throw (.unsupported "SIMD reduction operand"))]
            · rw [hloopC]
              simp only [bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ↓reduceIte,
                Bool.false_or, resC, exclC, inclC]
              rfl
            · intro i st; rcases st with ⟨b0, p0, u0⟩
              cases xsC[i]! with
              | none => rfl
              | some v => cases v with
                | int w' b => by_cases hw' : w' = w <;>
                    simp [hw', bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
                | poison _ | undef _ | wide _ _ | flt _ _ | ptr _ _ | vec _ | agg _ =>
                  simp [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
          · rw [getElem!_pos _ i (by simp; exact hi), getElem!_pos resC i (by simp [resC, hxSz]; exact hi)]
            simp only [Array.getElem_map, Array.getElem_range, resC]
            rw [getElem!_pos exclC i (by simp [exclC, hxSz]; exact hi)]
            simp only [exclC, Array.getElem_map, Array.getElem_range]
            cases i with
            | zero =>
              simp only [beq_self_eq_true, ↓reduceIte]
              exact ⟨congrArg (Val.int w) (u64_of_imm_lt hw64 idn hidn_lt e.V).symm, trivial⟩
            | succ i' =>
              simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, Nat.add_sub_cancel]
              exact ⟨congrArg (Val.int w) (hincCEq i' (by omega)).symm, trivial⟩
  | float k =>
    dsimp only at h
    cases hkd : (k == .double) with
    | true =>
      simp only [hkd, ↓reduceIte] at h
      obtain ⟨_, _, h1, _⟩ := sm_bind_ok h; exact (sm_unsup_ok h1).elim
    | false =>
      simp only [hkd, Bool.false_eq_true, ↓reduceIte, bind, pure_bind] at h
      have hk : k ≠ .double := by intro he; rw [he] at hkd; simp at hkd
      have hk64 : k.bits ≤ 64 := fkind_bits_le k
      cases hfop : symFop op k ftz with
      | none => rw [hfop] at h; exact (sm_unsup_ok h).elim
      | some p =>
        obtain ⟨gs, idn⟩ := p
        rw [hfop] at h; dsimp only at h
        obtain ⟨hidn_lt, gc, hfopC, _, _⟩ := symFop_ok hk hfop
        obtain ⟨bs, s1, h1, h2⟩ := sm_bind_ok h
        obtain ⟨rsA, s2, h3, h4⟩ := sm_bind_ok h2
        obtain ⟨rfl, rfl⟩ := sm_pure_ok h4
        obtain ⟨le1, hbsLen, hbs⟩ := sm_mapM_ok h1
          (fun opt a _ => ∀ (e : SEnv) (oc : Option Val), OptSVOK e.V opt oc →
            (oc = none ∧ a = .imm idn.toNat) ∨
            (∃ b, oc = some (.flt k b) ∧ Int.u64 (a.val e.V k.bits) = b))
          (fun _ _ _ _ hp _ => hp)
          (fun opt _ s0 a s' _ hm => by
            cases opt with
            | none =>
              obtain ⟨rfl, rfl⟩ := sm_pure_ok hm
              refine ⟨SLe.refl _, fun e oc hoc => ?_⟩
              cases oc with | none => exact .inl ⟨rfl, rfl⟩ | some _ => exact hoc.elim
            | some sv =>
              cases sv with
              | flt k' a' =>
                dsimp only at hm
                cases hkeq : (k' == k) with
                | false =>
                  simp only [hkeq, Bool.false_eq_true, ↓reduceIte] at hm
                  obtain ⟨_, _, h1', _⟩ := sm_bind_ok hm; exact (sm_unsup_ok h1').elim
                | true =>
                  simp only [hkeq, ↓reduceIte, bind, pure_bind] at hm
                  cases fkind_beq hkeq
                  obtain ⟨rfl, rfl⟩ := sm_pure_ok hm
                  refine ⟨SLe.refl _, fun e oc hoc => ?_⟩
                  cases oc with
                  | none => exact hoc.elim
                  | some vc =>
                    have hvc : vc = .flt k (Int.u64 (Arg.val e.V k.bits a)) := hoc
                    exact .inr ⟨_, congrArg some hvc, rfl⟩
              | int _ _ | ptr _ _ _ | vec _ | agg _ | unset => exact (sm_unsup_ok hm).elim)
        have hbsLen' : bs.length = xs.size := by simpa using hbsLen
        obtain ⟨_, le2, hrsSz, hfc⟩ := symFloatCol_ok
          (by obtain ⟨m, hm⟩ := hpow; exact ⟨m, by simp [hbsLen', hm]⟩) h3
        refine ⟨le1.trans le2, by simp [hrsSz, hbsLen'], fun e hge xsC hxSz hxOK => ?_⟩
        -- Build concrete `bsC` matching `bs.toArray`
        have hstep_ok : ∀ i < xs.size,
            (xsC[i]! = none ∧ Int.u64 (bs[i]!.val e.V k.bits) = idn) ∨
            (∃ b, xsC[i]! = some (.flt k b) ∧ Int.u64 (bs[i]!.val e.V k.bits) = b) := by
          intro i hi
          have hbi := hbs i (by omega) (by simp; exact hi) e xsC[i]!
            (by rw [Array.getElem_toList, ← getElem!_pos xs i hi]; exact hxOK i hi)
          rw [← getElem!_pos bs i (by omega)] at hbi
          rcases hbi with ⟨hn, ha⟩ | ⟨b, hsc, hb⟩
          · exact .inl ⟨hn, by rw [ha]; exact u64_of_imm_lt hk64 idn hidn_lt e.V⟩
          · exact .inr ⟨b, hsc, hb⟩
        let stepF (i : Nat) (st : Array UInt64 × Option Nat × Option Nat) :
            R (Array UInt64 × Option Nat × Option Nat) :=
          match xsC[i]! with
          | none => pure st
          | some (.poison _) => pure (st.1, st.2.1 <|> some i, st.2.2)
          | some (.undef _) => pure (st.1.set! i 0, st.2.1, st.2.2 <|> some i)
          | some (.flt k' b) =>
            if k' == k then pure (st.1.set! i b, st.2.1, st.2.2)
            else throw (.unsupported "SIMD reduction of mixed formats")
          | some _ => throw (.unsupported "SIMD reduction operand")
        have hind : ∀ k0 ≤ xs.size,
            ∃ bsC : Array UInt64,
              (List.range k0).foldlM (fun st i => stepF i st) (Array.replicate xs.size idn, none, none) =
                .ok (bsC, none, none) ∧
              bsC.size = xs.size ∧
              (∀ i < k0, Int.u64 (bs[i]!.val e.V k.bits) = bsC[i]!) ∧
              (∀ i, k0 ≤ i → i < xs.size → bsC[i]! = idn) := by
          intro k0; induction k0 with
          | zero =>
            intro _
            exact ⟨Array.replicate xs.size idn, rfl, by simp,
              fun _ h => absurd h (Nat.not_lt_zero _),
              fun i _ hi => by rw [getElem!_pos _ i (by simp; exact hi)]; simp⟩
          | succ k0 ih =>
            intro hk0
            obtain ⟨bs1, h1', hsz1, heq1, htail1⟩ := ih (by omega)
            rw [List.range_succ, List.foldlM_append, h1']
            simp only [bind, Except.bind, List.foldlM_cons, List.foldlM_nil]
            rcases hstep_ok k0 (by omega) with ⟨hn, hbk⟩ | ⟨b, hsc, hbk⟩
            · refine ⟨bs1, by simp [stepF, hn, pure, Except.pure], hsz1, fun i hi => ?_,
                fun i hge' hi => htail1 i (by omega) hi⟩
              by_cases hik : i = k0
              · rw [hik, htail1 k0 (Nat.le_refl _) (by omega), hbk]
              · exact heq1 i (by omega)
            · have hkrefl : (k == k) = true := by cases k <;> rfl
              refine ⟨bs1.set! k0 b, by simp [stepF, hsc, hkrefl, pure, Except.pure],
                by rw [Array.set!, Array.size_setIfInBounds, hsz1], fun i hi => ?_, fun i hge' hi => ?_⟩
              · have hi' : i < (bs1.set! k0 b).size := by rw [Array.set!, Array.size_setIfInBounds, hsz1]; omega
                rw [getElem!_pos (bs1.set! k0 b) i hi']
                by_cases hik : i = k0
                · subst hik; simp only [Array.set!, Array.getElem_setIfInBounds_self]; exact hbk
                · have hne : k0 ≠ i := fun h => hik h.symm
                  rw [show (bs1.set! k0 b)[i]'hi' = bs1[i]'(by omega) by
                    simp only [Array.set!, Array.getElem_setIfInBounds_ne (by omega : i < bs1.size) hne]]
                  rw [← getElem!_pos bs1 i (by omega)]
                  exact heq1 i (by omega)
              · have hi' : i < (bs1.set! k0 b).size := by rw [Array.set!, Array.size_setIfInBounds, hsz1]; omega
                have hne : k0 ≠ i := by omega
                rw [getElem!_pos (bs1.set! k0 b) i hi',
                  show (bs1.set! k0 b)[i]'hi' = bs1[i]'(by omega) by
                    simp only [Array.set!, Array.getElem_setIfInBounds_ne (by omega : i < bs1.size) hne],
                  ← getElem!_pos bs1 i (by omega)]
                exact htail1 i (by omega) hi
        obtain ⟨bsC, hfoldC, hbsCSz, hbsCEq, _⟩ := hind xs.size (Nat.le_refl _)
        obtain ⟨rsC, hfcC, hrsCSz, hrsCEq⟩ := hfc e hge bsC (by simp [hbsCSz, hbsLen']) (fun i hi => by
          have hi' : i < xs.size := by simp [hbsLen'] at hi; exact hi
          rw [getElem!_pos bs.toArray i hi, List.getElem_toArray, ← getElem!_pos bs i (by omega)]
          exact hbsCEq i hi')
        let resC := (Array.range xsC.size).map fun i => (Val.flt k rsC[i]!, false)
        refine ⟨resC, ?_, by simp [resC, hxSz], fun i hi => ?_⟩
        · unfold column
          simp only [hfopC, bind, Except.bind, pure, Except.pure]
          rw [forIn_range_except_eq (f := stepF)]
          · rw [hxSz, hfoldC]
            simp only [bind, Except.bind, hfcC, pure, Except.pure]
            simp [resC, hxSz]
          · intro i st; rcases st with ⟨b0, p0, u0⟩
            dsimp only [stepF]
            cases xsC[i]! with
            | none => simp [bind, Except.bind, pure, Except.pure]
            | some v => cases v with
              | flt k' b => by_cases hk' : (k' == k) = true <;>
                  simp [hk', bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
              | poison _ | undef _ | int _ _ | wide _ _ | ptr _ _ | vec _ | agg _ =>
                simp [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
        · rw [getElem!_pos _ i (by simp [hrsSz, hbsLen']; exact hi),
            getElem!_pos resC i (by simp [resC, hxSz]; exact hi)]
          simp only [Array.getElem_map, resC, Array.getElem_range]
          have := hrsCEq i (by simp [hbsLen']; exact hi)
          rw [getElem!_pos rsA i (by simp [hrsSz, hbsLen']; exact hi)] at this
          exact ⟨congrArg (Val.flt k) this.symm, trivial⟩
  | void | ptr _ _ | vec _ _ | arr _ _ | struct _ _ | label | metadata | named _ | func _ _ =>
    exact (sm_unsup_ok h).elim

private theorem findSome_agree {V : Nat → PBV} {xs : Array (Option SV)} {xsC : Array (Option Val)}
    (hsz : xs.size = xsC.size) (hok : ∀ i < xs.size, OptSVOK V xs[i]! xsC[i]!) :
    match xs.find? Option.isSome, xsC.find? Option.isSome with
    | none, none => True
    | some a, some b => OptSVOK V a b
    | _, _ => False := by
  have aux : ∀ (l1 : List (Option SV)) (l2 : List (Option Val)),
      l1.length = l2.length →
      (∀ i (h1 : i < l1.length) (h2 : i < l2.length), OptSVOK V l1[i] l2[i]) →
      match l1.find? Option.isSome, l2.find? Option.isSome with
      | none, none => True
      | some a, some b => OptSVOK V a b
      | _, _ => False := by
    intro l1; induction l1 with
    | nil =>
      intro l2 hl _
      cases l2 with | nil => trivial | cons _ _ => simp at hl
    | cons a l1 ih =>
      intro l2 hl hall
      cases l2 with
      | nil => simp at hl
      | cons b l2 =>
        have h0 := hall 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
        cases a with
        | none =>
          cases b with
          | none =>
            simp only [List.find?_cons, Option.isSome]
            exact ih l2 (Nat.succ.inj hl) fun i h1 h2 =>
              hall (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
          | some _ => exact h0.elim
        | some s =>
          cases b with
          | none => exact h0.elim
          | some v =>
            simp only [List.find?_cons, Option.isSome]
            exact h0
  rcases xs with ⟨l1⟩; rcases xsC with ⟨l2⟩
  simp only [List.find?_toArray]
  exact aux l1 l2 (by simpa using hsz) fun i h1 h2 => by
    have := hok i (by simpa using h1)
    rwa [getElem!_pos l1.toArray i (by simpa using h1), getElem!_pos l2.toArray i (by simpa using h2)] at this

theorem symReduceGroup_ok {op : RedOp} {s ftz : Bool} {scan : Option Bool}
    {xs : Array (Option SV)} (hpow : ∃ m, xs.size = 2 ^ m) {rs : Array SV} {ss ss' : SS}
    (h : (symReduceGroup op s ftz scan xs).run ss = .ok (rs, ss')) :
    SLe ss ss' ∧ rs.size = xs.size ∧
    ∀ e, Good e ss' → ∀ xsC : Array (Option Val), xsC.size = xs.size →
      (∀ i < xs.size, OptSVOK e.V xs[i]! xsC[i]!) →
      ∃ resC : Array Out, reduceGroup op s ftz scan xsC = .ok resC ∧
        resC.size = xs.size ∧
        ∀ i < xs.size, SVOK e.V rs[i]! resC[i]!.val ∧
          resC[i]!.inactive = false ∧ resC[i]!.approx = false := by
  unfold symReduceGroup at h
  cases hf : xs.find? Option.isSome with
  | none => rw [hf] at h; exact (sm_unsup_ok h).elim
  | some opt0 =>
    cases opt0 with
    | none => rw [hf] at h; exact (sm_unsup_ok h).elim
    | some v0 =>
      rw [hf] at h; dsimp only at h
      cases v0 with
      | vec es0 =>
        dsimp only at h
        by_cases hnpos : es0.length > 0
        · simp only [hnpos, ↓reduceIte, bind, pure_bind] at h
          obtain ⟨cols, s1, h1, h2⟩ := sm_bind_ok h
          obtain ⟨rfl, rfl⟩ := sm_pure_ok h2
          obtain ⟨le1, hcolsLen, hcols⟩ := sm_mapM_ok h1
            (fun el colRes ss0 => colRes.size = xs.size ∧
              ∀ (e : SEnv), Good e ss0 → ∀ xsC : Array (Option Val), xsC.size = xs.size →
                (∀ i < xs.size, OptSVOK e.V xs[i]! xsC[i]!) →
                ∀ vs0 : Array Val, SVsOK e.V es0 vs0.toList →
                ∃ colC : Array (Option Val),
                  (xsC.mapM fun
                    | none => (pure none : R (Option Val))
                    | some (.vec es) => if es.size = es0.length then (pure (some es[el]!) : R (Option Val))
                        else throw (Fault.unsupported "SIMD reduction of mixed vector sizes")
                    | some _ => throw (Fault.unsupported "SIMD reduction of a vector and a scalar")) = Except.ok colC ∧
                  ∃ t, leafTy vs0[el]! = some t ∧
                  ∃ resC : Array (Val × Bool), column op s ftz scan t colC = Except.ok resC ∧
                    resC.size = xs.size ∧
                    ∀ i < xs.size, SVOK e.V colRes[i]! resC[i]!.1 ∧ resC[i]!.2 = false)
            (fun _ _ _ _ hp hle => ⟨hp.1, fun e hge => hp.2 e (hge.mono hle)⟩)
            (fun el hel s0 colRes s' _ hm => by
              have hel_lt : el < es0.length := List.mem_range.mp hel
              obtain ⟨colL, sA, hA, hB⟩ := sm_bind_ok hm
              obtain ⟨leA, hcolLen, hcolMap⟩ := sm_mapM_ok hA
                (fun opt res _ => ∀ (e : SEnv) (oc : Option Val), OptSVOK e.V opt oc →
                  ∃ rC : Option Val,
                    (match oc with
                      | none => (pure none : R (Option Val))
                      | some (.vec es) => if es.size = es0.length then (pure (some es[el]!) : R (Option Val))
                          else throw (Fault.unsupported "SIMD reduction of mixed vector sizes")
                      | some _ => throw (Fault.unsupported "SIMD reduction of a vector and a scalar")) = Except.ok rC ∧
                    OptSVOK e.V res rC)
                (fun _ _ _ _ hp _ => hp)
                (fun opt _ sX res sY _ hopt => by
                  cases opt with
                  | none =>
                    obtain ⟨rfl, rfl⟩ := sm_pure_ok hopt
                    refine ⟨SLe.refl _, fun e oc hoc => ?_⟩
                    cases oc with
                    | none => exact ⟨none, rfl, trivial⟩
                    | some _ => exact hoc.elim
                  | some sv =>
                    cases sv with
                    | vec es =>
                      dsimp only at hopt
                      cases hsz : (es.length == es0.length) with
                      | false => simp only [hsz, Bool.false_eq_true, ↓reduceIte] at hopt; exact (sm_unsup_ok hopt).elim
                      | true =>
                        simp only [hsz, ↓reduceIte] at hopt
                        have hesLen : es.length = es0.length := beq_iff_eq.mp hsz
                        obtain ⟨rfl, rfl⟩ := sm_pure_ok hopt
                        refine ⟨SLe.refl _, fun e oc hoc => ?_⟩
                        cases oc with
                        | none => exact hoc.elim
                        | some vc =>
                          cases vc with
                          | vec ves =>
                            have hvesSz : ves.size = es0.length := by
                              have := SVsOK.length hoc; simp at this; omega
                            refine ⟨some ves[el]!, by simp [hvesSz, pure, Except.pure], ?_⟩
                            rw [getElem!_pos es el (by omega), getElem!_pos ves el (by omega)]
                            show SVOK e.V es[el] ves[el]
                            have := SVsOK.getElem hoc el (by omega) (by simp; omega)
                            simpa [Array.getElem_toList] using this
                          | _ => exact hoc.elim
                    | int _ _ | flt _ _ | ptr _ _ _ | agg _ | unset => exact (sm_unsup_ok hopt).elim)
              have hcolLen' : colL.length = xs.size := by simpa using hcolLen
              cases ht : svLeafTy es0[el]! with
              | none => rw [ht] at hB; exact (sm_unsup_ok hB).elim
              | some t =>
                rw [ht] at hB; dsimp only at hB
                obtain ⟨leB, hresSz, hcolOK⟩ := symColumn_ok
                  (by obtain ⟨m, hm⟩ := hpow; exact ⟨m, by simp [hcolLen', hm]⟩) hB
                refine ⟨leA.trans leB, by simp [hresSz, hcolLen'], fun e hge xsC hxSz hxOK vs0 hvs0 => ?_⟩
                -- build colC via List.mapM on xsC.toList
                have hmapC : ∀ (l1 : List (Option SV)) (l2 : List (Option Val)) (r1 : List (Option SV)),
                    l1.length = l2.length → r1.length = l1.length →
                    (∀ i (h1 : i < r1.length) (h2 : i < l1.length),
                      ∀ (oc : Option Val), OptSVOK e.V l1[i] oc →
                        ∃ rC : Option Val,
                          (match oc with
                            | none => (pure none : R (Option Val))
                            | some (.vec es) => if es.size = es0.length then (pure (some es[el]!) : R (Option Val))
                                else throw (Fault.unsupported "SIMD reduction of mixed vector sizes")
                            | some _ => throw (Fault.unsupported "SIMD reduction of a vector and a scalar")) = Except.ok rC ∧
                          OptSVOK e.V r1[i] rC) →
                    (∀ i (h1 : i < l1.length) (h2 : i < l2.length), OptSVOK e.V l1[i] l2[i]) →
                    ∃ r2 : List (Option Val),
                      (l2.mapM (m := R) fun
                        | none => pure none
                        | some (.vec es) => if es.size = es0.length then pure (some es[el]!)
                            else throw (Fault.unsupported "SIMD reduction of mixed vector sizes")
                        | some _ => throw (Fault.unsupported "SIMD reduction of a vector and a scalar")) = Except.ok r2 ∧
                      r2.length = r1.length ∧
                      ∀ i (h1 : i < r1.length) (h2 : i < r2.length), OptSVOK e.V r1[i] r2[i] := by
                  intro l1; induction l1 with
                  | nil =>
                    intro l2 r1 hl hr _ _
                    cases l2 with | cons _ _ => simp at hl | nil =>
                    cases r1 with | cons _ _ => simp at hr | nil =>
                    exact ⟨[], rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
                  | cons a l1 ih =>
                    intro l2 r1 hl hr hm ho
                    cases l2 with | nil => simp at hl | cons b l2 =>
                    cases r1 with | nil => simp at hr | cons c r1 =>
                    obtain ⟨rc, hrc, hokc⟩ := hm 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) b
                      (ho 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))
                    obtain ⟨r2, hr2, hr2l, hok2⟩ := ih l2 r1 (Nat.succ.inj hl) (Nat.succ.inj hr)
                      (fun i h1 h2 => hm (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
                      (fun i h1 h2 => ho (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
                    refine ⟨rc :: r2, ?_, by simp [hr2l], fun i h1 h2 => ?_⟩
                    · rw [List.mapM_cons]
                      change (match b with
                        | none => (pure none : R (Option Val))
                        | some (.vec es) => if es.size = es0.length then (pure (some es[el]!) : R (Option Val))
                            else throw (Fault.unsupported "SIMD reduction of mixed vector sizes")
                        | some _ => throw (Fault.unsupported "SIMD reduction of a vector and a scalar")) >>= _ = _
                      rw [hrc]
                      dsimp only [bind, Except.bind]
                      rw [hr2]; rfl
                    cases i with
                    | zero => exact hokc
                    | succ i => exact hok2 i (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
                obtain ⟨colCL, hcolCL, hcolCLLen, hcolCLOK⟩ := hmapC xs.toList xsC.toList colL
                  (by simp [hxSz]) hcolLen
                  (fun i h1 h2 oc hoc => hcolMap i h1 h2 e oc hoc)
                  (fun i h1 h2 => by
                    have h1' : i < xs.size := by simpa using h1
                    have h2' : i < xsC.size := by simpa using h2
                    have := hxOK i h1'
                    rw [getElem!_pos xs i h1', getElem!_pos xsC i h2'] at this
                    exact this)
                have hvs0Sz : vs0.size = es0.length := by have := SVsOK.length hvs0; simp at this; omega
                have hleaf : leafTy vs0[el]! = some t := by
                  have hok_el := SVsOK.getElem hvs0 el hel_lt (by simp; omega)
                  rw [getElem!_pos es0 el hel_lt] at ht
                  rw [getElem!_pos vs0 el (by omega)]
                  simp only [Array.getElem_toList] at hok_el
                  cases hes : es0[el] with
                  | int w _ => rw [hes] at ht hok_el; simp [svLeafTy] at ht; subst ht; rw [hok_el]; rfl
                  | flt k _ => rw [hes] at ht hok_el; simp [svLeafTy] at ht; subst ht; rw [hok_el]; rfl
                  | ptr _ _ _ | vec _ | agg _ | unset => rw [hes] at ht; simp [svLeafTy] at ht
                obtain ⟨resC, hcolC, hresCSz, hresCOK⟩ := hcolOK e hge colCL.toArray
                  (by simp [hcolCLLen]) (fun i hi => by
                    have hi' : i < colL.length := by simpa using hi
                    rw [getElem!_pos colL.toArray i hi, getElem!_pos colCL.toArray i (by simp [hcolCLLen]; exact hi')]
                    exact hcolCLOK i hi' (by omega))
                refine ⟨colCL.toArray, by rw [Array.mapM_eq_mapM_toList, hcolCL]; rfl,
                  t, hleaf, resC, hcolC, by simpa [hcolLen'] using hresCSz, fun i hi => ?_⟩
                exact hresCOK i (by simp [hcolLen']; exact hi))
          simp only [List.length_range] at hcolsLen
          refine ⟨le1, by simp, fun e hge xsC hxSz hxOK => ?_⟩
          have hfa := findSome_agree hxSz.symm hxOK
          rw [hf] at hfa
          cases hfC : xsC.find? Option.isSome with
          | none => rw [hfC] at hfa; exact hfa.elim
          | some optC =>
            rw [hfC] at hfa
            cases optC with
            | none => exact hfa.elim
            | some vC =>
              cases vC with
              | vec vs0 =>
                have hvs0Sz : vs0.size = es0.length := by have := SVsOK.length hfa; simp at this; omega
                -- run the concrete `for e in [0:vs0.size]` loop
                let stepC (el : Nat) (acc : Array (Array (Val × Bool))) : R (Array (Array (Val × Bool))) := do
                  let col ← xsC.mapM fun
                    | none => pure none
                    | some (.vec es) => if es.size = vs0.size then pure (some es[el]!)
                        else throw (.unsupported "SIMD reduction of mixed vector sizes")
                    | some _ => throw (.unsupported "SIMD reduction of a vector and a scalar")
                  let some t := leafTy vs0[el]! | throw (.unsupported "SIMD reduction operand")
                  pure (acc.push (← column op s ftz scan t col))
                have hind : ∀ k0 ≤ es0.length,
                    ∃ colsC : Array (Array (Val × Bool)),
                      (List.range k0).foldlM (fun acc el => stepC el acc) #[] = .ok colsC ∧
                      colsC.size = k0 ∧
                      ∀ el < k0, colsC[el]!.size = xs.size ∧
                        ∀ i < xs.size, SVOK e.V cols[el]![i]! colsC[el]![i]!.1 ∧ colsC[el]![i]!.2 = false := by
                  intro k0; induction k0 with
                  | zero => intro _; exact ⟨#[], rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
                  | succ k0 ih =>
                    intro hk0
                    obtain ⟨c1, hc1, hsz1, hok1⟩ := ih (by omega)
                    have hkel := hcols k0 (by omega) (by simp; omega)
                    simp only [List.getElem_range] at hkel
                    obtain ⟨_, hcolStep⟩ := hkel
                    obtain ⟨colC, hmapC, t, hleaf, resC, hcolC, hresCSz, hresCOK⟩ :=
                      hcolStep e hge xsC hxSz hxOK vs0 hfa
                    rw [List.range_succ, List.foldlM_append, hc1]
                    simp only [bind, Except.bind, List.foldlM_cons, List.foldlM_nil]
                    have hstepk : stepC k0 c1 = .ok (c1.push resC) := by
                      dsimp only [stepC]
                      simp only [hvs0Sz]
                      rw [hmapC]
                      simp only [bind, Except.bind, hleaf, hcolC, pure, Except.pure]
                    rw [hstepk]
                    refine ⟨c1.push resC, rfl, by simp [hsz1], fun el hel => ?_⟩
                    by_cases heq : el = k0
                    · rw [heq, getElem!_pos (c1.push resC) k0 (by simp [hsz1]),
                        getElem!_pos cols k0 (by omega)]
                      have hpe : (c1.push resC)[k0]'(by simp [hsz1]) = resC := by
                        have := @Array.getElem_push_eq _ c1 resC
                        simpa [hsz1] using this
                      rw [hpe]
                      exact ⟨hresCSz, hresCOK⟩
                    · have hel' : el < k0 := by omega
                      rw [getElem!_pos (c1.push resC) el (by simp [hsz1]; omega),
                        Array.getElem_push_lt (by omega), ← getElem!_pos c1 el (by omega)]
                      exact hok1 el hel'
                obtain ⟨colsC, hcolsC, hcolsCSz, hcolsCOK⟩ := hind es0.length (Nat.le_refl _)
                let resC := (Array.range xsC.size).map fun i =>
                  { val := Val.vec (colsC.map (·[i]!.1)), approx := colsC.any (·[i]!.2) : Out }
                refine ⟨resC, ?_, by simp [resC, hxSz], fun i hi => ?_⟩
                · unfold reduceGroup
                  simp only [hfC, bind, Except.bind, pure, Except.pure]
                  rw [forIn_range_except_eq (f := stepC)]
                  · rw [hvs0Sz, hcolsC]
                  · intro el acc
                    dsimp only [stepC]
                    simp only [bind, Except.bind, pure, Except.pure]
                    generalize hm : xsC.mapM (m := R) (fun
                      | none => Except.ok none
                      | some (.vec es) =>
                        if es.size = vs0.size then Except.ok (some es[el]!)
                        else throw (Fault.unsupported "SIMD reduction of mixed vector sizes")
                      | some _ => throw (Fault.unsupported "SIMD reduction of a vector and a scalar")) = r
                    cases r with
                    | error err => rfl
                    | ok col =>
                      dsimp only
                      cases leafTy vs0[el]! with
                      | none => simp [throw, throwThe, MonadExceptOf.throw]
                      | some t =>
                        dsimp only
                        cases column op s ftz scan t col with
                        | error err => rfl
                        | ok r' => rfl
                · rw [getElem!_pos _ i (by simp; exact hi), getElem!_pos resC i (by simp [resC, hxSz]; exact hi)]
                  simp only [Array.getElem_map, Array.getElem_range, resC]
                  refine ⟨?_, trivial, ?_⟩
                  · show SVsOK e.V (cols.map (·[i]!)) (colsC.map (·[i]!.1)).toList
                    rw [Array.toList_map]
                    refine svsOK_of_getElem (by simp [hcolsLen, hcolsCSz]) fun el h1' h2' => ?_
                    have hel : el < es0.length := by simp [hcolsLen] at h1'; exact h1'
                    simp only [List.getElem_map, Array.getElem_toList]
                    have := (hcolsCOK el hel).2 i hi
                    rw [getElem!_pos cols el (by omega), getElem!_pos colsC el (by omega)] at this
                    exact this.1
                  · rw [Array.any_eq_false]
                    intro el hel
                    have hel' : el < es0.length := by omega
                    have := (hcolsCOK el hel').2 i hi
                    rw [getElem!_pos colsC el (by omega)] at this
                    simp [this.2]
              | _ => exact hfa.elim
        · simp only [hnpos, ↓reduceIte] at h
          obtain ⟨_, _, h1, _⟩ := sm_bind_ok h; exact (sm_unsup_ok h1).elim
      | int w a =>
        dsimp only [svLeafTy] at h
        obtain ⟨hle, hrsSz, hcol⟩ := symColumn_ok hpow h
        refine ⟨hle, hrsSz, fun e hge xsC hxSz hxOK => ?_⟩
        have hfa := findSome_agree hxSz.symm hxOK
        rw [hf] at hfa
        cases hfC : xsC.find? Option.isSome with
        | none => rw [hfC] at hfa; exact hfa.elim
        | some optC =>
          rw [hfC] at hfa
          cases optC with
          | none => exact hfa.elim
          | some vC =>
            have hv' : vC = .int w (Int.u64 (Arg.val e.V w a)) := hfa
            obtain ⟨resC, hcolC, hresCSz, hresCOK⟩ := hcol e hge xsC hxSz hxOK
            refine ⟨resC.map fun (v, ap) => { val := v, approx := ap }, ?_, by simp [hresCSz], fun i hi => ?_⟩
            · unfold reduceGroup
              simp only [hfC, hv', leafTy, hcolC, bind, Except.bind, pure, Except.pure]
            · rw [getElem!_pos (resC.map _) i (by simp [hresCSz]; exact hi)]
              simp only [Array.getElem_map]
              have := hresCOK i hi
              rw [getElem!_pos resC i (by omega)] at this
              exact ⟨this.1, trivial, this.2⟩
      | flt k a =>
        dsimp only [svLeafTy] at h
        obtain ⟨hle, hrsSz, hcol⟩ := symColumn_ok hpow h
        refine ⟨hle, hrsSz, fun e hge xsC hxSz hxOK => ?_⟩
        have hfa := findSome_agree hxSz.symm hxOK
        rw [hf] at hfa
        cases hfC : xsC.find? Option.isSome with
        | none => rw [hfC] at hfa; exact hfa.elim
        | some optC =>
          rw [hfC] at hfa
          cases optC with
          | none => exact hfa.elim
          | some vC =>
            have hv' : vC = .flt k (Int.u64 (Arg.val e.V k.bits a)) := hfa
            obtain ⟨resC, hcolC, hresCSz, hresCOK⟩ := hcol e hge xsC hxSz hxOK
            refine ⟨resC.map fun (v, ap) => { val := v, approx := ap }, ?_, by simp [hresCSz], fun i hi => ?_⟩
            · unfold reduceGroup
              simp only [hfC, hv', leafTy, hcolC, bind, Except.bind, pure, Except.pure]
            · rw [getElem!_pos (resC.map _) i (by simp [hresCSz]; exact hi)]
              simp only [Array.getElem_map]
              have := hresCOK i hi
              rw [getElem!_pos resC i (by omega)] at this
              exact ⟨this.1, trivial, this.2⟩
      | ptr _ _ _ | agg _ | unset =>
        simp [svLeafTy] at h; exact (sm_unsup_ok h).elim


end AIRLean.Prove
