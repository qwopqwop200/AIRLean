import AIRLean.Prove.SimdSemBase

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem AIRLean.Sem.Group

/-! ## Scalar helpers: `identInt`, `symRedInt`, `symFop` -/

private theorem one_shl_sub_one_toNat {w : Nat} (hw0 : 0 < w) (hw64 : w ≤ 64) :
    ((1 : UInt64) <<< (w - 1).toUInt64).toNat = 2 ^ (w - 1) := by
  rw [UInt64.toNat_shiftLeft, show (1 : UInt64).toNat = 1 from rfl,
    UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : w - 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : w - 1 < 64), Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))

private theorem identInt_lt (op : RedOp) (s : Bool) {w : Nat} (hw0 : 0 < w) (hw64 : w ≤ 64) :
    (identInt op s w).toNat < 2 ^ w := by
  have h2w : 1 < 2 ^ w := Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) hw0)
  cases op with
  | sum | or | xor | product => simp [identInt]; omega
  | and => simp [identInt, Sem.toNat_mask w hw64]; omega
  | min =>
    cases s with
    | false => simp only [identInt, Bool.false_eq_true, ↓reduceIte, Sem.toNat_mask w hw64]; omega
    | true =>
      simp only [identInt, ↓reduceIte]
      rw [UInt64.toNat_shiftRight, show (1 : UInt64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by decide : 1 < 64), Sem.toNat_mask w hw64, Nat.shiftRight_eq_div_pow]
      omega
  | max =>
    cases s with
    | false => simp [identInt]; omega
    | true =>
      simp only [identInt, ↓reduceIte, one_shl_sub_one_toNat hw0 hw64]
      exact Nat.pow_lt_pow_right (by omega) (by omega)

private theorem u64_of_imm_lt {w : Nat} (hw64 : w ≤ 64) (x : UInt64) (hlt : x.toNat < 2 ^ w) (V : Nat → PBV) :
    Int.u64 ((Arg.imm x.toNat).val V w) = x := by
  apply UInt64.toNat_inj.mp
  rw [u64_toNat hw64]; simp only [Arg.val, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt

private theorem nat_xor_two_pow_of_lt {y k : Nat} (hy : y < 2 ^ k) : y ^^^ 2 ^ k = 2 ^ k + y := by
  have hor : 2 ^ k + y = 2 ^ k ||| y := by simpa [Nat.shiftLeft_eq] using Nat.shiftLeft_add_eq_or_of_lt (a := 1) hy
  rw [hor]; apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hi : k = i
  · subst hi; simp [Nat.testBit_lt_two_pow hy]
  · simp [hi]

private theorem le_eq_bv {s : Bool} {w : Nat} (hw0 : 0 < w) (hw64 : w ≤ 64) (a b : BitVec w) :
    Group.le s w (Int.u64 a) (Int.u64 b) = (if s then a.sle b else a.ule b) := by
  cases s with
  | false =>
    simp only [Group.le, Bool.false_eq_true, ↓reduceIte, BitVec.ule]
    change decide ((Int.u64 a).toNat ≤ (Int.u64 b).toNat) = decide (a.toNat ≤ b.toNat)
    rw [u64_toNat hw64, u64_toNat hw64]
  | true =>
    simp only [Group.le, ↓reduceIte]
    have hpow : 2 ^ w = 2 ^ (w - 1) + 2 ^ (w - 1) := by
      have := Nat.pow_succ 2 (w - 1); rw [show (w - 1).succ = w by omega] at this; omega
    have hbd : ∀ x : BitVec w, (x.msb = false → x.toNat < 2 ^ (w - 1)) ∧ (x.msb = true → 2 ^ (w - 1) ≤ x.toNat) := fun x =>
      ⟨fun hf => by have := (BitVec.msb_eq_false_iff_two_mul_lt (x := x)).mp hf; omega,
       fun ht => by
         have hne : ¬ x.msb = false := by simp [ht]
         rw [BitVec.msb_eq_false_iff_two_mul_lt] at hne; omega⟩
    have hxor : ∀ x : BitVec w, (Int.u64 x ^^^ ((1 : UInt64) <<< (w - 1).toUInt64)).toNat =
        if x.msb then x.toNat - 2 ^ (w - 1) else x.toNat + 2 ^ (w - 1) := fun x => by
      rw [UInt64.toNat_xor, u64_toNat hw64, one_shl_sub_one_toNat hw0 hw64]
      have hx := x.isLt
      cases hm : x.msb with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [nat_xor_two_pow_of_lt ((hbd x).1 hm), Nat.add_comm]
      | true =>
        simp only [↓reduceIte]
        have hge := (hbd x).2 hm
        have heq : x.toNat = (x.toNat - 2 ^ (w - 1)) ^^^ 2 ^ (w - 1) := by
          rw [nat_xor_two_pow_of_lt (by omega)]; omega
        conv => lhs; rw [heq]
        rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    change decide ((Int.u64 a ^^^ _).toNat ≤ (Int.u64 b ^^^ _).toNat) = a.sle b
    rw [hxor a, hxor b, BitVec.sle, BitVec.toInt_eq_msb_cond, BitVec.toInt_eq_msb_cond]
    have ha_i : (a.toNat : Int) < (2 : Int) ^ w := by exact_mod_cast a.isLt
    have hb_i : (b.toNat : Int) < (2 : Int) ^ w := by exact_mod_cast b.isLt
    have hpow_i : (2 : Int) ^ w = 2 * (2 ^ (w - 1) : Nat) := by exact_mod_cast (by omega : 2 ^ w = 2 * 2 ^ (w - 1))
    cases hma : a.msb <;> cases hmb : b.msb <;>
      simp only [↓reduceIte, Bool.false_eq_true, decide_eq_decide]
    · omega
    · have := (hbd a).1 hma; have := (hbd b).2 hmb; omega
    · have := (hbd a).2 hma; have := (hbd b).1 hmb; omega
    · have := (hbd a).2 hma; have := (hbd b).2 hmb; omega

private theorem symRedInt_minmax_ok {s : Bool} {w : Nat} (hw0 : 0 < w) (hw64 : w ≤ 64)
    {x y t f r : Arg} {ss ss' : SS}
    (h : (do let le ← cmp (if s then .sle else .ule) w x y; ite w le t f).run ss = .ok (r, ss')) :
    SLe ss ss' ∧ ∀ e, Good e ss' →
      Int.u64 (r.val e.V w) =
        if Group.le s w (Int.u64 (x.val e.V w)) (Int.u64 (y.val e.V w)) then Int.u64 (t.val e.V w)
        else Int.u64 (f.val e.V w) := by
  obtain ⟨leA, s1, h1, h2⟩ := sm_bind_ok h
  obtain ⟨le1, hv1⟩ := sm_cmp_ok (by cases s <;> simp) h1
  obtain ⟨le2, hv2⟩ := sm_ite_ok h2
  refine ⟨le1.trans le2, fun e hg => ?_⟩
  rw [hv2 e hg, le_eq_bv hw0 hw64]
  have hbit : (leA.val e.V 1).getLsbD 0 = (if s then (x.val e.V w).sle (y.val e.V w) else (x.val e.V w).ule (y.val e.V w)) := by
    rw [hv1 e (hg.mono le2)]; cases s <;> simp [Node.sem]
  rw [hbit]; cases (if s then (x.val e.V w).sle (y.val e.V w) else (x.val e.V w).ule (y.val e.V w)) <;> rfl

theorem symRedInt_ok {op : RedOp} {s : Bool} {w : Nat} (hw0 : 0 < w) (hw64 : w ≤ 64)
    {a b r : Arg} {ss ss' : SS} (h : (symRedInt op s w a b).run ss = .ok (r, ss')) :
    SLe ss ss' ∧ ∀ e, Good e ss' →
      Int.u64 (r.val e.V w) = redInt op s w (Int.u64 (a.val e.V w)) (Int.u64 (b.val e.V w)) := by
  unfold symRedInt at h
  cases op with
  | sum | product | and | or | xor =>
    obtain ⟨hle, hv⟩ := sm_bin_ok (by simp) h
    refine ⟨hle, fun e hg => UInt64.toNat_inj.mp ?_⟩
    rw [u64_toNat hw64, hv e hg, Node.sem, redInt]
    first
    | (rw [Sem.toNat_and_mask _ _ hw64, UInt64.toNat_add, u64_toNat hw64, u64_toNat hw64, BitVec.toNat_add]
       exact (Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hw64)).symm)
    | (rw [Sem.toNat_and_mask _ _ hw64, UInt64.toNat_mul, u64_toNat hw64, u64_toNat hw64, BitVec.toNat_mul]
       exact (Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hw64)).symm)
    | rw [UInt64.toNat_and, u64_toNat hw64, u64_toNat hw64, BitVec.toNat_and]
    | rw [UInt64.toNat_or, u64_toNat hw64, u64_toNat hw64, BitVec.toNat_or]
    | rw [UInt64.toNat_xor, u64_toNat hw64, u64_toNat hw64, BitVec.toNat_xor]
  | min => exact symRedInt_minmax_ok hw0 hw64 h
  | max =>
    dsimp only at h
    obtain ⟨hle, hv⟩ := symRedInt_minmax_ok hw0 hw64 h
    exact ⟨hle, fun e hg => by rw [hv e hg, redInt]⟩

private theorem fbin_approx_false (op : Float.FBin) {k : FKind} (hk : k ≠ .double) (ftz : Bool)
    (a b : UInt64) : (Float.binop op k ftz a b).approx = false := by
  cases k with
  | half | bfloat => rfl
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
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨by cases k <;> simp_all [Float.signBit, FKind.bits], Float.binop .add k ftz,
      by simp [fop], fbin_approx_false .add hk ftz,
      fun _ _ _ _ _ hr => sm_opq_u64_ok (o := .fbin .add k ftz) hk64 hk64 hk64 hk64 hr⟩
  | product =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨by cases k <;> simp_all [Float.one, FKind.bits], Float.binop .mul k ftz,
      by simp [fop], fbin_approx_false .mul hk ftz,
      fun _ _ _ _ _ hr => sm_opq_u64_ok (o := .fbin .mul k ftz) hk64 hk64 hk64 hk64 hr⟩
  | min =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨by cases k <;> simp_all [Float.qnan, FKind.bits],
      fun x y => ⟨fpick false (ftz && (k == .float || k == .bfloat)) k x y,
        k == .double && Sem.Float.isNaN .double x && Sem.Float.isNaN .double y⟩,
      by simp [fop], fun _ _ => by simp [hkd],
      fun _ _ _ _ _ hr => sm_opq_u64_ok (o := .fpick false (ftz && (k == .float || k == .bfloat)) k) hk64 hk64 hk64 hk64 hr⟩
  | max =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨by cases k <;> simp_all [Float.qnan, FKind.bits],
      fun x y => ⟨fpick true (ftz && (k == .float || k == .bfloat)) k x y,
        k == .double && Sem.Float.isNaN .double x && Sem.Float.isNaN .double y⟩,
      by simp [fop], fun _ _ => by simp [hkd],
      fun _ _ _ _ _ hr => sm_opq_u64_ok (o := .fpick true (ftz && (k == .float || k == .bfloat)) k) hk64 hk64 hk64 hk64 hr⟩
  | and | or | xor => cases h

/-! ## `sklansky`, `butterfly`, `floatCol` -/

private theorem forIn_range'_id {α : Type} (n : Nat) (f : Nat → α → α) (a : α) :
    (forIn [0:n] a (fun i acc => (pure (.yield (f i acc)) : Id (ForInStep α)))).run =
      (List.range n).foldl (fun acc i => f i acc) a := by
  have h := Std.Legacy.Range.forIn_eq_forIn_range' (m := Id) (r := [0:n]) (init := a)
    (f := fun i acc => (pure (.yield (f i acc)) : Id (ForInStep α)))
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] at h
  rw [h, ← List.range_eq_range']
  have hr := ProofUtil.forIn_range'_id_yield (f := fun acc i => f i acc) 0 n a
  rw [← List.range_eq_range'] at hr
  exact hr

private theorem symArrayUpdateStep_ok {k : FKind}
    {v v' : Array Arg} {ss ss' : SS}
    {stepS : Array Arg → Nat → SM (Array Arg)}
    {stepC : Array UInt64 → (Array UInt64 × Bool) → Nat → Array UInt64 × Bool}
    (hstep : ∀ i < v.size, ∀ acc s acc1 s1, acc.size = v.size → (stepS acc i).run s = .ok (acc1, s1) →
      SLe s s1 ∧ acc1.size = v.size ∧
      ∀ e, Good e s1 → ∀ vC p0 : Array UInt64, vC.size = v.size → p0.size = v.size →
        (∀ j < v.size, Int.u64 (v[j]!.val e.V k.bits) = vC[j]!) →
        (∀ j < v.size, Int.u64 (acc[j]!.val e.V k.bits) = p0[j]!) →
        let q := stepC vC (p0, false) i
        q.1.size = v.size ∧ q.2 = false ∧ ∀ j < v.size, Int.u64 (acc1[j]!.val e.V k.bits) = q.1[j]!)
    (h : ((List.range v.size).foldlM stepS v).run ss = .ok (v', ss')) :
    SLe ss ss' ∧ v'.size = v.size ∧
    ∀ e, Good e ss' → ∀ vC : Array UInt64, vC.size = v.size →
      (∀ i < v.size, Int.u64 (v[i]!.val e.V k.bits) = vC[i]!) →
      let res := (List.range v.size).foldl (stepC vC) (vC, false)
      res.1.size = v.size ∧ res.2 = false ∧
      ∀ i < v.size, Int.u64 (v'[i]!.val e.V k.bits) = res.1[i]! :=
  sm_foldlM_ok (List.range v.size)
    (fun xs acc s => acc.size = v.size ∧
      ∀ e, Good e s → ∀ vC : Array UInt64, vC.size = v.size →
        (∀ i < v.size, Int.u64 (v[i]!.val e.V k.bits) = vC[i]!) →
        let res := xs.foldl (stepC vC) (vC, false)
        res.1.size = v.size ∧ res.2 = false ∧
        ∀ i < v.size, Int.u64 (acc[i]!.val e.V k.bits) = res.1[i]!)
    (fun xs i _ acc s acc1 s1 hxs ⟨hsz, hprev⟩ hst => by
      have hi_lt : i < v.size := by have hlen := congrArg List.length hxs; simp at hlen; have := range_elem hxs; omega
      obtain ⟨hle, hsz1, hst1⟩ := hstep i hi_lt acc s acc1 s1 hsz hst
      refine ⟨hle, hsz1, fun e hge vC hvSz hvEq => ?_⟩
      obtain ⟨hrSz, hrAp, hrEq⟩ := hprev e (hge.mono hle) vC hvSz hvEq
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize hp0 : xs.foldl (stepC vC) (vC, false) = p0 at hrSz hrAp hrEq ⊢
      have hp0' : p0 = (p0.1, false) := Prod.ext rfl hrAp
      rw [hp0']
      exact hst1 e hge vC p0.1 hvSz hrSz hvEq hrEq)
    (List.range v.size) [] v ss v' ss' rfl
    ⟨rfl, fun _ _ vC hvSz hvEq => ⟨hvSz, rfl, hvEq⟩⟩ h

private theorem array_set!_agree {k : FKind} {V : Nat → PBV} {n i : Nat} (hi : i < n)
    {acc : Array Arg} {p0 : Array UInt64} {r : Arg} {rC : UInt64}
    (hacc : acc.size = n) (hp0 : p0.size = n)
    (heq : ∀ j < n, Int.u64 (acc[j]!.val V k.bits) = p0[j]!) (hr : Int.u64 (r.val V k.bits) = rC) :
    ∀ j < n, Int.u64 ((acc.set! i r)[j]!.val V k.bits) = (p0.set! i rC)[j]! := fun j hj => by
  by_cases hji : j = i
  · subst hji; rw [ProofUtil.array_getElem!_set!_self (by omega), ProofUtil.array_getElem!_set!_self (by omega)]; exact hr
  · rw [ProofUtil.array_getElem!_set!_ne _ hji, ProofUtil.array_getElem!_set!_ne _ hji]; exact heq j hj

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
  exact symArrayUpdateStep_ok (k := k)
    (stepC := fun _ p i => if (i / d) % 2 == 1 then
      let r := gc p.1[i / (2 * d) * (2 * d) + d - 1]! p.1[i]!
      (p.1.set! i r.bits, p.2 || r.approx) else p)
    (fun i hi acc s acc1 s1 hsz hst => by
      by_cases hodd : ((i / d) % 2 == 1) = true
      · simp only [hodd, ↓reduceIte] at hst
        obtain ⟨r, s0, hr, hp⟩ := sm_bind_ok hst; obtain ⟨rfl, rfl⟩ := sm_pure_ok hp
        obtain ⟨hle, hvr⟩ := hg _ _ _ _ _ hr
        refine ⟨hle, by simp [hsz], fun e hge vC p0 _ hp0 _ hp0Eq => ?_⟩
        simp only [hodd, ↓reduceIte, Array.size_set!, hp0, hgc_ap, Bool.or_false, true_and]
        have hidx_lt : i / (2 * d) * (2 * d) + d - 1 < v.size := by
          have hd0 : 0 < d := by cases d with | zero => simp at hodd | succ _ => omega
          have hdiv : i / d = 2 * (i / (2 * d)) + (i / d) % 2 := by
            have hdm := (Nat.div_add_mod (i / d) 2).symm
            rwa [Nat.div_div_eq_div_mul, Nat.mul_comm d 2] at hdm
          have hrem : (i / d) % 2 = 1 := beq_iff_eq.mp hodd
          have hle_i : i / d * d ≤ i := Nat.div_mul_le_self i d
          rw [hdiv, hrem, Nat.add_mul, Nat.one_mul, Nat.mul_comm 2, Nat.mul_assoc] at hle_i; omega
        exact array_set!_agree hi hsz hp0 hp0Eq (by rw [hvr e hge, hp0Eq _ hidx_lt, hp0Eq i hi])
      · have hf : ((i / d) % 2 == 1) = false := Bool.eq_false_iff.mpr hodd
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at hst
        obtain ⟨rfl, rfl⟩ := sm_pure_ok hst
        exact ⟨SLe.refl _, hsz, fun _ _ _ _ _ hp0 _ hp0Eq => by simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact ⟨hp0, trivial, hp0Eq⟩⟩) h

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
  exact symArrayUpdateStep_ok (k := k)
    (stepC := fun vC p i => let r := gc vC[i]! vC[i ^^^ d]!; (p.1.set! i r.bits, p.2 || r.approx))
    (fun i hi acc s acc1 s1 hsz hst => by
      obtain ⟨r, s0, hr, hp⟩ := sm_bind_ok hst; obtain ⟨rfl, rfl⟩ := sm_pure_ok hp
      obtain ⟨hle, hvr⟩ := hg _ _ _ _ _ hr
      refine ⟨hle, by simp [hsz], fun e hge vC p0 _ hp0 hvEq hp0Eq => ?_⟩
      simp only [Array.size_set!, hp0, hgc_ap, Bool.or_false, true_and]
      have hxor_lt : i ^^^ d < v.size := by rw [hm]; exact ProofUtil.xor_lt_two_pow (hm ▸ hi) (hm ▸ hd)
      exact array_set!_agree hi hsz hp0 hp0Eq (by rw [hvr e hge, hvEq i hi, hvEq (i ^^^ d) hxor_lt])) h

private theorem symDoubleLoop_ok {k : FKind} {P : Array Arg → Prop}
    {stepS : Nat → Array Arg → SM (Array Arg)}
    {stepC : Nat → Nat → (Array UInt64 × Bool) → Array UInt64 × Bool}
    (hstep : ∀ d v v' ss ss', P v → d < v.size → (stepS d v).run ss = .ok (v', ss') →
      SLe ss ss' ∧ v'.size = v.size ∧ P v' ∧
      ∀ e, Good e ss' → ∀ vC : Array UInt64, vC.size = v.size →
        (∀ i < v.size, Int.u64 (v[i]!.val e.V k.bits) = vC[i]!) →
        (stepC v.size d (vC, false)).1.size = v.size ∧ (stepC v.size d (vC, false)).2 = false ∧
        ∀ i < v.size, Int.u64 (v'[i]!.val e.V k.bits) = (stepC v.size d (vC, false)).1[i]!)
    {α : Type} {loopS : Nat → Nat → Array Arg → SM α} {finS : Array Arg → α}
    (h0 : ∀ d v, loopS 0 d v = pure (finS v))
    (hs : ∀ fuel d v, loopS (fuel + 1) d v =
      if d ≥ v.size then pure (finS v) else stepS d v >>= loopS fuel (2 * d))
    {Q : SEnv → α → Array UInt64 → Prop}
    (hQ : ∀ e (v : Array Arg) (vC : Array UInt64), P v → vC.size = v.size →
      (∀ i < v.size, Int.u64 (v[i]!.val e.V k.bits) = vC[i]!) → Q e (finS v) vC) :
    ∀ (fuel d : Nat) (v : Array Arg) (r : α) (ss ss' : SS),
      P v → (loopS fuel d v).run ss = .ok (r, ss') →
      SLe ss ss' ∧
      ∀ e, Good e ss' → ∀ (vC : Array UInt64), vC.size = v.size →
        (∀ i < v.size, Int.u64 (v[i]!.val e.V k.bits) = vC[i]!) →
        let res := (forIn (m := Id) (List.range' 0 fuel 1) (vC, false, d) fun _ p =>
          if p.2.2 ≥ v.size then (pure (.done p) : Id _)
          else
            let p' := stepC v.size p.2.2 (p.1, p.2.1)
            (pure (.yield (p'.1, p'.2, 2 * p.2.2)) : Id _)).run
        res.1.size = v.size ∧ res.2.1 = false ∧ Q e r res.1
  | 0, d, v, r, ss, ss', hP, h => by
    rw [h0] at h; obtain ⟨rfl, rfl⟩ := sm_pure_ok h
    exact ⟨SLe.refl _, fun e _ vC hvSz hvEq => ⟨hvSz, rfl, hQ e v vC hP hvSz hvEq⟩⟩
  | fuel + 1, d, v, r, ss, ss', hP, h => by
    rw [hs] at h
    by_cases hge : d ≥ v.size
    · simp only [hge, ↓reduceIte] at h; obtain ⟨rfl, rfl⟩ := sm_pure_ok h
      refine ⟨SLe.refl _, fun e _ vC hvSz hvEq => ?_⟩
      simp only [List.range'_succ, List.forIn_cons, hge, ↓reduceIte, pure, Id.run]
      exact ⟨hvSz, rfl, hQ e v vC hP hvSz hvEq⟩
    · simp only [hge, ↓reduceIte] at h
      obtain ⟨v1, s1, h1, h2⟩ := sm_bind_ok h
      obtain ⟨le1, hsz1, hP1, hst1⟩ := hstep d v v1 ss s1 hP (by omega) h1
      obtain ⟨le2, hst2⟩ := symDoubleLoop_ok hstep h0 hs hQ fuel (2 * d) v1 r s1 ss' hP1 h2
      refine ⟨le1.trans le2, fun e hge' vC hvSz hvEq => ?_⟩
      obtain ⟨h1Sz, h1Ap, h1Eq⟩ := hst1 e (hge'.mono le2) vC hvSz hvEq
      generalize hp1 : stepC v.size d (vC, false) = p1 at h1Sz h1Ap h1Eq
      have h2res := hst2 e hge' p1.1 (h1Sz.trans hsz1.symm) (fun i hi => h1Eq i (by omega))
      have hsh : (forIn (m := Id) (List.range' 1 fuel 1) (p1.1, false, 2 * d) fun _ p =>
          if p.2.2 ≥ v.size then ForInStep.done p
          else ForInStep.yield ((stepC v.size p.2.2 (p.1, p.2.1)).1, (stepC v.size p.2.2 (p.1, p.2.1)).2, 2 * p.2.2)) =
        (forIn (m := Id) (List.range' 0 fuel 1) (p1.1, false, 2 * d) fun _ p =>
          if p.2.2 ≥ v.size then ForInStep.done p
          else ForInStep.yield ((stepC v.size p.2.2 (p.1, p.2.1)).1, (stepC v.size p.2.2 (p.1, p.2.1)).2, 2 * p.2.2)) :=
        ProofUtil.forIn_const_elem_congr
          (step := fun p : Array UInt64 × Bool × Nat =>
            if p.2.2 ≥ v.size then .done p else .yield ((stepC v.size p.2.2 (p.1, p.2.1)).1, (stepC v.size p.2.2 (p.1, p.2.1)).2, 2 * p.2.2))
          (List.range' 1 fuel 1) (List.range' 0 fuel 1) (p1.1, false, 2 * d) (by simp)
      dsimp only
      rw [List.range'_succ, List.forIn_cons]
      simp only [hge, ↓reduceIte, hp1, h1Ap, Nat.zero_add, pure, bind]
      change let res := (forIn (m := Id) (List.range' 1 fuel 1) (p1.1, false, 2 * d) _).run; res.1.size = v.size ∧ res.2.1 = false ∧ Q e r res.1
      rw [hsh]; rw [hsz1] at h2res; exact h2res

private theorem forIn_nested_range_eq_foldl (n : Nat)
    (innerStep : Array UInt64 → Nat → (Array UInt64 × Bool) → Nat → Array UInt64 × Bool)
    (v0 : Array UInt64) :
    (forIn (m := Id) [0:n] (v0, false, 1) fun _ p =>
      if p.2.2 ≥ n then (pure (.done (p.1, p.2.1, p.2.2)) : Id _)
      else do
        let q ← forIn [0:n] (p.1, p.2.1) fun i q => pure (.yield (innerStep p.1 p.2.2 q i))
        pure (.yield (q.1, q.2, 2 * p.2.2))) =
    (forIn (m := Id) (List.range' 0 n 1) (v0, false, 1) fun _ p =>
      if p.2.2 ≥ n then (pure (.done p) : Id _)
      else
        let p' := (List.range n).foldl (innerStep p.1 p.2.2) (p.1, p.2.1)
        (pure (.yield (p'.1, p'.2, 2 * p.2.2)) : Id _)) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  suffices ∀ (l : List Nat) (st : Array UInt64 × Bool × Nat),
      (forIn (m := Id) l st fun _ p =>
        if p.2.2 ≥ n then (pure (.done (p.1, p.2.1, p.2.2)) : Id _)
        else do
          let q ← forIn [0:n] (p.1, p.2.1) fun i q => pure (.yield (innerStep p.1 p.2.2 q i))
          pure (.yield (q.1, q.2, 2 * p.2.2))) =
      (forIn (m := Id) l st fun _ p =>
        if p.2.2 ≥ n then (pure (.done p) : Id _)
        else
          let p' := (List.range n).foldl (innerStep p.1 p.2.2) (p.1, p.2.1)
          (pure (.yield (p'.1, p'.2, 2 * p.2.2)) : Id _)) from this _ _
  intro l; induction l with
  | nil => intro _; rfl
  | cons _ l ih =>
    intro st; simp only [List.forIn_cons]
    split; · rfl
    · have hi := forIn_range'_id n (fun i q => innerStep st.1 st.2.2 q i) (st.1, st.2.1)
      change (do let q ← forIn (m := Id) [0:n] (st.1, st.2.1) fun i q =>
        (pure (ForInStep.yield (innerStep st.1 st.2.2 q i)) : Id _); (pure (ForInStep.yield (q.1, q.2, 2 * st.2.2)) : Id _)) >>= _ = _
      rw [show (forIn (m := Id) [0:n] (st.1, st.2.1) fun i q =>
        (pure (ForInStep.yield (innerStep st.1 st.2.2 q i)) : Id _)) =
        (List.range n).foldl (innerStep st.1 st.2.2) (st.1, st.2.1) from hi]
      exact ih _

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
  let inner (_ : Array UInt64) (d : Nat) (q : Array UInt64 × Bool) (i : Nat) : Array UInt64 × Bool :=
    if (i / d) % 2 == 1 then
      let r := gc q.1[i / (2 * d) * (2 * d) + d - 1]! q.1[i]!
      (q.1.set! i r.bits, q.2 || r.approx)
    else q
  have hloop := symDoubleLoop_ok (k := k) (P := fun v => v.size = xs.size)
    (stepS := symSklanskyStep gs) (stepC := fun n d q => (List.range n).foldl (inner q.1 d) q)
    (fun d v v' ss ss' hPv _ h1 => by
      obtain ⟨hle, hsz, hst⟩ := symSklanskyStep_ok hgc_ap hg h1
      exact ⟨hle, hsz, hsz.trans hPv, hst⟩)
    (loopS := symSklanskyLoop gs) (finS := id) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (Q := fun e r rC => r.size = xs.size ∧ ∀ i < xs.size, Int.u64 (r[i]!.val e.V k.bits) = rC[i]!)
    (fun _ v _ hPv _ hvEq => ⟨hPv, fun i hi => hvEq i (by omega)⟩)
    xs.size 1 xs xs' ss ss' rfl h
  have hsz' : xs'.size = xs.size := by
    have hSzLoop : ∀ (fuel d : Nat) (v v' : Array Arg) (s0 s1 : SS),
        (symSklanskyLoop gs fuel d v).run s0 = .ok (v', s1) → v'.size = v.size := by
      intro fuel; induction fuel with
      | zero => intro _ _ _ _ _ hm; exact (sm_pure_ok hm).1 ▸ rfl
      | succ fuel ih =>
        intro d v v' s0 s1 hm; unfold symSklanskyLoop at hm
        by_cases hge : d ≥ v.size
        · simp only [hge, ↓reduceIte] at hm; exact (sm_pure_ok hm).1 ▸ rfl
        · simp only [hge, ↓reduceIte] at hm
          obtain ⟨v1, sA, h1, h2⟩ := sm_bind_ok hm
          exact (ih _ _ _ _ _ h2).trans (symSklanskyStep_ok hgc_ap hg h1).2.1
    exact hSzLoop xs.size 1 xs xs' ss ss' h
  refine ⟨hloop.1, hsz', fun e hge xsC hvSz hvEq => ?_⟩
  have hl := hloop.2 e hge xsC hvSz hvEq
  have hsk : sklansky gc xsC =
      let res := (forIn (m := Id) (List.range' 0 xs.size 1) (xsC, false, 1) fun _ p =>
        if p.2.2 ≥ xs.size then (pure (.done p) : Id _)
        else let p' := (List.range xs.size).foldl (inner p.1 p.2.2) (p.1, p.2.1); (pure (.yield (p'.1, p'.2, 2 * p.2.2)) : Id _)).run
      (res.1, res.2.1) := by
    unfold sklansky; simp only [Id.run, hvSz]
    have hfn := forIn_nested_range_eq_foldl xs.size inner xsC
    have hcongr : (forIn (m := Id) [0:xs.size] (xsC, false, 1) fun _ p =>
        if p.2.2 ≥ xs.size then (pure (.done (p.1, p.2.1, p.2.2)) : Id _)
        else do
          let q ← forIn [0:xs.size] (p.1, p.2.1) fun i q =>
            if (i / p.2.2) % 2 == 1 then
              let r := gc q.1[i / (2 * p.2.2) * (2 * p.2.2) + p.2.2 - 1]! q.1[i]!
              pure (.yield (q.1.set! i r.bits, q.2 || r.approx))
            else pure (.yield q)
          pure (.yield (q.1, q.2, 2 * p.2.2))) =
      (forIn (m := Id) [0:xs.size] (xsC, false, 1) fun _ p =>
        if p.2.2 ≥ xs.size then (pure (.done (p.1, p.2.1, p.2.2)) : Id _)
        else do
          let q ← forIn [0:xs.size] (p.1, p.2.1) fun i q => pure (.yield (inner p.1 p.2.2 q i))
          pure (.yield (q.1, q.2, 2 * p.2.2))) := by
      congr 1; funext _ p; split; · rfl
      · congr 1; congr 1; funext i q; dsimp only [inner]; split <;> rfl
    exact congrArg (fun r => (r.1, r.2.1)) (hcongr.trans hfn)
  rw [hsk]; exact ⟨hl.1, hl.2.1, hl.2.2.2⟩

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
  let inner (v0 : Array UInt64) (d : Nat) (q : Array UInt64 × Bool) (i : Nat) : Array UInt64 × Bool :=
    let r := gc v0[i]! v0[i ^^^ d]!
    (q.1.set! i r.bits, q.2 || r.approx)
  have hloop := symDoubleLoop_ok (k := k) (P := fun v => ∃ m, v.size = 2 ^ m)
    (stepS := symButterflyStep gs) (stepC := fun n d q => (List.range n).foldl (inner q.1 d) q)
    (fun d v v' ss ss' hPv hd h1 => by
      obtain ⟨hle, hsz, hst⟩ := symButterflyStep_ok hgc_ap hg hPv hd h1
      exact ⟨hle, hsz, by obtain ⟨m, hm⟩ := hPv; exact ⟨m, by omega⟩, hst⟩)
    (loopS := symButterflyLoop gs) (finS := fun v => v[0]!) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (Q := fun e r rC => Int.u64 (r.val e.V k.bits) = rC[0]!)
    (fun _ v _ hPv _ hvEq => hvEq 0 (by obtain ⟨m, hm⟩ := hPv; rw [hm]; exact Nat.two_pow_pos m))
    xs.size 1 xs r ss ss' hpow h
  refine ⟨hloop.1, fun e hge xsC hvSz hvEq => ?_⟩
  have hl := hloop.2 e hge xsC hvSz hvEq
  have hbt : butterfly gc xsC =
      let res := (forIn (m := Id) (List.range' 0 xs.size 1) (xsC, false, 1) fun _ p =>
        if p.2.2 ≥ xs.size then (pure (.done p) : Id _)
        else let p' := (List.range xs.size).foldl (inner p.1 p.2.2) (p.1, p.2.1); (pure (.yield (p'.1, p'.2, 2 * p.2.2)) : Id _)).run
      (res.1[0]!, res.2.1) := by
    unfold butterfly; simp only [Id.run, hvSz]
    have hswap_for : ∀ (d : Nat) (v0 : Array UInt64) (b0 : Bool),
        (do
          let q ← forIn (m := Id) [0:xs.size] (b0, v0) fun i q =>
            let r := gc v0[i]! v0[i ^^^ d]!
            pure (.yield (q.1 || r.approx, q.2.set! i r.bits))
          pure (ForInStep.yield (q.2, q.1, 2 * d))) =
        (do
          let q ← forIn (m := Id) [0:xs.size] (v0, b0) fun i q => pure (.yield (inner v0 d q i))
          pure (ForInStep.yield (q.1, q.2, 2 * d))) := by
      intro d v0 b0
      have h1 := forIn_range'_id xs.size (fun i (q : Bool × Array UInt64) =>
        let r := gc v0[i]! v0[i ^^^ d]!; (q.1 || r.approx, q.2.set! i r.bits)) (b0, v0)
      have h2 := forIn_range'_id xs.size (fun i q => inner v0 d q i) (v0, b0)
      have hsw : ∀ (l : List Nat) (st : Array UInt64 × Bool),
          l.foldl (fun (q : Bool × Array UInt64) i =>
            let r := gc v0[i]! v0[i ^^^ d]!; (q.1 || r.approx, q.2.set! i r.bits)) (st.2, st.1) =
          let res := l.foldl (inner v0 d) st; (res.2, res.1) := by
        intro l; induction l with | nil => intro _; rfl | cons x l ih => intro st; exact ih (inner v0 d st x)
      have h1' : (forIn (m := Id) [0:xs.size] (b0, v0) fun i q =>
          let r := gc v0[i]! v0[i ^^^ d]!; pure (ForInStep.yield (q.1 || r.approx, q.2.set! i r.bits))) =
          (List.range xs.size).foldl (fun (q : Bool × Array UInt64) i =>
            let r := gc v0[i]! v0[i ^^^ d]!; (q.1 || r.approx, q.2.set! i r.bits)) (b0, v0) := h1
      have h2' : (forIn (m := Id) [0:xs.size] (v0, b0) fun i q =>
          pure (ForInStep.yield (inner v0 d q i))) =
          (List.range xs.size).foldl (inner v0 d) (v0, b0) := h2
      rw [h1', h2', hsw (List.range xs.size) (v0, b0)]; rfl
    have hcongr : (forIn (m := Id) [0:xs.size] (xsC, false, 1) fun _ p =>
        if p.2.2 ≥ xs.size then (pure (.done (p.1, p.2.1, p.2.2)) : Id _)
        else do
          let q ← forIn [0:xs.size] (p.2.1, p.1) fun i q =>
            let r := gc p.1[i]! p.1[i ^^^ p.2.2]!
            pure (.yield (q.1 || r.approx, q.2.set! i r.bits))
          pure (.yield (q.2, q.1, 2 * p.2.2))) =
      (forIn (m := Id) [0:xs.size] (xsC, false, 1) fun _ p =>
        if p.2.2 ≥ xs.size then (pure (.done (p.1, p.2.1, p.2.2)) : Id _)
        else do
          let q ← forIn [0:xs.size] (p.1, p.2.1) fun i q => pure (.yield (inner p.1 p.2.2 q i))
          pure (.yield (q.1, q.2, 2 * p.2.2))) := by
      congr 1; funext _ p
      split
      · rfl
      · exact hswap_for p.2.2 p.1 p.2.1
    exact congrArg (fun r => (r.1[0]!, r.2.1)) (hcongr.trans (forIn_nested_range_eq_foldl xs.size inner xsC))
  rw [hbt]; exact ⟨hl.2.1, hl.2.2⟩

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
  obtain ⟨r, s1, h1, h2⟩ := sm_bind_ok h; obtain ⟨rfl, rfl⟩ := sm_pure_ok h2
  obtain ⟨hle, hres⟩ := sm_foldlM_ok xs.toList
    (fun done acc s => ∀ e, Good e s → ∀ xsC : Array UInt64, xsC.size = xs.size →
      (∀ i < xs.size, Int.u64 (xs[i]!.val e.V k.bits) = xsC[i]!) →
      Int.u64 (acc.val e.V k.bits) = (xsC.toList.take done.length).foldl (fun a b => (gc a b).bits) idn)
    (fun done x rest acc s acc1 s1 hdone hinv hst => by
      obtain ⟨hle, hvr⟩ := hgs acc x s acc1 s1 hst
      refine ⟨hle, fun e hge xsC hvSz hvEq => ?_⟩
      obtain ⟨hlen, hx_eq, htake⟩ := list_foldl_take_step hdone (by simpa using hvSz)
      have hlen' : done.length < xs.size := by simpa using hlen
      have hx' : x = xs[done.length]! := by
        rw [hx_eq, getElem!_pos xs.toList done.length hlen, getElem!_pos xs done.length hlen']; rfl
      simp only [List.length_append, List.length_cons, List.length_nil]
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, hvr e hge,
        hinv e (hge.mono hle) xsC hvSz hvEq, hx', hvEq done.length hlen'])
    xs.toList [] (.imm idn.toNat) ss r ss' rfl
    (fun e _ _ _ _ => u64_of_imm_lt hk64 idn hidn_lt e.V) h1
  refine ⟨hk, hle, by simp, fun e hge xsC hvSz hvEq =>
    ⟨Array.replicate xsC.size (xsC.foldl (fun a b => (gc a b).bits) idn), ?_, by simp [hvSz], fun i hi => ?_⟩⟩
  · rcases hop with rfl | rfl <;> (unfold floatCol; simp only [hfopC, hkd, Bool.false_and]; rfl)
  · have hr := hres e hge xsC hvSz hvEq
    simp only [List.nil_append, List.take_of_length_le (show xsC.toList.length ≤ xs.toList.length by simp [hvSz])] at hr
    rcases xsC with ⟨lC⟩; simp only [List.foldl_toArray'] at hr ⊢
    rw [getElem!_pos _ i (by simp; exact hi), getElem!_pos _ i (by simp [hvSz]; exact hi)]; simp [hr]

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
  obtain ⟨r, s1, h1, h2⟩ := sm_bind_ok h; obtain ⟨rfl, rfl⟩ := sm_pure_ok h2
  obtain ⟨hle, hbt⟩ := symButterfly_ok hgc_ap hgs hpow h1
  refine ⟨hk, hle, by simp, fun e hge xsC hvSz hvEq => ?_⟩
  obtain ⟨hap, hval⟩ := hbt e hge xsC hvSz hvEq
  refine ⟨Array.replicate xsC.size (butterfly gc xsC).1, ?_, by simp [hvSz], fun i hi => ?_⟩
  · cases op with
    | min => exact absurd rfl hop.1
    | max => exact absurd rfl hop.2
    | _ => unfold floatCol; simp only [hfopC, hap]; rfl
  · rw [getElem!_pos _ i (by simp; exact hi), getElem!_pos _ i (by simp [hvSz]; exact hi)]; simp [hval]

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
  let exclVal (xsC : Array UInt64) (i : Nat) : UInt64 :=
    if i == 0 then idn else let v := (sklansky gc xsC).1[i - 1]!; if fz then Float.flush k v else v
  obtain ⟨le2, hexclLen, hexcl⟩ := sm_mapM_ok h3
    (fun i a s => ∀ e, Good e s → ∀ xsC : Array UInt64, xsC.size = xs.size →
      (∀ j < xs.size, Int.u64 (xs[j]!.val e.V k.bits) = xsC[j]!) →
      Int.u64 (a.val e.V k.bits) = exclVal xsC i)
    (fun _ _ _ _ hp hle e hge => hp e (hge.mono hle))
    (fun i hi s0 a s' hle0 hm => by
      have hi_lt : i < xs.size := List.mem_range.mp hi
      by_cases hi0 : (i == 0) = true
      · simp only [hi0, ↓reduceIte] at hm; obtain ⟨rfl, rfl⟩ := sm_pure_ok hm
        exact ⟨SLe.refl _, fun e _ _ _ _ => by simp only [exclVal, hi0, ↓reduceIte]; exact u64_of_imm_lt hk64 idn hidn_lt e.V⟩
      · have hi0f : (i == 0) = false := Bool.eq_false_iff.mpr hi0
        have hi_pos : 0 < i := by cases i with | zero => simp at hi0f | succ _ => omega
        simp only [hi0f, Bool.false_eq_true, ↓reduceIte] at hm
        by_cases hfz : fz = true
        · simp only [fz] at hfz; simp only [hfz, ↓reduceIte] at hm
          obtain ⟨hleF, hvalF⟩ := sm_opq_u64_ok (o := .fflush k) hk64 hk64 hk64 hk64 hm
          refine ⟨hleF, fun e hge xsC hvSz hvEq => ?_⟩
          have hsk_res := hsk e (hge.mono (hle0.trans hleF)) xsC hvSz hvEq
          simp only [exclVal, hi0f, Bool.false_eq_true, ↓reduceIte, fz, hfz]
          have hvf := hvalF e hge; simp only [Opq.width, Opq.argWidth, Opq.eval] at hvf
          rw [hvf, hsk_res.2.2 (i - 1) (by omega)]
        · have hfzf : fz = false := Bool.eq_false_iff.mpr hfz
          simp only [fz] at hfzf; simp only [hfzf, Bool.false_eq_true, ↓reduceIte] at hm
          obtain ⟨rfl, rfl⟩ := sm_pure_ok hm
          refine ⟨SLe.refl _, fun e hge xsC hvSz hvEq => ?_⟩
          have hsk_res := hsk e (hge.mono hle0) xsC hvSz hvEq
          simp only [exclVal, hi0f, Bool.false_eq_true, ↓reduceIte, fz, hfzf]
          exact hsk_res.2.2 (i - 1) (by omega))
  have hexclSz : excl.toArray.size = xs.size := by simpa using hexclLen
  have hexcl_at : ∀ e, Good e s2 → ∀ xsC : Array UInt64, xsC.size = xs.size →
      (∀ j < xs.size, Int.u64 (xs[j]!.val e.V k.bits) = xsC[j]!) →
      ∀ i < xs.size, Int.u64 (excl.toArray[i]!.val e.V k.bits) = ((Array.range xsC.size).map (exclVal xsC))[i]! := by
    intro e hge xsC hvSz hvEq i hi
    have h1i := hexcl i (by simp at hexclLen; omega) (by simp; exact hi) e hge xsC hvSz hvEq
    simp only [List.getElem_range] at h1i
    rw [getElem!_pos excl.toArray i (by omega), getElem!_pos _ i (by simp [hvSz]; exact hi)]
    simpa [hvSz] using h1i
  cases incl with
  | false =>
    simp only [Bool.not_false, ↓reduceIte] at h4; obtain ⟨rfl, rfl⟩ := sm_pure_ok h4
    refine ⟨hk, le1.trans le2, hexclSz, fun e hge xsC hvSz hvEq =>
      ⟨(Array.range xsC.size).map (exclVal xsC), ?_, by simp [hvSz], hexcl_at e hge xsC hvSz hvEq⟩⟩
    unfold floatCol; simp only [hfopC, (hsk e (hge.mono le2) xsC hvSz hvEq).2.1]; rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h4
    obtain ⟨rsL, s3, h5, h6⟩ := sm_bind_ok h4; obtain ⟨rfl, rfl⟩ := sm_pure_ok h6
    obtain ⟨le3, hrsLen, hrs⟩ := sm_mapM_ok h5
      (fun i a s => ∀ e, Good e s → ∀ xsC : Array UInt64, xsC.size = xs.size →
        (∀ j < xs.size, Int.u64 (xs[j]!.val e.V k.bits) = xsC[j]!) →
        Int.u64 (a.val e.V k.bits) = (gc (exclVal xsC i) xsC[i]!).bits)
      (fun _ _ _ _ hp hle e hge => hp e (hge.mono hle))
      (fun i hi s0 a s' hle0 hm => by
        have hi_lt : i < xs.size := List.mem_range.mp hi
        obtain ⟨hle, hvr⟩ := hgs _ _ _ _ _ hm
        refine ⟨hle, fun e hge xsC hvSz hvEq => ?_⟩
        have h1i := hexcl_at e (hge.mono (hle0.trans hle)) xsC hvSz hvEq i hi_lt
        rw [getElem!_pos ((Array.range xsC.size).map (exclVal xsC)) i (by simp [hvSz]; exact hi_lt), Array.getElem_map, Array.getElem_range] at h1i
        rw [hvr e hge, h1i, hvEq i hi_lt])
    refine ⟨hk, (le1.trans le2).trans le3, by simpa using hrsLen, fun e hge xsC hvSz hvEq => ?_⟩
    let exclC := (Array.range xsC.size).map (exclVal xsC)
    let rsC0 := (Array.range xsC.size).map fun i => gc exclC[i]! xsC[i]!
    have hany : rsC0.any (·.approx) = false := by
      rw [Array.any_eq_false]; intro i hi
      simp only [rsC0, Array.size_map, Array.size_range] at hi
      simp [rsC0, hgc_ap]
    refine ⟨rsC0.map (·.bits), ?_, by simp [rsC0, hvSz], fun i hi => ?_⟩
    · unfold floatCol
      simp only [hfopC, (hsk e (hge.mono (le2.trans le3)) xsC hvSz hvEq).2.1,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.false_or, exclC, rsC0, hany, exclVal, fz, pure, Except.pure]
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
  obtain ⟨hkd', h⟩ := sm_ite_unsup_left_ok h
  have hkd : (k == .double) = false := Bool.eq_false_iff.mpr hkd'
  have hk : k ≠ .double := fun he => by rw [he] at hkd; simp at hkd
  have hk64 : k.bits ≤ 64 := fkind_bits_le k
  cases hfop : symFop op k ftz with
  | none => rw [hfop] at h; exact (sm_unsup_ok h).elim
  | some p =>
    obtain ⟨gs, idn⟩ := p; rw [hfop] at h; dsimp only at h
    obtain ⟨hidn_lt, gc, hfopC, hgc_ap, hgs⟩ := symFop_ok hk hfop
    cases scan with
    | none =>
      cases op with
      | min => exact symFloatCol_minmax_ok hk hkd hk64 hidn_lt hfopC (.inl rfl) hgs h
      | max => exact symFloatCol_minmax_ok hk hkd hk64 hidn_lt hfopC (.inr rfl) hgs h
      | _ => exact symFloatCol_butterfly_ok hpow hk hfopC hgc_ap ⟨by decide, by decide⟩ hgs h
    | some _ => exact symFloatCol_scan_ok hk hk64 hidn_lt hfopC hgc_ap hgs h

/-! ## `symColumn` and `symReduceGroup` -/

theorem forIn_list_except {α β : Type} (l : List α) (f : α → β → R β) (b : β) :
    (forIn (m := R) l b fun x acc => do pure (.yield (← f x acc))) =
      l.foldlM (fun acc x => f x acc) b := by
  induction l generalizing b with
  | nil => rfl
  | cons x l ih =>
    simp only [List.forIn_cons, List.foldlM_cons, bind, Except.bind]
    cases f x b with | error _ => rfl | ok b' => exact ih b'

private theorem forIn_range_except {α : Type} (n : Nat) (f : Nat → α → R α) (a : α) :
    (forIn [0:n] a fun i acc => do pure (.yield (← f i acc))) =
      (List.range n).foldlM (fun acc i => f i acc) a := by
  have h := Std.Legacy.Range.forIn_eq_forIn_range' (m := R) (r := [0:n]) (init := a)
    (f := fun i acc => do pure (.yield (← f i acc)))
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] at h
  rw [h, ← List.range_eq_range']; exact forIn_list_except (List.range n) f a

theorem forIn_range_except_eq {α : Type} (n : Nat)
    (g : Nat → α → R (ForInStep α)) (f : Nat → α → R α) (a : α)
    (h : ∀ i acc, g i acc = (f i acc >>= fun a' => pure (.yield a'))) :
    forIn (m := R) [0:n] a g = (List.range n).foldlM (fun acc i => f i acc) a := by
  rw [← forIn_range_except]; congr 1; funext i acc; exact h i acc

private theorem col_gather_ok {w : Nat} (hw64 : w ≤ 64) {idn : UInt64} (hidn_lt : idn.toNat < 2 ^ w)
    {xs : Array (Option SV)} {bs : List Arg} {ss s1 : SS}
    {fS : Option SV → SM Arg}
    {stepC : Array (Option Val) → Nat → Array UInt64 × Option Nat × Option Nat → R (Array UInt64 × Option Nat × Option Nat)}
    (hfS : ∀ opt s0 a s', (fS opt).run s0 = .ok (a, s') → SLe s0 s' ∧
      ∀ (e : SEnv) (oc : Option Val), OptSVOK e.V opt oc →
        (oc = none ∧ a = .imm idn.toNat) ∨
        (∃ b, Int.u64 (a.val e.V w) = b ∧
          ∀ (xsC : Array (Option Val)) (i : Nat) (arr : Array UInt64),
            xsC[i]! = oc → stepC xsC i (arr, none, none) = .ok (arr.set! i b, none, none)))
    (hnoneC : ∀ (xsC : Array (Option Val)) (i : Nat) (arr : Array UInt64),
      xsC[i]! = none → stepC xsC i (arr, none, none) = .ok (arr, none, none))
    (h1 : (xs.toList.mapM fS).run ss = .ok (bs, s1)) :
    SLe ss s1 ∧ bs.length = xs.size ∧
    ∀ (e : SEnv) (xsC : Array (Option Val)), xsC.size = xs.size →
      (∀ i < xs.size, OptSVOK e.V xs[i]! xsC[i]!) →
      ∃ bsC : Array UInt64,
        (List.range xsC.size).foldlM (fun st i => stepC xsC i st) (Array.replicate xsC.size idn, none, none) =
          .ok (bsC, none, none) ∧
        bsC.size = xs.size ∧
        ∀ i < xs.size, Int.u64 (bs[i]!.val e.V w) = bsC[i]! := by
  obtain ⟨le1, hbsLen, hbs⟩ := sm_mapM_ok h1
    (fun opt a _ => ∀ (e : SEnv) (oc : Option Val), OptSVOK e.V opt oc →
      (oc = none ∧ a = .imm idn.toNat) ∨
      (∃ b, Int.u64 (a.val e.V w) = b ∧
        ∀ (xsC : Array (Option Val)) (i : Nat) (arr : Array UInt64),
          xsC[i]! = oc → stepC xsC i (arr, none, none) = .ok (arr.set! i b, none, none)))
    (fun _ _ _ _ hp _ => hp)
    (fun opt _ _ _ _ _ hm => hfS opt _ _ _ hm)
  have hbsLen' : bs.length = xs.size := by simpa using hbsLen
  refine ⟨le1, hbsLen', fun e xsC hxSz hxOK => ?_⟩
  have hind : ∀ k0 ≤ xs.size,
      ∃ bsC : Array UInt64,
        (List.range k0).foldlM (fun st i => stepC xsC i st) (Array.replicate xs.size idn, none, none) =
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
      have hbi := hbs k0 (by omega) (by simp; omega) e xsC[k0]!
        (by rw [Array.getElem_toList, ← getElem!_pos xs k0 (by omega)]; exact hxOK k0 (by omega))
      rw [← getElem!_pos bs k0 (by omega)] at hbi
      rcases hbi with ⟨hn, ha⟩ | ⟨b, hbk, hsc⟩
      · refine ⟨bs1, by rw [hnoneC xsC k0 bs1 hn]; rfl, hsz1, fun i hi => ?_,
          fun i hge' hi => htail1 i (by omega) hi⟩
        by_cases hik : i = k0
        · rw [hik, htail1 k0 (Nat.le_refl _) (by omega), ha]; exact u64_of_imm_lt hw64 idn hidn_lt e.V
        · exact heq1 i (by omega)
      · refine ⟨bs1.set! k0 b, by rw [hsc xsC k0 bs1 rfl]; rfl, by simp [hsz1], fun i hi => ?_, fun i hge' hi => ?_⟩
        · by_cases hik : i = k0
          · subst hik; rw [ProofUtil.array_getElem!_set!_self (by omega)]; exact hbk
          · rw [ProofUtil.array_getElem!_set!_ne _ hik]; exact heq1 i (by omega)
        · rw [ProofUtil.array_getElem!_set!_ne _ (by omega)]; exact htail1 i (by omega) hi
  obtain ⟨bsC, hfoldC, hbsCSz, hbsCEq, _⟩ := hind xs.size (Nat.le_refl _)
  exact ⟨bsC, hxSz ▸ hfoldC, hbsCSz, hbsCEq⟩

theorem symColumn_ok {op : RedOp} {s ftz : Bool} {scan : Option Bool} {t : Ty}
    {xs : Array (Option SV)} (hpow : ∃ m, xs.size = 2 ^ m) {rs : Array SV} {ss ss' : SS}
    (h : (symColumn op s ftz scan t xs).run ss = .ok (rs, ss')) :
    SLe ss ss' ∧ rs.size = xs.size ∧
    ∀ e, Good e ss' → ∀ xsC : Array (Option Val), xsC.size = xs.size →
      (∀ i < xs.size, OptSVOK e.V xs[i]! xsC[i]!) →
      ∃ resC : Array (Val × Bool), column op s ftz scan t xsC = .ok resC ∧
        resC.size = xs.size ∧
        ∀ i < xs.size, SVOK e.V rs[i]! resC[i]!.1 ∧ resC[i]!.2 = false := by
  unfold symColumn at h
  cases t with
  | int w =>
    dsimp only at h
    obtain ⟨hokw, h⟩ := sm_ite_unsup_ok h
    simp only [okW, Bool.and_eq_true, decide_eq_true_eq] at hokw
    obtain ⟨hw0, hw64⟩ := hokw
    let idn := identInt op s w
    have hidn_lt : idn.toNat < 2 ^ w := identInt_lt op s hw0 hw64
    let stepInt (xsC : Array (Option Val)) (i : Nat) (st : Array UInt64 × Option Nat × Option Nat) :
        R (Array UInt64 × Option Nat × Option Nat) :=
      match xsC[i]! with
      | none => pure st
      | some (.poison _) => pure (st.1, st.2.1 <|> some i, st.2.2)
      | some (.undef _) => pure (st.1.set! i 0, st.2.1, st.2.2 <|> some i)
      | some (.int w' b) =>
        if w' = w then pure (st.1.set! i b, st.2.1, st.2.2)
        else throw (.unsupported "SIMD reduction of mixed widths")
      | some _ => throw (.unsupported "SIMD reduction operand")
    obtain ⟨bs, s1, h1, h2⟩ := sm_bind_ok h
    obtain ⟨le1, hbsLen', hcol_loop⟩ := col_gather_ok hw64 hidn_lt (stepC := stepInt)
      (fun opt _ a _ hm => by
        cases opt with
        | none => obtain ⟨rfl, rfl⟩ := sm_pure_ok hm; exact ⟨SLe.refl _, fun _ oc hoc => by cases oc with | none => exact .inl ⟨rfl, rfl⟩ | some _ => exact hoc.elim⟩
        | some sv => cases sv with
          | int w' a' =>
            dsimp only at hm
            obtain ⟨hweq, hm'⟩ := sm_ite_unsup_ok hm
            obtain rfl : w' = w := beq_iff_eq.mp hweq
            obtain ⟨rfl, rfl⟩ := sm_pure_ok hm'
            refine ⟨SLe.refl _, fun e oc hoc => ?_⟩
            cases oc with
            | none => exact hoc.elim
            | some vc =>
              have hvc : vc = .int w' (Int.u64 (a.val e.V w')) := hoc
              exact .inr ⟨Int.u64 (a.val e.V w'), rfl, fun xsC i arr hx => by simp [stepInt, hx, hvc, pure, Except.pure]⟩
          | _ => exact (sm_unsup_ok hm).elim)
      (fun xsC i arr hx => by simp [stepInt, hx, pure, Except.pure]) h1
    cases scan with
    | none =>
      obtain ⟨r, s0, hr, hp0⟩ := sm_bind_ok h2
      obtain ⟨rsA, s2, hp1, hp2⟩ := sm_bind_ok hp0
      obtain ⟨rfl, rfl⟩ := sm_pure_ok hp1; obtain ⟨rfl, rfl⟩ := sm_pure_ok hp2
      obtain ⟨le2, hres⟩ := sm_foldlM_ok (f := symRedInt op s w) bs
        (fun done acc ss0 => ∀ e, Good e ss0 → ∀ bsC : Array UInt64, bsC.size = xs.size →
          (∀ i < xs.size, Int.u64 (bs[i]!.val e.V w) = bsC[i]!) →
          Int.u64 (acc.val e.V w) = (bsC.toList.take done.length).foldl (redInt op s w) idn)
        (fun done x rest acc ss0 acc1 s1 hdone hinv hst => by
          obtain ⟨hle, hvr⟩ := symRedInt_ok hw0 hw64 hst
          refine ⟨hle, fun e hge bsC hbSz hbEq => ?_⟩
          obtain ⟨hlen, hx_eq, htake⟩ := list_foldl_take_step (xsC := bsC) hdone (by omega)
          simp only [List.length_append, List.length_cons, List.length_nil]
          rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, hvr e hge,
            hinv e (hge.mono hle) bsC hbSz hbEq, hx_eq, hbEq done.length (by omega)])
        bs [] (.imm idn.toNat) s1 r ss' rfl
        (fun e _ _ _ _ => u64_of_imm_lt hw64 idn hidn_lt e.V) hr
      refine ⟨le1.trans le2, by simp, fun e hge xsC hxSz hxOK => ?_⟩
      obtain ⟨bsC, hloopC, hbsCSz, hbsCEq⟩ := hcol_loop e xsC hxSz hxOK
      have hr_eq : Int.u64 (r.val e.V w) = bsC.foldl (redInt op s w) idn := by
        have h1' := hres e hge bsC hbsCSz hbsCEq
        simp only [List.nil_append, List.take_of_length_le (show bsC.toList.length ≤ bs.length by simp [hbsCSz, hbsLen'])] at h1'
        rcases bsC with ⟨lC⟩; simpa [List.foldl_toArray'] using h1'
      let resC := (Array.range xsC.size).map fun i => (Val.int w (Array.replicate xsC.size (bsC.foldl (redInt op s w) idn))[i]!, false)
      refine ⟨resC, ?_, by simp [resC, hxSz], fun i hi => ?_⟩
      · unfold column; simp only [bind, Except.bind, pure, Except.pure]
        rw [forIn_range_except_eq (f := stepInt xsC)]
        · rw [hloopC]; rfl
        · intro i ⟨_, _, _⟩; dsimp only [stepInt]
          cases xsC[i]! with | none => rfl | some v => cases v with
            | int w' _ => by_cases hw' : w' = w <;> simp [hw', bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
            | _ => simp [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
      · rw [getElem!_pos _ i (by simp; exact hi), getElem!_pos resC i (by simp [resC, hxSz]; exact hi)]
        simp only [Array.getElem_map, Array.getElem_replicate, resC, Array.getElem_range]
        rw [getElem!_pos _ i (by simp [hxSz]; exact hi)]; simp only [Array.getElem_replicate]
        exact ⟨congrArg (Val.int w) hr_eq.symm, trivial⟩
    | some incl =>
      obtain ⟨incls, s0, hinc, hp0⟩ := sm_bind_ok h2
      obtain ⟨le2, hincSz, hincRes⟩ := sm_foldlM_ok bs
        (fun done acc ss0 => acc.size = done.length ∧
          ∀ e, Good e ss0 → ∀ bsC : Array UInt64, bsC.size = xs.size →
            (∀ i < xs.size, Int.u64 (bs[i]!.val e.V w) = bsC[i]!) →
            let inclC := (bsC.toList.take done.length).foldl
              (fun (a : Array UInt64) b => a.push (redInt op s w (a.back?.getD idn) b)) #[]
            inclC.size = done.length ∧
            ∀ i < done.length, Int.u64 (acc[i]!.val e.V w) = inclC[i]!)
        (fun done x rest acc ss0 acc1 s1 hdone ⟨haccSz, hprev⟩ hst => by
          obtain ⟨gval, s', hg, hpu⟩ := sm_bind_ok hst; obtain ⟨rfl, rfl⟩ := sm_pure_ok hpu
          obtain ⟨hle, hvr⟩ := symRedInt_ok hw0 hw64 hg
          refine ⟨hle, by simp [haccSz], fun e hge bsC hbSz hbEq => ?_⟩
          obtain ⟨hlen, hx_eq, htake⟩ := list_foldl_take_step (xsC := bsC) hdone (by omega)
          obtain ⟨hiSz, hiEq⟩ := hprev e (hge.mono hle) bsC hbSz hbEq
          simp only [List.length_append, List.length_cons, List.length_nil]
          rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
          generalize hinclC : (bsC.toList.take done.length).foldl _ #[] = inclC at hiSz hiEq ⊢
          refine ⟨by simp [hiSz], fun i hi => ?_⟩
          have hback : Int.u64 ((acc.back?.getD (.imm idn.toNat)).val e.V w) = inclC.back?.getD idn := by
            cases hdl : done.length with
            | zero => simp [Array.back?, show acc.size = 0 by omega, show inclC.size = 0 by omega]; exact u64_of_imm_lt hw64 idn hidn_lt e.V
            | succ m =>
              rw [Array.back?, Array.back?, Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem (by omega)]
              simp only [haccSz, hiSz, hdl, Nat.add_sub_cancel, Option.getD_some,
                ← getElem!_pos acc m (by omega), ← getElem!_pos inclC m (by omega)]
              exact hiEq m (by omega)
          by_cases hik : i = done.length
          · subst hik
            have ha' := ProofUtil.array_getElem!_push_self acc gval; rw [haccSz] at ha'
            have hc' := ProofUtil.array_getElem!_push_self inclC (redInt op s w (inclC.back?.getD idn) bsC[done.length]!); rw [hiSz] at hc'
            rw [ha', hc', hvr e hge, hback, hx_eq, hbEq done.length (by omega)]
          · rw [ProofUtil.array_getElem!_push_lt (by omega), ProofUtil.array_getElem!_push_lt (by omega)]
            exact hiEq i (by omega))
        bs [] #[] s1 incls s0 rfl
        ⟨rfl, fun _ _ _ _ _ => ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩ hinc
      simp only [List.nil_append] at hincSz
      have hinc_arr : ∀ e, Good e s0 → ∀ bsC : Array UInt64, bsC.size = xs.size →
          (∀ i < xs.size, Int.u64 (bs[i]!.val e.V w) = bsC[i]!) →
          let inclC := bsC.foldl (fun (a : Array UInt64) b => a.push (redInt op s w (a.back?.getD idn) b)) #[]
          inclC.size = xs.size ∧ ∀ i < xs.size, Int.u64 (incls[i]!.val e.V w) = inclC[i]! := by
        intro e hge bsC hbsCSz hbsCEq
        obtain ⟨hszC, heqC⟩ := hincRes e hge bsC hbsCSz hbsCEq
        simp only [List.nil_append] at hszC heqC
        have htake : bsC.toList.take bs.length = bsC.toList := List.take_of_length_le (by simp [hbsCSz, hbsLen'])
        rw [htake, hbsLen'] at hszC heqC
        rcases bsC with ⟨lC⟩; simpa [List.foldl_toArray'] using And.intro hszC heqC
      cases incl with
      | true =>
        simp only [↓reduceIte] at hp0
        obtain ⟨rsA, s2, hp1, hp2⟩ := sm_bind_ok hp0
        obtain ⟨hrsa, hs2⟩ := sm_pure_ok hp1; rw [hrsa, hs2] at hp2; obtain ⟨rfl, rfl⟩ := sm_pure_ok hp2
        refine ⟨le1.trans le2, by simp [hincSz, hbsLen'], fun e hge xsC hxSz hxOK => ?_⟩
        obtain ⟨bsC, hloopC, hbsCSz, hbsCEq⟩ := hcol_loop e xsC hxSz hxOK
        obtain ⟨_, hincCEq⟩ := hinc_arr e hge bsC hbsCSz hbsCEq
        let inclC := bsC.foldl (fun (a : Array UInt64) b => a.push (redInt op s w (a.back?.getD idn) b)) #[]
        let resC := (Array.range xsC.size).map fun i => (Val.int w inclC[i]!, false)
        refine ⟨resC, ?_, by simp [resC, hxSz], fun i hi => ?_⟩
        · unfold column; simp only [bind, Except.bind, pure, Except.pure]
          rw [forIn_range_except_eq (f := stepInt xsC)]
          · rw [hloopC]; rfl
          · intro i ⟨_, _, _⟩; dsimp only [stepInt]
            cases xsC[i]! with | none => rfl | some v => cases v with
              | int w' _ => by_cases hw' : w' = w <;> simp [hw', bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
              | _ => simp [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
        · rw [getElem!_pos _ i (by simp [hincSz, hbsLen']; exact hi), getElem!_pos resC i (by simp [resC, hxSz]; exact hi)]
          simp only [Array.getElem_map, resC, Array.getElem_range]
          rw [← getElem!_pos incls i (by omega)]
          exact ⟨congrArg (Val.int w) (hincCEq i hi).symm, trivial⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hp0
        obtain ⟨rsA, s2, hp1, hp2⟩ := sm_bind_ok hp0
        obtain ⟨hrsa, hs2⟩ := sm_pure_ok hp1; rw [hrsa, hs2] at hp2; obtain ⟨rfl, rfl⟩ := sm_pure_ok hp2
        refine ⟨le1.trans le2, by simp, fun e hge xsC hxSz hxOK => ?_⟩
        obtain ⟨bsC, hloopC, hbsCSz, hbsCEq⟩ := hcol_loop e xsC hxSz hxOK
        obtain ⟨_, hincCEq⟩ := hinc_arr e hge bsC hbsCSz hbsCEq
        let inclC := bsC.foldl (fun (a : Array UInt64) b => a.push (redInt op s w (a.back?.getD idn) b)) #[]
        let exclC := (Array.range xsC.size).map fun i => if i == 0 then idn else inclC[i - 1]!
        let resC := (Array.range xsC.size).map fun i => (Val.int w exclC[i]!, false)
        refine ⟨resC, ?_, by simp [resC, hxSz], fun i hi => ?_⟩
        · unfold column; simp only [bind, Except.bind, pure, Except.pure]
          rw [forIn_range_except_eq (f := stepInt xsC)]
          · rw [hloopC]; rfl
          · intro i ⟨_, _, _⟩; dsimp only [stepInt]
            cases xsC[i]! with | none => rfl | some v => cases v with
              | int w' _ => by_cases hw' : w' = w <;> simp [hw', bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
              | _ => simp [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
        · rw [getElem!_pos _ i (by simp; exact hi), getElem!_pos resC i (by simp [resC, hxSz]; exact hi)]
          simp only [Array.getElem_map, Array.getElem_range, resC]
          rw [getElem!_pos exclC i (by simp [exclC, hxSz]; exact hi)]
          simp only [exclC, Array.getElem_map, Array.getElem_range]
          cases i with
          | zero => simp only [beq_self_eq_true, ↓reduceIte]; exact ⟨congrArg (Val.int w) (u64_of_imm_lt hw64 idn hidn_lt e.V).symm, trivial⟩
          | succ i' =>
            simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, Nat.add_sub_cancel]
            exact ⟨congrArg (Val.int w) (hincCEq i' (by omega)).symm, trivial⟩
  | float k =>
    dsimp only at h
    obtain ⟨hkd', h⟩ := sm_ite_unsup_left_ok h
    have hkd : (k == .double) = false := Bool.eq_false_iff.mpr hkd'
    have hk : k ≠ .double := fun he => by rw [he] at hkd; simp at hkd
    have hk64 : k.bits ≤ 64 := fkind_bits_le k
    cases hfop : symFop op k ftz with
    | none => rw [hfop] at h; exact (sm_unsup_ok h).elim
    | some p =>
      obtain ⟨gs, idn⟩ := p; rw [hfop] at h; dsimp only at h
      obtain ⟨hidn_lt, gc, hfopC, _, _⟩ := symFop_ok hk hfop
      let stepFlt (xsC : Array (Option Val)) (i : Nat) (st : Array UInt64 × Option Nat × Option Nat) :
          R (Array UInt64 × Option Nat × Option Nat) :=
        match xsC[i]! with
        | none => pure st
        | some (.poison _) => pure (st.1, st.2.1 <|> some i, st.2.2)
        | some (.undef _) => pure (st.1.set! i 0, st.2.1, st.2.2 <|> some i)
        | some (.flt k' b) =>
          if k' == k then pure (st.1.set! i b, st.2.1, st.2.2)
          else throw (.unsupported "SIMD reduction of mixed formats")
        | some _ => throw (.unsupported "SIMD reduction operand")
      obtain ⟨bs, s1, h1, h2⟩ := sm_bind_ok h
      obtain ⟨rsA, s2, h3, h4⟩ := sm_bind_ok h2
      obtain ⟨rfl, rfl⟩ := sm_pure_ok h4
      obtain ⟨le1, hbsLen', hcol_loop⟩ := col_gather_ok hk64 hidn_lt (stepC := stepFlt)
        (fun opt _ a _ hm => by
          cases opt with
          | none => obtain ⟨rfl, rfl⟩ := sm_pure_ok hm; exact ⟨SLe.refl _, fun _ oc hoc => by cases oc with | none => exact .inl ⟨rfl, rfl⟩ | some _ => exact hoc.elim⟩
          | some sv => cases sv with
            | flt k' a' =>
              dsimp only at hm
              obtain ⟨hkeq, hm'⟩ := sm_ite_unsup_ok hm
              cases fkind_beq hkeq
              obtain ⟨rfl, rfl⟩ := sm_pure_ok hm'
              refine ⟨SLe.refl _, fun e oc hoc => ?_⟩
              cases oc with
              | none => exact hoc.elim
              | some vc =>
                have hvc : vc = .flt k (Int.u64 (a.val e.V k.bits)) := hoc
                exact .inr ⟨Int.u64 (a.val e.V k.bits), rfl, fun xsC i arr hx => by simp [stepFlt, hx, hvc, pure, Except.pure]⟩
            | _ => exact (sm_unsup_ok hm).elim)
        (fun xsC i arr hx => by simp [stepFlt, hx, pure, Except.pure]) h1
      obtain ⟨_, le2, hrsSz, hfc⟩ := symFloatCol_ok
        (by obtain ⟨m, hm⟩ := hpow; exact ⟨m, by simp [hbsLen', hm]⟩) h3
      refine ⟨le1.trans le2, by simp [hrsSz, hbsLen'], fun e hge xsC hxSz hxOK => ?_⟩
      obtain ⟨bsC, hfoldC, hbsCSz, hbsCEq⟩ := hcol_loop e xsC hxSz hxOK
      obtain ⟨rsC, hfcC, hrsCSz, hrsCEq⟩ := hfc e hge bsC (by simp [hbsCSz, hbsLen']) fun i hi => by
        have hi' : i < xs.size := by simp [hbsLen'] at hi; exact hi
        rw [getElem!_pos bs.toArray i hi, List.getElem_toArray, ← getElem!_pos bs i (by omega)]
        exact hbsCEq i hi'
      let resC := (Array.range xsC.size).map fun i => (Val.flt k rsC[i]!, false)
      refine ⟨resC, ?_, by simp [resC, hxSz], fun i hi => ?_⟩
      · unfold column; simp only [hfopC, bind, Except.bind, pure, Except.pure]
        rw [forIn_range_except_eq (f := stepFlt xsC)]
        · rw [hfoldC]; dsimp only; rw [hfcC]; rfl
        · intro i ⟨_, _, _⟩; dsimp only [stepFlt]
          cases xsC[i]! with
          | none => rfl
          | some v => cases v with
            | flt k' _ => by_cases hk' : (k' == k) = true <;> simp [hk', bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
            | _ => simp [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
      · rw [getElem!_pos _ i (by simp [hrsSz, hbsLen']; exact hi), getElem!_pos resC i (by simp [resC, hxSz]; exact hi)]
        simp only [Array.getElem_map, resC, Array.getElem_range]
        have := hrsCEq i (by simp [hbsLen']; exact hi)
        rw [getElem!_pos rsA i (by simp [hrsSz, hbsLen']; exact hi)] at this
        exact ⟨congrArg (Val.flt k) this.symm, trivial⟩
  | _ => exact (sm_unsup_ok h).elim

private theorem findSome_agree {V : Nat → PBV} {xs : Array (Option SV)} {xsC : Array (Option Val)}
    (hsz : xs.size = xsC.size) (hok : ∀ i < xs.size, OptSVOK V xs[i]! xsC[i]!) :
    match xs.find? Option.isSome, xsC.find? Option.isSome with
    | none, none => True
    | some a, some b => OptSVOK V a b
    | _, _ => False := by
  have aux : ∀ (l1 : List (Option SV)) (l2 : List (Option Val)), l1.length = l2.length →
      (∀ i (h1 : i < l1.length) (h2 : i < l2.length), OptSVOK V l1[i] l2[i]) →
      match l1.find? Option.isSome, l2.find? Option.isSome with
      | none, none => True | some a, some b => OptSVOK V a b | _, _ => False := by
    intro l1; induction l1 with
    | nil => intro l2 hl _; cases l2 with | nil => trivial | cons _ _ => simp at hl
    | cons a l1 ih =>
      intro l2 hl hall; cases l2 with | nil => simp at hl | cons b l2 =>
      have h0 := hall 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      cases a <;> cases b
      · exact ih l2 (Nat.succ.inj hl) fun i h1 h2 => hall (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
      · exact h0.elim
      · exact h0.elim
      · exact h0
  rcases xs with ⟨l1⟩; rcases xsC with ⟨l2⟩
  simp only [List.find?_toArray]
  exact aux l1 l2 (by simpa using hsz) fun i h1 h2 => by
    have := hok i (by simpa using h1)
    rwa [getElem!_pos l1.toArray i (by simpa using h1), getElem!_pos l2.toArray i (by simpa using h2)] at this

private theorem svLeafTy_sound {V : Nat → PBV} {v : SV} {vc : Val} {t : Ty}
    (hok : SVOK V v vc) (ht : svLeafTy v = some t) : leafTy vc = some t := by
  cases v with
  | int _ _ | flt _ _ => simp only [svLeafTy, Option.some.injEq] at ht; subst ht; rw [hok]; rfl
  | _ => simp [svLeafTy] at ht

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
        obtain ⟨hnpos, h⟩ := sm_ite_unsup_ok h
        obtain ⟨cols, s1, h1, h2⟩ := sm_bind_ok h; obtain ⟨rfl, rfl⟩ := sm_pure_ok h2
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
          (fun el hel _ _ _ _ hm => by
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
              (fun opt _ _ _ _ _ hopt => by
                cases opt with
                | none =>
                  obtain ⟨rfl, rfl⟩ := sm_pure_ok hopt
                  exact ⟨SLe.refl _, fun _ oc hoc => by cases oc with | none => exact ⟨none, rfl, trivial⟩ | some _ => exact hoc.elim⟩
                | some sv => cases sv with
                  | vec es =>
                    dsimp only at hopt
                    cases hsz : (es.length == es0.length) with
                    | false => simp only [hsz, Bool.false_eq_true, ↓reduceIte] at hopt; exact (sm_unsup_ok hopt).elim
                    | true =>
                      simp only [hsz, ↓reduceIte] at hopt
                      have hesLen : es.length = es0.length := beq_iff_eq.mp hsz
                      obtain ⟨rfl, rfl⟩ := sm_pure_ok hopt
                      refine ⟨SLe.refl _, fun e oc hoc => ?_⟩
                      cases oc with | none => exact hoc.elim | some vc => cases vc with
                      | vec ves =>
                        have hvesSz : ves.size = es0.length := by have := SVsOK.length hoc; simp at this; omega
                        refine ⟨some ves[el]!, by simp [hvesSz, pure, Except.pure], ?_⟩
                        rw [getElem!_pos es el (by omega), getElem!_pos ves el (by omega)]
                        show SVOK e.V es[el] ves[el]
                        have := SVsOK.getElem hoc el (by omega) (by simp; omega)
                        simpa [Array.getElem_toList] using this
                      | _ => exact hoc.elim
                  | _ => exact (sm_unsup_ok hopt).elim)
            have hcolLen' : colL.length = xs.size := by simpa using hcolLen
            cases ht : svLeafTy es0[el]! with
            | none => rw [ht] at hB; exact (sm_unsup_ok hB).elim
            | some t =>
              rw [ht] at hB; dsimp only at hB
              obtain ⟨leB, hresSz, hcolOK⟩ := symColumn_ok
                (by obtain ⟨m, hm⟩ := hpow; exact ⟨m, by simp [hcolLen', hm]⟩) hB
              refine ⟨leA.trans leB, by simp [hresSz, hcolLen'], fun e hge xsC hxSz hxOK vs0 hvs0 => ?_⟩
              obtain ⟨colCL, hcolCL, hcolCLLen, hcolCLOK⟩ := ProofUtil.list_mapM_except_ok_of_forall
                (f := fun oc : Option Val => match oc with
                  | none => (pure none : R (Option Val))
                  | some (.vec es) => if es.size = es0.length then (pure (some es[el]!) : R (Option Val))
                      else throw (Fault.unsupported "SIMD reduction of mixed vector sizes")
                  | some _ => throw (Fault.unsupported "SIMD reduction of a vector and a scalar"))
                (l := xsC.toList)
                (P := fun i _ rc => ∀ (hi : i < colL.length), OptSVOK e.V colL[i] rc)
                (fun i hi => by
                  have hi' : i < xs.size := by simp [hxSz] at hi; exact hi
                  have hok_i := hxOK i hi'
                  rw [getElem!_pos xs i hi', getElem!_pos xsC i (by omega)] at hok_i
                  obtain ⟨rc, hrc, hokc⟩ := hcolMap i (by omega) (by simp; exact hi') e xsC.toList[i] hok_i
                  exact ⟨rc, hrc, fun _ => hokc⟩)
              have hvs0Sz : vs0.size = es0.length := by have := SVsOK.length hvs0; simp at this; omega
              have hleaf : leafTy vs0[el]! = some t := by
                have hok_el := SVsOK.getElem hvs0 el hel_lt (by simp; omega)
                rw [getElem!_pos es0 el hel_lt] at ht
                rw [getElem!_pos vs0 el (by omega)]
                exact svLeafTy_sound (by simpa [Array.getElem_toList] using hok_el) ht
              obtain ⟨resC, hcolC, hresCSz, hresCOK⟩ := hcolOK e hge colCL.toArray
                (by simp [hcolCLLen, hxSz, hcolLen']) fun i hi => by
                  have hi' : i < colL.length := by simpa using hi
                  rw [getElem!_pos colL.toArray i hi, getElem!_pos colCL.toArray i (by simp [hcolCLLen, hxSz]; omega)]
                  exact hcolCLOK i (by simp [hcolCLLen, hxSz]; omega) (by simp [hxSz]; omega) hi'
              exact ⟨colCL.toArray, by rw [Array.mapM_eq_mapM_toList, hcolCL]; rfl,
                t, hleaf, resC, hcolC, by simpa [hcolLen'] using hresCSz, fun i hi => hresCOK i (by simp [hcolLen']; exact hi)⟩)
        simp only [List.length_range] at hcolsLen
        refine ⟨le1, by simp, fun e hge xsC hxSz hxOK => ?_⟩
        have hfa := findSome_agree hxSz.symm hxOK; rw [hf] at hfa
        cases hfC : xsC.find? Option.isSome with
        | none => rw [hfC] at hfa; exact hfa.elim
        | some optC =>
          rw [hfC] at hfa; cases optC with | none => exact hfa.elim | some vC => cases vC with
          | vec vs0 =>
            have hvs0Sz : vs0.size = es0.length := by have := SVsOK.length hfa; simp at this; omega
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
                have hkel := hcols k0 (by omega) (by simp; omega); simp only [List.getElem_range] at hkel
                obtain ⟨colC, hmapC, t, hleaf, resC, hcolC, hresCSz, hresCOK⟩ := hkel.2 e hge xsC hxSz hxOK vs0 hfa
                rw [List.range_succ, List.foldlM_append, hc1]
                simp only [bind, Except.bind, List.foldlM_cons, List.foldlM_nil]
                have hstepk : stepC k0 c1 = .ok (c1.push resC) := by
                  dsimp only [stepC]; simp only [hvs0Sz]; rw [hmapC]
                  simp only [bind, Except.bind, hleaf, hcolC, pure, Except.pure]
                rw [hstepk]
                refine ⟨c1.push resC, rfl, by simp [hsz1], fun el hel => ?_⟩
                by_cases heq : el = k0
                · rw [heq, ← hsz1, ProofUtil.array_getElem!_push_self, hsz1, getElem!_pos cols k0 (by omega)]
                  exact ⟨hresCSz, hresCOK⟩
                · rw [ProofUtil.array_getElem!_push_lt (by omega)]; exact hok1 el (by omega)
            obtain ⟨colsC, hcolsC, hcolsCSz, hcolsCOK⟩ := hind es0.length (Nat.le_refl _)
            let resC := (Array.range xsC.size).map fun i =>
              { val := Val.vec (colsC.map (·[i]!.1)), approx := colsC.any (·[i]!.2) : Out }
            refine ⟨resC, ?_, by simp [resC, hxSz], fun i hi => ?_⟩
            · unfold reduceGroup; simp only [hfC, bind, Except.bind, pure, Except.pure]
              rw [forIn_range_except_eq (f := stepC)]
              · rw [hvs0Sz, hcolsC]
              · intro el _; dsimp only [stepC]; simp only [bind, Except.bind, pure, Except.pure]
                cases xsC.mapM (m := R) (fun | none => Except.ok none | some (.vec es) => if es.size = vs0.size then Except.ok (some es[el]!) else throw (Fault.unsupported "SIMD reduction of mixed vector sizes") | some _ => throw (Fault.unsupported "SIMD reduction of a vector and a scalar")) with
                | error _ => rfl
                | ok col =>
                  dsimp only
                  cases leafTy vs0[el]! with
                  | none => simp [throw, throwThe, MonadExceptOf.throw]
                  | some t => dsimp only; cases column op s ftz scan t col <;> rfl
            · rw [getElem!_pos _ i (by simp; exact hi), getElem!_pos resC i (by simp [resC, hxSz]; exact hi)]
              simp only [Array.getElem_map, Array.getElem_range, resC]
              refine ⟨?_, trivial, ?_⟩
              · show SVsOK e.V (cols.map (·[i]!)) (colsC.map (·[i]!.1)).toList
                rw [Array.toList_map]
                refine svsOK_of_getElem (by simp [hcolsLen, hcolsCSz]) fun el h1' _ => ?_
                have hel : el < es0.length := by simp [hcolsLen] at h1'; exact h1'
                simp only [List.getElem_map, Array.getElem_toList]
                have := (hcolsCOK el hel).2 i hi
                rw [getElem!_pos cols el (by omega), getElem!_pos colsC el (by omega)] at this
                exact this.1
              · rw [Array.any_eq_false]; intro el hel
                have := (hcolsCOK el (by omega)).2 i hi
                rw [getElem!_pos colsC el (by omega)] at this; simp [this.2]
          | _ => exact hfa.elim
      | int _ _ | flt _ _ =>
        dsimp only [svLeafTy] at h
        obtain ⟨hle, hrsSz, hcol⟩ := symColumn_ok hpow h
        refine ⟨hle, hrsSz, fun e hge xsC hxSz hxOK => ?_⟩
        have hfa := findSome_agree hxSz.symm hxOK; rw [hf] at hfa
        cases hfC : xsC.find? Option.isSome with
        | none => rw [hfC] at hfa; exact hfa.elim
        | some optC =>
          rw [hfC] at hfa; cases optC with | none => exact hfa.elim | some vC =>
          have hleaf : leafTy vC = some _ := svLeafTy_sound hfa rfl
          have hnv : ∀ es, vC ≠ .vec es := fun es he => by rw [he] at hleaf; cases hleaf
          obtain ⟨resC, hcolC, hresCSz, hresCOK⟩ := hcol e hge xsC hxSz hxOK
          refine ⟨resC.map fun (v, ap) => { val := v, approx := ap }, ?_, by simp [hresCSz], fun i hi => ?_⟩
          · unfold reduceGroup; rw [hfC]; dsimp only
            cases vC with
            | vec es => exact absurd rfl (hnv es)
            | _ => simp only [hleaf, hcolC, bind, Except.bind, pure, Except.pure]
          · rw [getElem!_pos (resC.map _) i (by simp [hresCSz]; exact hi)]; simp only [Array.getElem_map]
            have := hresCOK i hi; rw [getElem!_pos resC i (by omega)] at this
            exact ⟨this.1, trivial, this.2⟩
      | _ => simp [svLeafTy] at h; exact (sm_unsup_ok h).elim

end AIRLean.Prove
