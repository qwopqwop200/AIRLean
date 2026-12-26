import AIRLean.Sem.Finder
import AIRLean.Sem.MonitorSound
import AIRLean.Sem.Int
import AIRLean.Sem.ProofUtil

/-!
# Soundness of the finder's shadow rules

Proves soundness of `partShadow` (`partShadow_bitsExact`, `partVal_*`, `partOp_*`), taint-only
rules (`taintOne_not_bitsExact`, `ptrSh_not_bitsExact`, `racySh_not_bitsExact`, `raise_not_bitsExact`,
`schedDep_rmw`), and `DiffExec.untie` (`untie_lane`, `untie_spec`).
-/

namespace AIRLean.Sem.FinderSoundSh
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Shadow AIRLean.Sem.Finder AIRLean.Sem.ProofUtil

def bit (x : UInt64) (i : Nat) : Bool := x.toBitVec.getLsbD i
theorem ext_bits {x y : UInt64} (h : ∀ i, bit x i = bit y i) : x = y :=
  UInt64.toBitVec_inj.1 (BitVec.eq_of_getLsbD_eq fun i _ => h i)
theorem bit_and (x y : UInt64) (i : Nat) : bit (x &&& y) i = (bit x i && bit y i) := by simp [bit]
theorem bit_or (x y : UInt64) (i : Nat) : bit (x ||| y) i = (bit x i || bit y i) := by simp [bit]
theorem bit_xor (x y : UInt64) (i : Nat) : bit (x ^^^ y) i = (bit x i ^^ bit y i) := by simp [bit]
theorem bit_not (x : UInt64) (i : Nat) : bit (~~~x) i = (decide (i < 64) && !bit x i) := by simp [bit]
theorem bit_shr (x s : UInt64) (i : Nat) : bit (x >>> s) i = bit x (s.toNat % 64 + i) := by simp [bit, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight]
theorem bit_zero (i : Nat) : bit 0 i = false := by simp [bit]
theorem bit_ge (x : UInt64) {i : Nat} (h : 64 ≤ i) : bit x i = false := by simp [bit, BitVec.getLsbD_of_ge _ _ h]
theorem bit_one (i : Nat) : bit 1 i = decide (i = 0) := by simp [bit]
theorem bit_toNat (x : UInt64) (j : Nat) : bit x j = x.toNat.testBit j := rfl
theorem eq_zero_iff (x : UInt64) : x = 0 ↔ ∀ i, bit x i = false :=
  ⟨fun h i => h ▸ bit_zero i, fun h => ext_bits fun i => (h i).trans (bit_zero i).symm⟩

local syntax "bit_simp" (Lean.Parser.Tactic.location)? : tactic
local macro_rules | `(tactic| bit_simp $[$loc:location]?) => `(tactic| simp only [bit_and, bit_or, bit_xor, bit_not, bit_shr, bit_zero, bit_one] $[$loc:location]?)

theorem shr_and_one (x s : UInt64) : ((x >>> s) &&& 1 == 1) = bit x (s.toNat % 64) :=
  Bool.eq_iff_iff.2 (by
    simp only [beq_iff_eq]
    exact ⟨fun e => by have := congrArg (bit · 0) e; bit_simp at this; simpa using this,
      fun hb => ext_bits fun i => by bit_simp; by_cases hi : i = 0 <;> simp [hi, hb]⟩)

theorem agree_bit {x y a : UInt64} (h : (x ^^^ y) &&& ~~~a = 0) {j : Nat} (hj : bit a j = false) :
    bit x j = bit y j := by
  have := congrArg (bit · j) h; bit_simp at this; rw [hj] at this
  by_cases hl : j < 64; · cases hx : bit x j <;> cases hy : bit y j <;> simp_all
  · rw [bit_ge x (by omega), bit_ge y (by omega)]

def partVal (keep shift fill sign v : UInt64) : UInt64 :=
  ((v &&& keep) >>> shift) ||| (if fill != 0 && (v >>> sign) &&& 1 == 1 then fill else 0)

theorem narrow_zero {a keep shift fill sign : UInt64}
    (h : (if fill != 0 && (a >>> sign) &&& 1 == 1 then ((a &&& keep) >>> shift) ||| fill else (a &&& keep) >>> shift) = 0) :
    (a &&& keep) >>> shift = 0 ∧ (fill ≠ 0 → bit a (sign.toNat % 64) = false) := by
  split at h
  · next hc => simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
               exact absurd ((eq_zero_iff _).2 fun i => (Bool.or_eq_false_iff.1 (bit_or _ _ i ▸ (eq_zero_iff _).1 h i)).2) hc.1
  · next hc => simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, not_and, shr_and_one] at hc; exact ⟨h, fun hf => by simpa using hc hf⟩

theorem partVal_agree {u t keep shift fill sign v w : UInt64}
    (hu : (if fill != 0 && (u >>> sign) &&& 1 == 1 then ((u &&& keep) >>> shift) ||| fill else (u &&& keep) >>> shift) = 0)
    (ht : (if fill != 0 && (t >>> sign) &&& 1 == 1 then ((t &&& keep) >>> shift) ||| fill else (t &&& keep) >>> shift) = 0)
    (h : (v ^^^ w) &&& ~~~(u ||| t) = 0) : partVal keep shift fill sign v = partVal keep shift fill sign w := by
  obtain ⟨hu1, hu2⟩ := narrow_zero hu; obtain ⟨ht1, ht2⟩ := narrow_zero ht; unfold partVal
  have hcond : (fill != 0 && (v >>> sign) &&& 1 == 1) = (fill != 0 && (w >>> sign) &&& 1 == 1) := by
    cases hf : (fill != 0)
    · rfl
    · simp only [Bool.true_and, shr_and_one]
      have hf : fill ≠ 0 := by simpa using hf
      exact agree_bit h (by simp [bit_or, hu2 hf, ht2 hf])
  rw [hcond]; congr 1; apply ext_bits; intro i; bit_simp
  have e1 := congrArg (bit · i) hu1; have e2 := congrArg (bit · i) ht1; bit_simp at e1 e2
  cases hk : bit keep (shift.toNat % 64 + i); simp; simp only [hk, Bool.and_true] at e1 e2 ⊢; exact agree_bit h (by simp [bit_or, e1, e2])

theorem partShadow_bitsExact {x : Sh} {b : Bad} {keep shift fill sign u t : UInt64}
    (hx : x.bad = some b) (hv : b.kind.varies = true) (hp : b.part = some (u, t))
    (h : (partShadow x b keep shift fill sign).bitsExact = true) :
    b.taint = false ∧ ∀ v w : UInt64, (v ^^^ w) &&& ~~~(u ||| t) = 0 → partVal keep shift fill sign v = partVal keep shift fill sign w := by
  unfold partShadow at h; rw [hp] at h; dsimp only at h
  generalize hnu : (if (fill != 0 && (u >>> sign) &&& 1 == 1) = true then ((u &&& keep) >>> shift) ||| fill else (u &&& keep) >>> shift) = nu at h
  generalize hnt : (if (fill != 0 && (t >>> sign) &&& 1 == 1) = true then ((t &&& keep) >>> shift) ||| fill else (t &&& keep) >>> shift) = nt at h
  by_cases h0 : nu = 0
  · subst h0; by_cases h1 : b.taint = false ∧ nt = 0
    · exact ⟨h1.1, fun _ _ hvw => partVal_agree hnu (h1.2 ▸ hnt) hvw⟩
    · have hc : (b.taint || nt != 0) = true := by cases hb : b.taint <;> simp_all
      simp only [beq_self_eq_true, ↓reduceIte, hc, Sh.bitsExact, Bool.and_eq_true, beq_iff_eq] at h; cases hl : x.lvl <;> simp [hl, Lvl.join] at h
  · simp only [beq_iff_eq, h0, ↓reduceIte] at h; split at h <;> simp [Sh.bitsExact, hx, hv] at h

theorem taintOne_not_bitsExact (x : Sh) : (taintOne x).bitsExact = false := by simp [taintOne, Sh.bitsExact]
theorem ptrSh_not_bitsExact (x : Sh) : (ptrSh x).bitsExact = false := by unfold ptrSh; split; simp [Sh.bitsExact]; cases x.lvl <;> simp [Sh.bitsExact, Lvl.join]
theorem racySh_not_bitsExact {b : Bad} (hb : b.kind = .race) (x : Sh) : (racySh b x).bitsExact = false := by simp [racySh, Sh.bitsExact, hb, Kind.varies]
theorem raise_not_bitsExact (s : Sh) : s.raise.bitsExact = false := rfl
theorem schedDep_rmw (aw : Std.HashMap (Nat × Nat × Nat) Awr) (key : Nat × Nat × Nat) (lin ep tid : Nat) :
    (schedDep aw key lin ep tid .rmw).2 = true := by unfold schedDep; split <;> rfl

theorem flush_not_nan {k : FKind} {b : UInt64} (h : Float.isNaN k b = false) (ftz : Bool) : Float.isNaN k (Float.fz32 k ftz b) = false := by
  unfold Float.fz32; split
  · unfold Float.flush; split
    · have hk : Float.signBit k &&& Float.absMask k = 0 := by cases k <;> decide
      simp only [Float.isNaN, show b &&& Float.signBit k &&& Float.absMask k = 0 by rw [UInt64.and_assoc, hk, UInt64.and_zero]]; cases k <;> decide
    · exact h
  · exact h

theorem noTie {ftz : Bool} {k : FKind} {a b : UInt64} (ht : DiffExec.bitTie ftz (.flt k a) (.flt k b) = false)
    (ha : Float.isNaN k a = false) (hb : Float.isNaN k b = false) : a = b ∨ Float.key k (Float.fz32 k ftz a) ≠ Float.key k (Float.fz32 k ftz b) := by
  by_cases e : a = b; · exact .inl e
  right; have hk : (k == k) = true := by cases k <;> rfl
  have hfa := flush_not_nan ha ftz; have hfb := flush_not_nan hb ftz
  simp only [DiffExec.bitTie, hk, Bool.true_and, Bool.and_eq_false_iff, bne_eq_false_iff_eq, e, false_or, Float.fcmp, Float.fz32, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at ht
  simp only [Float.fz32] at hfa hfb ⊢; simp only [hfa, hfb, Bool.or_self, Bool.not_false, Bool.true_eq_false, false_or, beq_eq_false_iff_ne] at ht; exact ht

theorem key_lt_or_gt {x y : UInt64} (h : x ≠ y) : x < y ∨ y < x :=
  (Nat.lt_or_gt_of_ne fun e => h (UInt64.toNat_inj.1 e)).imp UInt64.lt_iff_toNat_lt.2 UInt64.lt_iff_toNat_lt.2

theorem untie_lane {ftz : Bool} {k : FKind} {a b : UInt64} (ht : DiffExec.bitTie ftz (.flt k a) (.flt k b) = false)
    (ha : Float.isNaN k a = false) (hb : Float.isNaN k b = false) (isMax tf tf' : Bool) :
    Float.minmax isMax tf k ftz a b = Float.minmax isMax tf' k ftz b a := by
  rcases noTie ht ha hb with rfl | e; · simp only [Float.minmax, ite_self]
  simp only [Float.minmax, ha, hb, Bool.false_eq_true, ↓reduceIte]
  have hlt_facts : ∀ {x y : UInt64}, x < y → ¬ y < x ∧ x ≠ y ∧ y ≠ x := fun h =>
    ⟨fun h2 => absurd (UInt64.lt_trans h h2) (UInt64.lt_irrefl _),
     fun he => absurd (he ▸ h) (UInt64.lt_irrefl _),
     fun he => absurd (he ▸ h) (UInt64.lt_irrefl _)⟩
  rcases key_lt_or_gt e with h | h <;> (
    obtain ⟨h', hne, hne'⟩ := hlt_facts h
    cases isMax <;> cases tf <;> cases tf' <;> simp [h, h', hne, hne', GT.gt])

theorem untie_spec (o : DiffExec.Opts) (ins : Eval.PI) (regs : Array Val) (shOf : Eval.Opnd → Shd) (s : Shd) :
    (DiffExec.untie o ins regs shOf s = s) ∨
    ∃ name fl args, ins.op = .ext name fl args ∧ args.size = 2 ∧ o.untie.contains ins.line = true ∧
      (∀ a ∈ args, (shOf a).clean = true) ∧
      (((DiffExec.lanes (Eval.fetch regs args[0]!)).zip (DiffExec.lanes (Eval.fetch regs args[1]!))).any fun (a, b) => DiffExec.bitTie o.ftz a b) = false ∧
      (∀ v ∈ DiffExec.lanes (Eval.fetch regs args[0]!) ++ DiffExec.lanes (Eval.fetch regs args[1]!), ∃ k b, v = .flt k b ∧ Float.isNaN k b = false) ∧
      DiffExec.untie o ins regs shOf s = .exact := by
  unfold DiffExec.untie; split
  · next name fl args hop =>
    split; exact .inl rfl
    next hc =>
      simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, not_or, Bool.not_eq_false, Decidable.not_not, Array.all_eq_true'] at hc
      dsimp only; split; exact .inl rfl
      next hc2 =>
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Option.isSome_iff_ne_none, Decidable.not_not, bne_iff_ne, ne_eq] at hc2
        exact .inr ⟨name, fl, args, hop, hc.1.2, hc.1.1, hc.2, hc2.1.1.1, fun v hv => by
          have h := Array.any_eq_false'.1 hc2.1.1.2 v hv; split at h; exact ⟨_, _, rfl, by simpa using h⟩; simp at h, rfl⟩
  · exact .inl rfl

theorem bit_low {s : UInt64} (hs : s.toNat < 64) (j : Nat) : bit (((1 : UInt64) <<< s) - 1) j = decide (j < s.toNat) := by
  rw [bit_toNat]
  have h1 : ((1 : UInt64) <<< s).toNat = 2 ^ s.toNat := by
    rw [show s = s.toNat.toUInt64 from UInt64.ofNat_toNat.symm]
    simpa using u64_shl_toNat 1 s.toNat hs (by simp; exact Nat.pow_lt_pow_right (by omega) hs)
  rw [u64_sub_toNat (by rw [h1, UInt64.toNat_one]; exact Nat.one_le_two_pow), h1, UInt64.toNat_one, Nat.testBit_two_pow_sub_one]

theorem bit_mask {w : Nat} (hw : w ≤ 64) (j : Nat) : bit (mask w) j = decide (j < w) := by
  unfold mask; split
  · have hw64 : w = 64 := by omega
    subst hw64
    by_cases hj : j < 64
    · exact (Nat.testBit_two_pow_sub_one 64 j).trans (by simp [hj])
    · simp [hj, bit_ge _ (by omega : 64 ≤ j)]
  · rw [bit_low (by simp; omega), show w.toUInt64.toNat = w by simp; omega]

theorem partVal_nofill (keep shift sign x : UInt64) : partVal keep shift 0 sign x = (x &&& keep) >>> shift := by
  unfold partVal; exact ext_bits fun _ => by simp

theorem bit_width {w : Nat} (hw : w ≤ 64) {x : UInt64} (hx : x &&& ~~~mask w = 0) {j : Nat} (h : bit x j = true) : j < w := by
  have := congrArg (bit · j) hx; bit_simp at this; rw [bit_mask hw, h, Bool.true_and] at this
  by_cases hj : j < 64
  · simpa [hj] using this
  · rw [bit_ge x (by omega)] at h; cases h

theorem partOp_trunc (t : IR.Ty) (w : Nat) (a : Eval.Opnd) (f : Val) (hw : w ≤ 64) :
    partOp (.cast .trunc [] t (.int w) a f) = some (a, mask w, 0, 0, 0) := by
  simp only [partOp, show partOp.mask w = mask w from rfl, hw, ↓reduceIte]
theorem partOp_and (w w' : Nat) (a : Eval.Opnd) (k : UInt64) (hw : w ≤ 64) :
    partOp (.ibin .and [] (.int w) a (.const (.int w' k))) = some (a, k &&& mask w, 0, 0, 0) := by
  simp only [partOp, show partOp.mask w = mask w from rfl, hw, ↓reduceIte]
theorem partOp_lshr (w w' : Nat) (a : Eval.Opnd) (k : UInt64) (hw : w ≤ 64) (hk : (k &&& mask w).toNat < w) :
    partOp (.ibin .lshr [] (.int w) a (.const (.int w' k))) = some (a, mask w &&& ~~~((1 <<< (k &&& mask w)) - 1), k &&& mask w, 0, (w - 1).toUInt64) := by
  simp only [partOp, show partOp.mask w = mask w from rfl, hw, show (BinOp.lshr == BinOp.ashr) = false from rfl, Bool.false_and, Bool.false_eq_true, ↓reduceIte, show ¬ ((k &&& mask w).toNat ≥ w) by omega]
theorem partOp_ashr (w w' : Nat) (a : Eval.Opnd) (k : UInt64) (hw : w ≤ 64) (hk : (k &&& mask w).toNat < w) :
    partOp (.ibin .ashr [] (.int w) a (.const (.int w' k))) = some (a, mask w &&& ~~~((1 <<< (k &&& mask w)) - 1), k &&& mask w,
      if w - (k &&& mask w).toNat < 64 then mask w &&& ~~~((1 <<< (w - (k &&& mask w).toNat).toUInt64) - 1) else 0, (w - 1).toUInt64) := by
  simp only [partOp, show partOp.mask w = mask w from rfl, hw, show (BinOp.ashr == BinOp.ashr) = true from rfl, Bool.true_and, decide_eq_true_eq, ↓reduceIte, show ¬ ((k &&& mask w).toNat ≥ w) by omega]

theorem partVal_trunc (w : Nat) (x : UInt64) : partVal (mask w) 0 0 0 x = x &&& mask w := by rw [partVal_nofill]; exact ext_bits fun _ => by simp [bit_and]
theorem partVal_and {w : Nat} (hw : w ≤ 64) {x : UInt64} (k : UInt64) (hx : x &&& ~~~mask w = 0) :
    partVal (k &&& mask w) 0 0 0 x = x &&& k := by
  rw [partVal_nofill]; refine ext_bits fun i => ?_; bit_simp; simp only [UInt64.toNat_zero, Nat.zero_mod, Nat.zero_add, bit_mask hw]
  cases h : bit x i with | false => simp | true => simp [bit_width hw hx h]
theorem partVal_lshr {w : Nat} (hw : w ≤ 64) {x k : UInt64} (hk : k.toNat < w) (hx : x &&& ~~~mask w = 0) :
    partVal (mask w &&& ~~~((1 <<< k) - 1)) k 0 0 x = x >>> k := by
  rw [partVal_nofill]; refine ext_bits fun i => ?_; have hk64 : k.toNat < 64 := by omega
  bit_simp; simp only [bit_mask hw, bit_low hk64, Nat.mod_eq_of_lt hk64]
  cases h : bit x (k.toNat + i); simp; have := bit_width hw hx h; simp [this]; omega

theorem partVal_ashr {w : Nat} (h0 : 0 < w) (hw : w ≤ 64) {x k : UInt64} (hk : k.toNat < w) (hx : x &&& ~~~mask w = 0) :
    partVal (mask w &&& ~~~((1 <<< k) - 1)) k
      (if w - k.toNat < 64 then mask w &&& ~~~((1 <<< (w - k.toNat).toUInt64) - 1) else 0) (w - 1).toUInt64 x = Int.ashrE w x k := by
  have hx_lt : x.toNat < 2 ^ w := by
    have hle : x.toNat ≤ (mask w).toNat := by
      rw [show x = x &&& mask w from ext_bits fun i => by rw [bit_and, bit_mask hw]; cases h : bit x i with | false => simp | true => simp [bit_width hw hx h], UInt64.toNat_and]; exact Nat.and_le_right
    have := Int.toNat_mask hw; have := Nat.two_pow_pos w; omega
  let X : BitVec w := BitVec.ofNat w x.toNat
  have hash : Int.Rel w (Int.ashrE w x k) (X.sshiftRight k.toNat) :=
    Int.rel_ashr h0 hw (by unfold Int.Rel; simp [X, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx_lt]) (by omega)
  have hbit_x : ∀ j, X.getLsbD j = bit x j := fun j => by rw [bit_toNat, BitVec.getLsbD_ofNat]; cases hb : x.toNat.testBit j with | false => simp | true => simp [bit_width hw hx (by simpa [bit_toNat] using hb)]
  have hsign : ((x >>> (w - 1).toUInt64) &&& 1 == 1) = bit x (w - 1) := by rw [shr_and_one, show (w - 1).toUInt64.toNat = w - 1 by simp; omega, Nat.mod_eq_of_lt (by omega)]
  have hlow : ((x &&& (mask w &&& ~~~((1 <<< k) - 1))) >>> k) = x >>> k := by rw [← partVal_nofill (sign := 0), partVal_lshr hw hk hx]
  let fill : UInt64 := if w - k.toNat < 64 then mask w &&& ~~~((1 <<< (w - k.toNat).toUInt64) - 1) else 0
  have hfill : ∀ i, bit fill i = decide (w - k.toNat ≤ i ∧ i < w) := fun i => by
    dsimp only [fill]; split
    · next hlt => bit_simp; rw [bit_mask hw, bit_low (by simp; omega), show (w - k.toNat).toUInt64.toNat = w - k.toNat by simp; omega]
                  by_cases hi : i < w
                  · by_cases h2 : i < w - k.toNat <;> simp [hi, h2, show i < 64 by omega] <;> omega
                  · simp [hi]
    · rw [bit_zero]; symm; simp only [decide_eq_false_iff_not]; omega
  refine ext_bits fun i => ?_
  rw [show bit (Int.ashrE w x k) i = (X.sshiftRight k.toNat).getLsbD i by rw [bit_toNat, hash]; rfl,
    BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last, hbit_x, hbit_x]
  change bit (partVal _ k fill _ x) i = _; unfold partVal
  rw [hlow, hsign, bit_or, bit_shr, Nat.mod_eq_of_lt (by omega : k.toNat < 64),
    show ∀ (f : UInt64) (b : Bool), bit (if f != 0 && b then f else 0) i = (bit f i && b) from fun f b => by by_cases hf : f = 0; subst hf; simp [bit_zero]; cases b <;> simp [hf, bit_zero], hfill]
  have hx0 : w ≤ k.toNat + i → bit x (k.toNat + i) = false := fun hle => by cases h : bit x (k.toNat + i); rfl; exact absurd (bit_width hw hx h) (by omega)
  by_cases hi : i < w
  · by_cases hki : k.toNat + i < w
    · simp only [show ¬ w ≤ i by omega, show ¬ (w - k.toNat ≤ i ∧ i < w) by omega, hki, decide_false, decide_true, Bool.false_and, Bool.or_false, ite_true]
      simp [show ¬ (w ≤ i) by omega, show i < w - k.toNat by omega]
    · simp only [show ¬ w ≤ i by omega, show w - k.toNat ≤ i ∧ i < w by omega, hki, decide_true, decide_false, Bool.true_and, Bool.or_true, Bool.and_true, ite_false]
      rw [hx0 (by omega)]; simp
  · simp only [show w ≤ i by omega, show ¬ (w - k.toNat ≤ i ∧ i < w) by omega, decide_true, decide_false, Bool.false_and, Bool.or_false, ite_true]
    rw [hx0 (by omega)]; simp [show ¬ i < w by omega]

end AIRLean.Sem.FinderSoundSh
