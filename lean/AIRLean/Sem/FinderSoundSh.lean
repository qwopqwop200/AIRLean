import AIRLean.Sem.Finder
import AIRLean.Sem.MonitorSound
import AIRLean.Sem.Int

/-!
# Soundness of the finder's shadow rules

Besides `Monitor.mstep`, `Sem.Finder` changes shadows by rules of its own. Most only taint: a GEP
far out of its window (`taintOne`), a `ptrtoint` constant operand (`ptrSh`), the value of a racing
plain load (`racySh`), the result of an atomic whose value the schedule chooses (`Sh.raise`,
`schedDep`). Two make a value exact where the plain monitor would not:

* `partShadow`: an integer read of partly initialised (or generated) bytes, narrowed by `trunc`,
  `and`, `lshr` or `ashr` with a constant (`partOp`), is exact when none of the bits the
  narrowing keeps is uninitialised or generated. `partShadow_bitsExact`: then the narrowed value
  (`partVal`) is the same for any two values that agree on the initialised, not generated
  bits, which is what `Sh.bitsExact` claims (`MonitorSound`). `partVal_trunc`, `partVal_and`,
  `partVal_lshr` and `partVal_ashr` prove `partVal` is the evaluator's `trunc`, `and`, `lshr` and
  `ashr` (`Sem.Int`) for `partOp`'s masks.
* `DiffExec.untie` (stage D's reference run): an `fmin`/`fmax` of a constant and a register that
  only `Concrete.swapsTie` makes approximate is exact when no lane holds a NaN or a tie between
  different bits (`bitTie`). `untie_lane`: then `Float.minmax` gives the same bits with the
  operands in either order and either tie rule, so the back end's swap changes nothing.

The rules are applied by the partial run loop (`fnext`), which is not proved.
-/

namespace AIRLean.Sem.FinderSoundSh
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Shadow AIRLean.Sem.Finder

/-! ## Bits of a `UInt64` -/

/-- Bit `i` of `x`. -/
def bit (x : UInt64) (i : Nat) : Bool := x.toBitVec.getLsbD i

theorem ext_bits {x y : UInt64} (h : ∀ i, bit x i = bit y i) : x = y := by
  apply UInt64.toBitVec_inj.1
  apply BitVec.eq_of_getLsbD_eq
  intro i _; exact h i

theorem bit_and (x y : UInt64) (i : Nat) : bit (x &&& y) i = (bit x i && bit y i) := by
  simp [bit]
theorem bit_or (x y : UInt64) (i : Nat) : bit (x ||| y) i = (bit x i || bit y i) := by
  simp [bit]
theorem bit_xor (x y : UInt64) (i : Nat) : bit (x ^^^ y) i = (bit x i ^^ bit y i) := by
  simp [bit]
theorem bit_not (x : UInt64) (i : Nat) : bit (~~~x) i = (decide (i < 64) && !bit x i) := by
  simp [bit]
theorem bit_shr (x s : UInt64) (i : Nat) : bit (x >>> s) i = bit x (s.toNat % 64 + i) := by
  simp [bit, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight]
theorem bit_zero (i : Nat) : bit 0 i = false := by simp [bit]
theorem bit_ge (x : UInt64) {i : Nat} (h : 64 ≤ i) : bit x i = false := by
  simp [bit, BitVec.getLsbD_of_ge _ _ h]
theorem eq_zero_iff (x : UInt64) : x = 0 ↔ ∀ i, bit x i = false := by
  constructor
  · rintro rfl i; exact bit_zero i
  · intro h; exact ext_bits fun i => by rw [h, bit_zero]

theorem bit_one (i : Nat) : bit 1 i = decide (i = 0) := by
  simp [bit]

theorem shr_and_one (x s : UInt64) : ((x >>> s) &&& 1 == 1) = bit x (s.toNat % 64) := by
  cases hb : bit x (s.toNat % 64)
  · simp only [beq_eq_false_iff_ne, ne_eq]
    intro e
    have := congrArg (bit · 0) e
    simp only [bit_and, bit_shr, bit_one, Nat.add_zero, hb] at this
    simp at this
  · simp only [beq_iff_eq]
    apply ext_bits; intro i
    simp only [bit_and, bit_shr, bit_one]
    by_cases hi : i = 0
    · subst hi; simp [hb]
    · simp [hi]

/-- Bits of `x` and `y` agree outside `a`. -/
theorem agree_bit {x y a : UInt64} (h : (x ^^^ y) &&& ~~~a = 0) {j : Nat} (hj : bit a j = false) :
    bit x j = bit y j := by
  have := congrArg (bit · j) h
  simp only [bit_and, bit_xor, bit_not, bit_zero, hj] at this
  by_cases hl : j < 64
  · cases hx : bit x j <;> cases hy : bit y j <;> simp_all
  · rw [bit_ge x (by omega), bit_ge y (by omega)]

/-- The value a `partOp` narrowing computes from a register's bits `v` (`partShadow`'s model):
bits `keep` shifted right by `shift`, with `fill` set when bit `sign` is (an `ashr`'s sign). -/
def partVal (keep shift fill sign v : UInt64) : UInt64 :=
  ((v &&& keep) >>> shift) ||| (if fill != 0 && (v >>> sign) &&& 1 == 1 then fill else 0)

/-- The narrowed bits `partShadow` tests: none of `a`'s bits is kept, and when the operation
fills with the sign, the sign bit is not one of `a`'s. -/
theorem narrow_zero {a keep shift fill sign : UInt64}
    (h : (if fill != 0 && (a >>> sign) &&& 1 == 1 then ((a &&& keep) >>> shift) ||| fill
      else (a &&& keep) >>> shift) = 0) :
    (a &&& keep) >>> shift = 0 ∧ (fill ≠ 0 → bit a (sign.toNat % 64) = false) := by
  split at h
  · next hc =>
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
    have := (eq_zero_iff _).1 h
    exfalso; apply hc.1
    exact (eq_zero_iff _).2 fun i => by have := this i; simp [bit_or] at this; exact this.2
  · next hc =>
    refine ⟨h, fun hf => ?_⟩
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, not_and] at hc
    have := hc hf
    rw [shr_and_one] at this
    simpa using this

theorem partVal_agree {u t keep shift fill sign v w : UInt64}
    (hu : (if fill != 0 && (u >>> sign) &&& 1 == 1 then ((u &&& keep) >>> shift) ||| fill
      else (u &&& keep) >>> shift) = 0)
    (ht : (if fill != 0 && (t >>> sign) &&& 1 == 1 then ((t &&& keep) >>> shift) ||| fill
      else (t &&& keep) >>> shift) = 0)
    (h : (v ^^^ w) &&& ~~~(u ||| t) = 0) :
    partVal keep shift fill sign v = partVal keep shift fill sign w := by
  obtain ⟨hu1, hu2⟩ := narrow_zero hu
  obtain ⟨ht1, ht2⟩ := narrow_zero ht
  have hsign : fill != 0 → ((v >>> sign) &&& 1 == 1) = ((w >>> sign) &&& 1 == 1) := by
    intro hf
    have hf : fill ≠ 0 := by simpa using hf
    rw [shr_and_one, shr_and_one]
    exact agree_bit h (by simp [bit_or, hu2 hf, ht2 hf])
  unfold partVal
  have hcond : (fill != 0 && (v >>> sign) &&& 1 == 1) = (fill != 0 && (w >>> sign) &&& 1 == 1) := by
    cases hf : (fill != 0)
    · rfl
    · simp only [Bool.true_and]; exact hsign hf
  rw [hcond]
  congr 1
  apply ext_bits; intro i
  simp only [bit_shr, bit_and]
  have e1 := congrArg (bit · i) hu1
  have e2 := congrArg (bit · i) ht1
  simp only [bit_shr, bit_and, bit_zero] at e1 e2
  cases hk : bit keep (shift.toNat % 64 + i)
  · simp
  · simp only [hk, Bool.and_true] at e1 e2 ⊢
    exact agree_bit h (by simp [bit_or, e1, e2])

/-! ## Narrowing a partly initialised read -/

/-- `partShadow` gives exact bits only when the poison-like value was not tainted and the
narrowed value is the same for every two values that agree outside the uninitialised (`u`) and
generated (`t`) bits. -/
theorem partShadow_bitsExact {x : Sh} {b : Bad} {keep shift fill sign u t : UInt64}
    (hx : x.bad = some b) (hv : b.kind.varies = true) (hp : b.part = some (u, t))
    (h : (partShadow x b keep shift fill sign).bitsExact = true) :
    b.taint = false ∧ ∀ v w : UInt64, (v ^^^ w) &&& ~~~(u ||| t) = 0 →
      partVal keep shift fill sign v = partVal keep shift fill sign w := by
  unfold partShadow at h
  rw [hp] at h
  dsimp only at h
  generalize hnu : (if (fill != 0 && (u >>> sign) &&& 1 == 1) = true then
    ((u &&& keep) >>> shift) ||| fill else (u &&& keep) >>> shift) = nu at h
  generalize hnt : (if (fill != 0 && (t >>> sign) &&& 1 == 1) = true then
    ((t &&& keep) >>> shift) ||| fill else (t &&& keep) >>> shift) = nt at h
  by_cases h0 : nu = 0
  · subst h0
    by_cases h1 : b.taint = false ∧ nt = 0
    · obtain ⟨h1, h2⟩ := h1
      subst h2
      exact ⟨h1, fun v w hvw => partVal_agree hnu hnt hvw⟩
    · exfalso
      have hc : (b.taint || nt != 0) = true := by
        cases hb : b.taint <;> simp_all
      simp only [beq_self_eq_true, ↓reduceIte, hc, Sh.bitsExact, Bool.and_eq_true,
        beq_iff_eq] at h
      cases hl : x.lvl <;> simp [hl, Lvl.join] at h
  · exfalso
    simp only [beq_iff_eq, h0, ↓reduceIte] at h
    split at h
    · simp [Sh.bitsExact, hx, hv] at h
    · simp [Sh.bitsExact, hv] at h

/-! ## Rules that only taint -/

theorem taintOne_not_bitsExact (x : Sh) : (taintOne x).bitsExact = false := by
  simp [taintOne, Sh.bitsExact]

theorem ptrSh_not_bitsExact (x : Sh) : (ptrSh x).bitsExact = false := by
  unfold ptrSh
  split
  · simp [Sh.bitsExact]
  · simp only [Sh.bitsExact, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    left; cases x.lvl <;> simp [Lvl.join]

/-- A racing load's value holds the race (a poison-like value whose bits vary): its uses are
the race's (`report_bad`), never exact data. -/
theorem racySh_bad (b : Bad) (x : Sh) : ∃ b', (racySh b x).bad = some b' ∧ b'.kind = b.kind :=
  ⟨b, rfl, rfl⟩

theorem racySh_not_bitsExact {b : Bad} (hb : b.kind = .race) (x : Sh) :
    (racySh b x).bitsExact = false := by
  simp [racySh, Sh.bitsExact, hb, Kind.varies]

theorem raise_not_bitsExact (s : Sh) : s.raise.bitsExact = false := by
  simp [Sh.raise, Sh.bitsExact]

/-- A read-modify-write atomic's returned value is always the schedule's choice (`atomicDone`
raises its shadow). -/
theorem schedDep_rmw (aw : Std.HashMap (Nat × Nat × Nat) Awr) (key : Nat × Nat × Nat)
    (lin ep tid : Nat) : (schedDep aw key lin ep tid .rmw).2 = true := by
  unfold schedDep
  split <;> rfl

/-! ## Untied minima and maxima (stage D) -/

theorem flush_not_nan {k : FKind} {b : UInt64} (h : Float.isNaN k b = false) (ftz : Bool) :
    Float.isNaN k (Float.fz32 k ftz b) = false := by
  unfold Float.fz32
  split
  · unfold Float.flush
    split
    · have e : b &&& Float.signBit k &&& Float.absMask k = 0 := by
        rw [UInt64.and_assoc]
        have : Float.signBit k &&& Float.absMask k = 0 := by cases k <;> decide
        rw [this, UInt64.and_zero]
      simp only [Float.isNaN, e]
      cases k <;> decide
    · exact h
  · exact h

/-- Operands that are not NaN and do not tie (`bitTie`) are equal bits or have different keys. -/
theorem noTie {ftz : Bool} {k : FKind} {a b : UInt64} (ht : DiffExec.bitTie ftz (.flt k a) (.flt k b) = false)
    (ha : Float.isNaN k a = false) (hb : Float.isNaN k b = false) :
    a = b ∨ Float.key k (Float.fz32 k ftz a) ≠ Float.key k (Float.fz32 k ftz b) := by
  by_cases e : a = b
  · exact .inl e
  · right
    have hk : (k == k) = true := by cases k <;> rfl
    simp only [DiffExec.bitTie, hk, Bool.true_and, Bool.and_eq_false_iff, bne_eq_false_iff_eq, e,
      false_or] at ht
    have hfa := flush_not_nan ha ftz
    have hfb := flush_not_nan hb ftz
    simp only [Float.fcmp, Float.fz32, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at ht
    simp only [Float.fz32] at hfa hfb ⊢
    simp only [hfa, hfb, Bool.or_self, Bool.not_false, Bool.true_and, beq_eq_false_iff_ne] at ht
    exact ht

theorem key_lt_or_gt {x y : UInt64} (h : x ≠ y) : x < y ∨ y < x := by
  have : x.toNat ≠ y.toNat := fun e => h (UInt64.toNat_inj.1 e)
  rcases Nat.lt_or_gt_of_ne this with h | h
  · exact .inl (UInt64.lt_iff_toNat_lt.2 h)
  · exact .inr (UInt64.lt_iff_toNat_lt.2 h)

/-- `Float.minmax` of operands that are not NaN and do not tie gives the same bits in either
order, whatever the tie rule: `untie`'s exact result is the back end's with or without the
swap. -/
theorem untie_lane {ftz : Bool} {k : FKind} {a b : UInt64}
    (ht : DiffExec.bitTie ftz (.flt k a) (.flt k b) = false)
    (ha : Float.isNaN k a = false) (hb : Float.isNaN k b = false) (isMax tf tf' : Bool) :
    Float.minmax isMax tf k ftz a b = Float.minmax isMax tf' k ftz b a := by
  rcases noTie ht ha hb with e | e
  · subst e; simp only [Float.minmax, ite_self]
  · unfold Float.minmax
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte]
    have e' : Float.key k (Float.fz32 k ftz b) ≠ Float.key k (Float.fz32 k ftz a) := fun h => e h.symm
    rcases key_lt_or_gt e with h | h
    · have h' : ¬ (Float.key k (Float.fz32 k ftz b) < Float.key k (Float.fz32 k ftz a)) :=
        fun h2 => absurd (UInt64.lt_trans h h2) (UInt64.lt_irrefl _)
      cases isMax <;> cases tf <;> cases tf' <;> simp [h, h', e, e', GT.gt]
    · have h' : ¬ (Float.key k (Float.fz32 k ftz a) < Float.key k (Float.fz32 k ftz b)) :=
        fun h2 => absurd (UInt64.lt_trans h h2) (UInt64.lt_irrefl _)
      cases isMax <;> cases tf <;> cases tf' <;> simp [h, h', e, e', GT.gt]

/-- `untie` changes a shadow only to exact, and only for a two-operand call at a line of
`Opts.untie` whose operands are exact and whose lanes hold no NaN and no tie. -/
theorem untie_spec (o : DiffExec.Opts) (ins : Eval.PI) (regs : Array Val) (shOf : Eval.Opnd → Shd) (s : Shd) :
    (DiffExec.untie o ins regs shOf s = s) ∨
    ∃ name fl args, ins.op = .ext name fl args ∧ args.size = 2 ∧ o.untie.contains ins.line = true ∧
      (∀ a ∈ args, (shOf a).clean = true) ∧
      (((DiffExec.lanes (Eval.fetch regs args[0]!)).zip (DiffExec.lanes (Eval.fetch regs args[1]!))).any
        fun (a, b) => DiffExec.bitTie o.ftz a b) = false ∧
      (∀ v ∈ DiffExec.lanes (Eval.fetch regs args[0]!) ++ DiffExec.lanes (Eval.fetch regs args[1]!),
        ∃ k b, v = .flt k b ∧ Float.isNaN k b = false) ∧
      DiffExec.untie o ins regs shOf s = .exact := by
  unfold DiffExec.untie
  split
  · next name fl args hop =>
    split
    · exact .inl rfl
    · next hc =>
      simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, not_or,
        Bool.not_eq_false, Decidable.not_not, Array.all_eq_true'] at hc
      dsimp only
      split
      · exact .inl rfl
      · next hc2 =>
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Option.isSome_iff_ne_none,
          Decidable.not_not, bne_iff_ne, ne_eq] at hc2
        refine .inr ⟨name, fl, args, hop, hc.1.2, hc.1.1, hc.2, hc2.1.1.1, ?_, rfl⟩
        intro v hv
        have hn := hc2.1.1.2
        rw [Array.any_eq_false'] at hn
        have := hn v hv
        split at this
        · next k b => exact ⟨k, b, rfl, by simpa using this⟩
        · simp at this
  · exact .inl rfl

/-! ## `partVal` is the evaluator's narrowing

For the `trunc`, `and`, `lshr` and `ashr` that `partOp` takes, `partVal` of its `(keep, shift,
fill, sign)` computes what `Sem.Int` computes from a `w`-bit operand (`and`: the operand `x &&& k`,
`lshr`: `x >>> k`, `ashr`: `Int.ashrE w x k`, `trunc`: `x &&& mask w`). -/

theorem bit_toNat (x : UInt64) (j : Nat) : bit x j = x.toNat.testBit j := rfl

theorem bit_low {s : UInt64} (hs : s.toNat < 64) (j : Nat) :
    bit (((1 : UInt64) <<< s) - 1) j = decide (j < s.toNat) := by
  rw [bit_toNat]
  have h1 : ((1 : UInt64) <<< s).toNat = 2 ^ s.toNat := by
    rw [UInt64.toNat_shiftLeft]
    simp only [UInt64.toNat_one, Nat.mod_eq_of_lt hs, Nat.one_shiftLeft]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hs)
  have h2 : (((1 : UInt64) <<< s) - 1).toNat = 2 ^ s.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le, h1, UInt64.toNat_one]
    rw [UInt64.le_iff_toNat_le, h1, UInt64.toNat_one]; exact Nat.one_le_two_pow
  rw [h2, Nat.testBit_two_pow_sub_one]

theorem bit_mask {w : Nat} (hw : w ≤ 64) (j : Nat) : bit (mask w) j = decide (j < w) := by
  unfold mask
  split
  · have : w = 64 := by omega
    subst this
    by_cases hj : j < 64
    · have e : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
      rw [bit_toNat, e, Nat.testBit_two_pow_sub_one]
    · simp [hj, bit_ge _ (by omega : 64 ≤ j)]
  · have hs : w.toUInt64.toNat = w := by simp; omega
    rw [bit_low (by rw [hs]; omega), hs]

theorem partVal_nofill (keep shift sign x : UInt64) :
    partVal keep shift 0 sign x = (x &&& keep) >>> shift := by
  unfold partVal
  apply ext_bits; intro i
  simp

theorem bit_width {w : Nat} (hw : w ≤ 64) {x : UInt64} (hx : x &&& ~~~mask w = 0) {j : Nat}
    (h : bit x j = true) : j < w := by
  have := congrArg (bit · j) hx
  simp only [bit_and, bit_not, bit_zero, bit_mask hw, h, Bool.true_and] at this
  by_cases hj : j < 64
  · simpa [hj] using this
  · rw [bit_ge x (by omega)] at h; cases h

theorem partOp_trunc (t : IR.Ty) (w : Nat) (a : Eval.Opnd) (f : Val) (hw : w ≤ 64) :
    partOp (.cast .trunc [] t (.int w) a f) = some (a, mask w, 0, 0, 0) := by
  have e : partOp.mask w = mask w := rfl
  simp only [partOp, e, hw, ↓reduceIte]

theorem partOp_and (w w' : Nat) (a : Eval.Opnd) (k : UInt64) (hw : w ≤ 64) :
    partOp (.ibin .and [] (.int w) a (.const (.int w' k))) =
      some (a, k &&& mask w, 0, 0, 0) := by
  have e : partOp.mask w = mask w := rfl
  simp only [partOp, e, hw, ↓reduceIte]

theorem partOp_lshr (w w' : Nat) (a : Eval.Opnd) (k : UInt64) (hw : w ≤ 64) (hk : (k &&& mask w).toNat < w) :
    partOp (.ibin .lshr [] (.int w) a (.const (.int w' k))) =
      some (a, mask w &&& ~~~((1 <<< (k &&& mask w)) - 1), k &&& mask w, 0, (w - 1).toUInt64) := by
  have e : partOp.mask w = mask w := rfl
  have hb : (BinOp.lshr == BinOp.ashr) = false := rfl
  have hn : ¬ ((k &&& mask w).toNat ≥ w) := by omega
  simp only [partOp, e, hw, hb, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hn]

theorem partOp_ashr (w w' : Nat) (a : Eval.Opnd) (k : UInt64) (hw : w ≤ 64) (hk : (k &&& mask w).toNat < w) :
    partOp (.ibin .ashr [] (.int w) a (.const (.int w' k))) =
      some (a, mask w &&& ~~~((1 <<< (k &&& mask w)) - 1), k &&& mask w,
        if w - (k &&& mask w).toNat < 64 then mask w &&& ~~~((1 <<< (w - (k &&& mask w).toNat).toUInt64) - 1) else 0,
        (w - 1).toUInt64) := by
  have e : partOp.mask w = mask w := rfl
  have hb : (BinOp.ashr == BinOp.ashr) = true := rfl
  have hn : ¬ ((k &&& mask w).toNat ≥ w) := by omega
  simp only [partOp, e, hw, hb, Bool.true_and, decide_eq_true_eq, ↓reduceIte, hn]

/-- `trunc` to `w`: `x &&& mask w` (`Int.trunc`). -/
theorem partVal_trunc (w : Nat) (x : UInt64) : partVal (mask w) 0 0 0 x = x &&& mask w := by
  rw [partVal_nofill]
  apply ext_bits; intro i
  simp [bit_and]

/-- `and` with a constant `k` of a `w`-bit operand: `x &&& k` (`Int.and`). -/
theorem partVal_and {w : Nat} (hw : w ≤ 64) {x : UInt64} (k : UInt64) (hx : x &&& ~~~mask w = 0) :
    partVal (k &&& mask w) 0 0 0 x = x &&& k := by
  rw [partVal_nofill]
  apply ext_bits; intro i
  simp only [bit_shr, bit_and, UInt64.toNat_zero, Nat.zero_mod, Nat.zero_add, bit_mask hw]
  cases h : bit x i
  · simp
  · simp [bit_width hw hx h]

/-- `lshr` by `k < w` of a `w`-bit operand: `x >>> k` (`Int.lshr` without flags). -/
theorem partVal_lshr {w : Nat} (hw : w ≤ 64) {x k : UInt64} (hk : k.toNat < w)
    (hx : x &&& ~~~mask w = 0) :
    partVal (mask w &&& ~~~((1 <<< k) - 1)) k 0 0 x = x >>> k := by
  rw [partVal_nofill]
  apply ext_bits; intro i
  have hk64 : k.toNat < 64 := by omega
  simp only [bit_shr, bit_and, bit_not, bit_mask hw, bit_low hk64, Nat.mod_eq_of_lt hk64]
  cases h : bit x (k.toNat + i)
  · simp
  · have := bit_width hw hx h
    simp [this]; omega

/-- `ashr` by `k < w` of a `w`-bit operand: `Int.ashrE w x k` (`Int.ashr` without flags). -/
theorem partVal_ashr {w : Nat} (h0 : 0 < w) (hw : w ≤ 64) {x k : UInt64} (hk : k.toNat < w)
    (hx : x &&& ~~~mask w = 0) :
    partVal (mask w &&& ~~~((1 <<< k) - 1)) k
      (if w - k.toNat < 64 then mask w &&& ~~~((1 <<< (w - k.toNat).toUInt64) - 1) else 0)
      (w - 1).toUInt64 x = Int.ashrE w x k := by
  have hx_eq : x = x &&& mask w := ext_bits fun i => by
    simp only [bit_and, bit_mask hw]
    cases h : bit x i
    · simp
    · simp [bit_width hw hx h]
  have hx_lt : x.toNat < 2 ^ w := by
    have hle : x.toNat ≤ (mask w).toNat := by
      rw [hx_eq, UInt64.toNat_and]; exact Nat.and_le_right
    have hm := Int.toNat_mask hw
    have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
    omega
  let X : BitVec w := BitVec.ofNat w x.toNat
  have hrel : Int.Rel w x X := by
    unfold Int.Rel; simp [X, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx_lt]
  have hash : Int.Rel w (Int.ashrE w x k) (X.sshiftRight k.toNat) :=
    Int.rel_ashr h0 hw hrel (by omega)
  have hbit_x : ∀ j, X.getLsbD j = bit x j := by
    intro j
    rw [bit_toNat, BitVec.getLsbD_ofNat]
    cases hb : x.toNat.testBit j
    · simp
    · have hlt : j < w := bit_width hw hx (by simpa [bit_toNat] using hb)
      simp [hlt]
  have hmsb : X.msb = bit x (w - 1) := by
    rw [BitVec.msb_eq_getLsbD_last, hbit_x]
  have hsign : ((x >>> (w - 1).toUInt64) &&& 1 == 1) = bit x (w - 1) := by
    rw [shr_and_one]
    have hw1 : (w - 1).toUInt64.toNat = w - 1 := by simp; omega
    rw [hw1, Nat.mod_eq_of_lt (by omega)]
  have hlow : ((x &&& (mask w &&& ~~~((1 <<< k) - 1))) >>> k) = x >>> k := by
    rw [← partVal_nofill (sign := 0), partVal_lshr hw hk hx]
  apply ext_bits; intro i
  have hrhs : bit (Int.ashrE w x k) i = (X.sshiftRight k.toNat).getLsbD i := by
    rw [bit_toNat, hash]; rfl
  rw [hrhs, BitVec.getLsbD_sshiftRight, hmsb, hbit_x]
  unfold partVal
  rw [hlow, hsign, bit_or, bit_shr, Nat.mod_eq_of_lt (by omega : k.toNat < 64)]
  by_cases hi : i < w
  · have hni : ¬ w ≤ i := by omega
    simp only [hni, decide_false, Bool.not_false, Bool.true_and]
    by_cases hki : k.toNat + i < w
    · have hfill0 : bit (if (if w - k.toNat < 64 then mask w &&& ~~~((1 <<< (w - k.toNat).toUInt64) - 1) else 0) != 0 &&
          bit x (w - 1) then (if w - k.toNat < 64 then mask w &&& ~~~((1 <<< (w - k.toNat).toUInt64) - 1) else 0) else 0) i = false := by
        split
        · split
          · next hlt64 =>
            have hs : (w - k.toNat).toUInt64.toNat = w - k.toNat := by simp; omega
            rw [bit_and, bit_not, bit_low (by rw [hs]; omega), hs]
            have : i < w - k.toNat := by omega
            simp [this]
          · exact bit_zero i
        · exact bit_zero i
      rw [hfill0]; simp [hki]
    · have hx0 : bit x (k.toNat + i) = false := by
        cases h : bit x (k.toNat + i)
        · rfl
        · have := bit_width hw hx h; omega
      have hlt64 : w - k.toNat < 64 := by omega
      have hne0 : (mask w &&& ~~~((1 <<< (w - k.toNat).toUInt64) - 1)) ≠ 0 := by
        intro hz
        have := congrArg (bit · i) hz
        have hs : (w - k.toNat).toUInt64.toNat = w - k.toNat := by simp; omega
        rw [bit_and, bit_not, bit_mask hw, bit_low (by rw [hs]; omega), hs, bit_zero] at this
        have h1 : i < 64 := by omega
        have h2 : ¬ i < w - k.toNat := by omega
        simp [hi, h1, h2] at this
      have hb_fill : bit (mask w &&& ~~~((1 <<< (w - k.toNat).toUInt64) - 1)) i = true := by
        have hs : (w - k.toNat).toUInt64.toNat = w - k.toNat := by simp; omega
        rw [bit_and, bit_not, bit_mask hw, bit_low (by rw [hs]; omega), hs]
        have h1 : i < 64 := by omega
        have h2 : ¬ i < w - k.toNat := by omega
        simp [hi, h1, h2]
      have hne_bool : ((mask w &&& ~~~((1 <<< (w - k.toNat).toUInt64) - 1)) != 0) = true :=
        bne_iff_ne.2 hne0
      simp only [hki, ↓reduceIte, hx0, Bool.false_or, hlt64, hne_bool, Bool.true_and]
      cases bit x (w - 1)
      · simp [bit_zero]
      · simpa using hb_fill
  · have hle : w ≤ i := by omega
    have hx0 : bit x (k.toNat + i) = false := by
      cases h : bit x (k.toNat + i)
      · rfl
      · have := bit_width hw hx h; omega
    have hfill0 : bit (if (if w - k.toNat < 64 then mask w &&& ~~~((1 <<< (w - k.toNat).toUInt64) - 1) else 0) != 0 &&
        bit x (w - 1) then (if w - k.toNat < 64 then mask w &&& ~~~((1 <<< (w - k.toNat).toUInt64) - 1) else 0) else 0) i = false := by
      split
      · split
        · rw [bit_and, bit_mask hw]; simp [hi]
        · exact bit_zero i
      · exact bit_zero i
    rw [hx0, hfill0]; simp [hle]

end AIRLean.Sem.FinderSoundSh
