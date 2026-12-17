import AIRLean.Prove.Exec
import AIRLean.Prove.Rewrite
import AIRLean.Sem.IntVProof

/-!
# Prove-mode obligations give the specified integer values

`Prove.intBin` evaluates an integer operation as a formula node and, where the concrete
semantics would give poison or a fault, records an obligation. These theorems say that when
the obligations hold, the `IntSpec` operation gives the value the node denotes
(`Symb.Node.sem`): `mul`, `shl`, `lshr`, `ashr` (no poison), and `udiv`, `urem`, `sdiv`,
`srem` (no fault, no poison). The `nsw` (`nuw`) obligation of `mul` is that the product of the
operands sign (zero) extended to twice the width equals the extended result.

For the calls `Prove.step` handles (`.ext`): the shifts it builds for `llvm.fshl`/`llvm.fshr`
are `IntSpec.fshl`/`IntSpec.fshr`, the `ite` it builds for a min/max is the `IntSpec` min/max,
and the interpreter's call (`Concrete.ops`, `Ops.call`) of each name `Prove.funnelOf`,
`Prove.minmaxOf` and `Prove.isFma` accept, on scalar operands, returns that function's value.
-/

namespace AIRLean.Prove.IntObl
open AIRLean.Sem AIRLean.IR

variable {w : Nat}

/-! ## Arithmetic and shifts -/

theorem mul_nsw_of (x y : BitVec w)
    (h : x.signExtend (2 * w) * y.signExtend (2 * w) = (x * y).signExtend (2 * w)) :
    x.smulOverflow y = false := by
  cases w with
  | zero => simp [BitVec.smulOverflow, BitVec.toInt_zero_length]
  | succ v =>
    have h2 := congrArg BitVec.toInt h
    rw [BitVec.toInt_mul, BitVec.toInt_signExtend_of_le (by omega),
      BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_signExtend_of_le (by omega)] at h2
    have p1 := @BitVec.toInt_mul_toInt_le (v + 1) x y
    have p2 := @BitVec.le_toInt_mul_toInt (v + 1) x y
    have r1 := @BitVec.le_two_mul_toInt (v + 1) (x * y)
    have r2 := @BitVec.two_mul_toInt_lt (v + 1) (x * y)
    have eM : (v + 1) * 2 - 2 = 2 * v := by omega
    rw [eM] at p1 p2
    have hM : (0 : Int) < 2 ^ (2 * v) := Int.pow_pos (by decide)
    have e1 : ((2 ^ (2 * (v + 1)) : Nat) : Int) / 2 = 2 * 2 ^ (2 * v) := by
      rw [show 2 * (v + 1) = 2 * v + 1 + 1 by omega, Nat.pow_succ, Nat.pow_succ]; push_cast; omega
    have e2 : (((2 ^ (2 * (v + 1)) : Nat) : Int) + 1) / 2 = 2 * 2 ^ (2 * v) := by
      rw [show 2 * (v + 1) = 2 * v + 1 + 1 by omega, Nat.pow_succ, Nat.pow_succ]; push_cast; omega
    rw [Int.bmod_eq_of_le (by rw [e1]; omega) (by rw [e2]; omega)] at h2
    have eK : (2 : Int) ^ (v + 1) = 2 * 2 ^ v := by rw [Int.pow_succ]; omega
    rw [eK] at r1 r2
    simp only [BitVec.smulOverflow, Nat.add_sub_cancel, Bool.or_eq_false_iff,
      decide_eq_false_iff_not]
    omega

theorem mul_nuw_of (x y : BitVec w)
    (h : x.setWidth (2 * w) * y.setWidth (2 * w) = (x * y).setWidth (2 * w)) :
    x.umulOverflow y = false := by
  have h2 := congrArg BitVec.toNat h
  have hx := x.isLt
  have hy := y.isLt
  have hxy := (x * y).isLt
  have hp : x.toNat * y.toNat < 2 ^ (2 * w) := by
    rw [Nat.mul_comm 2 w]; exact BitVec.toNat_mul_toNat_lt
  have hle : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [BitVec.toNat_mul, BitVec.toNat_setWidth] at h2
  rw [Nat.mod_eq_of_lt (a := x.toNat) (by omega), Nat.mod_eq_of_lt (a := y.toNat) (by omega),
    Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt (a := x.toNat * y.toNat % 2 ^ w)
      (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos w)) hle)] at h2
  have := Nat.mod_lt (x.toNat * y.toNat) (Nat.two_pow_pos w)
  simp only [BitVec.umulOverflow, decide_eq_false_iff_not]
  omega

theorem mul_value (f : IntSpec.IntFlags) (x y : BitVec w)
    (hs : f.nsw → x.signExtend (2 * w) * y.signExtend (2 * w) = (x * y).signExtend (2 * w))
    (hu : f.nuw → x.setWidth (2 * w) * y.setWidth (2 * w) = (x * y).setWidth (2 * w)) :
    IntSpec.mul f x y = .value (x * y) := by
  unfold IntSpec.mul
  have a : (f.nsw && x.smulOverflow y) = false := by
    cases hn : f.nsw
    · rfl
    · simp [mul_nsw_of x y (hs hn)]
  have b : (f.nuw && x.umulOverflow y) = false := by
    cases hn : f.nuw
    · rfl
    · simp [mul_nuw_of x y (hu hn)]
  simp [a, b]

/-- The shift amount is below the width. -/
theorem lt_of_ult {y : BitVec w} (hy : y.ult (BitVec.ofNat w w) = true) : y.toNat < w := by
  simp only [BitVec.ult_eq_decide, BitVec.toNat_ofNat, decide_eq_true_eq,
    Nat.mod_eq_of_lt (Nat.lt_two_pow_self (n := w))] at hy
  exact hy

theorem shl_value (f : IntSpec.IntFlags) (x y : BitVec w)
    (hy : y.ult (BitVec.ofNat w w) = true) (hs : f.nsw → (x <<< y).sshiftRight' y = x)
    (hu : f.nuw → (x <<< y) >>> y = x) : IntSpec.shl f x y = .value (x <<< y) := by
  unfold IntSpec.shl
  have h0 : ¬ w ≤ y.toNat := by have := lt_of_ult hy; omega
  have a : (f.nsw && (x <<< y).sshiftRight y.toNat != x) = false := by
    cases hn : f.nsw
    · rfl
    · have := hs hn; rw [BitVec.sshiftRight_eq'] at this
      simp only [this, bne_self_eq_false, Bool.true_and]
  have b : (f.nuw && (x <<< y) >>> y != x) = false := by
    cases hn : f.nuw
    · rfl
    · simp only [hu hn, bne_self_eq_false, Bool.true_and]
  simp only [h0, a, b, Bool.or_self, Bool.false_eq_true, ite_false]

theorem lshr_value (f : IntSpec.IntFlags) (x y : BitVec w)
    (hy : y.ult (BitVec.ofNat w w) = true) (he : f.exact → (x >>> y) <<< y = x) :
    IntSpec.lshr f x y = .value (x >>> y) := by
  unfold IntSpec.lshr
  have h0 : ¬ w ≤ y.toNat := by have := lt_of_ult hy; omega
  have a : (f.exact && (x >>> y) <<< y != x) = false := by
    cases hn : f.exact
    · rfl
    · simp only [he hn, bne_self_eq_false, Bool.true_and]
  simp only [h0, a, Bool.false_eq_true, ite_false]

/-- An arithmetic and a logical right shift, shifted back left, agree: both clear the low
bits. -/
theorem sshiftRight_shiftLeft (x : BitVec w) (n : Nat) :
    (x.sshiftRight n) <<< n = (x >>> n) <<< n := by
  ext i hi
  simp only [BitVec.getElem_shiftLeft, BitVec.getElem_sshiftRight, BitVec.getElem_ushiftRight]
  by_cases h : i < n
  · simp [h]
  · have : n + (i - n) < w := by omega
    simp [h, this]

theorem ashr_value (f : IntSpec.IntFlags) (x y : BitVec w)
    (hy : y.ult (BitVec.ofNat w w) = true) (he : f.exact → (x.sshiftRight' y) <<< y = x) :
    IntSpec.ashr f x y = .value (x.sshiftRight' y) := by
  unfold IntSpec.ashr
  have h0 : ¬ w ≤ y.toNat := by have := lt_of_ult hy; omega
  have a : (f.exact && (x >>> y) <<< y != x) = false := by
    cases hn : f.exact
    · rfl
    · have e : (x >>> y) <<< y = x := by
        have := he hn
        rw [BitVec.sshiftRight_eq', BitVec.shiftLeft_eq', sshiftRight_shiftLeft] at this
        rw [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']; exact this
      simp only [e, bne_self_eq_false, Bool.true_and]
  simp only [h0, a, Bool.false_eq_true, ite_false]; rfl

/-! ## Division and remainder -/

theorem udiv_value (f : IntSpec.IntFlags) (x y : BitVec w) (hz : y ≠ 0#w)
    (he : f.exact → x.umod y = 0#w) :
    IntSpec.udiv f x y = .ok (.value (x.smtUDiv y)) := by
  unfold IntSpec.udiv
  have a : (f.exact && x % y != 0) = false := by
    cases hn : f.exact
    · rfl
    · have := he hn; rw [BitVec.umod_eq] at this
      simp [this]
  have hz' : ¬ y = 0 := hz
  rw [BitVec.smtUDiv_eq]
  simp only [hz, hz', a, Bool.false_eq_true, ite_false]; rfl

theorem urem_value (x y : BitVec w) (hz : y ≠ 0#w) :
    IntSpec.urem x y = .ok (.value (x.umod y)) := by
  unfold IntSpec.urem
  have hz' : ¬ y = 0 := hz
  simp only [hz', ite_false]; rfl

theorem intMin_eq_ofNat : BitVec.intMin w = BitVec.ofNat w (2 ^ (w - 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_intMin]

theorem allOnes_eq_ofNat : BitVec.allOnes w = BitVec.ofNat w (2 ^ w - 1) := by
  apply BitVec.eq_of_toNat_eq
  have := Nat.two_pow_pos w
  simp only [BitVec.toNat_allOnes, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]

/-- With a non-zero divisor, `sdiv` is the SMT-LIB signed division. -/
theorem sdiv_eq_smtSDiv (x y : BitVec w) (hz : y ≠ 0#w) : x.sdiv y = x.smtSDiv y := by
  have hn : -y ≠ 0#w := fun h => hz (BitVec.neg_eq_zero_iff.mp h)
  rw [BitVec.sdiv_eq, BitVec.smtSDiv_eq]
  cases x.msb <;> cases y.msb <;> simp [BitVec.smtUDiv_eq, hz, hn] <;> rfl

theorem sdiv_value (f : IntSpec.IntFlags) (x y : BitVec w) (hz : y ≠ 0#w)
    (ho : ¬ (x = BitVec.ofNat w (2 ^ (w - 1)) ∧ y = BitVec.ofNat w (2 ^ w - 1)))
    (he : f.exact → x.srem y = 0#w) : IntSpec.sdiv f x y = .ok (.value (x.smtSDiv y)) := by
  unfold IntSpec.sdiv
  rw [intMin_eq_ofNat, allOnes_eq_ofNat]
  have a : (f.exact && x.srem y != 0) = false := by
    cases hn : f.exact
    · rfl
    · simp [he hn]
  have hz' : ¬ y = 0 := hz
  simp only [hz', ho, a, Bool.false_eq_true, ite_false, sdiv_eq_smtSDiv x y hz]; rfl

theorem srem_value (x y : BitVec w) (hz : y ≠ 0#w)
    (ho : ¬ (x = BitVec.ofNat w (2 ^ (w - 1)) ∧ y = BitVec.ofNat w (2 ^ w - 1))) :
    IntSpec.srem x y = .ok (.value (x.srem y)) := by
  unfold IntSpec.srem
  rw [intMin_eq_ofNat, allOnes_eq_ofNat]
  have hz' : ¬ y = 0 := hz
  simp only [hz', ho, ite_false]; rfl

/-! ## Funnel shifts and min/max as `Prove.step` builds them -/

theorem umod_width_toNat (z : BitVec w) :
    (z.umod (BitVec.ofNat w w)).toNat = z.toNat % w := by
  simp [BitVec.toNat_umod, Nat.mod_eq_of_lt (Nat.lt_two_pow_self (n := w))]

theorem width_sub_toNat (h : 0 < w) (z : BitVec w) :
    (BitVec.ofNat w w - z.umod (BitVec.ofNat w w)).toNat = w - z.toNat % w := by
  have hw : (BitVec.ofNat w w).toNat = w := by
    simp [Nat.mod_eq_of_lt (Nat.lt_two_pow_self (n := w))]
  have hs := umod_width_toNat z
  have hlt := Nat.mod_lt z.toNat h
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hs, hw]; omega), hs, hw]

theorem fshl_nodes (h : 0 < w) (x y z : BitVec w) :
    (x <<< (z.umod (BitVec.ofNat w w))) |||
      (y >>> (BitVec.ofNat w w - z.umod (BitVec.ofNat w w))) = IntSpec.fshl x y z := by
  rw [Rewrite.fshl_shifts, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', umod_width_toNat,
    width_sub_toNat h]

theorem fshr_nodes (h : 0 < w) (x y z : BitVec w) :
    (x <<< (BitVec.ofNat w w - z.umod (BitVec.ofNat w w))) |||
      (y >>> (z.umod (BitVec.ofNat w w))) = IntSpec.fshr x y z := by
  rw [Rewrite.fshr_shifts, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', umod_width_toNat,
    width_sub_toNat h]

theorem smax_ite (x y : BitVec w) : IntSpec.smax x y = bif x.slt y then y else x := by
  unfold IntSpec.smax
  rw [BitVec.sle_eq_not_slt]
  cases x.slt y <;> rfl

theorem smin_ite (x y : BitVec w) : IntSpec.smin x y = bif x.slt y then x else y := by
  unfold IntSpec.smin
  by_cases h : x.slt y = true
  · have : x.sle y = true := by
      simp only [BitVec.slt_eq_decide, BitVec.sle_eq_decide, decide_eq_true_eq] at h ⊢; omega
    simp [h, this]
  · have h' : x.slt y = false := by simpa using h
    simp only [h', Bool.cond_false]
    by_cases e : x.sle y = true
    · simp only [e, ite_true]
      simp only [BitVec.slt_eq_decide, BitVec.sle_eq_decide, decide_eq_true_eq,
        decide_eq_false_iff_not] at e h'
      exact BitVec.eq_of_toInt_eq (by omega)
    · simp [e]

theorem umax_ite (x y : BitVec w) : IntSpec.umax x y = bif x.ult y then y else x := by
  unfold IntSpec.umax
  rw [BitVec.ule_eq_not_ult]
  cases x.ult y <;> rfl

theorem umin_ite (x y : BitVec w) : IntSpec.umin x y = bif x.ult y then x else y := by
  unfold IntSpec.umin
  by_cases h : x.ult y = true
  · have : x.ule y = true := by
      simp only [BitVec.ult_eq_decide, BitVec.ule_eq_decide, decide_eq_true_eq] at h ⊢; omega
    simp [h, this]
  · have h' : x.ult y = false := by simpa using h
    simp only [h', Bool.cond_false]
    by_cases e : x.ule y = true
    · simp only [e, ite_true]
      simp only [BitVec.ult_eq_decide, BitVec.ule_eq_decide, decide_eq_true_eq,
        decide_eq_false_iff_not] at e h'
      exact BitVec.eq_of_toNat_eq (by omega)
    · simp [e]

/-- The min/max `Prove.minmaxOf` names, by `(signed, max)`. -/
def minmax (sg mx : Bool) (x y : BitVec w) : BitVec w :=
  if mx then IntSpec.max sg x y else IntSpec.min sg x y

/-- The `ite` `Prove.step` builds for a min/max call. -/
theorem minmax_ite (sg mx : Bool) (x y : BitVec w) :
    minmax sg mx x y =
      let lt := if sg then x.slt y else x.ult y
      if mx then (bif lt then y else x) else (bif lt then x else y) := by
  cases sg <;> cases mx <;>
    simp [minmax, IntSpec.max, IntSpec.min, smax_ite, smin_ite, umax_ite, umin_ite]

/-! ## The interpreter's calls -/

theorem val_int (pm : Concrete.Priv) (v : Nat) (a : UInt64) : pm.val (.int v a) = .ok (.int v a) :=
  rfl

theorem val_flt (pm : Concrete.Priv) (k : FKind) (a : UInt64) :
    pm.val (.flt k a) = .ok (.flt k a) :=
  rfl

theorem mapM_val1 (pm : Concrete.Priv) (a : Val) (ha : pm.val a = .ok a) :
    (#[a]).mapM pm.val = .ok #[a] := by
  simp [Array.mapM_eq_mapM_toList, ha]; rfl

theorem mapM_val2 (pm : Concrete.Priv) (a b : Val) (ha : pm.val a = .ok a)
    (hb : pm.val b = .ok b) : (#[a, b]).mapM pm.val = .ok #[a, b] := by
  simp [Array.mapM_eq_mapM_toList, ha, hb]; rfl

theorem mapM_val3 (pm : Concrete.Priv) (a b c : Val) (ha : pm.val a = .ok a)
    (hb : pm.val b = .ok b) (hc : pm.val c = .ok c) :
    (#[a, b, c]).mapM pm.val = .ok #[a, b, c] := by
  simp [Array.mapM_eq_mapM_toList, ha, hb, hc]; rfl

/-- `Ops.call` of `Concrete.ops` on operands `Priv.val` leaves unchanged (no private pointers). -/
theorem ops_call {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {pm : Concrete.Priv} {args : Array Val} {r : Val} (hv : args.mapM pm.val = .ok args)
    (hc : Concrete.call L ftz ctx name rty args pm.mem = .ok (some r, pm.mem)) :
    (Concrete.ops L ftz).call ctx name rty args pm = .ok (some r, pm) := by
  simp only [Concrete.ops, hv, bind, Except.bind, hc]; rfl

theorem call_llvm_int {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {m : Mem} {b : String} {rest : List String} {args : Array Val} {r : Val}
    (h : name.splitOn "." = "llvm" :: b :: rest) (hr : L.resolve rty = .int w)
    (hb : b ≠ "lifetime" ∧ b ≠ "memcpy" ∧ b ≠ "memmove" ∧ b ≠ "memset" ∧ b ≠ "assume" ∧
      b ≠ "dbg" ∧ b ≠ "powi" ∧ b ≠ "vector")
    (e : Int.V.llvmIntr b rest args = .ok r) :
    Concrete.call L ftz ctx name rty args m = .ok (some r, m) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hb
  unfold Concrete.call
  simp only [h, hr, Concrete.laneTy]
  split
  · rename_i heq; simp only [List.cons.injEq] at heq; exact absurd heq.2.1 h1
  · rename_i heq
    simp only [List.cons.injEq] at heq
    obtain ⟨-, rfl, rfl⟩ := heq
    simp [h2, h3, h4, h5, h6, h7, h8, Int.V.intrinsic_llvm _ h, e]; rfl
  · rename_i heq; simp at heq
  · rename_i _ hne _; exact absurd rfl (hne b rest)

theorem call_fshl {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {pm : Concrete.Priv} {s : String} (h0 : 0 < w) (hw : w ≤ 64)
    (h : name.splitOn "." = ["llvm", "fshl", s]) (hr : L.resolve rty = .int w) (x y z : BitVec w) :
    (Concrete.ops L ftz).call ctx name rty
        #[.int w (Int.u64 x), .int w (Int.u64 y), .int w (Int.u64 z)] pm
      = .ok (some (.int w (Int.u64 (IntSpec.fshl x y z))), pm) :=
  ops_call (mapM_val3 pm _ _ _ (val_int ..) (val_int ..) (val_int ..))
    (call_llvm_int h hr (by decide) (Int.V.llvm_fshl h0 hw [s] (.value x) (.value y) (.value z)))

theorem call_fshr {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {pm : Concrete.Priv} {s : String} (h0 : 0 < w) (hw : w ≤ 64)
    (h : name.splitOn "." = ["llvm", "fshr", s]) (hr : L.resolve rty = .int w) (x y z : BitVec w) :
    (Concrete.ops L ftz).call ctx name rty
        #[.int w (Int.u64 x), .int w (Int.u64 y), .int w (Int.u64 z)] pm
      = .ok (some (.int w (Int.u64 (IntSpec.fshr x y z))), pm) :=
  ops_call (mapM_val3 pm _ _ _ (val_int ..) (val_int ..) (val_int ..))
    (call_llvm_int h hr (by decide) (Int.V.llvm_fshr h0 hw [s] (.value x) (.value y) (.value z)))

private theorem dropPrefix_none (s p : String) (h : ¬ p.toList <+: s.toList) :
    s.dropPrefix? p = none := by
  simp only [String.dropPrefix?, String.Slice.dropPrefix?, Option.map_eq_none_iff,
    String.Slice.skipPrefix?_eq_none_iff]
  cases hs : s.toSlice.startsWith p
  · rfl
  · exfalso; exact h (by simpa [String.copy_toSlice] using String.Slice.startsWith_string_iff.mp hs)

private theorem stripPrec_id (s : String)
    (h1 : ¬ ("fast_".toList <+: s.toList)) (h2 : ¬ ("precise_".toList <+: s.toList)) :
    Float.stripPrec s = s := by
  simp [Float.stripPrec, dropPrefix_none s "fast_" h1, dropPrefix_none s "precise_" h2]

theorem call_air_int {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {m : Mem} {fam : String} {rest : List String} {args : Array Val} {r : Val}
    (h : name.splitOn "." = "air" :: fam :: rest)
    (hf : fam = "max" ∨ fam = "min" ∨ fam = "clamp" ∨ fam = "max3" ∨ fam = "min3" ∨ fam = "abs" ∨
      fam = "abs_diff" ∨ fam = "median3" ∨ fam = "rotate" ∨ fam = "add_sat" ∨ fam = "sub_sat" ∨
      fam = "hadd" ∨ fam = "rhadd" ∨ fam = "mul_hi" ∨ fam = "mad_hi")
    (hr : L.resolve rty = .int w)
    (e : Int.V.airIntr fam (rest.dropLast.contains "s") args = .ok r) :
    Concrete.call L ftz ctx name rty args m = .ok (some r, m) := by
  have hg : Concrete.isGeomOrPackFam fam = false := by
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
    all_goals
      unfold Concrete.isGeomOrPackFam
      rw [stripPrec_id _ (by decide) (by decide)]
      decide
  unfold Concrete.call
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  all_goals
    simp only [h, hr, Concrete.laneTy, Int.V.intrinsic_air _ h, e]
    simp [hg]; rfl

theorem call_expect {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {pm : Concrete.Priv}
    (h : Prove.isExpect name = true) (hr : L.resolve rty = .int w) (x y : BitVec w) :
    (Concrete.ops L ftz).call ctx name rty #[.int w (Int.u64 x), .int w (Int.u64 y)] pm
      = .ok (some (.int w (Int.u64 x)), pm) := by
  refine ops_call (mapM_val2 pm _ _ (val_int ..) (val_int ..)) ?_
  unfold Prove.isExpect at h
  split at h
  · rename_i rest heq
    exact call_llvm_int heq hr (by decide) (by rw [Int.V.llvm_expect]; rfl)
  · cases h

theorem call_clamp {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {pm : Concrete.Priv} {sg : Bool} (h0 : 0 < w) (hw : w ≤ 64)
    (h : Prove.clampOf name = some sg) (hr : L.resolve rty = .int w) (x lo hi : BitVec w) :
    (Concrete.ops L ftz).call ctx name rty
        #[.int w (Int.u64 x), .int w (Int.u64 lo), .int w (Int.u64 hi)] pm
      = .ok (some (.int w (Int.u64 (IntSpec.clamp sg x lo hi))), pm) := by
  refine ops_call (mapM_val3 pm _ _ _ (val_int ..) (val_int ..) (val_int ..)) ?_
  unfold Prove.clampOf at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
  subst h
  rename_i s t heq
  have hs : [s, t].dropLast.contains "s" = (s == "s") := by simp [eq_comm]; rfl
  refine call_air_int heq (by decide) hr ?_
  rw [hs]; exact Int.V.air_clamp h0 hw (s == "s") (.value x) (.value lo) (.value hi)

theorem call_minmax3 {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {pm : Concrete.Priv} {sg mx : Bool} (h0 : 0 < w) (hw : w ≤ 64)
    (h : Prove.minmax3Of name = some (sg, mx)) (hr : L.resolve rty = .int w) (x y z : BitVec w) :
    (Concrete.ops L ftz).call ctx name rty
        #[.int w (Int.u64 x), .int w (Int.u64 y), .int w (Int.u64 z)] pm
      = .ok (some (.int w (Int.u64 (if mx then IntSpec.max3 sg x y z else IntSpec.min3 sg x y z))), pm) := by
  refine ops_call (mapM_val3 pm _ _ _ (val_int ..) (val_int ..) (val_int ..)) ?_
  unfold Prove.minmax3Of at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals obtain ⟨rfl, rfl⟩ := h
  all_goals
    rename_i s t heq
    have hs : [s, t].dropLast.contains "s" = (s == "s") := by simp [eq_comm]; rfl
  · refine call_air_int heq (by decide) hr ?_
    rw [hs]; exact Int.V.air_max3 h0 hw (s == "s") (.value x) (.value y) (.value z)
  · refine call_air_int heq (by decide) hr ?_
    rw [hs]; exact Int.V.air_min3 h0 hw (s == "s") (.value x) (.value y) (.value z)

theorem call_air_abs {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {pm : Concrete.Priv} {sg : Bool} (h0 : 0 < w) (hw : w ≤ 64)
    (h : Prove.airAbsOf name = some sg) (hr : L.resolve rty = .int w) (x : BitVec w) :
    (Concrete.ops L ftz).call ctx name rty #[.int w (Int.u64 x)] pm
      = .ok (some (.int w (Int.u64 (IntSpec.airAbs sg x))), pm) := by
  refine ops_call (mapM_val1 pm _ (val_int ..)) ?_
  unfold Prove.airAbsOf at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
  subst h
  rename_i s t heq
  have hs : [s, t].dropLast.contains "s" = (s == "s") := by simp [eq_comm]; rfl
  refine call_air_int heq (by decide) hr ?_
  rw [hs]; exact Int.V.air_abs h0 hw (s == "s") (.value x)

theorem call_abs_diff {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {pm : Concrete.Priv} {sg : Bool} (h0 : 0 < w) (hw : w ≤ 64)
    (h : Prove.absDiffOf name = some sg) (hr : L.resolve rty = .int w) (x y : BitVec w) :
    (Concrete.ops L ftz).call ctx name rty #[.int w (Int.u64 x), .int w (Int.u64 y)] pm
      = .ok (some (.int w (Int.u64 (IntSpec.absDiff sg x y))), pm) := by
  refine ops_call (mapM_val2 pm _ _ (val_int ..) (val_int ..)) ?_
  unfold Prove.absDiffOf at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
  subst h
  rename_i s t heq
  have hs : [s, t].dropLast.contains "s" = (s == "s") := by simp [eq_comm]; rfl
  refine call_air_int heq (by decide) hr ?_
  rw [hs]; exact Int.V.air_abs_diff h0 hw (s == "s") (.value x) (.value y)

theorem airAbs_ite {w : Nat} (x : BitVec w) :
    IntSpec.airAbs true x = if x.slt 0 then 0 - x else x := by
  simp only [IntSpec.airAbs, BitVec.abs, BitVec.slt, BitVec.msb_eq_toInt]
  by_cases h : x.toInt < 0
  · simp [h, BitVec.zero_sub]
  · simp [h]

private theorem ofInt_sub_toInt {w : Nat} (a b : BitVec w) :
    BitVec.ofInt w (a.toInt - b.toInt) = a - b := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
  rw [BitVec.sub_eq_add_neg]

theorem absDiff_ite {w : Nat} (sg : Bool) (x y : BitVec w) :
    IntSpec.absDiff sg x y = if (if sg then x.slt y else x.ult y) then y - x else x - y := by
  cases sg
  · simp only [IntSpec.absDiff, IntSpec.ival, Bool.false_eq_true, ↓reduceIte, BitVec.ult]
    by_cases h : x.toNat < y.toNat
    · simp only [decide_eq_true_eq, h, ↓reduceIte]
      have hsub : ((x.toNat : Int) - (y.toNat : Int)).natAbs = y.toNat - x.toNat := by omega
      rw [hsub]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofInt, ← Int.natCast_emod, Int.toNat_natCast,
        BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
      exact Nat.mod_eq_of_lt (by omega)
    · simp only [decide_eq_true_eq, h, ↓reduceIte]
      have hsub : ((x.toNat : Int) - (y.toNat : Int)).natAbs = x.toNat - y.toNat := by omega
      rw [hsub]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofInt, ← Int.natCast_emod, Int.toNat_natCast,
        BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
      exact Nat.mod_eq_of_lt (by omega)
  · simp only [IntSpec.absDiff, IntSpec.ival, ↓reduceIte, BitVec.slt]
    by_cases h : x.toInt < y.toInt
    · simp only [decide_eq_true_eq, h, ↓reduceIte]
      have hsub : ((x.toInt - y.toInt).natAbs : Int) = y.toInt - x.toInt := by omega
      rw [hsub, ofInt_sub_toInt]
    · simp only [decide_eq_true_eq, h, ↓reduceIte]
      have hsub : ((x.toInt - y.toInt).natAbs : Int) = x.toInt - y.toInt := by omega
      rw [hsub, ofInt_sub_toInt]

theorem call_air_minmax {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {m : Mem} {fam : String} {rest : List String} {args : Array Val} {r : Val}
    (h : name.splitOn "." = "air" :: fam :: rest) (hf : fam = "max" ∨ fam = "min")
    (hr : L.resolve rty = .int w)
    (e : Int.V.airIntr fam (rest.dropLast.contains "s") args = .ok r) :
    Concrete.call L ftz ctx name rty args m = .ok (some r, m) := by
  unfold Concrete.call
  rcases hf with rfl | rfl
  all_goals
    simp only [h, hr, Concrete.laneTy, Int.V.intrinsic_air _ h, e]
    simp; rfl

theorem call_minmax {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {pm : Concrete.Priv} {sg mx : Bool} (h0 : 0 < w) (hw : w ≤ 64)
    (h : Prove.minmaxOf name = some (sg, mx)) (hr : L.resolve rty = .int w) (x y : BitVec w) :
    (Concrete.ops L ftz).call ctx name rty #[.int w (Int.u64 x), .int w (Int.u64 y)] pm
      = .ok (some (.int w (Int.u64 (minmax sg mx x y))), pm) := by
  refine ops_call (mapM_val2 pm _ _ (val_int ..) (val_int ..)) ?_
  unfold Prove.minmaxOf at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals obtain ⟨rfl, rfl⟩ := h
  · exact call_llvm_int (by assumption) hr (by decide)
      (Int.V.llvm_smax h0 hw _ (.value x) (.value y))
  · exact call_llvm_int (by assumption) hr (by decide)
      (Int.V.llvm_smin h0 hw _ (.value x) (.value y))
  · exact call_llvm_int (by assumption) hr (by decide)
      (Int.V.llvm_umax h0 hw _ (.value x) (.value y))
  · exact call_llvm_int (by assumption) hr (by decide)
      (Int.V.llvm_umin h0 hw _ (.value x) (.value y))
  all_goals
    rename_i s t heq
    have hs : [s, t].dropLast.contains "s" = (s == "s") := by simp [eq_comm]; rfl
  · refine call_air_minmax heq (.inl rfl) hr ?_
    rw [hs]; exact Int.V.air_max h0 hw (s == "s") (.value x) (.value y)
  · refine call_air_minmax heq (.inr rfl) hr ?_
    rw [hs]; exact Int.V.air_min h0 hw (s == "s") (.value x) (.value y)

/-- One lane of a three-operand float intrinsic on scalars of the call's format. -/
theorem fma_lane {k : FKind} {name : String} {a b c bits : UInt64}
    {f : Array UInt64 → Option Float.FRes} (hf : (f #[a, b, c]).map (·.bits) = some bits) :
    Concrete.perLane (Concrete.floatLane k f name) #[.flt k a, .flt k b, .flt k c] =
      .ok (.flt k bits) := by
  have hk : (k == k) = true := by cases k <;> rfl
  obtain ⟨r, hr, rfl⟩ : ∃ r, f #[a, b, c] = some r ∧ r.bits = bits := by
    cases e : f #[a, b, c] <;> simp_all
  simp [Concrete.perLane, Concrete.lanesOf, Int.V.vecLen, Concrete.floatLane, Concrete.fbits, hk,
    hr]; rfl

theorem call_llvm_flt {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {m : Mem} {k : FKind} {b : String} {rest : List String} {args : Array Val} {r : Val}
    (h : name.splitOn "." = "llvm" :: b :: rest) (hr : L.resolve rty = .float k)
    (hb : b ≠ "lifetime" ∧ b ≠ "memcpy" ∧ b ≠ "memmove" ∧ b ≠ "memset" ∧ b ≠ "assume" ∧
      b ≠ "dbg" ∧ b ≠ "powi" ∧ b ≠ "vector")
    (e : Concrete.perLane (Concrete.floatLane k (Float.llvmFloat b k ftz) name) args = .ok r) :
    Concrete.call L ftz ctx name rty args m = .ok (some r, m) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hb
  unfold Concrete.call
  simp only [h, hr, Concrete.laneTy]
  split
  · rename_i heq; simp only [List.cons.injEq] at heq; exact absurd heq.2.1 h1
  · rename_i heq
    simp only [List.cons.injEq] at heq
    obtain ⟨-, rfl, rfl⟩ := heq
    simp [h2, h3, h4, h5, h6, h7, h8, e]; rfl
  · rename_i heq; simp at heq
  · rename_i _ hne _; exact absurd rfl (hne b rest)

theorem stripPrec_fma : Float.stripPrec "fma" = "fma" := by rfl

theorem call_fma {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {pm : Concrete.Priv} {k : FKind} (h : Prove.isFma name = true) (hr : L.resolve rty = .float k)
    (a b c : UInt64) :
    (Concrete.ops L ftz).call ctx name rty #[.flt k a, .flt k b, .flt k c] pm
      = .ok (some (.flt k (Float.fma k ftz a b c).bits), pm) := by
  refine ops_call (mapM_val3 pm _ _ _ (val_flt ..) (val_flt ..) (val_flt ..)) ?_
  unfold Prove.isFma at h
  split at h
  · rename_i heq
    exact call_llvm_flt heq hr (by decide) (fma_lane (by simp [Float.llvmFloat]))
  · rename_i heq
    exact call_llvm_flt heq hr (by decide) (fma_lane (by simp [Float.llvmFloat]))
  · rename_i heq
    unfold Concrete.call
    simp only [heq, hr, Concrete.laneTy]
    simp
    rw [fma_lane (bits := (Float.fma k ftz a b c).bits)
      (by simp [Float.airFloat, stripPrec_fma])]; rfl
  · exact absurd h (by decide)

/-! ## Additional exact float & integer intrinsics and `air.convert` (J5) -/

/-- One lane of a 1-operand float intrinsic on scalars of format `k`. -/
theorem flt_lane1 {k : FKind} {name : String} {a bits : UInt64}
    {f : Array UInt64 → Option Float.FRes} (hf : (f #[a]).map (·.bits) = some bits) :
    Concrete.perLane (Concrete.floatLane k f name) #[.flt k a] = .ok (.flt k bits) := by
  have hk : (k == k) = true := by cases k <;> rfl
  obtain ⟨r, hr, rfl⟩ : ∃ r, f #[a] = some r ∧ r.bits = bits := by
    cases e : f #[a] <;> simp_all
  simp [Concrete.perLane, Concrete.lanesOf, Int.V.vecLen, Concrete.floatLane, Concrete.fbits, hk,
    hr]; rfl

/-- One lane of a 2-operand float intrinsic on scalars of format `k`. -/
theorem flt_lane2 {k : FKind} {name : String} {a b bits : UInt64}
    {f : Array UInt64 → Option Float.FRes} (hf : (f #[a, b]).map (·.bits) = some bits) :
    Concrete.perLane (Concrete.floatLane k f name) #[.flt k a, .flt k b] = .ok (.flt k bits) := by
  have hk : (k == k) = true := by cases k <;> rfl
  obtain ⟨r, hr, rfl⟩ : ∃ r, f #[a, b] = some r ∧ r.bits = bits := by
    cases e : f #[a, b] <;> simp_all
  simp [Concrete.perLane, Concrete.lanesOf, Int.V.vecLen, Concrete.floatLane, Concrete.fbits, hk,
    hr]; rfl

private theorem call_air_flt {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {m : Mem} {k : FKind} {fam : String} {rest : List String} {args : Array Val} {r : Val}
    (h : name.splitOn "." = "air" :: fam :: rest) (hr : L.resolve rty = .float k)
    (hf1 : fam ≠ "convert" ∧ fam ≠ "get_simdgroup_size" ∧ fam ≠ "get_threads_per_simdgroup" ∧
      fam ≠ "get_thread_index_in_simdgroup" ∧ fam ≠ "is_uniform" ∧ fam ≠ "any" ∧ fam ≠ "all" ∧
      fam ≠ "normalize_function_constant_predicate" ∧ fam ≠ "frexp" ∧ fam ≠ "sincos" ∧
      fam ≠ "fast_sincos" ∧ fam ≠ "precise_sincos" ∧ fam ≠ "dot")
    (hf2 : fam.startsWith "simdgroup_matrix_8x8_" = false ∧ fam.startsWith "simdgroup_matrix" = false ∧
      Concrete.isGeomOrPackFam fam = false)
    (e : Concrete.perLane (Concrete.floatLane k (Float.airFloat fam k ftz) name) args = .ok r) :
    Concrete.call L ftz ctx name rty args m = .ok (some r, m) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hf1
  obtain ⟨g1, g2, g3⟩ := hf2
  unfold Concrete.call
  simp only [h]
  split
  all_goals first
    | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | exact absurd rfl h4
    | exact absurd rfl h5 | exact absurd rfl h6 | exact absurd rfl h7 | exact absurd rfl h8
    | exact absurd rfl h9 | exact absurd rfl h10 | exact absurd rfl h11 | exact absurd rfl h12
    | exact absurd rfl h13
    | (simp [g1] at *; try (simp [g2, g3, hr, Concrete.laneTy, e]; rfl))

private theorem startsWith_false_of {s p : String} (h : ¬ p.toList <+: s.toList) :
    s.startsWith p = false := by
  cases hs : s.startsWith p
  · rfl
  · exfalso
    have : p.toList <+: s.toList := by
      simpa [String.startsWith, String.copy_toSlice] using String.Slice.startsWith_string_iff.mp hs
    exact h this

private theorem dropPrefix_append_eq (p r : String) :
    ((p ++ r).dropPrefix? p).map (·.copy) = some r := by
  have hs : (p ++ r).toSlice.startsWith p = true := by
    rw [String.Slice.startsWith_string_iff]; simp [String.copy_toSlice]
  cases h : (p ++ r).toSlice.skipPrefix? p with
  | none => rw [String.Slice.skipPrefix?_eq_none_iff] at h; simp [hs] at h
  | some pos =>
    have h' := h
    simp at h'
    rcases h' with ⟨t, ht⟩
    have h1 := ht.eq_append
    have h2 : p ++ t = p ++ r := by simpa [String.copy_toSlice] using h1.symm
    have h3 : t = r := by
      have := congrArg String.toList h2
      simp only [String.toList_append, List.append_cancel_left_eq] at this
      exact String.toList_inj.mp this
    simp [String.dropPrefix?, String.Slice.dropPrefix?, h, ht.copy_sliceFrom_eq, h3]

private theorem stripPrec_not_special {fam : String}
    (h : Float.stripPrec fam ∈ ["fabs", "round", "floor", "ceil", "trunc", "rint", "saturate",
      "sqrt", "fmin", "fmax", "fdim", "fmod", "step", "divide", "fmax3", "fmin3", "fmedian3",
      "clamp"]) :
    (fam ≠ "convert" ∧ fam ≠ "get_simdgroup_size" ∧ fam ≠ "get_threads_per_simdgroup" ∧
      fam ≠ "get_thread_index_in_simdgroup" ∧ fam ≠ "is_uniform" ∧ fam ≠ "any" ∧ fam ≠ "all" ∧
      fam ≠ "normalize_function_constant_predicate" ∧ fam ≠ "frexp" ∧ fam ≠ "sincos" ∧
      fam ≠ "fast_sincos" ∧ fam ≠ "precise_sincos" ∧ fam ≠ "dot") ∧
    (fam.startsWith "simdgroup_matrix_8x8_" = false ∧ fam.startsWith "simdgroup_matrix" = false ∧
      Concrete.isGeomOrPackFam fam = false) := by
  have hne : ∀ s : String, Float.stripPrec s ∉ ["fabs", "round", "floor", "ceil", "trunc", "rint",
      "saturate", "sqrt", "fmin", "fmax", "fdim", "fmod", "step", "divide", "fmax3", "fmin3",
      "fmedian3", "clamp"] → fam ≠ s := fun s hs heq => by subst heq; exact hs h
  have hne_id : ∀ s : String, ¬ ("fast_".toList <+: s.toList) → ¬ ("precise_".toList <+: s.toList) →
      s ∉ ["fabs", "round", "floor", "ceil", "trunc", "rint",
        "saturate", "sqrt", "fmin", "fmax", "fdim", "fmod", "step", "divide", "fmax3", "fmin3",
        "fmedian3", "clamp"] → fam ≠ s := fun s h1 h2 h3 => hne s (by rw [stripPrec_id s h1 h2]; exact h3)
  have hfs : Float.stripPrec "fast_sincos" = "sincos" := by
    unfold Float.stripPrec
    have := dropPrefix_append_eq "fast_" "sincos"
    rw [show ("fast_" ++ "sincos") = "fast_sincos" from rfl] at this
    change (((("fast_sincos".dropPrefix? "fast_").map (·.copy)).getD _)) = "sincos"
    rw [this]; rfl
  have hps : Float.stripPrec "precise_sincos" = "sincos" := by
    unfold Float.stripPrec
    have h1 := dropPrefix_none "precise_sincos" "fast_" (by decide)
    have h2 := dropPrefix_append_eq "precise_" "sincos"
    rw [show ("precise_" ++ "sincos") = "precise_sincos" from rfl] at h2
    change ((("precise_sincos".dropPrefix? "fast_").map (·.copy)).getD
      ((("precise_sincos".dropPrefix? "precise_").map (·.copy)).getD "precise_sincos")) = "sincos"
    rw [h1, h2]; rfl
  have hng : Concrete.isGeomOrPackFam fam = false := by
    unfold Concrete.isGeomOrPackFam
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 |
      h1 | h1 | h1
    all_goals simp [h1]
  have hns_list : ¬ ("simdgroup_matrix".toList <+: fam.toList) := by
    intro hs
    have hnf : ¬ ("fast_".toList <+: fam.toList) := by
      intro hf
      rcases hs with ⟨r1, e1⟩; rcases hf with ⟨r2, e2⟩
      rw [← e1] at e2; simp at e2
    have hnp : ¬ ("precise_".toList <+: fam.toList) := by
      intro hp
      rcases hs with ⟨r1, e1⟩; rcases hp with ⟨r2, e2⟩
      rw [← e1] at e2; simp at e2
    rw [stripPrec_id fam hnf hnp] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 |
      h1 | h1 | h1
    all_goals (rw [h1] at hs; exact absurd hs (by decide))
  have hns8_list : ¬ ("simdgroup_matrix_8x8_".toList <+: fam.toList) := by
    intro hs
    rcases hs with ⟨r, er⟩
    exact hns_list ⟨"_8x8_".toList ++ r, by simpa [List.append_assoc] using er⟩
  refine ⟨⟨hne_id _ (by decide) (by decide) (by decide),
    hne_id _ (by decide) (by decide) (by decide),
    hne_id _ (by decide) (by decide) (by decide),
    hne_id _ (by decide) (by decide) (by decide),
    hne_id _ (by decide) (by decide) (by decide),
    hne_id _ (by decide) (by decide) (by decide),
    hne_id _ (by decide) (by decide) (by decide),
    hne_id _ (by decide) (by decide) (by decide),
    hne_id _ (by decide) (by decide) (by decide),
    hne_id _ (by decide) (by decide) (by decide),
    hne _ (by rw [hfs]; decide),
    hne _ (by rw [hps]; decide),
    hne_id _ (by decide) (by decide) (by decide)⟩,
    startsWith_false_of hns8_list, startsWith_false_of hns_list, hng⟩

theorem call_fltIntr1 {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {pm : Concrete.Priv} {k : FKind} {o : Opq}
    (h : Prove.fltIntr1 name k ftz = some o) (hr : L.resolve rty = .float k) (a : UInt64) :
    (Concrete.ops L ftz).call ctx name rty #[.flt k a] pm
      = .ok (some (.flt k (o.eval a 0 0)), pm) := by
  refine ops_call (mapM_val1 pm _ (val_flt ..)) ?_
  unfold Prove.fltIntr1 at h
  split at h
  · rename_i b s heq
    split at h
    · cases h; rename_i hb; rw [beq_iff_eq.mp hb] at heq
      exact call_llvm_flt heq hr (by decide) (flt_lane1 (by simp [Float.llvmFloat, Opq.eval]))
    · split at h
      · cases h; rename_i hb
        simp only [Bool.or_eq_true, beq_iff_eq] at hb
        rcases hb with (((rfl | rfl) | rfl) | rfl) | rfl
        all_goals
          exact call_llvm_flt heq hr (by decide) (flt_lane1 (by simp [Float.llvmFloat, Opq.eval]))
      · split at h
        · cases h; rename_i hb
          simp only [Bool.or_eq_true, beq_iff_eq] at hb
          rcases hb with rfl | rfl
          all_goals
            exact call_llvm_flt heq hr (by decide) (flt_lane1 (by simp [Float.llvmFloat, Opq.eval]))
        · cases h
  · rename_i fam s heq
    dsimp only at h
    split at h
    · cases h; rename_i hnm; have hnm' := beq_iff_eq.mp hnm
      have hs := stripPrec_not_special (by rw [hnm']; decide)
      exact call_air_flt heq hr hs.1 hs.2
        (flt_lane1 (by simp [Float.airFloat, hnm', Opq.eval]))
    · split at h
      · cases h; rename_i hnm; have hnm' := beq_iff_eq.mp hnm
        have hs := stripPrec_not_special (by rw [hnm']; decide)
        exact call_air_flt heq hr hs.1 hs.2
          (flt_lane1 (by simp [Float.airFloat, hnm', Opq.eval]))
      · split at h
        · cases h; rename_i hnm
          simp only [Bool.or_eq_true, beq_iff_eq] at hnm
          rcases hnm with ((hnm' | hnm') | hnm') | hnm'
          all_goals
            have hs := stripPrec_not_special (by rw [hnm']; decide)
            exact call_air_flt heq hr hs.1 hs.2
              (flt_lane1 (by simp [Float.airFloat, hnm', Opq.eval]))
        · split at h
          · cases h; rename_i hnm; have hnm' := beq_iff_eq.mp hnm
            have hs := stripPrec_not_special (by rw [hnm']; decide)
            exact call_air_flt heq hr hs.1 hs.2
              (flt_lane1 (by simp [Float.airFloat, Float.math1, hnm', Opq.eval]))
          · split at h
            · cases h; rename_i hnm; have hnm' := beq_iff_eq.mp hnm
              have hs := stripPrec_not_special (by rw [hnm']; decide)
              exact call_air_flt heq hr hs.1 hs.2
                (flt_lane1 (by simp [Float.airFloat, hnm', Opq.eval]))
            · cases h
  · cases h

theorem call_fltIntr2 {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {pm : Concrete.Priv} {k : FKind} {o : Opq}
    (h : Prove.fltIntr2 name k ftz = some o) (hr : L.resolve rty = .float k) (a b : UInt64) :
    (Concrete.ops L ftz).call ctx name rty #[.flt k a, .flt k b] pm
      = .ok (some (.flt k (o.eval a b 0)), pm) := by
  refine ops_call (mapM_val2 pm _ _ (val_flt ..) (val_flt ..)) ?_
  unfold Prove.fltIntr2 at h
  split at h
  · rename_i fn s heq
    split at h
    · cases h; rename_i hb; rw [beq_iff_eq.mp hb] at heq
      exact call_llvm_flt heq hr (by decide) (flt_lane2 (by simp [Float.llvmFloat, Opq.eval]))
    · split at h
      · cases h; rename_i hb; rw [beq_iff_eq.mp hb] at heq
        exact call_llvm_flt heq hr (by decide) (flt_lane2 (by simp [Float.llvmFloat, Opq.eval]))
      · cases h
  · rename_i fam s heq
    dsimp only at h
    split at h
    · cases h; rename_i hnm; have hnm' := beq_iff_eq.mp hnm
      have hs := stripPrec_not_special (by rw [hnm']; decide)
      exact call_air_flt heq hr hs.1 hs.2 (flt_lane2 (by simp [Float.airFloat, hnm', Opq.eval]))
    · split at h
      · cases h; rename_i hnm; have hnm' := beq_iff_eq.mp hnm
        have hs := stripPrec_not_special (by rw [hnm']; decide)
        exact call_air_flt heq hr hs.1 hs.2 (flt_lane2 (by simp [Float.airFloat, hnm', Opq.eval]))
      · split at h
        · cases h; rename_i hnm; have hnm' := beq_iff_eq.mp hnm
          have hs := stripPrec_not_special (by rw [hnm']; decide)
          exact call_air_flt heq hr hs.1 hs.2 (flt_lane2 (by simp [Float.airFloat, hnm', Opq.eval]))
        · split at h
          · cases h; rename_i hnm; have hnm' := beq_iff_eq.mp hnm
            have hs := stripPrec_not_special (by rw [hnm']; decide)
            exact call_air_flt heq hr hs.1 hs.2 (flt_lane2 (by simp [Float.airFloat, hnm', Opq.eval]))
          · split at h
            · cases h; rename_i hnm; have hnm' := beq_iff_eq.mp hnm
              have hs := stripPrec_not_special (by rw [hnm']; decide)
              exact call_air_flt heq hr hs.1 hs.2
                (flt_lane2 (by simp [Float.airFloat, Float.math2, hnm', Opq.eval]))
            · split at h
              · cases h; rename_i hnm; have hnm' := beq_iff_eq.mp hnm
                have hs := stripPrec_not_special (by rw [hnm']; decide)
                exact call_air_flt heq hr hs.1 hs.2
                  (flt_lane2 (by cases k <;> simp [Float.airFloat, Float.math2, hnm', Opq.eval]))
              · cases h
  · cases h

theorem call_fltIntr3 {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {pm : Concrete.Priv} {k : FKind} {o : Opq}
    (h : Prove.fltIntr3 name k ftz = some o) (hr : L.resolve rty = .float k) (a b c : UInt64) :
    (Concrete.ops L ftz).call ctx name rty #[.flt k a, .flt k b, .flt k c] pm
      = .ok (some (.flt k (o.eval a b c)), pm) := by
  refine ops_call (mapM_val3 pm _ _ _ (val_flt ..) (val_flt ..) (val_flt ..)) ?_
  unfold Prove.fltIntr3 at h
  split at h
  · rename_i fam s heq
    dsimp only at h
    split at h
    · cases h; rename_i hnm; have hnm' := beq_iff_eq.mp hnm
      have hs := stripPrec_not_special (by rw [hnm']; decide)
      exact call_air_flt heq hr hs.1 hs.2 (fma_lane (by simp [Float.airFloat, hnm', Opq.eval]))
    · split at h
      · cases h; rename_i hnm; have hnm' := beq_iff_eq.mp hnm
        have hs := stripPrec_not_special (by rw [hnm']; decide)
        exact call_air_flt heq hr hs.1 hs.2 (fma_lane (by simp [Float.airFloat, hnm', Opq.eval]))
      · split at h
        · cases h; rename_i hnm; have hnm' := beq_iff_eq.mp hnm
          have hs := stripPrec_not_special (by rw [hnm']; decide)
          exact call_air_flt heq hr hs.1 hs.2 (fma_lane (by simp [Float.airFloat, hnm', Opq.eval]))
        · split at h
          · cases h; rename_i hnm; have hnm' := beq_iff_eq.mp hnm
            have hs := stripPrec_not_special (by rw [hnm']; decide)
            exact call_air_flt heq hr hs.1 hs.2 (fma_lane (by simp [Float.airFloat, hnm', Opq.eval]))
          · cases h
  · cases h

private theorem convertOf_split {name : String} {sat : Bool} {dk dt sk : String}
    (h : Prove.convertOf name = some (sat, dk, dt, sk)) :
    ∃ rest st, name.splitOn "." = "air" :: "convert" :: rest ∧
      ((sat = true ∧ rest = ["sat", dk, dt, sk, st]) ∨
       (sat = false ∧ rest = [dk, dt, sk, st] ∧ dk ≠ "sat")) := by
  unfold Prove.convertOf at h
  split at h
  · rename_i rest heq
    dsimp only at h
    cases rest with
    | nil => simp at h
    | cons a r =>
      by_cases ha : a = "sat"
      · subst ha
        cases r with
        | nil => simp at h
        | cons dk' r2 =>
          cases r2 with
          | nil => simp at h
          | cons dt' r3 =>
            cases r3 with
            | nil => simp at h
            | cons sk' r4 =>
              cases r4 with
              | nil => simp at h
              | cons st r5 =>
                cases r5 with
                | nil =>
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
                  exact ⟨_, st, heq, .inl ⟨rfl, rfl⟩⟩
                | cons _ _ => simp at h
      · cases r with
        | nil => simp [ha] at h
        | cons b r2 =>
          cases r2 with
          | nil => simp [ha] at h
          | cons c r3 =>
            cases r3 with
            | nil => simp [ha] at h
            | cons d r4 =>
              cases r4 with
              | nil =>
                simp [ha] at h
                obtain ⟨rfl, rfl, rfl, rfl⟩ := h
                exact ⟨_, d, heq, .inr ⟨rfl, rfl, ha⟩⟩
              | cons _ _ => simp [ha] at h
  · cases h

private theorem call_air_convert_aux {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String}
    {rty : Ty} {m : Mem} {rest : List String} {x r : Val}
    (h : name.splitOn "." = "air" :: "convert" :: rest) (hs : Int.V.Scalar x)
    (he : Concrete.convert ftz rest x = .ok r) :
    Concrete.call L ftz ctx name rty #[x] m = .ok (some r, m) := by
  unfold Concrete.call
  simp only [h]
  have hvl : Int.V.vecLen #[x] = none := by
    apply Int.V.vecLen_none; intro a ha; simp at ha; subst ha; exact hs
  have hpl : Concrete.perLane (fun xs => Concrete.convert ftz rest xs[0]!) #[x] = .ok r := by
    simp only [Concrete.perLane, Concrete.lanesOf, hvl]
    exact he
  have hex : (#[x]).extract 0 1 = #[x] := rfl
  rw [hex, hpl]; rfl

theorem call_convert_ff {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {pm : Concrete.Priv} {sat : Bool} {dt : String} {k ko : FKind}
    (h : Prove.convertOf name = some (sat, "f", dt, "f")) (hko : Prove.convFKind dt = some ko)
    (a : UInt64) :
    (Concrete.ops L ftz).call ctx name rty #[.flt k a] pm =
      .ok (some (.flt ko (Float.convertF k ko ftz a).bits), pm) := by
  obtain ⟨rest, st, hsp, hr⟩ := convertOf_split h
  refine ops_call (mapM_val1 pm _ (val_flt ..)) (call_air_convert_aux hsp rfl ?_)
  unfold Prove.convFKind at hko
  split at hko <;> cases hko
  all_goals
    rename_i hs
    have hs' : (dt.dropWhile fun c => c == 'v' || c.isDigit).copy = _ := hs
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl, -⟩ <;>
      (unfold Concrete.convert; simp [hs']; rfl)

theorem call_convert_if {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {pm : Concrete.Priv} {sat : Bool} {dt sk : String} {w : Nat} {ko : FKind}
    (h : Prove.convertOf name = some (sat, "f", dt, sk)) (hko : Prove.convFKind dt = some ko)
    (hsk : sk = "s" ∨ sk = "u") (h0 : 0 < w) (hw : w ≤ 64) (x : BitVec w) :
    (Concrete.ops L ftz).call ctx name rty #[.int w (Int.u64 x)] pm =
      .ok (some (.flt ko (Float.fz32 ko ftz (Float.itof (sk == "s") w ko (Int.u64 x)).bits)), pm) := by
  obtain ⟨rest, st, hsp, hr⟩ := convertOf_split h
  refine ops_call (mapM_val1 pm _ (val_int ..)) (call_air_convert_aux hsp rfl ?_)
  unfold Prove.convFKind at hko
  split at hko <;> cases hko
  all_goals
    rename_i hs
    have hs' : (dt.dropWhile fun c => c == 'v' || c.isDigit).copy = _ := hs
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl, -⟩ <;> rcases hsk with rfl | rfl <;>
      (unfold Concrete.convert; simp [hs', Concrete.okW, h0, hw]; rfl)

theorem call_convert_fi {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {pm : Concrete.Priv} {sat : Bool} {dk dt : String} {k : FKind}
    (h : Prove.convertOf name = some (sat, dk, dt, "f"))
    (hdk : dk = "s" ∨ dk = "u") (h0 : 0 < Prove.convWidth dt) (hw : Prove.convWidth dt ≤ 64)
    (a : UInt64) :
    (Concrete.ops L ftz).call ctx name rty #[.flt k a] pm =
      .ok (some (.int (Prove.convWidth dt) (Float.fsat (dk == "s") (Prove.convWidth dt) k ftz a)), pm) := by
  obtain ⟨rest, st, hsp, hr⟩ := convertOf_split h
  refine ops_call (mapM_val1 pm _ (val_flt ..)) (call_air_convert_aux hsp rfl ?_)
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl, -⟩ <;> rcases hdk with rfl | rfl
  all_goals
    unfold Concrete.convert
    change (if Concrete.okW (Prove.convWidth dt) = true then _ else _) = _
    simp only [Concrete.okW, h0, hw, decide_true]
    rfl

/-- Bit-vector meaning of `Prove.clampToWidth`: clamping a signed `vw`-bit value to `w2`-bit
signed or unsigned bounds (`w2 < vw`) and extracting `w2` bits equals `BitVec.ofInt w2 (max lo (min hi v.toInt))`. -/
theorem clampBits_eq {vw w2 : Nat} (hw2 : 0 < w2) (hlt : w2 < vw) (ds : Bool) (v : BitVec vw) :
    let lo : Int := if ds then -(2 ^ (w2 - 1) : Int) else 0
    let hi : Int := if ds then 2 ^ (w2 - 1) - 1 else 2 ^ w2 - 1
    let loBV : BitVec vw := BitVec.ofNat vw (if ds then 2 ^ vw - 2 ^ (w2 - 1) else 0)
    let hiBV : BitVec vw := BitVec.ofNat vw (if ds then 2 ^ (w2 - 1) - 1 else 2 ^ w2 - 1)
    let c1 := if v.slt loBV then loBV else v
    let c2 := if hiBV.slt c1 then hiBV else c1
    c2.setWidth w2 = BitVec.ofInt w2 (max lo (min hi v.toInt)) := by
  have hp0 : 0 < (2 : Nat) ^ (w2 - 1) := Nat.two_pow_pos _
  have hpw2 : 0 < (2 : Nat) ^ w2 := Nat.two_pow_pos _
  have hp1 : (2 : Nat) ^ (w2 - 1) < 2 ^ (vw - 1) :=
    Nat.pow_lt_pow_right (by omega) (by omega)
  have hp2 : (2 : Nat) ^ w2 ≤ 2 ^ (vw - 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hp3 : (2 : Nat) ^ (vw - 1) + 2 ^ (vw - 1) = 2 ^ vw := by
    have h1 : vw = (vw - 1) + 1 := by omega
    conv => rhs; rw [h1, Nat.pow_succ]
    omega
  have hloI : (BitVec.ofNat vw (if ds then 2 ^ vw - 2 ^ (w2 - 1) else 0)).toInt =
      if ds then -(2 ^ (w2 - 1) : Int) else 0 := by
    cases ds
    · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toInt_zero]
    · simp only [↓reduceIte, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
      have hsub : (2 ^ vw - 2 ^ (w2 - 1)) % 2 ^ vw = 2 ^ vw - 2 ^ (w2 - 1) :=
        Nat.mod_eq_of_lt (by omega)
      rw [hsub]
      have hge : ¬ 2 * (2 ^ vw - 2 ^ (w2 - 1)) < 2 ^ vw := by omega
      simp only [hge, ↓reduceIte]
      have hle : 2 ^ (w2 - 1) ≤ 2 ^ vw := by omega
      have hcast : ((2 ^ (w2 - 1) : Nat) : Int) = (2 : Int) ^ (w2 - 1) := by simp
      rw [← hcast]; omega
  have hhiI : (BitVec.ofNat vw (if ds then 2 ^ (w2 - 1) - 1 else 2 ^ w2 - 1)).toInt =
      if ds then 2 ^ (w2 - 1) - 1 else 2 ^ w2 - 1 := by
    cases ds
    · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
      have hm : (2 ^ w2 - 1) % 2 ^ vw = 2 ^ w2 - 1 := Nat.mod_eq_of_lt (by omega)
      rw [hm]
      have hlt2 : 2 * (2 ^ w2 - 1) < 2 ^ vw := by omega
      simp only [hlt2, ↓reduceIte]
      have hcast : ((2 ^ w2 : Nat) : Int) = (2 : Int) ^ w2 := by simp
      rw [← hcast]; omega
    · simp only [↓reduceIte, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
      have hm : (2 ^ (w2 - 1) - 1) % 2 ^ vw = 2 ^ (w2 - 1) - 1 := Nat.mod_eq_of_lt (by omega)
      rw [hm]
      have hlt2 : 2 * (2 ^ (w2 - 1) - 1) < 2 ^ vw := by omega
      simp only [hlt2, ↓reduceIte]
      have hcast : ((2 ^ (w2 - 1) : Nat) : Int) = (2 : Int) ^ (w2 - 1) := by simp
      rw [← hcast]; omega
  have hset : ∀ x : BitVec vw, x.setWidth w2 = BitVec.ofInt w2 x.toInt := by
    intro x
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toInt_eq_toNat_cond]
    split
    · rw [← Int.natCast_emod, Int.toNat_natCast]
    · have hpow : (2 : Int) ^ w2 ∣ (2 : Int) ^ vw := by
        refine ⟨(2 : Int) ^ (vw - w2), ?_⟩
        rw [← Int.pow_add, show w2 + (vw - w2) = vw by omega]
      have hmod : ((x.toNat : Int) - (2 ^ vw : Nat)) % (2 ^ w2 : Int) =
          (x.toNat : Int) % (2 ^ w2 : Int) := by
        rw [Int.sub_emod, show ((2 ^ vw : Nat) : Int) = (2 : Int) ^ vw by simp,
          Int.emod_eq_zero_of_dvd hpow, Int.sub_zero, Int.emod_emod]
      rw [show ((2 ^ w2 : Nat) : Int) = (2 : Int) ^ w2 by simp]
      rw [hmod, ← show ((2 ^ w2 : Nat) : Int) = (2 : Int) ^ w2 by simp,
        ← Int.natCast_emod, Int.toNat_natCast]
  have h2pos : (1 : Int) ≤ (2 : Int) ^ (w2 - 1) := by exact_mod_cast hp0
  have h2pos' : (1 : Int) ≤ (2 : Int) ^ w2 := by exact_mod_cast hpw2
  dsimp only
  rw [hset]
  congr 1
  simp only [BitVec.slt, decide_eq_true_eq]
  cases ds <;> (
    simp only [Bool.false_eq_true, ↓reduceIte] at hloI hhiI ⊢
    split <;> rename_i h1 <;> split <;> rename_i h2 <;>
      (simp only [hloI, hhiI] at h1 h2 ⊢; omega))

theorem call_convert_ii {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {pm : Concrete.Priv} {sat : Bool} {dk dt sk : String} {w1 : Nat}
    (h : Prove.convertOf name = some (sat, dk, dt, sk))
    (hdk : dk = "s" ∨ dk = "u") (hsk : sk = "s" ∨ sk = "u")
    (h01 : 0 < w1) (hw1 : w1 ≤ 64) (h02 : 0 < Prove.convWidth dt) (hw2 : Prove.convWidth dt ≤ 64)
    (x : BitVec w1) :
    (Concrete.ops L ftz).call ctx name rty #[.int w1 (Int.u64 x)] pm =
      .ok (some (.int (Prove.convWidth dt) (Int.u64 (
        let w2 := Prove.convWidth dt
        let v := IntSpec.ival (sk == "s") x
        let v := if sat then
            let lo : Int := if dk == "s" then -(2 ^ (w2 - 1) : Int) else 0
            let hi : Int := if dk == "s" then 2 ^ (w2 - 1) - 1 else 2 ^ w2 - 1
            max lo (min hi v)
          else v
        BitVec.ofInt w2 v))), pm) := by
  obtain ⟨rest, st, hsp, hr⟩ := convertOf_split h
  refine ops_call (mapM_val1 pm _ (val_int ..)) (call_air_convert_aux hsp rfl ?_)
  have hofInt : ∀ v : Int, Int.ofInt (Prove.convWidth dt) v = Int.u64 (BitVec.ofInt (Prove.convWidth dt) v) := fun v =>
    Int.Rel.eq_u64 (Int.rel_ofInt hw2 v)
  have hival : Int.ival (sk == "s") w1 (Int.u64 x) = IntSpec.ival (sk == "s") x :=
    Int.Rel.ival h01 hw1 (Int.rel_u64 hw1 x) (sk == "s")
  have hok : (Concrete.okW (Prove.convWidth dt) && Concrete.okW w1) = true := by
    simp [Concrete.okW, h01, hw1, h02, hw2]
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl, -⟩ <;> rcases hdk with rfl | rfl <;> rcases hsk with rfl | rfl
  all_goals
    unfold Concrete.convert
    change (if (Concrete.okW (Prove.convWidth dt) && Concrete.okW w1) = true then
        pure (Val.int (Prove.convWidth dt) (Int.ofInt (Prove.convWidth dt) _))
      else _) = _
    rw [hok]
    simp only [↓reduceIte, hival, hofInt]
    rfl

theorem call_median3 {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {pm : Concrete.Priv} {sg : Bool} (h0 : 0 < w) (hw : w ≤ 64)
    (h : Prove.median3Of name = some sg) (hr : L.resolve rty = .int w) (x y z : BitVec w) :
    (Concrete.ops L ftz).call ctx name rty #[.int w (Int.u64 x), .int w (Int.u64 y), .int w (Int.u64 z)] pm
      = .ok (some (.int w (Int.u64 (IntSpec.median3 sg x y z))), pm) := by
  refine ops_call (mapM_val3 pm _ _ _ (val_int ..) (val_int ..) (val_int ..)) ?_
  unfold Prove.median3Of at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
  subst h
  rename_i s t heq
  have hs : [s, t].dropLast.contains "s" = (s == "s") := by simp [eq_comm]; rfl
  refine call_air_int heq (by decide) hr ?_
  rw [hs]; exact Int.V.air_median3 h0 hw (s == "s") (.value x) (.value y) (.value z)

theorem call_rotate {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {pm : Concrete.Priv} (h0 : 0 < w) (hw : w ≤ 64)
    (h : Prove.isRotate name = true) (hr : L.resolve rty = .int w) (x y : BitVec w) :
    (Concrete.ops L ftz).call ctx name rty #[.int w (Int.u64 x), .int w (Int.u64 y)] pm
      = .ok (some (.int w (Int.u64 (IntSpec.fshl x x y))), pm) := by
  refine ops_call (mapM_val2 pm _ _ (val_int ..) (val_int ..)) ?_
  unfold Prove.isRotate at h
  split at h
  · rename_i t heq
    refine call_air_int heq (by decide) hr ?_
    exact Int.V.air_rotate h0 hw _ (.value x) (.value y)
  · cases h

theorem call_llvm_abs {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {pm : Concrete.Priv} (h0 : 0 < w) (hw : w ≤ 64)
    (h : Prove.isLlvmAbs name = true) (hr : L.resolve rty = .int w) (x : BitVec w) (p : Bool)
    (hno : p = true → x ≠ BitVec.intMin w) :
    (Concrete.ops L ftz).call ctx name rty #[.int w (Int.u64 x), .int 1 (if p then 1 else 0)] pm
      = .ok (some (.int w (Int.u64 (if x.slt 0 then 0 - x else x))), pm) := by
  refine ops_call (mapM_val2 pm _ _ (val_int ..) (val_int ..)) ?_
  unfold Prove.isLlvmAbs at h
  split at h
  · rename_i t heq
    have hp : (if p then (1 : UInt64) else 0) = Int.u64 (BitVec.ofBool p) := by cases p <;> rfl
    have habs : IntSpec.abs p x = .value (if x.slt 0 then 0 - x else x) := by
      unfold IntSpec.abs
      have hc : (p && (x == BitVec.intMin w)) = false := by
        cases p
        · rfl
        · simp [hno rfl]
      rw [hc]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact congrArg PoisonOr.value (airAbs_ite x)
    refine call_llvm_int heq hr (by decide) ?_
    simpa [Int.ofW, Int.V.ofBool, habs] using Int.V.llvm_abs h0 hw [t] p (.value x)
  · cases h

theorem call_sat_arith {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {pm : Concrete.Priv} {sg isAdd : Bool} (h0 : 0 < w) (hw : w ≤ 64)
    (h : Prove.satArithOf name = some (sg, isAdd)) (hr : L.resolve rty = .int w) (x y : BitVec w) :
    (Concrete.ops L ftz).call ctx name rty #[.int w (Int.u64 x), .int w (Int.u64 y)] pm
      = .ok (some (.int w (Int.u64 (if isAdd then IntSpec.addSat sg x y else IntSpec.subSat sg x y))), pm) := by
  refine ops_call (mapM_val2 pm _ _ (val_int ..) (val_int ..)) ?_
  unfold Prove.satArithOf at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals obtain ⟨rfl, rfl⟩ := h
  · exact call_llvm_int (by assumption) hr (by decide)
      (Int.V.llvm_sadd_sat h0 hw _ (.value x) (.value y))
  · exact call_llvm_int (by assumption) hr (by decide)
      (Int.V.llvm_uadd_sat h0 hw _ (.value x) (.value y))
  · exact call_llvm_int (by assumption) hr (by decide)
      (Int.V.llvm_ssub_sat h0 hw _ (.value x) (.value y))
  · exact call_llvm_int (by assumption) hr (by decide)
      (Int.V.llvm_usub_sat h0 hw _ (.value x) (.value y))
  all_goals
    rename_i s t heq
    have hs : [s, t].dropLast.contains "s" = (s == "s") := by simp [eq_comm]; rfl
  · refine call_air_int heq (by decide) hr ?_
    rw [hs]; exact Int.V.air_add_sat h0 hw (s == "s") (.value x) (.value y)
  · refine call_air_int heq (by decide) hr ?_
    rw [hs]; exact Int.V.air_sub_sat h0 hw (s == "s") (.value x) (.value y)

theorem uaddSat_ite {w : Nat} (_h0 : 0 < w) (x y : BitVec w) :
    IntSpec.addSat false x y = if (x + y).ult x then BitVec.ofNat w (2 ^ w - 1) else x + y := by
  simp only [IntSpec.addSat, IntSpec.sat, IntSpec.clampI, IntSpec.ival, Bool.false_eq_true,
    ↓reduceIte, BitVec.ult, BitVec.toNat_add, decide_eq_true_eq]
  have hx := x.isLt; have hy := y.isLt
  have h2w : (2 : Int) ^ w = ((2 ^ w : Nat) : Int) := by simp
  by_cases h : x.toNat + y.toNat < 2 ^ w
  · have hmod : (x.toNat + y.toNat) % 2 ^ w = x.toNat + y.toNat := Nat.mod_eq_of_lt h
    have hnot : ¬ (x.toNat + y.toNat) % 2 ^ w < x.toNat := by omega
    simp only [hnot, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hmod, BitVec.toNat_ofInt]
    have hm : max (0 : Int) (min ((2 : Int) ^ w - 1) ((x.toNat : Int) + y.toNat)) =
        ((x.toNat + y.toNat : Nat) : Int) := by rw [h2w]; omega
    rw [hm, ← Int.natCast_emod, Int.toNat_natCast, hmod]
  · have hmod : (x.toNat + y.toNat) % 2 ^ w = x.toNat + y.toNat - 2 ^ w := by
      have : x.toNat + y.toNat = (x.toNat + y.toNat - 2 ^ w) + 2 ^ w := by omega
      conv => lhs; rw [this]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hlt : (x.toNat + y.toNat) % 2 ^ w < x.toNat := by omega
    simp only [hlt, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    have hm : max (0 : Int) (min ((2 : Int) ^ w - 1) ((x.toNat : Int) + y.toNat)) =
        ((2 ^ w - 1 : Nat) : Int) := by
      have : 1 ≤ 2 ^ w := Nat.two_pow_pos w; rw [h2w]; omega
    rw [hm, ← Int.natCast_emod, Int.toNat_natCast]

theorem usubSat_ite {w : Nat} (_h0 : 0 < w) (x y : BitVec w) :
    IntSpec.subSat false x y = if x.ult y then BitVec.ofNat w 0 else x - y := by
  simp only [IntSpec.subSat, IntSpec.sat, IntSpec.clampI, IntSpec.ival, Bool.false_eq_true,
    ↓reduceIte, BitVec.ult, decide_eq_true_eq]
  have hx := x.isLt; have hy := y.isLt
  have h2w : (2 : Int) ^ w = ((2 ^ w : Nat) : Int) := by simp
  by_cases h : x.toNat < y.toNat
  · simp only [h, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    have hm : max (0 : Int) (min ((2 : Int) ^ w - 1) ((x.toNat : Int) - y.toNat)) = 0 := by
      have : 1 ≤ 2 ^ w := Nat.two_pow_pos w; rw [h2w]; omega
    rw [hm]; simp
  · simp only [h, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
    have hm : max (0 : Int) (min ((2 : Int) ^ w - 1) ((x.toNat : Int) - y.toNat)) =
        ((x.toNat - y.toNat : Nat) : Int) := by rw [h2w]; omega
    rw [hm, ← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt (by omega)]

theorem saddSat_toInt {w : Nat} (_h0 : 0 < w) (x y : BitVec w) :
    (x.signExtend (w + 1) + y.signExtend (w + 1)).toInt = x.toInt + y.toInt := by
  have hx := @BitVec.le_two_mul_toInt w x; have hx2 := @BitVec.two_mul_toInt_lt w x
  have hy := @BitVec.le_two_mul_toInt w y; have hy2 := @BitVec.two_mul_toInt_lt w y
  rw [BitVec.toInt_add, BitVec.toInt_signExtend_of_le (by omega),
    BitVec.toInt_signExtend_of_le (by omega)]
  have e1 : ((2 ^ (w + 1) : Nat) : Int) / 2 = (2 : Int) ^ w := by
    rw [Nat.pow_succ]; push_cast; omega
  have e2 : (((2 ^ (w + 1) : Nat) : Int) + 1) / 2 = (2 : Int) ^ w := by
    rw [Nat.pow_succ]; push_cast; omega
  rw [Int.bmod_eq_of_le (by rw [e1]; omega) (by rw [e2]; omega)]

theorem ssubSat_toInt {w : Nat} (_h0 : 0 < w) (x y : BitVec w) :
    (x.signExtend (w + 1) - y.signExtend (w + 1)).toInt = x.toInt - y.toInt := by
  have hx := @BitVec.le_two_mul_toInt w x; have hx2 := @BitVec.two_mul_toInt_lt w x
  have hy := @BitVec.le_two_mul_toInt w y; have hy2 := @BitVec.two_mul_toInt_lt w y
  rw [BitVec.toInt_sub, BitVec.toInt_signExtend_of_le (by omega),
    BitVec.toInt_signExtend_of_le (by omega)]
  have e1 : ((2 ^ (w + 1) : Nat) : Int) / 2 = (2 : Int) ^ w := by
    rw [Nat.pow_succ]; push_cast; omega
  have e2 : (((2 ^ (w + 1) : Nat) : Int) + 1) / 2 = (2 : Int) ^ w := by
    rw [Nat.pow_succ]; push_cast; omega
  rw [Int.bmod_eq_of_le (by rw [e1]; omega) (by rw [e2]; omega)]

theorem call_hadd {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {pm : Concrete.Priv} {sg rnd : Bool} (h0 : 0 < w) (hw : w ≤ 64)
    (h : Prove.haddOf name = some (sg, rnd)) (hr : L.resolve rty = .int w) (x y : BitVec w) :
    (Concrete.ops L ftz).call ctx name rty #[.int w (Int.u64 x), .int w (Int.u64 y)] pm
      = .ok (some (.int w (Int.u64 (if rnd then IntSpec.rhadd sg x y else IntSpec.hadd sg x y))), pm) := by
  refine ops_call (mapM_val2 pm _ _ (val_int ..) (val_int ..)) ?_
  unfold Prove.haddOf at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals
    obtain ⟨rfl, rfl⟩ := h
    rename_i s t heq
    have hs : [s, t].dropLast.contains "s" = (s == "s") := by simp [eq_comm]; rfl
    refine call_air_int heq (by decide) hr ?_
    rw [hs]
  · exact Int.V.air_hadd h0 hw (s == "s") (.value x) (.value y)
  · exact Int.V.air_rhadd h0 hw (s == "s") (.value x) (.value y)

theorem hadd_nodes {w : Nat} (h0 : 0 < w) (sg rnd : Bool) (x y : BitVec w) :
    let xv := if sg then x.signExtend (w + 1) else x.setWidth (w + 1)
    let yv := if sg then y.signExtend (w + 1) else y.setWidth (w + 1)
    let s := if rnd then xv + yv + BitVec.ofNat (w + 1) 1 else xv + yv
    let sh := if sg then s.sshiftRight 1 else s >>> 1
    sh.setWidth w = if rnd then IntSpec.rhadd sg x y else IntSpec.hadd sg x y := by
  dsimp only
  cases sg
  · -- unsigned: x, y < 2^w so x + y (+ 1) < 2^(w+1)
    have hx := x.isLt; have hy := y.isLt
    have hp : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ]; omega
    cases rnd <;> (
      apply BitVec.eq_of_toNat_eq
      simp only [IntSpec.hadd, IntSpec.rhadd, IntSpec.ival, Bool.false_eq_true, ↓reduceIte,
        BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat,
        BitVec.toNat_ofInt]
      have hm1 : x.toNat % 2 ^ (w + 1) = x.toNat := Nat.mod_eq_of_lt (by omega)
      have hm2 : y.toNat % 2 ^ (w + 1) = y.toNat := Nat.mod_eq_of_lt (by omega)
      rw [hm1, hm2]
      try rw [Nat.mod_eq_of_lt (show 1 < 2 ^ (w + 1) by omega)]
      try rw [Nat.mod_eq_of_lt (show x.toNat + y.toNat < 2 ^ (w + 1) by omega)]
      try rw [Nat.mod_eq_of_lt (show x.toNat + y.toNat + 1 < 2 ^ (w + 1) by omega)]
      simp only [Int.shiftRight_eq_div_pow, Nat.pow_one]
      norm_cast)
  · -- signed: -(2^w) <= x + y (+ 1) < 2^w
    have hx := @BitVec.le_two_mul_toInt w x; have hx2 := @BitVec.two_mul_toInt_lt w x
    have hy := @BitVec.le_two_mul_toInt w y; have hy2 := @BitVec.two_mul_toInt_lt w y
    have hs1 : (x.signExtend (w + 1) + y.signExtend (w + 1)).toInt = x.toInt + y.toInt :=
      saddSat_toInt h0 x y
    have hs2 : (x.signExtend (w + 1) + y.signExtend (w + 1) + BitVec.ofNat (w + 1) 1).toInt =
        x.toInt + y.toInt + 1 := by
      rw [BitVec.toInt_add, hs1]
      have h1 : (BitVec.ofNat (w + 1) 1).toInt = 1 := by
        rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
        have h1lt : 1 < 2 ^ (w + 1) := by have := Nat.two_pow_pos w; rw [Nat.pow_succ]; omega
        rw [Nat.mod_eq_of_lt h1lt]
        have h2lt : 2 * 1 < 2 ^ (w + 1) := by
          have := Nat.two_pow_pos (w - 1)
          rw [show w + 1 = (w - 1) + 2 by omega, Nat.pow_succ, Nat.pow_succ]; omega
        simp [h2lt]
      rw [h1]
      have heven : (2 : Int) ^ w = 2 * (2 : Int) ^ (w - 1) := by
        rw [← Int.pow_succ', show w - 1 + 1 = w by omega]
      have e1 : ((2 ^ (w + 1) : Nat) : Int) / 2 = (2 : Int) ^ w := by rw [Nat.pow_succ]; push_cast; omega
      have e2 : (((2 ^ (w + 1) : Nat) : Int) + 1) / 2 = (2 : Int) ^ w := by rw [Nat.pow_succ]; push_cast; omega
      rw [Int.bmod_eq_of_le (by rw [e1]; omega) (by rw [e2]; omega)]
    have hset : ∀ a : BitVec (w + 1), a.setWidth w = BitVec.ofInt w a.toInt := by
      intro a
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toInt_eq_toNat_cond]
      split
      · rw [← Int.natCast_emod, Int.toNat_natCast]
      · have hpow : (2 : Int) ^ w ∣ (2 : Int) ^ (w + 1) := ⟨2, by rw [Int.pow_succ]⟩
        have hmod : ((a.toNat : Int) - (2 ^ (w + 1) : Nat)) % (2 ^ w : Int) =
            (a.toNat : Int) % (2 ^ w : Int) := by
          rw [Int.sub_emod, show ((2 ^ (w + 1) : Nat) : Int) = (2 : Int) ^ (w + 1) by simp,
            Int.emod_eq_zero_of_dvd hpow, Int.sub_zero, Int.emod_emod]
        rw [show ((2 ^ w : Nat) : Int) = (2 : Int) ^ w by simp, hmod,
          ← show ((2 ^ w : Nat) : Int) = (2 : Int) ^ w by simp,
          ← Int.natCast_emod, Int.toNat_natCast]
    cases rnd
    · simp only [Bool.false_eq_true, ↓reduceIte, IntSpec.hadd, IntSpec.ival, hset,
        BitVec.toInt_sshiftRight, hs1]
    · simp only [↓reduceIte, IntSpec.rhadd, IntSpec.ival, hset, BitVec.toInt_sshiftRight, hs2]

theorem call_mul_hi {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {pm : Concrete.Priv} {sg : Bool} (h0 : 0 < w) (hw : w ≤ 64)
    (h : Prove.mulHiOf name = some (sg, false)) (hr : L.resolve rty = .int w) (x y : BitVec w) :
    (Concrete.ops L ftz).call ctx name rty #[.int w (Int.u64 x), .int w (Int.u64 y)] pm
      = .ok (some (.int w (Int.u64 (IntSpec.mulHi sg x y))), pm) := by
  refine ops_call (mapM_val2 pm _ _ (val_int ..) (val_int ..)) ?_
  unfold Prove.mulHiOf at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq, Bool.true_eq_false,
    and_false] at h
  obtain ⟨rfl, -⟩ := h
  rename_i s t heq
  have hs : [s, t].dropLast.contains "s" = (s == "s") := by simp [eq_comm]; rfl
  refine call_air_int heq (by decide) hr ?_
  rw [hs]; exact Int.V.air_mul_hi h0 hw (s == "s") (.value x) (.value y)

theorem call_mad_hi {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {pm : Concrete.Priv} {sg : Bool} (h0 : 0 < w) (hw : w ≤ 64)
    (h : Prove.mulHiOf name = some (sg, true)) (hr : L.resolve rty = .int w) (x y z : BitVec w) :
    (Concrete.ops L ftz).call ctx name rty #[.int w (Int.u64 x), .int w (Int.u64 y), .int w (Int.u64 z)] pm
      = .ok (some (.int w (Int.u64 (IntSpec.madHi sg x y z))), pm) := by
  refine ops_call (mapM_val3 pm _ _ _ (val_int ..) (val_int ..) (val_int ..)) ?_
  unfold Prove.mulHiOf at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq, Bool.false_eq_true,
    and_false] at h
  obtain ⟨rfl, -⟩ := h
  rename_i s t heq
  have hs : [s, t].dropLast.contains "s" = (s == "s") := by simp [eq_comm]; rfl
  refine call_air_int heq (by decide) hr ?_
  rw [hs]; exact Int.V.air_mad_hi h0 hw (s == "s") (.value x) (.value y) (.value z)

theorem mulHi_nodes {w : Nat} (h0 : 0 < w) (sg : Bool) (x y : BitVec w) :
    let xv := if sg then x.signExtend (2 * w) else x.setWidth (2 * w)
    let yv := if sg then y.signExtend (2 * w) else y.setWidth (2 * w)
    (xv * yv).extractLsb' w w = IntSpec.mulHi sg x y := by
  dsimp only
  cases sg
  · simp only [IntSpec.mulHi, IntSpec.ival, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    have hx := x.isLt; have hy := y.isLt
    have hxy : x.toNat * y.toNat < 2 ^ (2 * w) := by
      rw [show 2 * w = w + w by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt hx hy
    have hpow : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [BitVec.extractLsb'_toNat, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hx hpow), Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hy hpow),
      Nat.mod_eq_of_lt hxy, BitVec.toNat_ofInt, Nat.shiftRight_eq_div_pow]
    simp only [Int.shiftRight_eq_div_pow]
    have : ((x.toNat : Int) * y.toNat) / ((2 ^ w : Nat) : Int) = ((x.toNat * y.toNat / 2 ^ w : Nat) : Int) := by
      norm_cast
    rw [this, ← Int.natCast_emod, Int.toNat_natCast]
  · simp only [IntSpec.mulHi, IntSpec.ival, ↓reduceIte]
    cases w with
    | zero => omega
    | succ v =>
      have hpr : (x.signExtend (2 * (v + 1)) * y.signExtend (2 * (v + 1))).toInt = x.toInt * y.toInt := by
        rw [BitVec.toInt_mul, BitVec.toInt_signExtend_of_le (by omega),
          BitVec.toInt_signExtend_of_le (by omega)]
        have p1 := @BitVec.toInt_mul_toInt_le (v + 1) x y
        have p2 := @BitVec.le_toInt_mul_toInt (v + 1) x y
        have eM : (v + 1) * 2 - 2 = 2 * v := by omega
        rw [eM] at p1 p2
        have hM : (0 : Int) < 2 ^ (2 * v) := Int.pow_pos (by decide)
        have e1 : ((2 ^ (2 * (v + 1)) : Nat) : Int) / 2 = 2 * 2 ^ (2 * v) := by
          rw [show 2 * (v + 1) = 2 * v + 1 + 1 by omega, Nat.pow_succ, Nat.pow_succ]; push_cast; omega
        have e2 : (((2 ^ (2 * (v + 1)) : Nat) : Int) + 1) / 2 = 2 * 2 ^ (2 * v) := by
          rw [show 2 * (v + 1) = 2 * v + 1 + 1 by omega, Nat.pow_succ, Nat.pow_succ]; push_cast; omega
        rw [Int.bmod_eq_of_le (by rw [e1]; omega) (by rw [e2]; omega)]
      have hex : ∀ p : BitVec (2 * (v + 1)), p.extractLsb' (v + 1) (v + 1) =
          BitVec.ofInt (v + 1) (p.toInt >>> (v + 1)) := by
        intro p
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, BitVec.toInt_eq_toNat_cond,
          Nat.shiftRight_eq_div_pow]
        simp only [Int.shiftRight_eq_div_pow]
        split
        · have : (p.toNat : Int) / ((2 ^ (v + 1) : Nat) : Int) = ((p.toNat / 2 ^ (v + 1) : Nat) : Int) := by
            norm_cast
          rw [this, ← Int.natCast_emod, Int.toNat_natCast]
        · have h2 : (2 : Int) ^ (2 * (v + 1)) = (2 : Int) ^ (v + 1) * (2 : Int) ^ (v + 1) := by
            rw [← Int.pow_add, show (v + 1) + (v + 1) = 2 * (v + 1) by omega]
          have hpos : (2 : Int) ^ (v + 1) ≠ 0 := by
            have := Nat.two_pow_pos (v + 1); exact_mod_cast Nat.ne_of_gt this
          have hsub : ((p.toNat : Int) - ((2 ^ (2 * (v + 1)) : Nat) : Int)) =
              (p.toNat : Int) + (-(2 : Int) ^ (v + 1)) * (2 : Int) ^ (v + 1) := by
            rw [show ((2 ^ (2 * (v + 1)) : Nat) : Int) = (2 : Int) ^ (v + 1) * (2 : Int) ^ (v + 1) by
              simpa using h2]
            rw [Int.neg_mul, Int.sub_eq_add_neg]
          have hneg : (-(2 : Int) ^ (v + 1)) % (2 : Int) ^ (v + 1) = 0 := by
            rw [show -(2 : Int) ^ (v + 1) = (-1) * (2 : Int) ^ (v + 1) by omega, Int.mul_emod_left]
          rw [hsub, show ((2 ^ (v + 1) : Nat) : Int) = (2 : Int) ^ (v + 1) by simp,
            Int.add_mul_ediv_right _ _ hpos, Int.add_emod, hneg, Int.add_zero, Int.emod_emod]
          have : (p.toNat : Int) / (2 : Int) ^ (v + 1) = ((p.toNat / 2 ^ (v + 1) : Nat) : Int) := by
            norm_cast
          rw [this, ← show ((2 ^ (v + 1) : Nat) : Int) = (2 : Int) ^ (v + 1) by simp,
            ← Int.natCast_emod, Int.toNat_natCast]
      rw [hex, hpr]

theorem call_norm_fc {L : Layout} {ftz : Bool} {ctx : ThreadCtx} {name : String} {rty : Ty}
    {pm : Concrete.Priv} (h0 : 0 < w) (hw : w ≤ 64)
    (h : Prove.isNormFC name = true) (hr : rty = .int w) (x : BitVec w) :
    (Concrete.ops L ftz).call ctx name rty #[.int w (Int.u64 x)] pm
      = .ok (some (.int w (Int.u64 (if x ≠ 0 then BitVec.ofNat w 1 else BitVec.ofNat w 0))), pm) := by
  refine ops_call (mapM_val1 pm _ (val_int ..)) ?_
  unfold Prove.isNormFC at h
  split at h
  · rename_i rest heq
    unfold Concrete.call
    simp only [heq, hr]
    have h0' : Int.u64 (0 : BitVec w) = 0 := (Int.V.u64_eq_zero hw 0).mpr rfl
    have h1 : Int.u64 (BitVec.ofNat w 1) = 1 := by
      apply UInt64.toNat_inj.mp; unfold Int.u64
      have : 1 < 2 ^ w := by
        cases w with
        | zero => omega
        | succ v => have := Nat.two_pow_pos v; rw [Nat.pow_succ]; omega
      simp [Nat.mod_eq_of_lt this]
    have hget : (#[Val.int w (Int.u64 x)])[0]? = some (.int w (Int.u64 x)) := rfl
    rw [hget]
    by_cases hx : x = 0
    · subst hx
      simp only [h0', bne_self_eq_false, Bool.false_eq_true, ite_false, ne_eq, not_true_eq_false]
      rfl
    · have hne : Int.u64 x ≠ 0 := mt (Int.V.u64_eq_zero hw x).mp hx
      have hbne : (Int.u64 x != 0) = true := bne_iff_ne.mpr hne
      simp only [hbne, ite_true, hx, ne_eq, not_false_eq_true, h1]
      rfl
  · cases h

end AIRLean.Prove.IntObl
