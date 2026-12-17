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
    (hf : fam = "max" ∨ fam = "min" ∨ fam = "clamp" ∨ fam = "max3" ∨ fam = "min3" ∨ fam = "abs" ∨ fam = "abs_diff")
    (hr : L.resolve rty = .int w)
    (e : Int.V.airIntr fam (rest.dropLast.contains "s") args = .ok r) :
    Concrete.call L ftz ctx name rty args m = .ok (some r, m) := by
  have hg : Concrete.isGeomOrPackFam fam = false := by
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      unfold Concrete.isGeomOrPackFam
      rw [stripPrec_id _ (by decide) (by decide)]
      decide
  unfold Concrete.call
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end AIRLean.Prove.IntObl
