import AIRLean.Sem.IntSpec

/-!
# The rewrites of prove-mode terms keep their values

`Prove.Dag` rewrites a term when it is built: the bytes of a stored value, read back, are the
value again (`Dag.extract` of an extract, of a zero extension, of a concatenation;
`Dag.concat` of adjacent extracts, of two `ite`s on one condition), and `llvm.fshl` becomes
shifts (`Prove.step`). These are the bit-vector identities behind them, at the widths
`Symb.Node.sem` gives the nodes. That the builder applies each one only under its side
condition is checked by reading the code (`Dag.lean`), not proved.

The obligation `Prove.intBin` makes for `add`/`sub` with `nsw` (`nuw`) is that the operation one
bit wider on the sign (zero) extended operands gives the extended result; `add_value` and
`sub_value`: then the `IntSpec` result is the wrapped value, not poison.
-/

namespace AIRLean.Prove.Rewrite
open AIRLean.Sem

theorem extract_extract {n : Nat} (x : BitVec n) (lo0 w0 lo w : Nat) (h : lo + w ≤ w0) :
    (x.extractLsb' lo0 w0).extractLsb' lo w = x.extractLsb' (lo0 + lo) w := by
  ext i hi
  have : lo + i < w0 := by omega
  simp [BitVec.getElem_extractLsb', this, Nat.add_assoc]

theorem extract_zext {n : Nat} (x : BitVec n) (v lo w : Nat) (hv : n ≤ v) (h : lo + w ≤ n) :
    (x.setWidth v).extractLsb' lo w = x.extractLsb' lo w := by
  ext i hi
  have : lo + i < v := by omega
  simp [BitVec.getElem_extractLsb', this]

theorem extract_concat_lo {m n : Nat} (hi : BitVec m) (lo : BitVec n) (l w : Nat)
    (h : l + w ≤ n) : (hi ++ lo).extractLsb' l w = lo.extractLsb' l w := by
  ext i hi'
  simp [BitVec.getElem_extractLsb', BitVec.getLsbD_append]
  omega

theorem extract_concat_hi {m n : Nat} (hi : BitVec m) (lo : BitVec n) (l w : Nat) (h : n ≤ l) :
    (hi ++ lo).extractLsb' l w = hi.extractLsb' (l - n) w := by
  ext i hi'
  simp [BitVec.getElem_extractLsb', BitVec.getLsbD_append, show ¬ l + i < n by omega]
  congr 1; omega

theorem concat_extract {n : Nat} (x : BitVec n) (l a b : Nat) :
    x.extractLsb' (l + a) b ++ x.extractLsb' l a = (x.extractLsb' l (a + b)).cast (by omega) := by
  ext i hi
  simp [BitVec.getElem_append, BitVec.getElem_extractLsb']
  intro h; congr 1; omega

theorem concat_ite {m n : Nat} (c : Bool) (a1 b1 : BitVec m) (a0 b0 : BitVec n) :
    ((bif c then a1 else b1) ++ (bif c then a0 else b0)) = bif c then a1 ++ a0 else b1 ++ b0 := by
  cases c <;> rfl

/-- `llvm.fshl` as `Prove.step` builds it: shifts by the width give 0. -/
theorem fshl_shifts {w : Nat} (x y z : BitVec w) :
    IntSpec.fshl x y z = (x <<< (z.toNat % w)) ||| (y >>> (w - z.toNat % w)) := by
  unfold IntSpec.fshl
  have hy : y >>> w = 0#w := by
    ext i hi
    simp
  by_cases h : z.toNat % w = 0 <;> simp [h, hy]

theorem fshr_shifts {w : Nat} (x y z : BitVec w) :
    IntSpec.fshr x y z = (x <<< (w - z.toNat % w)) ||| (y >>> (z.toNat % w)) := by
  unfold IntSpec.fshr
  by_cases h : z.toNat % w = 0 <;> simp [h]

/-- `bmod` by `2 ^ (w + 1)` of a sum of two `w`-bit signed values is the sum. -/
theorem bmod_sum {w : Nat} (x y : BitVec w) :
    (x.toInt + y.toInt).bmod (2 ^ (w + 1)) = x.toInt + y.toInt := by
  have l1 := @BitVec.le_two_mul_toInt w x
  have l2 := @BitVec.two_mul_toInt_lt w x
  have l3 := @BitVec.le_two_mul_toInt w y
  have l4 := @BitVec.two_mul_toInt_lt w y
  apply Int.bmod_eq_of_le
  · have : ((2 ^ (w + 1) : Nat) : Int) / 2 = 2 ^ w := by
      rw [Nat.pow_succ]; push_cast; omega
    rw [this]; omega
  · have : (((2 ^ (w + 1) : Nat) : Int) + 1) / 2 = 2 ^ w := by
      rw [Nat.pow_succ]; push_cast; omega
    rw [this]; omega

theorem add_nsw_of {w : Nat} (x y : BitVec w)
    (h : x.signExtend (w + 1) + y.signExtend (w + 1) = (x + y).signExtend (w + 1)) :
    x.saddOverflow y = false := by
  have h2 := congrArg BitVec.toInt h
  simp only [BitVec.toInt_add, BitVec.toInt_signExtend, Nat.min_eq_right (Nat.le_succ w),
    BitVec.toInt_bmod_cancel, bmod_sum, Int.bmod_bmod] at h2
  cases w with
  | zero => simp [BitVec.saddOverflow, BitVec.toInt_zero_length]
  | succ v =>
    have r1 := @Int.le_bmod (x.toInt + y.toInt) (2 ^ (v + 1)) (Nat.two_pow_pos _)
    have r2 := @Int.bmod_lt (x.toInt + y.toInt) (2 ^ (v + 1)) (Nat.two_pow_pos _)
    have e1 : ((2 ^ (v + 1) : Nat) : Int) / 2 = 2 ^ v := by rw [Nat.pow_succ]; push_cast; omega
    have e2 : (((2 ^ (v + 1) : Nat) : Int) + 1) / 2 = 2 ^ v := by rw [Nat.pow_succ]; push_cast; omega
    rw [e1] at r1; rw [e2] at r2
    simp only [BitVec.saddOverflow, Nat.add_sub_cancel, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega

theorem bmod_diff {w : Nat} (x y : BitVec w) :
    (x.toInt - y.toInt).bmod (2 ^ (w + 1)) = x.toInt - y.toInt := by
  have l1 := @BitVec.le_two_mul_toInt w x
  have l2 := @BitVec.two_mul_toInt_lt w x
  have l3 := @BitVec.le_two_mul_toInt w y
  have l4 := @BitVec.two_mul_toInt_lt w y
  apply Int.bmod_eq_of_le
  · have : ((2 ^ (w + 1) : Nat) : Int) / 2 = 2 ^ w := by
      rw [Nat.pow_succ]; push_cast; omega
    rw [this]; omega
  · have : (((2 ^ (w + 1) : Nat) : Int) + 1) / 2 = 2 ^ w := by
      rw [Nat.pow_succ]; push_cast; omega
    rw [this]; omega

theorem sub_nsw_of {w : Nat} (x y : BitVec w)
    (h : x.signExtend (w + 1) - y.signExtend (w + 1) = (x - y).signExtend (w + 1)) :
    x.ssubOverflow y = false := by
  have h2 := congrArg BitVec.toInt h
  simp only [BitVec.toInt_sub, BitVec.toInt_signExtend, Nat.min_eq_right (Nat.le_succ w),
    BitVec.toInt_bmod_cancel, bmod_diff, Int.bmod_bmod] at h2
  cases w with
  | zero => simp [BitVec.ssubOverflow, BitVec.toInt_zero_length]
  | succ v =>
    have r1 := @Int.le_bmod (x.toInt - y.toInt) (2 ^ (v + 1)) (Nat.two_pow_pos _)
    have r2 := @Int.bmod_lt (x.toInt - y.toInt) (2 ^ (v + 1)) (Nat.two_pow_pos _)
    have e1 : ((2 ^ (v + 1) : Nat) : Int) / 2 = 2 ^ v := by rw [Nat.pow_succ]; push_cast; omega
    have e2 : (((2 ^ (v + 1) : Nat) : Int) + 1) / 2 = 2 ^ v := by rw [Nat.pow_succ]; push_cast; omega
    rw [e1] at r1; rw [e2] at r2
    simp only [BitVec.ssubOverflow, Nat.add_sub_cancel, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega

theorem add_nuw_of {w : Nat} (x y : BitVec w)
    (h : x.setWidth (w + 1) + y.setWidth (w + 1) = (x + y).setWidth (w + 1)) :
    x.uaddOverflow y = false := by
  have h2 := congrArg BitVec.toNat h
  have hx := x.isLt
  have hy := y.isLt
  have hm := Nat.mod_lt (x.toNat + y.toNat) (Nat.two_pow_pos w)
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, Nat.pow_succ] at h2
  rw [Nat.mod_eq_of_lt (a := x.toNat) (by omega), Nat.mod_eq_of_lt (a := y.toNat) (by omega),
    Nat.mod_eq_of_lt (a := x.toNat + y.toNat) (by omega),
    Nat.mod_eq_of_lt (a := (x.toNat + y.toNat) % 2 ^ w) (by omega)] at h2
  simp only [BitVec.uaddOverflow, decide_eq_false_iff_not]
  omega

theorem sub_nuw_of {w : Nat} (x y : BitVec w)
    (h : x.setWidth (w + 1) - y.setWidth (w + 1) = (x - y).setWidth (w + 1)) :
    x.usubOverflow y = false := by
  have h2 := congrArg BitVec.toNat h
  have hx := x.isLt
  have hy := y.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_setWidth, Nat.pow_succ] at h2
  rw [Nat.mod_eq_of_lt (a := x.toNat) (by omega), Nat.mod_eq_of_lt (a := y.toNat) (by omega)] at h2
  simp only [BitVec.usubOverflow, decide_eq_false_iff_not]
  intro hc
  rw [Nat.mod_eq_of_lt (a := 2 ^ w * 2 - y.toNat + x.toNat) (by omega),
    Nat.mod_eq_of_lt (a := 2 ^ w - y.toNat + x.toNat) (by omega),
    Nat.mod_eq_of_lt (a := 2 ^ w - y.toNat + x.toNat) (by omega)] at h2
  omega

theorem add_value (f : IntSpec.IntFlags) {w : Nat} (x y : BitVec w)
    (hs : f.nsw → x.signExtend (w + 1) + y.signExtend (w + 1) = (x + y).signExtend (w + 1))
    (hu : f.nuw → x.setWidth (w + 1) + y.setWidth (w + 1) = (x + y).setWidth (w + 1)) :
    IntSpec.add f x y = .value (x + y) := by
  unfold IntSpec.add
  have a : (f.nsw && x.saddOverflow y) = false := by
    cases hn : f.nsw
    · rfl
    · simp [add_nsw_of x y (hs hn)]
  have b : (f.nuw && x.uaddOverflow y) = false := by
    cases hn : f.nuw
    · rfl
    · simp [add_nuw_of x y (hu hn)]
  simp [a, b]

theorem sub_value (f : IntSpec.IntFlags) {w : Nat} (x y : BitVec w)
    (hs : f.nsw → x.signExtend (w + 1) - y.signExtend (w + 1) = (x - y).signExtend (w + 1))
    (hu : f.nuw → x.setWidth (w + 1) - y.setWidth (w + 1) = (x - y).setWidth (w + 1)) :
    IntSpec.sub f x y = .value (x - y) := by
  unfold IntSpec.sub
  have a : (f.nsw && x.ssubOverflow y) = false := by
    cases hn : f.nsw
    · rfl
    · simp [sub_nsw_of x y (hs hn)]
  have b : (f.nuw && x.usubOverflow y) = false := by
    cases hn : f.nuw
    · rfl
    · simp [sub_nuw_of x y (hu hn)]
  simp [a, b]

end AIRLean.Prove.Rewrite
