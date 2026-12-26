import AIRLean.Overflow.DemandedGuardDefs

/-!
# LLVM DemandedBits overflow false-positive guards

When LLVM's DemandedBits pass sees that only the low `d = w - k` bits of an expression `x + c`
are demanded (because the result is shifted left by `k` at width `w`, or multiplied by `2^k`), it
clears the high `k` bits of a negative constant `c`, rewriting `-c` as `(-c) mod 2^d` (bits
`d..w-1` clear and bit `d - 1` set). The IR's shift then wraps on values where the source's
`(x - c) << k` does not wrap, even though both produce the exact same `w`-bit result modulo `2^w`.

Similarly, when a wide integer is truncated to `w` bits (`trunc` to `iW`), LLVM may widen a
signed `w`-bit term with `zext` instead of `sext`: each negative `w`-bit term adds a spurious
`+2^w` that `trunc` drops, making the truncation look lossy when a congruent representative
`x - j * 2^w` fits in signed `w` bits.

All functions in this module are total (bounded `Nat` fuel, zero `partial def`, zero `sorry`).
Matching guards downgrade an otherwise-untainted recorded-launch wrap from `DEFINITE` to
`undecided`/SUSPECT with an explicit reason string, while genuine wraps without a fitting
congruent representative remain `DEFINITE`.

Headline soundness theorems:
* `shrunkConst_rep_mod`: a shrunk constant has a negative `d`-bit representative congruent after
  left-shifting by `w - d` modulo `2^w`.
* `shrunkFits_sound_mod` / `shrunkFitsU_sound_mod`: whenever `shrunkFits` (`shrunkFitsU`) holds,
  there exists a congruent shifted representative that fits in signed (unsigned) `w` bits and
  agrees identically modulo `2^w` (`canonS` / `canonU`).
* `zextFits_sound_mod`: whenever `zextFits` holds, there exists a congruent representative
  `x - j * 2^w` that fits in signed `w` bits and agrees identically modulo `2^w` after `trunc`.
-/

namespace AIRLean.Overflow
open AIRLean.IR

/-! ### Soundness & specification theorems -/

theorem pw_add (a b : Nat) : pw (a + b) = pw a * pw b := Int.pow_add 2 a b

theorem sub_mul_pw_emod (x : Int) (j : Nat) (w : Nat) :
    (x - (j : Int) * pw w) % pw w = x % pw w := by
  rw [Int.sub_eq_add_neg, ← Int.neg_mul, Int.add_mul_emod_self_right]

theorem shifted_rep_emod {w k : Nat} (hk : k ≤ w) (x : Int) (j : Nat) :
    ((x - (j : Int) * pw (w - k)) * pw k) % pw w = (x * pw k) % pw w := by
  rw [Int.sub_mul, Int.mul_assoc, ← pw_add, Nat.sub_add_cancel hk, sub_mul_pw_emod]

/-- A constant accepted by `shrunkConst d w v` represents a negative `d`-bit signed value
`v' = canonU w v - 2^d` in `[-2^(d-1), -1]` whose left shift by `w - d` agrees identically with
`v * 2^(w - d)` modulo `2^w`. -/
theorem shrunkConst_rep_mod {d w : Nat} {v : Int} (h : shrunkConst d w v = true) :
    0 < d ∧ d < w ∧
    -pw (d - 1) ≤ canonU w v - pw d ∧ canonU w v - pw d < 0 ∧
    ((canonU w v - pw d) * pw (w - d)) % pw w = (v * pw (w - d)) % pw w := by
  simp only [shrunkConst, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hd, hdw⟩, ⟨hlo, hhi⟩⟩ := h
  refine ⟨hd, hdw, ?_, by omega, ?_⟩
  · have : pw d = 2 * pw (d - 1) := by rw [← pw_succ (d - 1), Nat.sub_add_cancel hd]
    omega
  · rw [Int.sub_mul, ← pw_add, Nat.add_sub_cancel' (Nat.le_of_lt hdw),
        show canonU w v * pw (w - d) - pw w = canonU w v * pw (w - d) - (1 : Nat) * pw w by simp,
        sub_mul_pw_emod, canonU, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

private theorem canonS_of_mod_bounds {w : Nat} {a r : Int}
    (hw : 0 < w) (hlo : -pw (w - 1) ≤ r) (hhi : r < pw (w - 1)) (hmod : r % pw w = a % pw w) :
    canonS w a = r := by
  have : canonS w a = canonS w r := by simp only [canonS, hmod]
  rw [this]; exact canonS_eq hw hlo hhi

/-- **Soundness of `shrunkFits` modulo `2^w` (signed).**
Whenever `shrunkFits w k n x = true`, there exists `j` (`1 ≤ j ≤ n`) such that the congruent
shifted representative `r = (x - j * 2^(w - k)) * 2^k` fits in signed `w` bits without wrapping,
agrees with `x * 2^k` modulo `2^w`, and equals `canonS w (x * 2^k)`. -/
theorem shrunkFits_sound_mod {w k n : Nat} {x : Int} (h : shrunkFits w k n x = true) :
    0 < w ∧ k ≤ w ∧
    ∃ j : Nat, 1 ≤ j ∧ j ≤ n ∧
      (let r := (x - (j : Int) * pw (w - k)) * pw k;
       -pw (w - 1) ≤ r ∧ r < pw (w - 1) ∧
       r % pw w = (x * pw k) % pw w ∧
       canonS w (x * pw k) = r) := by
  simp only [shrunkFits, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range] at h
  obtain ⟨⟨hw, hkw⟩, j0, hj0, hlo, hhi⟩ := h
  have hmod := shifted_rep_emod hkw x (j0 + 1)
  exact ⟨hw, hkw, j0 + 1, by omega, by omega, hlo, hhi, hmod, canonS_of_mod_bounds hw hlo hhi hmod⟩

/-- **Soundness of `shrunkFitsU` modulo `2^w` (unsigned).**
Whenever `shrunkFitsU w k n x = true`, there exists `j` (`1 ≤ j ≤ n`) such that the congruent
shifted representative `r = (x - j * 2^(w - k)) * 2^k` fits in unsigned `w` bits `[0, 2^w - 1]`,
agrees with `x * 2^k` modulo `2^w`, and equals `canonU w (x * 2^k)`. -/
theorem shrunkFitsU_sound_mod {w k n : Nat} {x : Int} (h : shrunkFitsU w k n x = true) :
    0 < w ∧ k ≤ w ∧
    ∃ j : Nat, 1 ≤ j ∧ j ≤ n ∧
      (let r := (x - (j : Int) * pw (w - k)) * pw k;
       0 ≤ r ∧ r < pw w ∧
       r % pw w = (x * pw k) % pw w ∧
       canonU w (x * pw k) = r) := by
  simp only [shrunkFitsU, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range] at h
  obtain ⟨⟨hw, hkw⟩, j0, hj0, hlo, hhi⟩ := h
  have hmod := shifted_rep_emod hkw x (j0 + 1)
  exact ⟨hw, hkw, j0 + 1, by omega, by omega, hlo, hhi, hmod,
    by rw [canonU, ← hmod]; exact Int.emod_eq_of_lt hlo hhi⟩

/-- An expression with zero shrunk constants never triggers `shrunkFits`. -/
theorem shrunkFits_zero (w k : Nat) (x : Int) : shrunkFits w k 0 x = false := by simp [shrunkFits]

/-- An expression with zero shrunk constants never triggers `shrunkFitsU`. -/
theorem shrunkFitsU_zero (w k : Nat) (x : Int) : shrunkFitsU w k 0 x = false := by simp [shrunkFitsU]

/-- **Soundness of `zextFits` modulo `2^w`.**
Whenever `zextFits w n x = true`, there exists `j` (`1 ≤ j ≤ n`) such that the congruent
representative `r = x - j * 2^w` fits in signed `w` bits without lossy truncation, agrees with
`x` modulo `2^w`, and equals `canonS w x`. -/
theorem zextFits_sound_mod {w n : Nat} {x : Int} (h : zextFits w n x = true) :
    0 < w ∧
    ∃ j : Nat, 1 ≤ j ∧ j ≤ n ∧
      (let r := x - (j : Int) * pw w;
       -pw (w - 1) ≤ r ∧ r < pw (w - 1) ∧
       r % pw w = x % pw w ∧
       canonS w x = r) := by
  simp only [zextFits, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range] at h
  obtain ⟨hw, j0, hj0, hlo, hhi⟩ := h
  have hmod := sub_mul_pw_emod x (j0 + 1) w
  exact ⟨hw, j0 + 1, by omega, by omega, hlo, hhi, hmod, canonS_of_mod_bounds hw hlo hhi hmod⟩

/-- A value with zero `zext`-from-`w` terms never triggers `zextFits`. -/
theorem zextFits_zero (w : Nat) (x : Int) : zextFits w 0 x = false := by simp [zextFits]

/-- Specification of `shiftOf`: any shift it extracts has `0 < k < w` and corresponds either to
`shl` by `k` (left operand shifted) or `mul` by `2^k`. -/
theorem shiftOf_sound {op : BinOp} {bk ak : Option Int} {w k : Nat} {left : Bool}
    (h : shiftOf op bk ak w = some (k, left)) :
    0 < k ∧ k < w ∧
    ((op = .shl ∧ bk = some (k : Int) ∧ left = true) ∨
     (op = .mul ∧ ((left = true ∧ bk = some (pw k)) ∨ (left = false ∧ ak = some (pw k))))) := by
  have hmul : ∀ {v : Int} {b : Bool},
      ((List.range w).find? (fun k => decide (0 < k) && decide (pw k = v))).map (·, b) = some (k, left) →
      0 < k ∧ k < w ∧ left = b ∧ v = pw k := by
    intro v b hm
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hm
    obtain ⟨k', hfind, rfl, rfl⟩ := hm
    have hp := List.find?_some hfind; have hmem := List.mem_of_find?_eq_some hfind
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_range] at hp hmem
    exact ⟨hp.1, hmem, rfl, hp.2.symm⟩
  unfold shiftOf at h
  cases op <;> cases bk <;> cases ak <;> simp only at h <;> try cases h
  case shl.some.none v | shl.some.some v _ =>
    split at h
    · next hc =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨by omega, by omega, Or.inl ⟨rfl, by congr 1; omega, rfl⟩⟩
    · cases h
  case mul.some.none v | mul.some.some v _ =>
    obtain ⟨h1, h2, h3, h4⟩ := hmul h; exact ⟨h1, h2, Or.inr ⟨rfl, Or.inl ⟨h3, by rw [h4]⟩⟩⟩
  case mul.none.some v =>
    obtain ⟨h1, h2, h3, h4⟩ := hmul h; exact ⟨h1, h2, Or.inr ⟨rfl, Or.inr ⟨h3, by rw [h4]⟩⟩⟩

/-! ### Regression theorems for 2-phi cycles (`P0-4`) -/

private def mkTestInstr (res : String) (ty : Ty) (op : Op) : Instr :=
  { res := some res, ty, op, line := 0 }

private theorem vis2_not_p2 :
    ((({} : Std.HashSet String).insert "p1").insert "step").contains "p2" = false := by
  simp [Std.HashSet.contains_insert, Std.HashSet.contains_empty]

private theorem vis1_not_step :
    (({} : Std.HashSet String).insert "p1").contains "step" = false := by
  simp [Std.HashSet.contains_insert, Std.HashSet.contains_empty]

private theorem vis3_has_p1 :
    (((({} : Std.HashSet String).insert "p1").insert "step").insert "p2").contains "p1" = true := by
  simp [Std.HashSet.contains_insert]

/-- Regression (P0-4): a 2-phi cycle adding a shrunk constant on each iteration
(`%p1 = phi [0, %entry], [%step, %latch]`, `%p2 = phi [%p1, %header]`,
`%step = add %p2, 2^29`) must cause `shrunkIn` to return `none` rather than `some 1`. -/
theorem shrunkIn_two_phi_cycle_none (m : Module) (defs : Std.HashMap String Instr)
    (hp1 : defs.get? "p1" = some (mkTestInstr "p1" (.int 32)
      (.phi [(.int (.int 32) 0, "entry"), (.local "step" (.int 32), "latch")])))
    (hp2 : defs.get? "p2" = some (mkTestInstr "p2" (.int 32)
      (.phi [(.local "p1" (.int 32), "header")])))
    (hstep : defs.get? "step" = some (mkTestInstr "step" (.int 32)
      (.bin .add (.local "p2" (.int 32)) (.int (.int 32) 536870912)))) :
    shrunkIn m defs 30 (.local "p1" (.int 32)) 32 = none := by
  have hc0 : shrunkConst 30 32 0 = false := by decide
  have hc1 : shrunkConst 30 32 536870912 = true := by decide
  have h0 : ∀ vis f, shrunkInB m defs 30 vis f (.int (.int 32) 0) = (0, false, false, ⟨f, Nat.le_refl f⟩) := by
    intro vis f; simp [shrunkInB, bitsOfTy, hc0]
  have h1 : ∀ vis f, shrunkInB m defs 30 vis f (.int (.int 32) 536870912) = (1, false, false, ⟨f, Nat.le_refl f⟩) := by
    intro vis f; simp [shrunkInB, bitsOfTy, hc1]
  have h_p2 : shrunkInB m defs 30 ((({} : Std.HashSet String).insert "p1").insert "step") 30
      (.local "p2" (.int 32)) = (0, false, true, ⟨28, by omega⟩) := by
    rw [shrunkInB]; simp only [vis2_not_p2, Bool.false_eq_true, ↓reduceIte, hp2, mkTestInstr, shrunkInPhi]
    have hb : shrunkInB m defs 30 (((({} : Std.HashSet String).insert "p1").insert "step").insert "p2") 29
        (.local "p1" (.int 32)) = (0, false, true, ⟨28, by omega⟩) := by simp [shrunkInB, vis3_has_p1]
    simp [hb]
  have h_step : shrunkInB m defs 30 (({} : Std.HashSet String).insert "p1") 31
      (.local "step" (.int 32)) = (1, false, true, ⟨28, by omega⟩) := by
    rw [shrunkInB]; simp only [vis1_not_step, Bool.false_eq_true, ↓reduceIte, hstep, mkTestInstr]
    simp [h_p2, h1]
  unfold shrunkIn; rw [shrunkInB]
  simp only [Std.HashSet.contains_empty, Bool.false_eq_true, ↓reduceIte, hp1, mkTestInstr, shrunkInPhi]
  rw [h0]; simp [h_step]

/-- Regression (P0-4): a 2-phi cycle adding a `zext`-from-`i16` term on each iteration
(`%p1 = phi [0, %entry], [%step, %latch]`, `%p2 = phi [%p1, %header]`,
`%z = zext i16 %x to i32`, `%step = add %p2, %z`) must cause `zextIn` to return `none`
rather than `some 1`. -/
theorem zextIn_two_phi_cycle_none (m : Module) (defs : Std.HashMap String Instr)
    (hp1 : defs.get? "p1" = some (mkTestInstr "p1" (.int 32)
      (.phi [(.int (.int 32) 0, "entry"), (.local "step" (.int 32), "latch")])))
    (hp2 : defs.get? "p2" = some (mkTestInstr "p2" (.int 32)
      (.phi [(.local "p1" (.int 32), "header")])))
    (hz : defs.get? "z" = some (mkTestInstr "z" (.int 32)
      (.cast .zext (.local "x" (.int 16)) (.int 32))))
    (hstep : defs.get? "step" = some (mkTestInstr "step" (.int 32)
      (.bin .add (.local "p2" (.int 32)) (.local "z" (.int 32))))) :
    zextIn m defs 16 (.local "p1" (.int 32)) 32 = none := by
  have h0 : ∀ vis f, zextInB m defs 16 vis f (.int (.int 32) 0) = (0, false, false, ⟨f, Nat.le_refl f⟩) := by
    intro vis f; simp [zextInB]
  have h_p2 : zextInB m defs 16 ((({} : Std.HashSet String).insert "p1").insert "step") 30
      (.local "p2" (.int 32)) = (0, false, true, ⟨28, by omega⟩) := by
    rw [zextInB]; simp only [vis2_not_p2, Bool.false_eq_true, ↓reduceIte, hp2, mkTestInstr, zextInPhi]
    have hb : zextInB m defs 16 (((({} : Std.HashSet String).insert "p1").insert "step").insert "p2") 29
        (.local "p1" (.int 32)) = (0, false, true, ⟨28, by omega⟩) := by simp [zextInB, vis3_has_p1]
    simp [hb]
  have h_z : zextInB m defs 16 ((({} : Std.HashSet String).insert "p1").insert "step") 28
      (.local "z" (.int 32)) = (1, false, false, ⟨27, by omega⟩) := by
    have hz_not : ((({} : Std.HashSet String).insert "p1").insert "step").contains "z" = false := by
      simp [Std.HashSet.contains_insert, Std.HashSet.contains_empty]
    rw [zextInB]; simp only [hz_not, Bool.false_eq_true, ↓reduceIte, hz, mkTestInstr, bitsOfTy, demandedValTy]; rfl
  have h_step : zextInB m defs 16 (({} : Std.HashSet String).insert "p1") 31
      (.local "step" (.int 32)) = (1, false, true, ⟨27, by omega⟩) := by
    rw [zextInB]; simp only [vis1_not_step, Bool.false_eq_true, ↓reduceIte, hstep, mkTestInstr]
    rw [h_p2]; simp [h_z]
  unfold zextIn; rw [zextInB]
  simp only [Std.HashSet.contains_empty, Bool.false_eq_true, ↓reduceIte, hp1, mkTestInstr, zextInPhi]
  rw [h0]; simp [h_step]

end AIRLean.Overflow
