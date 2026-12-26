import AIRLean.Symb.Term
import AIRLean.Symb.SVal
import AIRLean.Symb.Exec
import AIRLean.Symb.SolveProofs
import AIRLean.Symb.Narrow
import AIRLean.Sem.IntSpec
import AIRLean.Sem.Eval

/-!
# Soundness of Stage C's term table, `Tab.query`, private memory, and vector operations

Closes the Stage C translation soundness gap for `Tab.query` (`Symb/Term.lean`), concrete `SVal`
operations (`Symb/SVal.lean`), `undef-use` (`unreachable`) checks (`Symb/Exec.lean`), private
alloca cell/fill invalidation (`AMem.cut`, `Symb/Engine.lean`), and aggregate/vector operations
(`insPath`, `extractvalue`, `extractelement`, `insertelement`) against `Symb.Formula`,
`Symb.Solve`, `Sem.IntSpec`, and `Sem.Eval`:

1. **Bit-vector semantics (`apply_eq_nodeSem`)**: `Search.apply` (`Term.lean`) matches
   `(Node.sem ...).toNat` (`Formula.lean`) for every non-input, non-constant bit-vector operator.
2. **Term table and `Tab.value` (`tab_mk_sound`, `tab_value_eq_evalTm`)**: `Search.mk` preserves
   well-formedness (`Tab.WF`) and existing node values, and `Tab.value` computes `(Tab.evalTm ...).toNat`.
3. **`Tab.query` translation (`tabQuery_wf`, `tabQuery_ins_spec`, `tabQuery_eval_iff`,
   `tabQuery_unsat_of_check_opt`, `tabQuery_unsat_of_opt_imm`, `tabQuery_implies_of_check_opt`,
   `tabQuery_invalid_model_sound`)**: for any well-formed `Tab` and valid topological cone
   (`ConeOK`), `(t.query cs).1` is well-formed (`Prog.wf = true`), records the exact input bijection
   in `(t.query cs).2`, holds under the lifted environment iff the conjunction of `cs` is false, and
   lifts `Symb.Prog.holds_of_check_opt` / `Prog.holds_of_opt_imm` directly to unsatisfiability /
   entailment of `Tab` terms.
4. **Stage C `undef-use`, `SVal`, private memory, and vectors (`tabQuery_undef_use_sound`,
   `sval_conc_eq_bitvec`, `sval_icmpC_eq_intSpec`, `amem_cut_cells_spec`, `amem_cut_fills_spec`,
   `insPath_sound`, `extractVal_sound`, `vec_extract_insert_sound`)**: links `undef-use` queries to
   `Eval.step` faulting `.unreachable`, proves `Search.conc`/`icmpC` against `BitVec`/`IntSpec`,
   proves byte-exact cell/fill invalidation of `AMem.cut`, and proves aggregate/vector value
   correspondence against `Sem.Eval`.
-/

namespace AIRLean.Symb.TabSound
open AIRLean.Symb AIRLean.Symb.Search AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval
open Std.Tactic.BVDecide Std.Sat

/-! ## Section 1: `Search.apply` ↔ `Symb.Node.sem` -/

theorem sx_eq_toInt {w : Nat} (x : BitVec w) : sx x.toNat w = x.toInt := by
  unfold sx BitVec.toInt
  by_cases hw : w = 0
  · subst hw
    have hx : x.toNat = 0 := by have := x.isLt; omega
    simp [hx]
  · have hpos : w > 0 := by omega
    have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega
    have hshift : x.toNat >>> (w - 1) = x.toNat / 2 ^ (w - 1) := Nat.shiftRight_eq_div_pow _ _
    have hdiv_lt : x.toNat / 2 ^ (w - 1) < 2 := by
      have := x.isLt
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (w - 1))).2 (by omega)
    rw [hshift, Nat.mod_eq_of_lt hdiv_lt]
    by_cases hlt : 2 * x.toNat < 2 ^ w
    · have hd0 : x.toNat / 2 ^ (w - 1) = 0 := Nat.div_eq_of_lt (by omega)
      simp [hpos, hd0, hlt]
    · have hd1 : x.toNat / 2 ^ (w - 1) = 1 := by
        have hge : 2 ^ (w - 1) ≤ x.toNat := by omega
        have hge1 : 1 ≤ x.toNat / 2 ^ (w - 1) := (Nat.le_div_iff_mul_le (Nat.two_pow_pos (w - 1))).2 (by omega)
        omega
      simp [hpos, hd1, hlt]

theorem toW_eq_ofInt {w : Nat} (z : Int) : toW z w = (BitVec.ofInt w z).toNat := by
  unfold toW
  rw [BitVec.toNat_ofInt]
  rfl

private theorem msb_bit_eq {w : Nat} (hw : 0 < w) (x : BitVec w) :
    (x.toNat >>> (w - 1) % 2 == 1) = x.msb := by
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have hshift : x.toNat >>> (w - 1) = x.toNat / 2 ^ (w - 1) := Nat.shiftRight_eq_div_pow _ _
  have hdiv_lt : x.toNat / 2 ^ (w - 1) < 2 := by
    have := x.isLt
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (w - 1))).2 (by omega)
  rw [hshift, Nat.mod_eq_of_lt hdiv_lt, BitVec.msb_eq_decide]
  by_cases hge : 2 ^ (w - 1) ≤ x.toNat
  · have hd1 : x.toNat / 2 ^ (w - 1) = 1 := by
      have hge1 : 1 ≤ x.toNat / 2 ^ (w - 1) := (Nat.le_div_iff_mul_le (Nat.two_pow_pos (w - 1))).2 (by omega)
      omega
    simp [hd1, hge]
  · have hd0 : x.toNat / 2 ^ (w - 1) = 0 := Nat.div_eq_of_lt (by omega)
    simp [hd0, hge]

private theorem neg_toNat_eq {w : Nat} (x : BitVec w) :
    (2 ^ w - x.toNat) % 2 ^ w = (-x).toNat := by
  rw [BitVec.toNat_neg]

private theorem smtUDiv_toNat {w : Nat} (x y : BitVec w) :
    (if y.toNat != 0 then x.toNat / y.toNat else Search.mask w) = (x.smtUDiv y).toNat := by
  unfold BitVec.smtUDiv Search.mask
  by_cases hy : y = 0#w
  · subst hy; simp [BitVec.toNat_allOnes]
  · have hyn : y.toNat ≠ 0 := fun h => hy (BitVec.eq_of_toNat_eq (by simpa using h))
    simp [hy, hyn, BitVec.toNat_udiv]

private theorem sdivrem_sdiv_eq {w : Nat} (hw : 0 < w) (x y : BitVec w) :
    sdivrem .sdiv x.toNat y.toNat w = (x.smtSDiv y).toNat := by
  unfold sdivrem
  dsimp only
  have hsx := msb_bit_eq hw x
  have hsy := msb_bit_eq hw y
  have hsx' : x.toNat >>> (w - 1) % 2 = if x.msb then 1 else 0 := by
    cases h : x.msb <;> rw [h] at hsx
    · have hne : x.toNat >>> (w - 1) % 2 ≠ 1 := by simpa using hsx
      have hlt := Nat.mod_lt (x.toNat >>> (w - 1)) (by omega : 0 < 2)
      simp; omega
    · simpa using hsx
  have hsy' : y.toNat >>> (w - 1) % 2 = if y.msb then 1 else 0 := by
    cases h : y.msb <;> rw [h] at hsy
    · have hne : y.toNat >>> (w - 1) % 2 ≠ 1 := by simpa using hsy
      have hlt := Nat.mod_lt (y.toNat >>> (w - 1)) (by omega : 0 < 2)
      simp; omega
    · simpa using hsy
  rw [hsx', hsy']
  unfold BitVec.smtSDiv
  simp only [BitVec.neg_eq]
  cases hx : x.msb <;> cases hy : y.msb <;>
    simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, bne_self_eq_false,
      show (1 == 0) = false from rfl, show (0 == 1) = false from rfl,
      show (1 != 0) = true from rfl, show (0 != 1) = true from rfl]
  · exact smtUDiv_toNat x y
  · rw [neg_toNat_eq y, smtUDiv_toNat x (-y), neg_toNat_eq]
  · rw [neg_toNat_eq x, smtUDiv_toNat (-x) y, neg_toNat_eq]
  · rw [neg_toNat_eq x, neg_toNat_eq y, smtUDiv_toNat (-x) (-y)]

private theorem umod_toNat_if {w : Nat} (x y : BitVec w) :
    (if y.toNat != 0 then x.toNat % y.toNat else x.toNat) = (x.umod y).toNat := by
  by_cases hy : y.toNat = 0
  · simp [hy, BitVec.toNat_umod]
  · simp [hy, BitVec.toNat_umod]

private theorem sdivrem_srem_eq {w : Nat} (hw : 0 < w) (x y : BitVec w) :
    sdivrem .srem x.toNat y.toNat w = (x.srem y).toNat := by
  unfold sdivrem
  dsimp only
  have hsx := msb_bit_eq hw x
  have hsy := msb_bit_eq hw y
  have hsx' : x.toNat >>> (w - 1) % 2 = if x.msb then 1 else 0 := by
    cases h : x.msb <;> rw [h] at hsx
    · have hne : x.toNat >>> (w - 1) % 2 ≠ 1 := by simpa using hsx
      have hlt := Nat.mod_lt (x.toNat >>> (w - 1)) (by omega : 0 < 2)
      simp; omega
    · simpa using hsx
  have hsy' : y.toNat >>> (w - 1) % 2 = if y.msb then 1 else 0 := by
    cases h : y.msb <;> rw [h] at hsy
    · have hne : y.toNat >>> (w - 1) % 2 ≠ 1 := by simpa using hsy
      have hlt := Nat.mod_lt (y.toNat >>> (w - 1)) (by omega : 0 < 2)
      simp; omega
    · simpa using hsy
  rw [hsx', hsy']
  rw [BitVec.srem_eq]
  simp only [← BitVec.umod_eq]
  cases hx : x.msb <;> cases hy : y.msb <;>
    simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
      show (1 == 0) = false from rfl, show (0 == 1) = false from rfl]
  · exact umod_toNat_if x y
  · rw [neg_toNat_eq y]; exact umod_toNat_if x (-y)
  · rw [neg_toNat_eq x, umod_toNat_if (-x) y, neg_toNat_eq]
  · rw [neg_toNat_eq x, neg_toNat_eq y, umod_toNat_if (-x) (-y), neg_toNat_eq]

private theorem sdivrem_smod_eq {w : Nat} (hw : 0 < w) (x y : BitVec w) :
    sdivrem .smod x.toNat y.toNat w = (x.smod y).toNat := by
  unfold sdivrem
  dsimp only
  have hsx := msb_bit_eq hw x
  have hsy := msb_bit_eq hw y
  have hsx' : x.toNat >>> (w - 1) % 2 = if x.msb then 1 else 0 := by
    cases h : x.msb <;> rw [h] at hsx
    · have hne : x.toNat >>> (w - 1) % 2 ≠ 1 := by simpa using hsx
      have hlt := Nat.mod_lt (x.toNat >>> (w - 1)) (by omega : 0 < 2)
      simp; omega
    · simpa using hsx
  have hsy' : y.toNat >>> (w - 1) % 2 = if y.msb then 1 else 0 := by
    cases h : y.msb <;> rw [h] at hsy
    · have hne : y.toNat >>> (w - 1) % 2 ≠ 1 := by simpa using hsy
      have hlt := Nat.mod_lt (y.toNat >>> (w - 1)) (by omega : 0 < 2)
      simp; omega
    · simpa using hsy
  rw [hsx', hsy']
  unfold BitVec.smod
  simp only [BitVec.neg_eq, BitVec.add_eq, BitVec.sub_eq, show BitVec.zero w = 0#w from rfl]
  cases hx : x.msb <;> cases hy : y.msb <;>
    simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.or_true, Bool.or_false,
      show (1 == 0) = false from rfl, show (0 == 1) = false from rfl]
  · exact umod_toNat_if x y
  · rw [neg_toNat_eq y, umod_toNat_if x (-y)]
    by_cases hu : x.umod (-y) = 0#w
    · simp only [hu, BitVec.toNat_zero, beq_self_eq_true, ↓reduceIte]
    · have hun : (x.umod (-y)).toNat ≠ 0 := fun h => hu (BitVec.eq_of_toNat_eq (by simpa using h))
      simp only [hu, beq_eq_false_iff_ne.2 hun, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_add]
  · rw [neg_toNat_eq x, umod_toNat_if (-x) y, neg_toNat_eq]
    by_cases hu : (-x).umod y = 0#w
    · simp only [hu, BitVec.neg_zero, BitVec.toNat_zero, beq_self_eq_true, ↓reduceIte, Nat.sub_zero, Nat.mod_self]
    · have hun : ((-x).umod y).toNat ≠ 0 := fun h => hu (BitVec.eq_of_toNat_eq (by simpa using h))
      simp only [hu, beq_eq_false_iff_ne.2 hun, Bool.false_eq_true, ↓reduceIte]
      rw [BitVec.sub_eq_add_neg, BitVec.toNat_add, Nat.add_comm]
  · rw [neg_toNat_eq x, neg_toNat_eq y, umod_toNat_if (-x) (-y), neg_toNat_eq]

private theorem ashr_toNat_eq {w : Nat} (hw : 0 < w) (x y : BitVec w) :
    toW (sx x.toNat w >>> min y.toNat w) w = (x.sshiftRight' y).toNat := by
  rw [sx_eq_toInt, toW_eq_ofInt]
  have h1 : x.sshiftRight' y = x.sshiftRight y.toNat := rfl
  rw [h1]
  have hmin : x.sshiftRight y.toNat = x.sshiftRight (min y.toNat w) := by
    by_cases hlt : y.toNat ≤ w
    · rw [Nat.min_eq_left hlt]
    · rw [Nat.min_eq_right (by omega)]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_sshiftRight, hi, decide_true, Bool.true_and]
      have h1' : ¬ (y.toNat + i < w) := by omega
      have h2' : ¬ (w + i < w) := by omega
      simp [h1', h2']
  rw [hmin]
  have hofInt : BitVec.ofInt w (x.toInt >>> min y.toNat w) = x.sshiftRight (min y.toNat w) := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_sshiftRight, BitVec.toInt_ofInt]
    have hsh : x.toInt >>> min y.toNat w = x.toInt / (2 ^ min y.toNat w : Nat) :=
      Int.shiftRight_eq_div_pow x.toInt (min y.toNat w)
    have hpos_nat : 0 < 2 ^ min y.toNat w := Nat.two_pow_pos _
    have hpos : (0 : Int) < (2 ^ min y.toNat w : Nat) := Int.natCast_pos.2 hpos_nat
    have hge1 : (1 : Int) ≤ (2 ^ min y.toNat w : Nat) := by omega
    have hcast : ((2 ^ (w - 1) : Nat) : Int) = (2 ^ (w - 1) : Int) := by simp
    have hnn_half : (0 : Int) ≤ (2 ^ (w - 1) : Int) := by
      rw [← hcast]; exact Int.natCast_nonneg _
    have hlo : -(2 ^ (w - 1) : Int) ≤ x.toInt >>> min y.toNat w := by
      rw [hsh]
      have hxm : -(2 ^ (w - 1) : Int) ≤ x.toInt := BitVec.le_toInt (x := x)
      have hneg : -(2 ^ (w - 1) : Int) ≤ 0 := by omega
      have hmul : -(2 ^ (w - 1) : Int) * (2 ^ min y.toNat w : Nat) ≤ -(2 ^ (w - 1) : Int) * 1 :=
        Int.mul_le_mul_of_nonpos_left hneg hge1
      exact (Int.le_ediv_iff_mul_le hpos).2 (by omega)
    have hhi : x.toInt >>> min y.toNat w < (2 ^ (w - 1) : Int) := by
      rw [hsh]
      have hxm : x.toInt < (2 ^ (w - 1) : Int) := BitVec.toInt_lt (x := x)
      have hmul : (2 ^ (w - 1) : Int) * 1 ≤ (2 ^ (w - 1) : Int) * (2 ^ min y.toNat w : Nat) :=
        Int.mul_le_mul_of_nonneg_left hge1 hnn_half
      exact (Int.ediv_lt_iff_lt_mul hpos).2 (by omega)
    have hpow_nat : (2 ^ w : Nat) = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
    apply Int.bmod_eq_of_le
    · rw [hpow_nat]; push_cast; omega
    · rw [hpow_nat]; push_cast; omega
  rw [hofInt]

private theorem sext_toNat_eq {aw w : Nat} (hle : aw ≤ w) (x : BitVec aw) :
    toW (sx x.toNat aw) w = (x.signExtend w).toNat := by
  rw [sx_eq_toInt, toW_eq_ofInt]
  have h : BitVec.ofInt w x.toInt = x.signExtend w := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend_of_le hle, BitVec.toInt_ofInt]
    by_cases haw : aw = 0
    · subst haw
      have hx0 : x = 0#0 := Subsingleton.elim x 0#0
      subst hx0
      simp
    · by_cases hw : w = 0
      · omega
      · have hxm1 : -(2 ^ (aw - 1) : Int) ≤ x.toInt := BitVec.le_toInt (x := x)
        have hxm2 : x.toInt < (2 ^ (aw - 1) : Int) := BitVec.toInt_lt (x := x)
        have hpow_le : (2 ^ (aw - 1) : Nat) ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hpow_le_i : (2 ^ (aw - 1) : Int) ≤ (2 ^ (w - 1) : Int) := by
          have : ((2 ^ (aw - 1) : Nat) : Int) ≤ ((2 ^ (w - 1) : Nat) : Int) := Int.ofNat_le.2 hpow_le
          simpa using this
        have hpow_w : (2 ^ w : Nat) = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
        apply Int.bmod_eq_of_le
        · rw [hpow_w]; push_cast; omega
        · rw [hpow_w]; push_cast; omega
  rw [h]

/-- **Soundness of `Search.apply` against `Symb.Node.sem`.** For every well-shaped non-input,
non-constant bit-vector node `n`, `Search.apply` computes the exact unsigned integer value of
`Node.sem`. -/
theorem apply_eq_nodeSem (n : Node) (k : Nat) (env : Nat → Nat) (get : Nat → PBV)
    (hnv : n.op ≠ .var) (hnc : ∀ v, n.op ≠ .const v) (hsh : n.shapeOK = true)
    (hwpos : (n.op = .sdiv ∨ n.op = .srem ∨ n.op = .smod ∨ n.op = .ashr) → 0 < n.w) :
    Search.apply n (n.a.val get (wa n)).toNat (n.b.val get (wb n)).toNat (n.c.val get 1).toNat =
      (n.sem k env get).toNat := by
  rcases n with ⟨op, w, aw, a, b, c⟩
  cases op with
  | var => exact absurd rfl hnv
  | const v => exact absurd rfl (hnc v)
  | add => simp [Search.apply, Node.sem, wa, wb, BitVec.toNat_add]
  | sub =>
    simp only [Search.apply, Node.sem, wa, wb, BitVec.toNat_sub]
    congr 1; have := (b.val get w).isLt; omega
  | mul => simp [Search.apply, Node.sem, wa, wb, BitVec.toNat_mul]
  | udiv => exact smtUDiv_toNat (a.val get w) (b.val get w)
  | urem => exact umod_toNat_if (a.val get w) (b.val get w)
  | sdiv => exact sdivrem_sdiv_eq (hwpos (.inl rfl)) (a.val get w) (b.val get w)
  | srem => exact sdivrem_srem_eq (hwpos (.inr (.inl rfl))) (a.val get w) (b.val get w)
  | smod => exact sdivrem_smod_eq (hwpos (.inr (.inr (.inl rfl)))) (a.val get w) (b.val get w)
  | neg => exact neg_toNat_eq (a.val get w)
  | and => simp [Search.apply, Node.sem, wa, wb, BitVec.toNat_and]
  | or => simp [Search.apply, Node.sem, wa, wb, BitVec.toNat_or]
  | xor => simp [Search.apply, Node.sem, wa, wb, BitVec.toNat_xor]
  | not =>
    simp only [Search.apply, Node.sem, wa, Search.mask, BitVec.toNat_not]
    have h1 : (a.val get w).toNat ^^^ (2 ^ w - 1) = (~~~(a.val get w)).toNat := by
      have : (a.val get w ^^^ BitVec.allOnes w).toNat = (~~~(a.val get w)).toNat := by
        rw [BitVec.xor_allOnes]
      rw [← this, BitVec.toNat_xor, BitVec.toNat_allOnes]
    rw [h1, BitVec.toNat_not]
  | shl =>
    simp only [Search.apply, Node.sem, wa, wb]
    have hshl : (a.val get w <<< b.val get w).toNat = ((a.val get w).toNat <<< (b.val get w).toNat) % 2 ^ w :=
      BitVec.toNat_shiftLeft
    rw [hshl]
    by_cases hlt : (b.val get w).toNat < w
    · simp [hlt]
    · simp only [hlt, ↓reduceIte, Nat.shiftLeft_eq]
      have hdvd : 2 ^ w ∣ 2 ^ (b.val get w).toNat := Nat.pow_dvd_pow 2 (by omega)
      rcases hdvd with ⟨q, hq⟩
      rw [hq, ← Nat.mul_assoc, Nat.mul_comm _ (2 ^ w), Nat.mul_assoc, Nat.mul_mod_right]
  | lshr =>
    simp only [Search.apply, Node.sem, wa, wb]
    have hlshr : (a.val get w >>> b.val get w).toNat = (a.val get w).toNat >>> (b.val get w).toNat :=
      BitVec.toNat_ushiftRight (a.val get w) (b.val get w).toNat
    rw [hlshr]
    by_cases hlt : (b.val get w).toNat < w
    · simp [hlt]
    · simp only [hlt, ↓reduceIte, Nat.shiftRight_eq_div_pow]
      have hge : 2 ^ w ≤ 2 ^ (b.val get w).toNat := Nat.pow_le_pow_right (by omega) (by omega)
      exact (Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (a.val get w).isLt hge)).symm
  | ashr => exact ashr_toNat_eq (hwpos (.inr (.inr (.inr rfl)))) (a.val get w) (b.val get w)
  | zext => simp [Search.apply, Node.sem, wa, BitVec.toNat_setWidth]
  | sext =>
    simp only [Node.shapeOK, decide_eq_true_eq] at hsh
    exact sext_toNat_eq hsh (a.val get aw)
  | extract lo =>
    simp only [Search.apply, Node.sem, wa, BitVec.extractLsb', BitVec.toNat_ofNat]
  | concat =>
    simp only [Node.shapeOK, decide_eq_true_eq] at hsh
    simp only [Search.apply, Node.sem, wa, wb, BitVec.toNat_setWidth, BitVec.toNat_append]
  | ite =>
    simp only [Search.apply, Node.sem, wa, wb]
    have hbit : ((c.val get 1).toNat % 2 == 1) = (c.val get 1).getLsbD 0 := by
      have hlt := (c.val get 1).isLt
      rw [BitVec.getLsbD_eq_getElem (by omega)]
      simp only [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
      have : (c.val get 1).toNat = 0 ∨ (c.val get 1).toNat = 1 := by omega
      rcases this with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hbit]
    cases (c.val get 1).getLsbD 0 <;> rfl
  | eq =>
    simp only [Node.shapeOK, beq_iff_eq] at hsh
    subst hsh
    simp only [Search.apply, Node.sem, wa, wb, BitVec.setWidth_eq]
    by_cases he : a.val get aw = b.val get aw
    · simp [he]
    · have hne : (a.val get aw).toNat ≠ (b.val get aw).toNat := fun h => he (BitVec.eq_of_toNat_eq h)
      simp [beq_eq_false_iff_ne.2 he, hne]
  | ult =>
    simp only [Node.shapeOK, beq_iff_eq] at hsh
    subst hsh
    simp only [Search.apply, Node.sem, wa, wb, BitVec.setWidth_eq, BitVec.ult]
    by_cases hlt : (a.val get aw).toNat < (b.val get aw).toNat <;> simp [hlt]
  | ule =>
    simp only [Node.shapeOK, beq_iff_eq] at hsh
    subst hsh
    simp only [Search.apply, Node.sem, wa, wb, BitVec.setWidth_eq, BitVec.ule]
    by_cases hle : (a.val get aw).toNat ≤ (b.val get aw).toNat <;> simp [hle]
  | slt =>
    simp only [Node.shapeOK, beq_iff_eq] at hsh
    subst hsh
    simp only [Search.apply, Node.sem, wa, wb, BitVec.setWidth_eq, sx_eq_toInt, BitVec.slt]
    by_cases hlt : (a.val get aw).toInt < (b.val get aw).toInt <;> simp [hlt]
  | sle =>
    simp only [Node.shapeOK, beq_iff_eq] at hsh
    subst hsh
    simp only [Search.apply, Node.sem, wa, wb, BitVec.setWidth_eq, sx_eq_toInt, BitVec.sle]
    by_cases hle : (a.val get aw).toInt ≤ (b.val get aw).toInt <;> simp [hle]

/-! ## Section 2: `Tab` well-formedness, `Tab.eval`, `Tab.mk`, and `Tab.value` -/

/-- Well-formedness invariant of Stage C's term table `Tab`:
every node references only earlier nodes, satisfies `Node.shapeOK`, and the hash-consing map
agrees with `t.nodes`. -/
def _root_.AIRLean.Symb.Search.Tab.WF (t : Tab) : Prop :=
  (∀ k (hk : k < t.nodes.size),
    let n := t.nodes[k]
    n.a.before k = true ∧ n.b.before k = true ∧ n.c.before k = true ∧ n.shapeOK = true) ∧
  (∀ n i, t.map.get? n = some i → ∃ hi : i < t.nodes.size, t.nodes[i] = n)

/-- Bit-vector evaluation of all nodes in `t` under input assignment `env`. -/
def _root_.AIRLean.Symb.Search.Tab.eval (t : Tab) (env : Nat → Nat) : Array PBV :=
  AIRLean.Symb.run env t.nodes.toList #[]

/-- Value of an `Arg` at width `w` in `t` under `env`. -/
def _root_.AIRLean.Symb.Search.Tab.evalArg (t : Tab) (env : Nat → Nat) (w : Nat) (a : Arg) : BitVec w :=
  a.val (getA (t.eval env)) w

/-- Value of a `Tm` in `t` under `env`. -/
def _root_.AIRLean.Symb.Search.Tab.evalTm (t : Tab) (env : Nat → Nat) (e : Tm) : BitVec e.w :=
  t.evalArg env e.w e.a

private theorem tab_eval_size (t : Tab) (env : Nat → Nat) :
    (t.eval env).size = t.nodes.size := by
  simp [Tab.eval, run_size]

private theorem arg_val_ext (a : Arg) (w : Nat) (g1 g2 : Nat → PBV)
    (h : ∀ j, a = .node j → g1 j = g2 j) : a.val g1 w = a.val g2 w := by
  cases a with
  | imm v => rfl
  | node j => simp only [Arg.val]; rw [h j rfl]

private theorem node_sem_ext (n : Node) (k : Nat) (env : Nat → Nat) (g1 g2 : Nat → PBV)
    (ha : ∀ j, n.a = .node j → g1 j = g2 j)
    (hb : ∀ j, n.b = .node j → g1 j = g2 j)
    (hc : ∀ j, n.c = .node j → g1 j = g2 j) :
    n.sem k env g1 = n.sem k env g2 := by
  unfold Node.sem
  rw [arg_val_ext n.a n.w g1 g2 ha, arg_val_ext n.b n.w g1 g2 hb,
      arg_val_ext n.a n.aw g1 g2 ha, arg_val_ext n.b n.aw g1 g2 hb,
      arg_val_ext n.b (n.w - n.aw) g1 g2 hb, arg_val_ext n.c 1 g1 g2 hc]

private theorem tab_eval_node {t : Tab} (hwf : t.WF) (env : Nat → Nat) {k : Nat}
    (hk : k < t.nodes.size) :
    getA (t.eval env) k = ⟨t.nodes[k].sem k env (getA (t.eval env))⟩ := by
  obtain ⟨pre, hsz, hagree, hval⟩ := run_step env t.nodes.toList #[] k (by simpa using hk)
  simp only [Array.size_empty, Nat.zero_add, Array.getElem_toList] at hsz hval
  unfold Tab.eval
  rw [hval]
  congr 1
  obtain ⟨ha, hb, hc, _⟩ := hwf.1 k hk
  refine node_sem_ext _ k env (getA pre) (getA (AIRLean.Symb.run env t.nodes.toList #[])) ?_ ?_ ?_
  · intro j hj; rw [hj] at ha; simp only [Arg.before, decide_eq_true_eq] at ha; exact hagree j (by omega)
  · intro j hj; rw [hj] at hb; simp only [Arg.before, decide_eq_true_eq] at hb; exact hagree j (by omega)
  · intro j hj; rw [hj] at hc; simp only [Arg.before, decide_eq_true_eq] at hc; exact hagree j (by omega)

private theorem run_append_singleton (env : Nat → Nat) (ns : List Node) (n : Node) (acc : Array PBV) :
    AIRLean.Symb.run env (ns ++ [n]) acc =
      let r := AIRLean.Symb.run env ns acc
      r.push ⟨n.sem r.size env (getA r)⟩ := by
  induction ns generalizing acc with
  | nil => rfl
  | cons x xs ih => exact ih (acc.push ⟨x.sem acc.size env (getA acc)⟩)

private theorem getA_push_lt (xs : Array PBV) (x : PBV) {k : Nat} (hk : k < xs.size) :
    getA (xs.push x) k = getA xs k := by
  simp [getA, Array.getD, Array.size_push, show k < xs.size + 1 by omega, hk, Array.getElem_push_lt hk]

private theorem getA_push_last (xs : Array PBV) (x : PBV) {k : Nat} (hk : xs.size = k) :
    getA (xs.push x) k = x := by
  subst hk
  simp [getA, Array.getD, Array.size_push, Array.getElem_push_eq]

/-- **Soundness of `Search.mk` (hash-consed node construction).** Inserting a well-shaped node `n`
whose operands refer only to existing nodes preserves `Tab.WF`, leaves every existing node's
meaning unchanged, and yields a term of width `n.w` whose `Tab.evalArg` equals `Node.sem`. -/
theorem tab_mk_sound {t : Tab} (hwf : t.WF) (n : Node)
    (ha : n.a.before t.nodes.size = true) (hb : n.b.before t.nodes.size = true)
    (hc : n.c.before t.nodes.size = true) (hsh : n.shapeOK = true) :
    let (r, t') := (Search.mk n).run t
    r.w = n.w ∧ t'.WF ∧
    (∀ env k, k < t.nodes.size → getA (t'.eval env) k = getA (t.eval env) k) ∧
    (∀ env, t'.evalArg env n.w r.a = n.sem (r.node?.getD 0) env (getA (t.eval env))) := by
  have hmk : (Search.mk n).run t =
      match t.map.get? n with
      | some i => (⟨n.w, .node i⟩, t)
      | none =>
        let i := t.nodes.size
        let fv := if n.op == .var then #[i]
          else union (union (argFv t n.a) (argFv t n.b)) (argFv t n.c)
        (⟨n.w, .node i⟩, { t with nodes := t.nodes.push n, map := t.map.insert n i, fv := t.fv.push fv }) := rfl
  rw [hmk]
  cases hget : t.map.get? n with
  | some i =>
    dsimp only
    obtain ⟨hi, hni⟩ := hwf.2 n i hget
    refine ⟨rfl, hwf, fun _ _ _ => rfl, fun env => ?_⟩
    simp only [Tab.evalArg, Tm.node?, Option.getD_some, Arg.val]
    rw [tab_eval_node hwf env hi]
    subst hni
    exact BitVec.setWidth_eq _
  | none =>
    dsimp only
    have hnodes : (t.nodes.push n).toList = t.nodes.toList ++ [n] := Array.toList_push
    have heval : ∀ env, ({ t with
          nodes := t.nodes.push n,
          map := t.map.insert n t.nodes.size,
          fv := t.fv.push (if n.op == .var then #[t.nodes.size]
            else union (union (argFv t n.a) (argFv t n.b)) (argFv t n.c)) } : Tab).eval env =
        (t.eval env).push ⟨n.sem t.nodes.size env (getA (t.eval env))⟩ := by
      intro env
      unfold Tab.eval
      dsimp only
      rw [hnodes, run_append_singleton]
      dsimp only
      rw [run_size, Array.size_empty, Nat.zero_add, Array.length_toList]
    refine ⟨rfl, ⟨?_, ?_⟩, fun env k hk => ?_, fun env => ?_⟩
    · intro k hk
      simp only [Array.size_push] at hk
      by_cases hlt : k < t.nodes.size
      · rw [Array.getElem_push_lt hlt]; exact hwf.1 k hlt
      · have heq : k = t.nodes.size := by omega
        subst heq; rw [Array.getElem_push_eq]; exact ⟨ha, hb, hc, hsh⟩
    · intro m j hm
      rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hm
      by_cases hnm : (n == m) = true
      · simp only [hnm, ↓reduceIte, Option.some.injEq] at hm
        have heq : n = m := beq_iff_eq.1 hnm
        subst hm; subst heq
        exact ⟨by simp, by rw [Array.getElem_push_eq]⟩
      · simp only [hnm, ↓reduceIte] at hm
        rw [← Std.HashMap.get?_eq_getElem?] at hm
        obtain ⟨hj, hnj⟩ := hwf.2 m j hm
        exact ⟨by simp; omega, by rw [Array.getElem_push_lt hj]; exact hnj⟩
    · rw [heval env]
      exact getA_push_lt _ _ (by rw [tab_eval_size]; exact hk)
    · simp only [Tab.evalArg, Tm.node?, Option.getD_some, Arg.val]
      rw [heval env, getA_push_last _ _ (tab_eval_size t env)]
      exact BitVec.setWidth_eq _

/-- Specification of a valid topological cone `cone` for root terms `cs` in table `t`:
every index is in bounds, `cone` is strictly increasing, closed under operand dependencies,
and contains every root node of `cs`. -/
def ConeOK (t : Tab) (cs : Array Tm) (cone : Array Nat) : Prop :=
  (∀ idx (h : idx < cone.size), cone[idx] < t.nodes.size) ∧
  (∀ idx1 idx2 (h1 : idx1 < cone.size) (h2 : idx2 < cone.size), idx1 < idx2 → cone[idx1] < cone[idx2]) ∧
  (∀ idx (h : idx < cone.size),
    let n := t.nodes[cone[idx]]!
    (n.op ≠ .var → ∀ j, n.a = .node j → j ∈ cone) ∧
    (∀ j, n.b = .node j → j ∈ cone) ∧
    (∀ j, n.c = .node j → j ∈ cone)) ∧
  (∀ c, c ∈ cs → ∀ j, c.a = .node j → j ∈ cone)

private theorem coneOK_lt_of_mem {t : Tab} {cs : Array Tm} {cone : Array Nat}
    (hc : ConeOK t cs cone) {idx : Nat} (hidx : idx < cone.size) {j : Nat}
    (hjmem : j ∈ cone) (hjlt : j < cone[idx]) :
    ∃ idx' : Nat, ∃ h' : idx' < idx, cone[idx']'(by omega) = j := by
  obtain ⟨idx', hidx', hval⟩ := Array.getElem_of_mem hjmem
  have hlt : idx' < idx := by
    by_cases h1 : idx' < idx
    · exact h1
    · by_cases h2 : idx' = idx
      · subst h2; omega
      · have := hc.2.1 idx idx' hidx hidx' (by omega); omega
  exact ⟨idx', hlt, hval⟩

private theorem array_forIn_eq_foldl {α β : Type} (xs : Array α) (init : β) (f : β → α → β) :
    (forIn (m := Id) xs init (fun x s => pure (ForInStep.yield (f s x)))) =
      xs.toList.foldl f init := by
  rw [← Array.forIn_toList]
  induction xs.toList generalizing init with
  | nil => rfl
  | cons x tl ih =>
    simp only [List.forIn_cons, pure, bind, Id.run]
    exact ih (f init x)

/-- **Agreement of `Tab.value` with `Tab.evalTm`.** Whenever `t.cone #[e]` is a valid topological
cone and its nodes are well-formed non-constant nodes (with positive width for signed div/rem/ashr),
`Tab.value env e` returns `(t.evalTm env e).toNat`. -/
theorem tab_value_eq_evalTm {t : Tab} (hwf : t.WF) (env : Nat → Nat) (e : Tm)
    (hcone : ConeOK t #[e] (t.cone #[e]))
    (himm : ∀ v, e.a = .imm v → v < 2 ^ e.w)
    (hnodes : ∀ i, i ∈ t.cone #[e] →
      let n := t.nodes[i]!
      (∀ v, n.op ≠ .const v) ∧
      ((n.op = .sdiv ∨ n.op = .srem ∨ n.op = .smod ∨ n.op = .ashr) → 0 < n.w)) :
    t.value env e = (t.evalTm env e).toNat := by
  unfold Tab.value
  cases hea : e.a with
  | imm v =>
    simp only [Id.run, pure, Tab.evalTm, Tab.evalArg, hea, Arg.val, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (himm v hea)).symm
  | node root =>
    generalize t.cone #[e] = cone at hcone hnodes ⊢
    let step : Std.HashMap Nat Nat → Nat → Std.HashMap Nat Nat := fun vals i =>
      let n := t.nodes[i]!
      let r := if n.op == .var then env i % 2 ^ n.w
        else Search.apply n (argVal vals (wa n) n.a) (argVal vals (wb n) n.b) (argVal vals 1 n.c)
      vals.insert i r
    have hfor : (Id.run do
        let mut vals : Std.HashMap Nat Nat := {}
        for i in cone do
          let n := t.nodes[i]!
          let r := if n.op == .var then env i % 2 ^ n.w
            else Search.apply n (argVal vals (wa n) n.a) (argVal vals (wb n) n.b) (argVal vals 1 n.c)
          vals := vals.insert i r
        return argVal vals e.w (.node root)) =
      argVal (cone.toList.foldl step {}) e.w (.node root) := by
      have hf := array_forIn_eq_foldl cone ({} : Std.HashMap Nat Nat) step
      dsimp only [Id.run, pure, bind] at hf ⊢
      exact congrArg (fun m => argVal m e.w (.node root)) hf
    change (Id.run do
        let mut vals : Std.HashMap Nat Nat := {}
        for i in cone do
          let n := t.nodes[i]!
          let r := if n.op == .var then env i % 2 ^ n.w
            else Search.apply n (argVal vals (wa n) n.a) (argVal vals (wb n) n.b) (argVal vals 1 n.c)
          vals := vals.insert i r
        return argVal vals e.w (.node root)) = _
    rw [hfor]
    have hinv : ∀ k (hk : k ≤ cone.size),
        let vals := (cone.toList.take k).foldl step {}
        ∀ idx (hidx : idx < k),
          vals.get? (cone[idx]'(by omega)) = some (getA (t.eval env) (cone[idx]'(by omega))).bv.toNat := by
      intro k
      induction k with
      | zero => intro _ idx hidx; omega
      | succ k ih =>
        intro hk
        have htake : cone.toList.take (k + 1) = cone.toList.take k ++ [cone[k]'(by omega)] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]
          simp
        rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hprev := ih (by omega)
        let vals0 := (cone.toList.take k).foldl step {}
        let i := cone[k]'(by omega)
        have hi_lt : i < t.nodes.size := hcone.1 k (by omega)
        have hni_eq : t.nodes[i]! = t.nodes[i] := by simp [hi_lt]
        have heval_i : getA (t.eval env) i = ⟨t.nodes[i].sem i env (getA (t.eval env))⟩ :=
          tab_eval_node hwf env hi_lt
        have hr_eq : (if t.nodes[i]!.op == .var then env i % 2 ^ t.nodes[i]!.w
            else Search.apply t.nodes[i]! (argVal vals0 (wa t.nodes[i]!) t.nodes[i]!.a)
              (argVal vals0 (wb t.nodes[i]!) t.nodes[i]!.b) (argVal vals0 1 t.nodes[i]!.c)) =
            (getA (t.eval env) i).bv.toNat := by
          rw [hni_eq, heval_i]
          dsimp only
          by_cases hvar : t.nodes[i].op = .var
          · simp only [hvar, beq_self_eq_true, ↓reduceIte, Node.sem, BitVec.toNat_ofNat]
          · simp only [beq_eq_false_iff_ne.2 hvar, Bool.false_eq_true, ↓reduceIte]
            have hwf_i := hwf.1 i hi_lt
            have hc_i := hcone.2.2.1 k (by omega)
            rw [hni_eq] at hc_i
            have harg_eq : ∀ (a : Arg) (w : Nat),
                (∀ j, a = .node j → j ∈ cone ∧ j < i) →
                argVal vals0 w a = (a.val (getA (t.eval env)) w).toNat := by
              intro a w ha_in
              cases a with
              | imm v => simp [argVal, Arg.val, BitVec.toNat_ofNat]
              | node j =>
                obtain ⟨hjmem, hjlt⟩ := ha_in j rfl
                obtain ⟨idx', hidx', hval'⟩ := coneOK_lt_of_mem hcone (by omega : k < cone.size) hjmem hjlt
                have hget := hprev idx' hidx'
                rw [hval'] at hget
                simp only [argVal, Arg.val, BitVec.toNat_setWidth]
                rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hget]
                rfl
            have ha_eq : argVal vals0 (wa t.nodes[i]) t.nodes[i].a =
                (t.nodes[i].a.val (getA (t.eval env)) (wa t.nodes[i])).toNat := by
              apply harg_eq
              intro j hj
              have hlt_j : j < i := by
                have := hwf_i.1; rw [hj] at this; simpa [Arg.before] using this
              exact ⟨hc_i.1 hvar j hj, hlt_j⟩
            have hb_eq : argVal vals0 (wb t.nodes[i]) t.nodes[i].b =
                (t.nodes[i].b.val (getA (t.eval env)) (wb t.nodes[i])).toNat := by
              apply harg_eq
              intro j hj
              have hlt_j : j < i := by
                have := hwf_i.2.1; rw [hj] at this; simpa [Arg.before] using this
              exact ⟨hc_i.2.1 j hj, hlt_j⟩
            have hc_eq : argVal vals0 1 t.nodes[i].c =
                (t.nodes[i].c.val (getA (t.eval env)) 1).toNat := by
              apply harg_eq
              intro j hj
              have hlt_j : j < i := by
                have := hwf_i.2.2.1; rw [hj] at this; simpa [Arg.before] using this
              exact ⟨hc_i.2.2 j hj, hlt_j⟩
            rw [ha_eq, hb_eq, hc_eq]
            have hmem_i : i ∈ cone := Array.getElem_mem (by omega)
            have hnd := hnodes i hmem_i
            rw [hni_eq] at hnd
            exact apply_eq_nodeSem t.nodes[i] i env (getA (t.eval env)) hvar hnd.1 hwf_i.2.2.2 hnd.2
        dsimp only
        intro idx hidx
        rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
        by_cases heq : idx = k
        · subst heq
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq]
          exact hr_eq
        · have hne : (cone[k]'(by omega) == cone[idx]'(by omega)) = false := by
            have hlt_c := hcone.2.1 idx k (by omega) (by omega) (by omega)
            exact beq_eq_false_iff_ne.2 (by omega)
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          rw [← Std.HashMap.get?_eq_getElem?]
          exact hprev idx (by omega)
    have hfin := hinv cone.size (Nat.le_refl _)
    rw [List.take_of_length_le (by simp)] at hfin
    have hroot_mem : root ∈ cone := hcone.2.2.2 e (by simp) root hea
    obtain ⟨ridx, hridx, hrval⟩ := Array.getElem_of_mem hroot_mem
    have hget_root := hfin ridx hridx
    rw [hrval] at hget_root
    simp only [argVal, Tab.evalTm, Tab.evalArg, hea, Arg.val, BitVec.toNat_setWidth]
    rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hget_root]
    rfl

/-! ## Section 3: `Tab.query` translation soundness (`Term.lean` ↔ `Formula.lean` ↔ `Solve.lean`) -/

private def reArg (num : Std.HashMap Nat Nat) : Arg → Arg
  | .node i => .node (num.getD i 0)
  | a => a

private structure QAcc where
  num : Std.HashMap Nat Nat
  nodes : Array Node
  ins : Array (Nat × Nat)

private def qStep (t : Tab) (s : QAcc) (i : Nat) : QAcc :=
  let n := t.nodes[i]!
  let ins := if n.op == .var then s.ins.push (s.nodes.size, i) else s.ins
  let num := s.num.insert i s.nodes.size
  let nodes := s.nodes.push
    { n with a := if n.op == .var then .imm 0 else reArg num n.a, b := reArg num n.b, c := reArg num n.c }
  { num, nodes, ins }

private def conjStep (num : Std.HashMap Nat Nat) (st : Array Node × Arg) (c : Tm) :
    Array Node × Arg :=
  let a := reArg num c.a
  match st.2 with
  | .imm 1 => (st.1, a)
  | acc =>
    let nodes := st.1.push { op := .and, w := 1, a := acc, b := a }
    (nodes, .node (nodes.size - 1))

private theorem conjStep_forIn (num : Std.HashMap Nat Nat) (xs : List Tm) (st : Array Node × Arg) :
    (forIn (m := Id) xs st fun c (nodes, acc) =>
      let a := reArg num c.a
      match acc with
      | .imm 1 => pure (ForInStep.yield (nodes, a))
      | _ =>
        let nodes := nodes.push { op := .and, w := 1, a := acc, b := a }
        pure (ForInStep.yield (nodes, .node (nodes.size - 1)))) =
    xs.foldl (conjStep num) st := by
  induction xs generalizing st with
  | nil => rfl
  | cons c tl ih =>
    rcases st with ⟨nodes, acc⟩
    simp only [List.forIn_cons, List.foldl_cons, conjStep, pure, bind, Id.run]
    cases acc with
    | imm v =>
      cases v with
      | zero => exact ih _
      | succ v' =>
        cases v' with
        | zero => exact ih _
        | succ _ => exact ih _
    | node p => exact ih _

private theorem tabQuery_unfold (t : Tab) (cs : Array Tm) :
    t.query cs =
      let cone := t.cone cs
      let s := cone.toList.foldl (qStep t) { num := {}, nodes := #[], ins := #[] }
      let (nodes1, acc) := cs.toList.foldl (conjStep s.num) (s.nodes, .imm 1)
      let nodes2 := nodes1.push { op := .not, w := 1, a := acc }
      ({ nodes := nodes2, goal := .node (nodes2.size - 1) }, s.ins) := by
  have h1 : (Id.run do
      let mut num : Std.HashMap Nat Nat := {}
      let mut nodes : Array Node := #[]
      let mut ins : Array (Nat × Nat) := #[]
      let re (num : Std.HashMap Nat Nat) : Arg → Arg
        | .node i => .node (num.getD i 0)
        | a => a
      for i in t.cone cs do
        let n := t.nodes[i]!
        if n.op == .var then ins := ins.push (nodes.size, i)
        num := num.insert i nodes.size
        nodes := nodes.push { n with a := if n.op == .var then .imm 0 else re num n.a, b := re num n.b, c := re num n.c }
      return (num, nodes, ins)) =
      let s := (t.cone cs).toList.foldl (qStep t) { num := {}, nodes := #[], ins := #[] }
      (s.num, s.nodes, s.ins) := by
    suffices hgo : ∀ (xs : List Nat) (s : QAcc),
        (Id.run do
          let mut num := s.num
          let mut nodes := s.nodes
          let mut ins := s.ins
          let re (num : Std.HashMap Nat Nat) : Arg → Arg
            | .node i => .node (num.getD i 0)
            | a => a
          for i in xs do
            let n := t.nodes[i]!
            if n.op == .var then ins := ins.push (nodes.size, i)
            num := num.insert i nodes.size
            nodes := nodes.push { n with a := if n.op == .var then .imm 0 else re num n.a, b := re num n.b, c := re num n.c }
          return (num, nodes, ins)) =
        let s' := xs.foldl (qStep t) s
        (s'.num, s'.nodes, s'.ins) by
      simpa only [← Array.forIn_toList] using hgo (t.cone cs).toList { num := {}, nodes := #[], ins := #[] }
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons i tl ih =>
      intro s
      simp only [Id.run, pure, bind, List.forIn_cons, List.foldl_cons] at ih ⊢
      by_cases hvar : (t.nodes[i]!.op == .var) = true
      · simp only [hvar, ↓reduceIte]
        let s1 : QAcc := {
          num := s.num.insert i s.nodes.size,
          nodes := s.nodes.push { t.nodes[i]! with
            a := .imm 0,
            b := reArg (s.num.insert i s.nodes.size) t.nodes[i]!.b,
            c := reArg (s.num.insert i s.nodes.size) t.nodes[i]!.c },
          ins := s.ins.push (s.nodes.size, i) }
        have hstep : qStep t s i = s1 := by unfold qStep; simp only [hvar, ↓reduceIte]; rfl
        rw [hstep]
        exact ih s1
      · simp only [hvar, Bool.false_eq_true, ↓reduceIte]
        let s1 : QAcc := {
          num := s.num.insert i s.nodes.size,
          nodes := s.nodes.push { t.nodes[i]! with
            a := reArg (s.num.insert i s.nodes.size) t.nodes[i]!.a,
            b := reArg (s.num.insert i s.nodes.size) t.nodes[i]!.b,
            c := reArg (s.num.insert i s.nodes.size) t.nodes[i]!.c },
          ins := s.ins }
        have hstep : qStep t s i = s1 := by unfold qStep; simp only [hvar, Bool.false_eq_true, ↓reduceIte]; rfl
        rw [hstep]
        exact ih s1
  have h2 : ∀ (num : Std.HashMap Nat Nat) (nodes0 : Array Node),
      (Id.run do
        let re (num : Std.HashMap Nat Nat) : Arg → Arg
          | .node i => .node (num.getD i 0)
          | a => a
        let mut nodes := nodes0
        let mut acc : Arg := .imm 1
        for c in cs do
          let a := re num c.a
          match acc with
          | .imm 1 => acc := a
          | _ =>
            nodes := nodes.push { op := .and, w := 1, a := acc, b := a }
            acc := .node (nodes.size - 1)
        return (nodes, acc)) =
      cs.toList.foldl (conjStep num) (nodes0, .imm 1) := by
    intro num nodes0
    change (forIn (m := Id) cs (nodes0, Arg.imm 1) _) = _
    rw [← Array.forIn_toList]
    exact conjStep_forIn num cs.toList (nodes0, .imm 1)
  have hq : t.query cs =
      (let p := (Id.run do
        let mut num : Std.HashMap Nat Nat := {}
        let mut nodes : Array Node := #[]
        let mut ins : Array (Nat × Nat) := #[]
        let re (num : Std.HashMap Nat Nat) : Arg → Arg
          | .node i => .node (num.getD i 0)
          | a => a
        for i in t.cone cs do
          let n := t.nodes[i]!
          if n.op == .var then ins := ins.push (nodes.size, i)
          num := num.insert i nodes.size
          nodes := nodes.push { n with a := if n.op == .var then .imm 0 else re num n.a, b := re num n.b, c := re num n.c }
        return (num, nodes, ins))
      let q := (Id.run do
        let re (num : Std.HashMap Nat Nat) : Arg → Arg
          | .node i => .node (num.getD i 0)
          | a => a
        let mut nodes := p.2.1
        let mut acc : Arg := .imm 1
        for c in cs do
          let a := re p.1 c.a
          match acc with
          | .imm 1 => acc := a
          | _ =>
            nodes := nodes.push { op := .and, w := 1, a := acc, b := a }
            acc := .node (nodes.size - 1)
        return (nodes, acc))
      let nodes2 := q.1.push { op := .not, w := 1, a := q.2 }
      ({ nodes := nodes2, goal := .node (nodes2.size - 1) }, p.2.2)) := rfl
  rw [hq, h1]
  dsimp only
  rw [h2]

private theorem qStep_fold_spec {t : Tab} {cs : Array Tm} (hwf : t.WF)
    (hcone : ConeOK t cs (t.cone cs)) :
    let cone := t.cone cs
    let s := cone.toList.foldl (qStep t) { num := {}, nodes := #[], ins := #[] }
    s.nodes.size = cone.size ∧
    (∀ idx (h : idx < cone.size), s.num.get? cone[idx] = some idx) ∧
    (∀ k (hk : k < s.nodes.size),
      let n := s.nodes[k]
      n.a.before k = true ∧ n.b.before k = true ∧ n.c.before k = true ∧ n.shapeOK = true) ∧
    (∀ k v, (k, v) ∈ s.ins → ∃ hk : k < cone.size, cone[k] = v ∧ (t.nodes[v]!).op = .var) ∧
    (∀ idx (h : idx < cone.size), (t.nodes[cone[idx]]!).op = .var → (idx, cone[idx]) ∈ s.ins) ∧
    (∀ env,
      let envQ := fun k => env (cone.getD k 0)
      ∀ idx (h : idx < cone.size),
        getA (AIRLean.Symb.run envQ s.nodes.toList #[]) idx = getA (t.eval env) cone[idx]) := by
  generalize t.cone cs = cone at hcone ⊢
  suffices hinv : ∀ m (hm : m ≤ cone.size),
      let s := (cone.toList.take m).foldl (qStep t) { num := {}, nodes := #[], ins := #[] }
      s.nodes.size = m ∧
      (∀ idx (h : idx < m), s.num.get? (cone[idx]'(by omega)) = some idx) ∧
      (∀ k (hk : k < s.nodes.size),
        let n := s.nodes[k]
        n.a.before k = true ∧ n.b.before k = true ∧ n.c.before k = true ∧ n.shapeOK = true) ∧
      (∀ k v, (k, v) ∈ s.ins → ∃ hk : k < m, cone[k]'(by omega) = v ∧ (t.nodes[v]!).op = .var) ∧
      (∀ idx (h : idx < m), (t.nodes[cone[idx]'(by omega)]!).op = .var → (idx, cone[idx]'(by omega)) ∈ s.ins) ∧
      (∀ env,
        let envQ := fun k => env (cone.getD k 0)
        ∀ idx (h : idx < m),
          getA (AIRLean.Symb.run envQ s.nodes.toList #[]) idx = getA (t.eval env) (cone[idx]'(by omega))) by
    have hf := hinv cone.size (Nat.le_refl _)
    rw [List.take_of_length_le (by simp)] at hf
    exact hf
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨rfl, fun _ h => by omega, fun _ h => by simp at h,
      fun _ _ h => by simp at h, fun _ h => by omega, fun _ _ h => by omega⟩
  | succ m ih =>
    intro hm
    have htake : cone.toList.take (m + 1) = cone.toList.take m ++ [cone[m]'(by omega)] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨hsz, hnum, hnd_wf, hins1, hins2, heval⟩ := ih (by omega)
    let s0 := (cone.toList.take m).foldl (qStep t) { num := {}, nodes := #[], ins := #[] }
    let i := cone[m]'(by omega)
    have hi_lt : i < t.nodes.size := hcone.1 m (by omega)
    have hni_eq : t.nodes[i]! = t.nodes[i] := by simp [hi_lt]
    have hwf_i := hwf.1 i hi_lt
    have hci := hcone.2.2.1 m (by omega)
    rw [hni_eq] at hci
    let num1 := s0.num.insert i s0.nodes.size
    have hnum1 : ∀ idx (h : idx < m + 1), num1.get? (cone[idx]'(by omega)) = some idx := by
      intro idx hidx
      dsimp only [num1]
      rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
      by_cases heq : idx = m
      · subst idx; simp [i]; exact hsz
      · have hne : (i == cone[idx]'(by omega)) = false := by
          have := hcone.2.1 idx m (by omega) (by omega) (by omega)
          exact beq_eq_false_iff_ne.2 (by omega)
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        rw [← Std.HashMap.get?_eq_getElem?]
        exact hnum idx (by omega)
    have hre_before : ∀ (a : Arg), a.before i = true → (∀ j, a = .node j → j ∈ cone) →
        (reArg num1 a).before m = true := by
      intro a hab hamem
      cases a with
      | imm _ => rfl
      | node j =>
        have hjlt : j < i := by simpa [Arg.before] using hab
        obtain ⟨idx', hidx', hval'⟩ := coneOK_lt_of_mem hcone (by omega : m < cone.size) (hamem j rfl) hjlt
        have hg := hnum1 idx' (by omega)
        rw [hval'] at hg
        simp only [reArg, Arg.before, decide_eq_true_eq]
        rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hg]
        exact hidx'
    let nNew : Node := { t.nodes[i]! with
      a := if t.nodes[i]!.op == .var then .imm 0 else reArg num1 t.nodes[i]!.a,
      b := reArg num1 t.nodes[i]!.b,
      c := reArg num1 t.nodes[i]!.c }
    have hnNew_wf : nNew.a.before m = true ∧ nNew.b.before m = true ∧
        nNew.c.before m = true ∧ nNew.shapeOK = true := by
      dsimp only [nNew]; rw [hni_eq]
      refine ⟨?_, hre_before _ hwf_i.2.1 hci.2.1, hre_before _ hwf_i.2.2.1 hci.2.2, ?_⟩
      · by_cases hvar : t.nodes[i].op = .var
        · simp [hvar, Arg.before]
        · simp only [beq_eq_false_iff_ne.2 hvar, Bool.false_eq_true, ↓reduceIte]
          exact hre_before _ hwf_i.1 (hci.1 hvar)
      · exact hwf_i.2.2.2
    refine ⟨by simp [qStep, hsz], hnum1, ?_, ?_, ?_, ?_⟩
    · have hq_nodes : (qStep t ((cone.toList.take m).foldl (qStep t) { num := {}, nodes := #[], ins := #[] })
          (cone[m]'(by omega))).nodes = s0.nodes.push nNew := rfl
      intro k hk
      simp only [hq_nodes, Array.size_push] at hk ⊢
      have hsz' : s0.nodes.size = m := hsz
      by_cases hlt : k < m
      · have hlt' : k < s0.nodes.size := hsz'.symm ▸ hlt
        rw [Array.getElem_push_lt hlt']
        exact hnd_wf k hlt'
      · have heq : k = m := by omega
        subst k
        have hget_last : (s0.nodes.push nNew)[m]'(by simp [hsz']) = nNew := by
          have h := Array.getElem_push_eq (xs := s0.nodes) (x := nNew)
          simpa [hsz'] using h
        rw [hget_last]
        exact hnNew_wf
    · intro k v hmem
      dsimp only [qStep] at hmem
      by_cases hvar : t.nodes[cone[m]'(by omega)]!.op = .var
      · simp only [hvar, beq_self_eq_true, ↓reduceIte] at hmem
        rcases Array.mem_push.1 hmem with h1 | h2
        · obtain ⟨hk, hcv, hop⟩ := hins1 k v h1
          exact ⟨by omega, hcv, hop⟩
        · simp only [Prod.mk.injEq] at h2
          obtain ⟨rfl, rfl⟩ := h2
          exact ⟨by omega, by simp [hsz], hvar⟩
      · simp only [beq_eq_false_iff_ne.2 hvar, Bool.false_eq_true, ↓reduceIte] at hmem
        obtain ⟨hk, hcv, hop⟩ := hins1 k v hmem
        exact ⟨by omega, hcv, hop⟩
    · intro idx hidx hvar
      dsimp only [qStep]
      by_cases heq : idx = m
      · subst idx
        simp only [hvar, beq_self_eq_true, ↓reduceIte, hsz]
        exact Array.mem_push.2 (.inr rfl)
      · by_cases hv_m : t.nodes[cone[m]'(by omega)]!.op = .var
        · simp only [hv_m, beq_self_eq_true, ↓reduceIte]
          exact Array.mem_push.2 (.inl (hins2 idx (by omega) hvar))
        · simp only [beq_eq_false_iff_ne.2 hv_m, Bool.false_eq_true, ↓reduceIte]
          exact hins2 idx (by omega) hvar
    · intro env envQ idx hidx
      dsimp only [qStep]
      rw [Array.toList_push, run_append_singleton]
      have hrun_sz : (AIRLean.Symb.run envQ s0.nodes.toList #[]).size = m := by
        rw [run_size, Array.size_empty, Nat.zero_add, Array.length_toList, hsz]
      by_cases hlt : idx < m
      · rw [getA_push_lt _ _ (by rw [hrun_sz]; exact hlt)]
        exact heval env idx hlt
      · have heq : idx = m := by omega
        subst idx
        rw [getA_push_last _ _ hrun_sz, hrun_sz, tab_eval_node hwf env hi_lt]
        have harg_sem : ∀ (a : Arg) (w : Nat), a.before i = true → (∀ j, a = .node j → j ∈ cone) →
            (reArg num1 a).val (getA (AIRLean.Symb.run envQ s0.nodes.toList #[])) w =
            a.val (getA (t.eval env)) w := by
          intro a w hab hamem
          cases a with
          | imm v => rfl
          | node j =>
            have hjlt : j < i := by simpa [Arg.before] using hab
            obtain ⟨idx', hidx', hval'⟩ := coneOK_lt_of_mem hcone (by omega : m < cone.size) (hamem j rfl) hjlt
            have hg := hnum1 idx' (by omega)
            rw [hval'] at hg
            simp only [reArg, Arg.val]
            rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hg]
            dsimp only [Option.getD]
            rw [heval env idx' hidx', hval']
        have hstep_sem : (({ t.nodes[i] with
            a := if t.nodes[i].op == .var then .imm 0 else reArg num1 t.nodes[i].a,
            b := reArg num1 t.nodes[i].b,
            c := reArg num1 t.nodes[i].c } : Node).sem m envQ (getA (AIRLean.Symb.run envQ s0.nodes.toList #[]))) =
            t.nodes[i].sem i env (getA (t.eval env)) := by
          by_cases hvar : t.nodes[i].op = .var
          · unfold Node.sem
            simp only [hvar, envQ, Array.getD, show m < cone.size by omega, ↓reduceDIte]
            rfl
          · unfold Node.sem
            simp only [beq_eq_false_iff_ne.2 hvar, Bool.false_eq_true, ↓reduceIte]
            rw [harg_sem t.nodes[i].a t.nodes[i].w hwf_i.1 (hci.1 hvar),
                harg_sem t.nodes[i].b t.nodes[i].w hwf_i.2.1 hci.2.1,
                harg_sem t.nodes[i].a t.nodes[i].aw hwf_i.1 (hci.1 hvar),
                harg_sem t.nodes[i].b t.nodes[i].aw hwf_i.2.1 hci.2.1,
                harg_sem t.nodes[i].b (t.nodes[i].w - t.nodes[i].aw) hwf_i.2.1 hci.2.1,
                harg_sem t.nodes[i].c 1 hwf_i.2.2.1 hci.2.2]
            cases hop : t.nodes[i].op <;> first | (exact absurd hop hvar) | rfl
        have hnd_eq : { t.nodes[cone[m]'(by omega)]! with
            a := if t.nodes[cone[m]'(by omega)]!.op == Op.var then .imm 0
              else reArg (s0.num.insert (cone[m]'(by omega)) s0.nodes.size) t.nodes[cone[m]'(by omega)]!.a,
            b := reArg (s0.num.insert (cone[m]'(by omega)) s0.nodes.size) t.nodes[cone[m]'(by omega)]!.b,
            c := reArg (s0.num.insert (cone[m]'(by omega)) s0.nodes.size) t.nodes[cone[m]'(by omega)]!.c } =
            { t.nodes[i] with
              a := if t.nodes[i].op == Op.var then .imm 0 else reArg num1 t.nodes[i].a,
              b := reArg num1 t.nodes[i].b,
              c := reArg num1 t.nodes[i].c } := by
          dsimp only [num1, i]; rw [hni_eq]
        dsimp only [s0] at hnd_eq hstep_sem
        rw [hnd_eq, hstep_sem]

private theorem conjStep_fold_spec {t : Tab} {cs : Array Tm}
    {num : Std.HashMap Nat Nat} {nodes0 : Array Node}
    (hnodes0_wf : ∀ k (hk : k < nodes0.size),
      let n := nodes0[k]
      n.a.before k = true ∧ n.b.before k = true ∧ n.c.before k = true ∧ n.shapeOK = true)
    (hcs_before : ∀ c, c ∈ cs → (reArg num c.a).before nodes0.size = true)
    (env : Nat → Nat) (envQ : Nat → Nat)
    (hcs_val : ∀ c, c ∈ cs →
      ((reArg num c.a).val (getA (AIRLean.Symb.run envQ nodes0.toList #[])) 1).getLsbD 0 =
        (t.evalArg env 1 c.a).getLsbD 0) :
    let (nodes1, acc) := cs.toList.foldl (conjStep num) (nodes0, .imm 1)
    nodes0.size ≤ nodes1.size ∧
    acc.before nodes1.size = true ∧
    (∀ k (hk : k < nodes1.size),
      let n := nodes1[k]
      n.a.before k = true ∧ n.b.before k = true ∧ n.c.before k = true ∧ n.shapeOK = true) ∧
    ((acc.val (getA (AIRLean.Symb.run envQ nodes1.toList #[])) 1).getLsbD 0 = true ↔
      ∀ c, c ∈ cs → (t.evalArg env 1 c.a).getLsbD 0 = true) := by
  have hgen : ∀ (xs : List Tm) (nds : Array Node) (acc0 : Arg),
      nodes0.size ≤ nds.size →
      (∀ k (hk : k < nodes0.size),
        getA (AIRLean.Symb.run envQ nds.toList #[]) k = getA (AIRLean.Symb.run envQ nodes0.toList #[]) k) →
      acc0.before nds.size = true →
      (∀ k (hk : k < nds.size),
        let n := nds[k]
        n.a.before k = true ∧ n.b.before k = true ∧ n.c.before k = true ∧ n.shapeOK = true) →
      (∀ c, c ∈ xs → c ∈ cs) →
      let (nds', acc') := xs.foldl (conjStep num) (nds, acc0)
      nds.size ≤ nds'.size ∧
      acc'.before nds'.size = true ∧
      (∀ k (hk : k < nds'.size),
        let n := nds'[k]
        n.a.before k = true ∧ n.b.before k = true ∧ n.c.before k = true ∧ n.shapeOK = true) ∧
      ((acc'.val (getA (AIRLean.Symb.run envQ nds'.toList #[])) 1).getLsbD 0 = true ↔
        (acc0.val (getA (AIRLean.Symb.run envQ nds.toList #[])) 1).getLsbD 0 = true ∧
        ∀ c, c ∈ xs → (t.evalArg env 1 c.a).getLsbD 0 = true) := by
    intro xs
    induction xs with
    | nil =>
      intro nds acc0 _ _ hacc hwf_n _
      exact ⟨Nat.le_refl _, hacc, hwf_n, by simp⟩
    | cons c tl ih =>
      intro nds acc0 hle hpre hacc hwf_n hsub
      have hc_mem : c ∈ cs := hsub c (List.mem_cons_self ..)
      have hc_bef0 : (reArg num c.a).before nodes0.size = true := hcs_before c hc_mem
      have hc_bef : (reArg num c.a).before nds.size = true := by
        cases hra : reArg num c.a with
        | imm _ => rfl
        | node j => rw [hra] at hc_bef0; simp only [Arg.before, decide_eq_true_eq] at hc_bef0 ⊢; omega
      have hc_val_nds : ((reArg num c.a).val (getA (AIRLean.Symb.run envQ nds.toList #[])) 1).getLsbD 0 =
          (t.evalArg env 1 c.a).getLsbD 0 := by
        rw [← hcs_val c hc_mem]
        congr 1
        apply arg_val_ext
        intro j hj
        rw [hj] at hc_bef0
        simp only [Arg.before, decide_eq_true_eq] at hc_bef0
        exact hpre j hc_bef0
      dsimp only [List.foldl_cons, conjStep]
      cases hacc_eq : acc0 with
      | imm v =>
        by_cases hv1 : v = 1
        · subst hv1
          have hm1 : (match (Arg.imm 1 : Arg) with
              | .imm 1 => (nds, reArg num c.a)
              | acc =>
                let nodes := nds.push { op := .and, w := 1, a := acc, b := reArg num c.a }
                (nodes, .node (nodes.size - 1))) = (nds, reArg num c.a) := rfl
          rw [hm1]
          obtain ⟨h1, h2, h3, h4⟩ := ih nds (reArg num c.a) hle hpre hc_bef hwf_n
            (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
          refine ⟨h1, h2, h3, ?_⟩
          rw [h4, hc_val_nds]
          simp only [Arg.val, show (BitVec.ofNat 1 1).getLsbD 0 = true from rfl, true_and,
            List.mem_cons, forall_eq_or_imp]
        · have hmatch : (match (Arg.imm v : Arg) with
              | .imm 1 => (nds, reArg num c.a)
              | acc =>
                let nodes := nds.push { op := .and, w := 1, a := acc, b := reArg num c.a }
                (nodes, .node (nodes.size - 1))) =
              (nds.push { op := .and, w := 1, a := .imm v, b := reArg num c.a }, .node nds.size) := by
            cases v with
            | zero => simp
            | succ v' =>
              cases v' with
              | zero => exact absurd rfl hv1
              | succ _ => simp
          rw [hmatch]
          let nds1 := nds.push { op := .and, w := 1, a := .imm v, b := reArg num c.a }
          have hpre1 : ∀ k (hk : k < nodes0.size),
              getA (AIRLean.Symb.run envQ nds1.toList #[]) k = getA (AIRLean.Symb.run envQ nodes0.toList #[]) k := by
            intro k hk
            dsimp only [nds1]; rw [Array.toList_push, run_append_singleton]
            have hrun_sz : (AIRLean.Symb.run envQ nds.toList #[]).size = nds.size := by
              rw [run_size, Array.size_empty, Nat.zero_add, Array.length_toList]
            rw [getA_push_lt _ _ (by rw [hrun_sz]; omega)]
            exact hpre k hk
          have hwf1 : ∀ k (hk : k < nds1.size),
              let n := nds1[k]
              n.a.before k = true ∧ n.b.before k = true ∧ n.c.before k = true ∧ n.shapeOK = true := by
            intro k hk
            simp only [nds1, Array.size_push] at hk
            by_cases hlt : k < nds.size
            · dsimp only [nds1]; rw [Array.getElem_push_lt hlt]; exact hwf_n k hlt
            · have heq : k = nds.size := by omega
              subst heq; dsimp only [nds1]; rw [Array.getElem_push_eq]
              exact ⟨rfl, hc_bef, rfl, rfl⟩
          obtain ⟨h1, h2, h3, h4⟩ := ih nds1 (.node nds.size) (by simp [nds1]; omega) hpre1
            (by simp [nds1, Arg.before]) hwf1 (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
          refine ⟨by simp [nds1] at h1; omega, h2, h3, ?_⟩
          rw [h4]
          have hnode_bit : ((Arg.node nds.size).val (getA (AIRLean.Symb.run envQ nds1.toList #[])) 1).getLsbD 0 = true ↔
              ((Arg.imm v).val (getA (AIRLean.Symb.run envQ nds.toList #[])) 1).getLsbD 0 = true ∧
              (t.evalArg env 1 c.a).getLsbD 0 = true := by
            dsimp only [nds1]; rw [Array.toList_push, run_append_singleton]
            have hrun_sz : (AIRLean.Symb.run envQ nds.toList #[]).size = nds.size := by
              rw [run_size, Array.size_empty, Nat.zero_add, Array.length_toList]
            simp only [Arg.val]
            rw [getA_push_last _ _ hrun_sz]
            simp only [Node.sem, BitVec.setWidth_eq, BitVec.getLsbD_and, Bool.and_eq_true, hc_val_nds]
            rfl
          rw [hnode_bit, and_assoc]
          simp only [List.mem_cons, forall_eq_or_imp]
      | node p =>
        dsimp only
        let nds1 := nds.push { op := .and, w := 1, a := .node p, b := reArg num c.a }
        have hpre1 : ∀ k (hk : k < nodes0.size),
            getA (AIRLean.Symb.run envQ nds1.toList #[]) k = getA (AIRLean.Symb.run envQ nodes0.toList #[]) k := by
          intro k hk
          dsimp only [nds1]; rw [Array.toList_push, run_append_singleton]
          have hrun_sz : (AIRLean.Symb.run envQ nds.toList #[]).size = nds.size := by
            rw [run_size, Array.size_empty, Nat.zero_add, Array.length_toList]
          rw [getA_push_lt _ _ (by rw [hrun_sz]; omega)]
          exact hpre k hk
        have hwf1 : ∀ k (hk : k < nds1.size),
            let n := nds1[k]
            n.a.before k = true ∧ n.b.before k = true ∧ n.c.before k = true ∧ n.shapeOK = true := by
          intro k hk
          simp only [nds1, Array.size_push] at hk
          by_cases hlt : k < nds.size
          · dsimp only [nds1]; rw [Array.getElem_push_lt hlt]; exact hwf_n k hlt
          · have heq : k = nds.size := by omega
            subst heq; dsimp only [nds1]; rw [Array.getElem_push_eq]
            exact ⟨by rwa [hacc_eq] at hacc, hc_bef, rfl, rfl⟩
        have hsz1 : nds1.size - 1 = nds.size := by simp [nds1]
        rw [hsz1]
        obtain ⟨h1, h2, h3, h4⟩ := ih nds1 (.node nds.size) (by simp [nds1]; omega) hpre1
          (by simp [nds1, Arg.before]) hwf1 (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        refine ⟨by simp [nds1] at h1; omega, h2, h3, ?_⟩
        rw [h4]
        have hnode_bit : ((Arg.node nds.size).val (getA (AIRLean.Symb.run envQ nds1.toList #[])) 1).getLsbD 0 = true ↔
            ((Arg.node p).val (getA (AIRLean.Symb.run envQ nds.toList #[])) 1).getLsbD 0 = true ∧
            (t.evalArg env 1 c.a).getLsbD 0 = true := by
          dsimp only [nds1]; rw [Array.toList_push, run_append_singleton]
          have hrun_sz : (AIRLean.Symb.run envQ nds.toList #[]).size = nds.size := by
            rw [run_size, Array.size_empty, Nat.zero_add, Array.length_toList]
          simp only [Arg.val]
          rw [getA_push_last _ _ hrun_sz]
          simp only [Node.sem, BitVec.setWidth_eq, BitVec.getLsbD_and, Bool.and_eq_true, hc_val_nds]
          rfl
        rw [hnode_bit, and_assoc]
        simp only [List.mem_cons, forall_eq_or_imp]
  obtain ⟨h1, h2, h3, h4⟩ := hgen cs.toList nodes0 (.imm 1) (Nat.le_refl _)
    (fun _ _ => rfl) rfl hnodes0_wf (fun _ hc => Array.mem_toList_iff.1 hc)
  refine ⟨h1, h2, h3, ?_⟩
  rw [h4]
  simp only [Arg.val, show (BitVec.ofNat 1 1).getLsbD 0 = true from rfl, true_and, Array.mem_toList_iff]

/-- **Well-formedness of `Tab.query`.** For any well-formed term table `t` and valid topological
cone `t.cone cs`, `(t.query cs).1` passes `Prog.wf`. -/
theorem tabQuery_wf {t : Tab} {cs : Array Tm} (hwf : t.WF) (hcone : ConeOK t cs (t.cone cs)) :
    (t.query cs).1.wf = true := by
  rw [tabQuery_unfold]
  obtain ⟨hsz, hnum, hnd_wf, _, _, heval⟩ := qStep_fold_spec hwf hcone
  let s := (t.cone cs).toList.foldl (qStep t) { num := {}, nodes := #[], ins := #[] }
  have hcs_bef : ∀ c, c ∈ cs → (reArg s.num c.a).before s.nodes.size = true := by
    intro c hc
    cases hca : c.a with
    | imm _ => rfl
    | node j =>
      obtain ⟨idx, hidx, hval⟩ := Array.getElem_of_mem (hcone.2.2.2 c hc j hca)
      have hg := hnum idx hidx
      rw [hval] at hg
      simp only [reArg, Arg.before, decide_eq_true_eq]
      rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hg]
      dsimp only [Option.getD]
      rw [hsz]
      exact hidx
  have hcs_val : ∀ c, c ∈ cs →
      ((reArg s.num c.a).val (getA (AIRLean.Symb.run (fun _ => 0) s.nodes.toList #[])) 1).getLsbD 0 =
        (t.evalArg (fun _ => 0) 1 c.a).getLsbD 0 := by
    intro c hc
    cases hca : c.a with
    | imm _ => rfl
    | node j =>
      obtain ⟨idx, hidx, hval⟩ := Array.getElem_of_mem (hcone.2.2.2 c hc j hca)
      have hg := hnum idx hidx
      rw [hval] at hg
      simp only [reArg, Tab.evalArg, Arg.val]
      rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hg]
      dsimp only [Option.getD]
      have hev := heval (fun _ => 0) idx hidx
      rw [hval] at hev
      rw [hev]
  obtain ⟨_, hacc_bef, h1_wf, _⟩ := conjStep_fold_spec hnd_wf hcs_bef (fun _ => 0) (fun _ => 0) hcs_val
  dsimp only
  rcases hfold : cs.toList.foldl (conjStep s.num) (s.nodes, .imm 1) with ⟨nodes1, acc⟩
  rw [hfold] at hacc_bef h1_wf
  unfold Prog.wf
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Array.size_push]
  refine ⟨fun k hk => ?_, ?_⟩
  · by_cases hlt : k < nodes1.size
    · have hget : (nodes1.push { op := .not, w := 1, a := acc })[k]! = nodes1[k] := by
        simp [Array.getElem!_eq_getD, Array.getD, Array.size_push, show k < nodes1.size + 1 by omega,
          Array.getElem_push_lt hlt]
      rw [hget]
      obtain ⟨h1, h2, h3, h4⟩ := h1_wf k hlt
      simp [h1, h2, h3, h4]
    · have heq : k = nodes1.size := by omega
      subst heq
      have hget : (nodes1.push { op := .not, w := 1, a := acc })[nodes1.size]! =
          { op := .not, w := 1, a := acc } := by
        simp [Array.getElem!_eq_getD, Array.getD, Array.size_push, Array.getElem_push_eq]
      rw [hget]
      dsimp only at hacc_bef
      exact ⟨⟨⟨hacc_bef, rfl⟩, rfl⟩, rfl⟩
  · simp [Arg.before]

/-- **Input-mapping specification of `Tab.query`.** `(t.query cs).2` records the exact bijection
between `.var` nodes in the renumbered query `Prog` and `.var` nodes in `t.cone cs`. -/
theorem tabQuery_ins_spec {t : Tab} {cs : Array Tm} (hwf : t.WF) (hcone : ConeOK t cs (t.cone cs)) :
    (∀ k v, (k, v) ∈ (t.query cs).2 →
      ∃ hk : k < (t.cone cs).size, (t.cone cs)[k] = v ∧ (t.nodes[v]!).op = .var) ∧
    (∀ idx (h : idx < (t.cone cs).size),
      (t.nodes[(t.cone cs)[idx]]!).op = .var → (idx, (t.cone cs)[idx]) ∈ (t.query cs).2) := by
  rw [tabQuery_unfold]
  obtain ⟨_, _, _, hins1, hins2, _⟩ := qStep_fold_spec hwf hcone
  exact ⟨hins1, hins2⟩

/-- **Exact semantic equivalence of `Tab.query`.** Under the lifted environment
`envQ k := env ((t.cone cs).getD k 0)`, the query program `(t.query cs).1` holds iff the conjunction
of `cs` is false in `t` under `env`. -/
theorem tabQuery_eval_iff {t : Tab} {cs : Array Tm} (hwf : t.WF) (hcone : ConeOK t cs (t.cone cs))
    (env : Nat → Nat) :
    let envQ := fun k => env ((t.cone cs).getD k 0)
    (t.query cs).1.holds envQ ↔ ¬ (∀ c, c ∈ cs → (t.evalArg env 1 c.a).getLsbD 0 = true) := by
  intro envQ
  rw [tabQuery_unfold]
  obtain ⟨hsz, hnum, hnd_wf, _, _, heval⟩ := qStep_fold_spec hwf hcone
  let s := (t.cone cs).toList.foldl (qStep t) { num := {}, nodes := #[], ins := #[] }
  have hcs_bef : ∀ c, c ∈ cs → (reArg s.num c.a).before s.nodes.size = true := by
    intro c hc
    cases hca : c.a with
    | imm _ => rfl
    | node j =>
      obtain ⟨idx, hidx, hval⟩ := Array.getElem_of_mem (hcone.2.2.2 c hc j hca)
      have hg := hnum idx hidx
      rw [hval] at hg
      simp only [reArg, Arg.before, decide_eq_true_eq]
      rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hg]
      dsimp only [Option.getD]
      rw [hsz]
      exact hidx
  have hcs_val : ∀ c, c ∈ cs →
      ((reArg s.num c.a).val (getA (AIRLean.Symb.run envQ s.nodes.toList #[])) 1).getLsbD 0 =
        (t.evalArg env 1 c.a).getLsbD 0 := by
    intro c hc
    cases hca : c.a with
    | imm _ => rfl
    | node j =>
      obtain ⟨idx, hidx, hval⟩ := Array.getElem_of_mem (hcone.2.2.2 c hc j hca)
      have hg := hnum idx hidx
      rw [hval] at hg
      simp only [reArg, Tab.evalArg, Arg.val]
      rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, hg]
      dsimp only [Option.getD]
      have hev := heval env idx hidx
      rw [hval] at hev
      rw [hev]
  obtain ⟨_, _, _, hconj⟩ := conjStep_fold_spec hnd_wf hcs_bef env envQ hcs_val
  dsimp only
  rcases hfold : cs.toList.foldl (conjStep s.num) (s.nodes, .imm 1) with ⟨nodes1, acc⟩
  rw [hfold] at hconj
  unfold Prog.holds Prog.goalBit Prog.vals
  dsimp only
  rw [Array.toList_push, run_append_singleton]
  have hrun_sz : (AIRLean.Symb.run envQ nodes1.toList #[]).size = nodes1.size := by
    rw [run_size, Array.size_empty, Nat.zero_add, Array.length_toList]
  have hsz_sub : (nodes1.push { op := .not, w := 1, a := acc }).size - 1 = nodes1.size := by
    simp
  rw [hsz_sub]
  simp only [Arg.val]
  rw [getA_push_last _ _ hrun_sz]
  simp only [Node.sem, BitVec.setWidth_eq, BitVec.getLsbD_not, Nat.zero_lt_one, decide_true,
    Bool.true_and, Bool.not_eq_true', Bool.eq_false_iff]
  exact not_congr hconj

/-- **End-to-end LRAT soundness of `Tab.query` (`Symb.Prog.holds_of_check_opt`).** If Lean's
verified LRAT checker accepts a proof for `(t.query cs).1.optProg.1.cnfS`, then no environment
satisfies every constraint in `cs`. -/
theorem tabQuery_unsat_of_check_opt {t : Tab} {cs : Array Tm} (hwf : t.WF)
    (hcone : ConeOK t cs (t.cone cs)) (proof : Array LRAT.IntAction)
    (hcheck : LRAT.check proof (t.query cs).1.optProg.1.cnfS = true) :
    ∀ env, ¬ (∀ c, c ∈ cs → (t.evalArg env 1 c.a).getLsbD 0 = true) := by
  have hall := Prog.holds_of_check_opt (t.query cs).1 (tabQuery_wf hwf hcone) proof hcheck
  intro env
  exact (tabQuery_eval_iff hwf hcone env).1 (hall (fun k => env ((t.cone cs).getD k 0)))

/-- **End-to-end constant-true short-circuit soundness of `Tab.query` (`Prog.holds_of_opt_imm`).** -/
theorem tabQuery_unsat_of_opt_imm {t : Tab} {cs : Array Tm} (hwf : t.WF)
    (hcone : ConeOK t cs (t.cone cs)) {v : Nat}
    (hrep : (t.query cs).1.optProg.1.goal.rep (t.query cs).1.optProg.1.simp.reps = .imm v)
    (hv : (v % 2 == 1) = true) :
    ∀ env, ¬ (∀ c, c ∈ cs → (t.evalArg env 1 c.a).getLsbD 0 = true) := by
  have hall := Prog.holds_of_opt_imm (t.query cs).1 (tabQuery_wf hwf hcone) hrep hv
  intro env
  exact (tabQuery_eval_iff hwf hcone env).1 (hall (fun k => env ((t.cone cs).getD k 0)))

/-- **Soundness of `Search.checkFault`'s entailment query.** If `nc` semantically negates `claim`
and Lean's LRAT checker accepts a proof for `(t.query (hyps.push nc)).1.optProg.1.cnfS`, then every
environment satisfying `hyps` also satisfies `claim`. -/
theorem tabQuery_implies_of_check_opt {t : Tab} {hyps : Array Tm} {claim nc : Tm}
    (hwf : t.WF) (hcone : ConeOK t (hyps.push nc) (t.cone (hyps.push nc)))
    (hneg : ∀ env, (t.evalArg env 1 nc.a).getLsbD 0 = !(t.evalArg env 1 claim.a).getLsbD 0)
    (proof : Array LRAT.IntAction)
    (hcheck : LRAT.check proof (t.query (hyps.push nc)).1.optProg.1.cnfS = true) :
    ∀ env, (∀ h, h ∈ hyps → (t.evalArg env 1 h.a).getLsbD 0 = true) →
      (t.evalArg env 1 claim.a).getLsbD 0 = true := by
  have hunsat := tabQuery_unsat_of_check_opt hwf hcone proof hcheck
  intro env hhyps
  cases hcl : (t.evalArg env 1 claim.a).getLsbD 0 with
  | true => rfl
  | false =>
    exfalso
    apply hunsat env
    intro c hc
    rcases Array.mem_push.1 hc with hh | rfl
    · exact hhyps c hh
    · rw [hneg env, hcl]; rfl

/-- **Soundness of `Tab.query` SAT counterexample models.** Whenever `(t.query cs).1.goalBit`
evaluates to `false` under the lifted environment `envQ` (as checked for `Symb.Answer.invalid`),
every constraint in `cs` holds in `t` under `env`. -/
theorem tabQuery_invalid_model_sound {t : Tab} {cs : Array Tm} (hwf : t.WF)
    (hcone : ConeOK t cs (t.cone cs)) (env : Nat → Nat)
    (hfalse : (t.query cs).1.goalBit (fun k => env ((t.cone cs).getD k 0)) = false) :
    ∀ c, c ∈ cs → (t.evalArg env 1 c.a).getLsbD 0 = true := by
  have hnot : ¬ (t.query cs).1.holds (fun k => env ((t.cone cs).getD k 0)) := by
    unfold Prog.holds; rw [hfalse]; exact Bool.false_ne_true
  have hiff := tabQuery_eval_iff hwf hcone env
  exact Classical.byContradiction fun h => hnot (hiff.2 h)

/-! ## Section 4: `undef-use`, `SVal`, private memory (`AMem.cut`), and vectors/aggregates -/

/-- **Soundness of `undef-use` (`unreachable`) checks.** When `Tab.query` + LRAT verification proves
that `hyps` entail the path condition `pc` (`hyps ⊢ pc`) and the prepared instruction at `(th.fn, th.pc)`
is `.fault .unreachable` at `line`, every environment satisfying `hyps` satisfies `pc` and concrete
`Eval.step` unconditionally stops with `.fault .unreachable line`. -/
theorem tabQuery_undef_use_sound {t : Tab} {hyps : Array Tm} {pc negPc : Tm}
    (hwf : t.WF) (hcone : ConeOK t (hyps.push negPc) (t.cone (hyps.push negPc)))
    (hneg : ∀ env, (t.evalArg env 1 negPc.a).getLsbD 0 = !(t.evalArg env 1 pc.a).getLsbD 0)
    (proof : Array LRAT.IntAction)
    (hcheck : LRAT.check proof (t.query (hyps.push negPc)).1.optProg.1.cnfS = true)
    {σ α : Type} (ops : Ops σ) (p : Eval.Prog) (hook : Eval.Hook α) (th : Thread) (m : σ) (hs : α)
    {line : Nat}
    (hins : ((p.fns.getD th.fn default).code.getD th.pc default).op = .fault .unreachable)
    (hline : ((p.fns.getD th.fn default).code.getD th.pc default).line = line) :
    (∀ env, (∀ h, h ∈ hyps → (t.evalArg env 1 h.a).getLsbD 0 = true) →
      (t.evalArg env 1 pc.a).getLsbD 0 = true) ∧
    Eval.step ops p hook th m hs =
      .stop (.fault .unreachable line) { th with steps := th.steps + 1 } m hs := by
  refine ⟨tabQuery_implies_of_check_opt hwf hcone hneg proof hcheck, ?_⟩
  rcases th with ⟨ctx, fi, pci, regs, allocs, rdst, stack, depth, steps, notes, pend⟩
  unfold Eval.step
  dsimp only
  generalize (p.fns.getD fi default).code.getD pci default = ins at hins hline ⊢
  obtain ⟨op, dst, l, note⟩ := ins
  simp only at hins hline
  subst hins; subst hline
  rfl

/-- **Soundness of Stage C's concrete integer comparisons (`Search.icmpC` ↔ `Sem.IntSpec.icmp`).** -/
theorem sval_icmpC_eq_intSpec (pred : IR.ICmp) {w : Nat} (x y : BitVec w) :
    Search.icmpC pred x.toNat y.toNat w = if IntSpec.icmp pred x y then 1 else 0 := by
  have hsx : sextInt x.toNat w = x.toInt := sx_eq_toInt x
  have hsy : sextInt y.toNat w = y.toInt := sx_eq_toInt y
  unfold Search.icmpC IntSpec.icmp
  cases pred with
  | eq =>
    by_cases h : x = y
    · simp [h]
    · have hne : x.toNat ≠ y.toNat := fun he => h (BitVec.eq_of_toNat_eq he)
      simp [h, hne]
  | ne =>
    by_cases h : x = y
    · simp [h]
    · have hne : x.toNat ≠ y.toNat := fun he => h (BitVec.eq_of_toNat_eq he)
      simp [h, hne]
  | ult => simp [BitVec.ult]
  | ule => simp [BitVec.ule]
  | ugt => simp [BitVec.ult]
  | uge => simp [BitVec.ule]
  | slt => simp [hsx, hsy, BitVec.slt]
  | sle => simp [hsx, hsy, BitVec.sle]
  | sgt => simp [hsx, hsy, BitVec.slt]
  | sge => simp [hsx, hsy, BitVec.sle]

/-- **Soundness of Stage C's concrete wrapping arithmetic (`Search.conc` ↔ `BitVec`).**
Covers the 11 integer binary operators `.add`, `.sub`, `.mul`, `.and`, `.or`, `.xor`, `.shl`,
`.lshr`, `.ashr`, `.udiv`, and `.urem` in `SVal.lean` under their non-UB preconditions (non-zero
divisor, shift amount `< w`); signed division/remainder (`.sdiv`, `.srem`) are handled separately. -/
theorem sval_conc_eq_bitvec {w : Nat} (hw : 0 < w) (x y : BitVec w) :
    Search.conc .add x.toNat y.toNat w = (x + y).toNat ∧
    Search.conc .sub x.toNat y.toNat w = (x - y).toNat ∧
    Search.conc .mul x.toNat y.toNat w = (x * y).toNat ∧
    Search.conc .and x.toNat y.toNat w = (x &&& y).toNat ∧
    Search.conc .or x.toNat y.toNat w = (x ||| y).toNat ∧
    Search.conc .xor x.toNat y.toNat w = (x ^^^ y).toNat ∧
    (y.toNat < w → Search.conc .shl x.toNat y.toNat w = (x <<< y).toNat) ∧
    (y.toNat < w → Search.conc .lshr x.toNat y.toNat w = (x >>> y).toNat) ∧
    (y.toNat < w → Search.conc .ashr x.toNat y.toNat w = (x.sshiftRight y.toNat).toNat) ∧
    (y ≠ 0#w → Search.conc .udiv x.toNat y.toNat w = (x / y).toNat) ∧
    (y ≠ 0#w → Search.conc .urem x.toNat y.toNat w = (x % y).toNat) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Search.conc, BitVec.toNat_add]
  · dsimp only [Search.conc, toU]
    rw [BitVec.toNat_sub]
    have hy := y.isLt
    have hx := x.isLt
    have hpos : (0 : Int) < (2 ^ w : Nat) := Int.natCast_pos.2 (Nat.two_pow_pos w)
    have hcast : ((2 ^ w : Nat) : Int) = (2 ^ w : Int) := by simp
    have heq : ((x.toNat : Int) - (y.toNat : Int)) % (2 ^ w : Int) =
        (((2 ^ w - y.toNat + x.toNat : Nat) : Int)) % (2 ^ w : Int) := by
      have hadd : ((2 ^ w - y.toNat + x.toNat : Nat) : Int) =
          ((x.toNat : Int) - (y.toNat : Int)) + (2 ^ w : Int) := by omega
      rw [hadd, Int.add_emod_right]
    rw [heq, ← hcast, ← Int.natCast_emod, Int.toNat_natCast]
  · simp [Search.conc, BitVec.toNat_mul]
  · simp [Search.conc, BitVec.toNat_and]
  · simp [Search.conc, BitVec.toNat_or]
  · simp [Search.conc, BitVec.toNat_xor]
  · intro hlt; simp [Search.conc, hlt, BitVec.toNat_shiftLeft]
  · intro hlt; simp [Search.conc, hlt, BitVec.toNat_ushiftRight]
  · intro hlt
    unfold Search.conc
    simp only [hlt, ↓reduceIte]
    have hmin : min y.toNat w = y.toNat := Nat.min_eq_left (by omega)
    have h := ashr_toNat_eq hw x y
    rw [hmin] at h
    exact h
  · intro hne
    have hyn : y.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq (by simpa using h))
    simp [Search.conc, hyn, BitVec.toNat_udiv]
  · intro hne
    have hyn : y.toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq (by simpa using h))
    simp [Search.conc, hyn, BitVec.toNat_umod]

/-! ### Private memory (`AMem.cut`) byte-level soundness -/

private def cutCellStep (lo hi : Int) (cells : Std.HashMap Int Cell) (p : Int × Cell) :
    Std.HashMap Int Cell :=
  if p.1 < hi && p.1 + p.2.n > lo then cells.erase p.1 else cells

private theorem cutCellStep_forIn (lo hi : Int) (xs : List (Int × Cell))
    (cur : Std.HashMap Int Cell) :
    (forIn (m := Id) xs cur fun (o, c) cells =>
      if o < hi && o + c.n > lo then pure (ForInStep.yield (cells.erase o))
      else pure (ForInStep.yield cells)) =
    xs.foldl (cutCellStep lo hi) cur := by
  induction xs generalizing cur with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨o, c⟩
    simp only [List.forIn_cons, List.foldl_cons, cutCellStep, pure, bind, Id.run]
    by_cases h : (decide (o < hi) && decide (o + c.n > lo)) = true
    · simp only [h, ↓reduceIte]; exact ih _
    · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact ih _

private theorem amem_cut_cells_fold (lo hi : Int) (xs : List (Int × Cell))
    (cur : Std.HashMap Int Cell) (o : Int) :
    ((∃ c, (o, c) ∈ xs ∧ o < hi ∧ o + c.n > lo) →
      (xs.foldl (cutCellStep lo hi) cur).get? o = none) ∧
    ((¬ ∃ c, (o, c) ∈ xs ∧ o < hi ∧ o + c.n > lo) →
      (xs.foldl (cutCellStep lo hi) cur).get? o = cur.get? o) := by
  induction xs generalizing cur with
  | nil => exact ⟨fun ⟨_, hm, _⟩ => by simp at hm, fun _ => rfl⟩
  | cons p tl ih =>
    rcases p with ⟨qo, qc⟩
    dsimp only [List.foldl_cons]
    obtain ⟨ih1, ih2⟩ := ih (cutCellStep lo hi cur (qo, qc))
    refine ⟨?_, ?_⟩
    · rintro ⟨c, hm, h1, h2⟩
      by_cases htl : ∃ c', (o, c') ∈ tl ∧ o < hi ∧ o + c'.n > lo
      · exact ih1 htl
      · rw [ih2 htl]
        rcases List.mem_cons.1 hm with hpair | hmem
        · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          unfold cutCellStep
          simp only [h1, h2, decide_true, Bool.and_self, ↓reduceIte,
            Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_erase_self]
        · exact absurd ⟨c, hmem, h1, h2⟩ htl
    · intro hno
      have htl : ¬ ∃ c', (o, c') ∈ tl ∧ o < hi ∧ o + c'.n > lo :=
        fun ⟨c', hm', h1, h2⟩ => hno ⟨c', List.mem_cons_of_mem _ hm', h1, h2⟩
      rw [ih2 htl]
      unfold cutCellStep
      dsimp only
      by_cases hcond : qo < hi ∧ qo + qc.n > lo
      · simp only [hcond.1, hcond.2, decide_true, Bool.and_self, ↓reduceIte]
        have hne : qo ≠ o := fun heq => by subst heq; exact hno ⟨qc, List.mem_cons_self .., hcond⟩
        simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_erase,
          beq_eq_false_iff_ne.2 hne, Bool.false_eq_true, ↓reduceIte]
      · have hf : (decide (qo < hi) && decide (qo + qc.n > lo)) = false := by
          cases h1 : decide (qo < hi) <;> cases h2 : decide (qo + qc.n > lo)
          · rfl
          · rfl
          · rfl
          · exact absurd ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩ hcond
        simp only [hf, Bool.false_eq_true, ↓reduceIte]

/-- **Soundness of private-memory cell invalidation (`AMem.cut`).** Every cell whose byte span
`[o, o + c.n)` overlaps `[lo, hi)` is erased, and every disjoint cell is preserved unchanged. -/
theorem amem_cut_cells_spec (m : AMem) (lo hi o : Int) :
    (m.cut lo hi).cells.get? o =
      match m.cells.get? o with
      | some c => if o < hi ∧ o + c.n > lo then none else some c
      | none => none := by
  have hcells_eq : (m.cut lo hi).cells = m.cells.toList.foldl (cutCellStep lo hi) m.cells := by
    unfold AMem.cut
    dsimp only [Id.run, pure, bind]
    exact cutCellStep_forIn lo hi m.cells.toList m.cells
  rw [hcells_eq]
  obtain ⟨h1, h2⟩ := amem_cut_cells_fold lo hi m.cells.toList m.cells o
  cases hg : m.cells.get? o with
  | none =>
    have hno : ¬ ∃ c, (o, c) ∈ m.cells.toList ∧ o < hi ∧ o + c.n > lo := by
      rintro ⟨c, hm, _, _⟩
      have hget := Std.HashMap.mem_toList_iff_getElem?_eq_some.1 hm
      rw [← Std.HashMap.get?_eq_getElem?, hg] at hget
      cases hget
    rw [h2 hno, hg]
  | some c =>
    have hmem : (o, c) ∈ m.cells.toList :=
      Std.HashMap.mem_toList_iff_getElem?_eq_some.2 (by rwa [← Std.HashMap.get?_eq_getElem?])
    by_cases hov : o < hi ∧ o + c.n > lo
    · simp only [hov, ↓reduceIte]
      exact h1 ⟨c, hmem, hov⟩
    · simp only [hov, ↓reduceIte]
      have hno : ¬ ∃ c', (o, c') ∈ m.cells.toList ∧ o < hi ∧ o + c'.n > lo := by
        rintro ⟨c', hm', ha, hb⟩
        have hget := Std.HashMap.mem_toList_iff_getElem?_eq_some.1 hm'
        rw [← Std.HashMap.get?_eq_getElem?, hg] at hget
        cases hget; exact hov ⟨ha, hb⟩
      rw [h2 hno, hg]

private def cutFillStep (lo hi : Int) (nf : Array (Int × Int × Nat)) (f : Int × Int × Nat) :
    Array (Int × Int × Nat) :=
  let (a, b, v) := f
  if b ≤ lo || a ≥ hi then nf.push (a, b, v)
  else
    let nf := if a < lo then nf.push (a, lo, v) else nf
    if b > hi then nf.push (hi, b, v) else nf

private theorem cutFillStep_forIn (lo hi : Int) (xs : List (Int × Int × Nat))
    (acc : Array (Int × Int × Nat)) :
    (forIn (m := Id) xs acc fun (a, b, v) nf =>
      if b ≤ lo || a ≥ hi then pure (ForInStep.yield (nf.push (a, b, v)))
      else
        if a < lo then
          if b > hi then pure (ForInStep.yield ((nf.push (a, lo, v)).push (hi, b, v)))
          else pure (ForInStep.yield (nf.push (a, lo, v)))
        else
          if b > hi then pure (ForInStep.yield (nf.push (hi, b, v)))
          else pure (ForInStep.yield nf)) =
    xs.foldl (cutFillStep lo hi) acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons f tl ih =>
    rcases f with ⟨a, b, v⟩
    simp only [List.forIn_cons, List.foldl_cons, cutFillStep, pure, bind, Id.run]
    by_cases h1 : (decide (b ≤ lo) || decide (a ≥ hi)) = true
    · simp only [h1, ↓reduceIte]; exact ih _
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : a < lo <;> by_cases h3 : b > hi <;> simp only [h2, h3, ↓reduceIte] <;> exact ih _

/-- **Soundness of private-memory fill interval trimming (`AMem.cut`).** For every byte offset `x`
and fill byte `v`, `x` is covered by a fill `(a, b, v)` after `m.cut lo hi` iff `x ∉ [lo, hi)` and
`x` was covered by a fill `(a, b, v)` in `m`. -/
theorem amem_cut_fills_spec (m : AMem) (lo hi x : Int) (v : Nat) :
    (∃ a b, (a, b, v) ∈ (m.cut lo hi).fills ∧ a ≤ x ∧ x < b) ↔
    (¬ (lo ≤ x ∧ x < hi) ∧ ∃ a b, (a, b, v) ∈ m.fills ∧ a ≤ x ∧ x < b) := by
  have hfills_eq : (m.cut lo hi).fills = m.fills.toList.foldl (cutFillStep lo hi) #[] := by
    unfold AMem.cut
    dsimp only [Id.run, pure, bind]
    rw [← Array.forIn_toList]
    exact cutFillStep_forIn lo hi m.fills.toList #[]
  rw [hfills_eq]
  suffices hgen : ∀ (xs : List (Int × Int × Nat)) (acc : Array (Int × Int × Nat)),
      (∃ a b, (a, b, v) ∈ xs.foldl (cutFillStep lo hi) acc ∧ a ≤ x ∧ x < b) ↔
      ((∃ a b, (a, b, v) ∈ acc ∧ a ≤ x ∧ x < b) ∨
       (¬ (lo ≤ x ∧ x < hi) ∧ ∃ a b, (a, b, v) ∈ xs ∧ a ≤ x ∧ x < b)) by
    have hf := hgen m.fills.toList #[]
    simp only [Array.not_mem_empty, false_and, exists_false, false_or, Array.mem_toList_iff] at hf
    exact hf
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons f tl ih =>
    intro acc
    rcases f with ⟨fa, fb, fv⟩
    dsimp only [List.foldl_cons]
    rw [ih]
    have hstep : (∃ a b, (a, b, v) ∈ cutFillStep lo hi acc (fa, fb, fv) ∧ a ≤ x ∧ x < b) ↔
        ((∃ a b, (a, b, v) ∈ acc ∧ a ≤ x ∧ x < b) ∨
         (¬ (lo ≤ x ∧ x < hi) ∧ fv = v ∧ fa ≤ x ∧ x < fb)) := by
      unfold cutFillStep
      dsimp only
      by_cases hdisj : fb ≤ lo ∨ fa ≥ hi
      · have hb : (decide (fb ≤ lo) || decide (fa ≥ hi)) = true := by
          rcases hdisj with h1 | h2
          · simp [h1]
          · simp [h2]
        simp only [hb, ↓reduceIte]
        constructor
        · rintro ⟨a, b, hm, h1, h2⟩
          rcases Array.mem_push.1 hm with hacc | hpair
          · exact .inl ⟨a, b, hacc, h1, h2⟩
          · rcases Prod.mk.inj hpair with ⟨rfl, hpair2⟩
            rcases Prod.mk.inj hpair2 with ⟨rfl, rfl⟩
            exact .inr ⟨by omega, rfl, h1, h2⟩
        · rintro (⟨a, b, hacc, h1, h2⟩ | ⟨_, rfl, h1, h2⟩)
          · exact ⟨a, b, Array.mem_push.2 (.inl hacc), h1, h2⟩
          · exact ⟨fa, fb, Array.mem_push.2 (.inr rfl), h1, h2⟩
      · have hb : (decide (fb ≤ lo) || decide (fa ≥ hi)) = false := by
          have h1 : ¬ (fb ≤ lo) := fun h => hdisj (.inl h)
          have h2 : ¬ (fa ≥ hi) := fun h => hdisj (.inr h)
          simp [h1, h2]
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        by_cases hleft : fa < lo <;> by_cases hright : fb > hi <;>
          simp only [hleft, hright, ↓reduceIte]
        · constructor
          · rintro ⟨a, b, hm, h1, h2⟩
            rcases Array.mem_push.1 hm with hm1 | hpair
            · rcases Array.mem_push.1 hm1 with hacc | hpair2
              · exact .inl ⟨a, b, hacc, h1, h2⟩
              · rcases Prod.mk.inj hpair2 with ⟨rfl, hpair3⟩
                rcases Prod.mk.inj hpair3 with ⟨rfl, rfl⟩
                exact .inr ⟨by omega, rfl, by omega, by omega⟩
            · rcases Prod.mk.inj hpair with ⟨rfl, hpair3⟩
              rcases Prod.mk.inj hpair3 with ⟨rfl, rfl⟩
              exact .inr ⟨by omega, rfl, by omega, by omega⟩
          · rintro (⟨a, b, hacc, h1, h2⟩ | ⟨hnot, rfl, h1, h2⟩)
            · exact ⟨a, b, Array.mem_push.2 (.inl (Array.mem_push.2 (.inl hacc))), h1, h2⟩
            · by_cases hxl : x < lo
              · exact ⟨fa, lo, Array.mem_push.2 (.inl (Array.mem_push.2 (.inr rfl))), h1, hxl⟩
              · exact ⟨hi, fb, Array.mem_push.2 (.inr rfl), by omega, h2⟩
        · constructor
          · rintro ⟨a, b, hm, h1, h2⟩
            rcases Array.mem_push.1 hm with hacc | hpair
            · exact .inl ⟨a, b, hacc, h1, h2⟩
            · rcases Prod.mk.inj hpair with ⟨rfl, hpair3⟩
              rcases Prod.mk.inj hpair3 with ⟨rfl, rfl⟩
              exact .inr ⟨by omega, rfl, by omega, by omega⟩
          · rintro (⟨a, b, hacc, h1, h2⟩ | ⟨hnot, rfl, h1, h2⟩)
            · exact ⟨a, b, Array.mem_push.2 (.inl hacc), h1, h2⟩
            · exact ⟨fa, lo, Array.mem_push.2 (.inr rfl), h1, by omega⟩
        · constructor
          · rintro ⟨a, b, hm, h1, h2⟩
            rcases Array.mem_push.1 hm with hacc | hpair
            · exact .inl ⟨a, b, hacc, h1, h2⟩
            · rcases Prod.mk.inj hpair with ⟨rfl, hpair3⟩
              rcases Prod.mk.inj hpair3 with ⟨rfl, rfl⟩
              exact .inr ⟨by omega, rfl, by omega, by omega⟩
          · rintro (⟨a, b, hacc, h1, h2⟩ | ⟨hnot, rfl, h1, h2⟩)
            · exact ⟨a, b, Array.mem_push.2 (.inl hacc), h1, h2⟩
            · exact ⟨hi, fb, Array.mem_push.2 (.inr rfl), by omega, h2⟩
        · constructor
          · rintro ⟨a, b, hacc, h1, h2⟩; exact .inl ⟨a, b, hacc, h1, h2⟩
          · rintro (⟨a, b, hacc, h1, h2⟩ | ⟨hnot, rfl, h1, h2⟩)
            · exact ⟨a, b, hacc, h1, h2⟩
            · omega
    rw [hstep]
    constructor
    · rintro ((hacc | ⟨hnot, rfl, h1, h2⟩) | ⟨hnot, a, b, hm, h1, h2⟩)
      · exact .inl hacc
      · exact .inr ⟨hnot, fa, fb, List.mem_cons_self .., h1, h2⟩
      · exact .inr ⟨hnot, a, b, List.mem_cons_of_mem _ hm, h1, h2⟩
    · rintro (hacc | ⟨hnot, a, b, hm, h1, h2⟩)
      · exact .inl (.inl hacc)
      · rcases List.mem_cons.1 hm with hpair | htl
        · rcases Prod.mk.inj hpair with ⟨rfl, hpair2⟩
          rcases Prod.mk.inj hpair2 with ⟨rfl, rfl⟩
          exact .inl (.inr ⟨hnot, rfl, h1, h2⟩)
        · exact .inr ⟨hnot, a, b, htl, h1, h2⟩

/-! ### Vector and aggregate operations (`insPath`, `extractvalue`, `extractelement`, `insertelement`) -/

/-- Structural correspondence between a concrete Stage C value (`SV`) and an evaluator value
(`Sem.Val`) for scalars, vectors, and aggregates. -/
inductive SVRel : SV → Val → Prop where
  | int {w : Nat} {b : UInt64} : SVRel (.i b.toNat) (.int w b)
  | flt {k : FKind} {b : UInt64} : SVRel (.f k b) (.flt k b)
  | ptr {as : Nat} {p : Ptr} : SVRel (.p p.alloc (.i (toU p.off 64))) (.ptr as p)
  | vec {ses : Array SV} {ves : Array Val}
      (hsz : ses.size = ves.size)
      (helem : ∀ i (h : i < ses.size), SVRel ses[i] (ves[i]'(by omega))) :
      SVRel (.t ses) (.vec ves)
  | agg {ses : Array SV} {ves : Array Val}
      (hsz : ses.size = ves.size)
      (helem : ∀ i (h : i < ses.size), SVRel ses[i] (ves[i]'(by omega))) :
      SVRel (.t ses) (.agg ves)

/-- **Soundness of Stage C's `insPath` against `Sem.Eval.insertVal`.** Updating a nested aggregate
along `path` in `Search.insPath` preserves `SVRel` whenever `Eval.insertVal` succeeds. -/
theorem insPath_sound : ∀ (path : List Nat) (agg : SV) (vagg : Val) (elem : SV) (velem vout : Val),
    SVRel agg vagg → SVRel elem velem →
    Eval.insertVal vagg path velem = .ok vout →
    SVRel (Search.insPath agg path elem) vout
  | [], _, _, _, _, _, _, he, hins => by
    simp only [Eval.insertVal, pure, Except.pure, Except.ok.injEq] at hins
    subst hins; exact he
  | k :: rest, agg, vagg, elem, velem, vout, hagg, he, hins => by
    cases hagg with
    | int | flt | ptr | vec _ _ => simp [Eval.insertVal, throw, throwThe, MonadExceptOf.throw] at hins
    | agg hsz helem =>
      rename_i ses ves
      unfold Eval.insertVal at hins
      by_cases hk : k < ves.size
      · simp only [hk, ↓reduceDIte] at hins
        cases hsub : Eval.insertVal ves[k] rest velem with
        | error e => rw [hsub] at hins; cases hins
        | ok x =>
          rw [hsub] at hins
          simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hins
          subst hins
          have hk' : k < ses.size := by omega
          have hsub_rel : SVRel (Search.insPath (ses.getD k .none) rest elem) x := by
            simp only [Array.getD, hk', ↓reduceDIte]
            exact insPath_sound rest ses[k] ves[k] elem velem x (helem k hk') he hsub
          unfold Search.insPath
          refine SVRel.agg (by simp [hsz]) fun i hi => ?_
          have hi' : i < ses.size := by simp at hi; exact hi
          by_cases hik : i = k
          · subst hik
            simp only [Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds_self, Array.getElem_set_self]
            exact hsub_rel
          · simp only [Array.set!_eq_setIfInBounds]
            rw [Array.getElem_setIfInBounds_ne (by omega) (Ne.symm hik),
                Array.getElem_set_ne (by omega) (by omega) (Ne.symm hik)]
            exact helem i hi'
      · simp only [hk, ↓reduceDIte, throw, throwThe, MonadExceptOf.throw] at hins
        cases hins

/-- Executable `extractvalue` loop of `Symb/Exec.lean` (lines 1156-1158). -/
def extractPath (a : SV) (path : List Nat) : SV :=
  path.foldl (fun x k => match x with | .t es => es.getD k .none | _ => .none) a

/-- **Soundness of Stage C's `extractvalue` path traversal against `Sem.Eval.extractVal`.** -/
theorem extractVal_sound : ∀ (path : List Nat) (agg : SV) (vagg vout : Val),
    SVRel agg vagg →
    Eval.extractVal vagg path = .ok vout →
    SVRel (extractPath agg path) vout
  | [], _, _, _, hagg, hext => by
    simp only [Eval.extractVal, pure, Except.pure, Except.ok.injEq] at hext
    subst hext; exact hagg
  | k :: rest, agg, vagg, vout, hagg, hext => by
    cases hagg with
    | int | flt | ptr | vec _ _ => simp [Eval.extractVal, throw, throwThe, MonadExceptOf.throw] at hext
    | agg hsz helem =>
      rename_i ses ves
      unfold Eval.extractVal at hext
      by_cases hk : k < ves.size
      · simp only [hk, ↓reduceDIte] at hext
        have hk' : k < ses.size := by omega
        unfold extractPath
        simp only [List.foldl_cons, Array.getD, hk', ↓reduceDIte]
        exact extractVal_sound rest ses[k] ves[k] vout (helem k hk') hext
      · simp only [hk, ↓reduceDIte, throw, throwThe, MonadExceptOf.throw] at hext
        cases hext

/-- **Soundness of concrete vector `extractelement` and `insertelement` (`Symb/Exec.lean` lines
1120 and 1142).** For any vector `(.t ses)` related to `(.vec ves)` and in-bounds lane `idx`,
lane extraction and lane insertion preserve `SVRel`. -/
theorem vec_extract_insert_sound {ses : Array SV} {ves : Array Val}
    (hvec : SVRel (.t ses) (.vec ves)) {idx : Nat} (hidx : idx < ves.size)
    {elem : SV} {velem : Val} (he : SVRel elem velem) :
    SVRel (ses[idx]'(by cases hvec with | vec hsz _ => omega)) ves[idx] ∧
    SVRel (.t (ses.set! idx elem)) (.vec (ves.set idx velem)) := by
  cases hvec with
  | vec hsz helem =>
    have hidx' : idx < ses.size := by omega
    refine ⟨helem idx hidx', SVRel.vec (by simp [hsz]) fun i hi => ?_⟩
    have hi' : i < ses.size := by simp at hi; exact hi
    by_cases heq : i = idx
    · subst heq
      simp only [Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds_self, Array.getElem_set_self]
      exact he
    · simp only [Array.set!_eq_setIfInBounds]
      rw [Array.getElem_setIfInBounds_ne (by omega) (Ne.symm heq),
          Array.getElem_set_ne (by omega) (by omega) (Ne.symm heq)]
      exact helem i hi'

/-! ## Section 5: Total cone builder, executable `ConeOK` checker, and builder-rule soundness -/

/-- Mark a node operand in a boolean reachability array. -/
def markArg (need : Array Bool) : Arg → Array Bool
  | .node i => need.setIfInBounds i true
  | .imm _ => need

/-- Mark the operand dependencies of node `k` if `k` is currently marked. -/
def markNode (nodes : Array Node) (need : Array Bool) (k : Nat) : Array Bool :=
  if need.getD k false then
    let n := nodes[k]!
    let need := if n.op == .var then need else markArg need n.a
    markArg (markArg need n.b) n.c
  else need

/-- Structural top-down backward pass over `0 ..< m` marking all transitive operand dependencies. -/
def markDown (nodes : Array Node) : Nat → Array Bool → Array Bool
  | 0, need => need
  | k + 1, need => markDown nodes k (markNode nodes need k)

/-- Collect all marked indices in strictly increasing order. -/
def collectMarked (need : Array Bool) : Array Nat :=
  ((List.range need.size).filter (fun i => need.getD i false)).toArray

/-- **Total topological cone builder** (structural on `t.nodes.size`, fail-closed, no `while` or
`qsort`). For any well-formed `Tab`, produces a strictly increasing, dependency-closed cone
containing every root in `cs`. -/
def coneTotal (t : Tab) (cs : Array Tm) : Array Nat :=
  let init := cs.toList.foldl (fun acc c => markArg acc c.a) (Array.replicate t.nodes.size false)
  collectMarked (markDown t.nodes t.nodes.size init)

private theorem size_markArg (need : Array Bool) (a : Arg) :
    (markArg need a).size = need.size := by
  cases a with
  | imm _ => rfl
  | node i => exact Array.size_setIfInBounds

private theorem getD_markArg (need : Array Bool) (a : Arg) (i : Nat) :
    (markArg need a).getD i false =
      match a with
      | .node j => if j = i ∧ j < need.size then true else need.getD i false
      | .imm _ => need.getD i false := by
  cases a with
  | imm _ => rfl
  | node j =>
    simp only [markArg, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
    by_cases hji : j = i
    · subst hji
      by_cases hlt : j < need.size
      · simp [hlt]
      · simp [hlt]
    · simp [hji]

private theorem markArg_mono {need : Array Bool} {a : Arg} {i : Nat}
    (h : need.getD i false = true) : (markArg need a).getD i false = true := by
  rw [getD_markArg]
  cases a with
  | imm _ => exact h
  | node j => simp [h]

private theorem markArg_self {need : Array Bool} {j : Nat} (hj : j < need.size) :
    (markArg need (.node j)).getD j false = true := by
  rw [getD_markArg]; simp [hj]

private theorem markArg_ge {need : Array Bool} {a : Arg} {k i : Nat}
    (hb : a.before k = true) (hki : k ≤ i) :
    (markArg need a).getD i false = need.getD i false := by
  rw [getD_markArg]
  cases a with
  | imm _ => rfl
  | node j =>
    simp only [Arg.before, decide_eq_true_eq] at hb
    have hne : ¬ (j = i ∧ j < need.size) := fun h => by omega
    simp [hne]

private theorem size_markNode (nodes : Array Node) (need : Array Bool) (k : Nat) :
    (markNode nodes need k).size = need.size := by
  unfold markNode
  split
  · dsimp only
    rw [size_markArg, size_markArg]
    split <;> simp [size_markArg]
  · rfl

private theorem markNode_mono {nodes : Array Node} {need : Array Bool} {k i : Nat}
    (h : need.getD i false = true) : (markNode nodes need k).getD i false = true := by
  unfold markNode
  split
  · dsimp only
    apply markArg_mono
    apply markArg_mono
    split
    · exact h
    · exact markArg_mono h
  · exact h

private theorem markNode_ge {t : Tab} (hwf : t.WF) {need : Array Bool} {k i : Nat}
    (hk : k < t.nodes.size) (hki : k ≤ i) :
    (markNode t.nodes need k).getD i false = need.getD i false := by
  unfold markNode
  split
  · dsimp only
    have hget : t.nodes[k]! = t.nodes[k] := by simp [hk]
    obtain ⟨ha, hb, hc, _⟩ := hwf.1 k hk
    rw [hget, markArg_ge hc hki, markArg_ge hb hki]
    split
    · rfl
    · exact markArg_ge ha hki
  · rfl

private theorem size_markDown (nodes : Array Node) : ∀ (m : Nat) (need : Array Bool),
    (markDown nodes m need).size = need.size
  | 0, _ => rfl
  | m + 1, need => (size_markDown nodes m _).trans (size_markNode nodes need m)

private theorem markDown_mono (nodes : Array Node) : ∀ (m : Nat) {need : Array Bool} {i : Nat},
    need.getD i false = true → (markDown nodes m need).getD i false = true
  | 0, _, _, h => h
  | m + 1, _, _, h => markDown_mono nodes m (markNode_mono h)

private theorem markDown_ge {t : Tab} (hwf : t.WF) :
    ∀ (m : Nat), m ≤ t.nodes.size → ∀ (need : Array Bool) {i : Nat}, m ≤ i →
      (markDown t.nodes m need).getD i false = need.getD i false
  | 0, _, _, _, _ => rfl
  | m + 1, hm, need, i, hmi => by
    unfold markDown
    rw [markDown_ge hwf m (by omega) _ (by omega)]
    exact markNode_ge hwf (by omega) (by omega)

private theorem markDown_closed {t : Tab} (hwf : t.WF) :
    ∀ (m : Nat), m ≤ t.nodes.size → ∀ (need : Array Bool), need.size = t.nodes.size →
      ∀ {i : Nat}, i < m → (markDown t.nodes m need).getD i false = true →
        let n := t.nodes[i]!
        (n.op ≠ .var → ∀ j, n.a = .node j → (markDown t.nodes m need).getD j false = true) ∧
        (∀ j, n.b = .node j → (markDown t.nodes m need).getD j false = true) ∧
        (∀ j, n.c = .node j → (markDown t.nodes m need).getD j false = true)
  | 0, _, _, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | m + 1, hm, need, hsz, i, hi, hmark => by
    unfold markDown at hmark ⊢
    by_cases hlt : i < m
    · exact markDown_closed hwf m (by omega) (markNode t.nodes need m)
        ((size_markNode t.nodes need m).trans hsz) hlt hmark
    · have him : i = m := by omega
      subst i
      have hmid : (markNode t.nodes need m).getD m false = true := by
        rwa [markDown_ge hwf m (by omega) _ (Nat.le_refl m)] at hmark
      have hpre : need.getD m false = true := by
        rwa [markNode_ge hwf (by omega) (Nat.le_refl m)] at hmid
      have hget : t.nodes[m]! = t.nodes[m] := by simp [show m < t.nodes.size by omega]
      obtain ⟨ha, hb, hc, _⟩ := hwf.1 m (by omega)
      have hmn : markNode t.nodes need m =
          markArg (markArg (if t.nodes[m].op == .var then need else markArg need t.nodes[m].a) t.nodes[m].b)
            t.nodes[m].c := by
        unfold markNode; simp only [hpre, ↓reduceIte, hget]
      refine ⟨?_, ?_, ?_⟩
      · intro hnv j hja
        rw [hget] at hnv hja
        have hjlt : j < m := by rw [hja] at ha; simpa [Arg.before] using ha
        apply markDown_mono
        rw [hmn]
        apply markArg_mono
        apply markArg_mono
        simp only [beq_eq_false_iff_ne.2 hnv, Bool.false_eq_true, ↓reduceIte, hja]
        exact markArg_self (by omega)
      · intro j hjb
        rw [hget] at hjb
        have hjlt : j < m := by rw [hjb] at hb; simpa [Arg.before] using hb
        apply markDown_mono
        rw [hmn]
        apply markArg_mono
        rw [hjb]
        apply markArg_self
        split
        · omega
        · rw [size_markArg]; omega
      · intro j hjc
        rw [hget] at hjc
        have hjlt : j < m := by rw [hjc] at hc; simpa [Arg.before] using hc
        apply markDown_mono
        rw [hmn, hjc]
        apply markArg_self
        rw [size_markArg]
        split
        · omega
        · rw [size_markArg]; omega

private theorem foldl_markArg_spec (cs : List Tm) (init : Array Bool) :
    (cs.foldl (fun acc c => markArg acc c.a) init).size = init.size ∧
    (∀ i, init.getD i false = true → (cs.foldl (fun acc c => markArg acc c.a) init).getD i false = true) ∧
    (∀ c ∈ cs, ∀ j, c.a = .node j → j < init.size →
      (cs.foldl (fun acc c => markArg acc c.a) init).getD j false = true) := by
  induction cs generalizing init with
  | nil => exact ⟨rfl, fun _ h => h, fun _ hm => nomatch hm⟩
  | cons c tl ih =>
    simp only [List.foldl_cons]
    obtain ⟨hsz, hmono, hmem⟩ := ih (markArg init c.a)
    refine ⟨hsz.trans (size_markArg init c.a), fun i hi => hmono i (markArg_mono hi), fun c' hc' j hj hlt => ?_⟩
    rcases List.mem_cons.1 hc' with rfl | htl
    · exact hmono j (by rw [hj]; exact markArg_self hlt)
    · exact hmem c' htl j hj (by rw [size_markArg]; exact hlt)

private theorem pairwise_getElem_lt : ∀ {l : List Nat}, l.Pairwise (· < ·) →
    ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length), i < j → l[i] < l[j]
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | a :: tl, hpw, i, j, hi, hj, hij => by
    rw [List.pairwise_cons] at hpw
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        have hj' : j' < tl.length := by simpa using hj
        exact hpw.1 tl[j'] (List.getElem_mem hj')
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' => exact pairwise_getElem_lt hpw.2 (by simpa using hi) (by simpa using hj) (by omega)

private theorem mem_collectMarked_iff (need : Array Bool) (j : Nat) :
    j ∈ collectMarked need ↔ j < need.size ∧ need.getD j false = true := by
  unfold collectMarked
  rw [← Array.mem_toList_iff, List.toList_toArray, List.mem_filter, List.mem_range]

/-- **Total topological cone soundness (`ConeOK`).** For any well-formed `Tab` and root terms
`cs` referencing existing nodes, `coneTotal t cs` satisfies `ConeOK t cs (coneTotal t cs)`. -/
theorem coneTotal_ok {t : Tab} (hwf : t.WF) (cs : Array Tm)
    (hcs : ∀ c, c ∈ cs → c.a.before t.nodes.size = true) :
    ConeOK t cs (coneTotal t cs) := by
  unfold coneTotal
  dsimp only
  let init := cs.toList.foldl (fun acc c => markArg acc c.a) (Array.replicate t.nodes.size false)
  let marked := markDown t.nodes t.nodes.size init
  change ConeOK t cs (collectMarked marked)
  have hinit := foldl_markArg_spec cs.toList (Array.replicate t.nodes.size false)
  have hinit_sz : init.size = t.nodes.size := by
    simpa [init, Array.size_replicate] using hinit.1
  have hmarked_sz : marked.size = t.nodes.size := (size_markDown t.nodes t.nodes.size init).trans hinit_sz
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro idx hidx
    have hm : (collectMarked marked)[idx] ∈ collectMarked marked := Array.getElem_mem hidx
    have hlt := ((mem_collectMarked_iff marked _).1 hm).1
    omega
  · intro idx1 idx2 h1 h2 hlt
    have hpw : ((List.range marked.size).filter (fun i => marked.getD i false)).Pairwise (· < ·) :=
      List.pairwise_lt_range.filter _
    simp only [collectMarked, List.size_toArray] at h1 h2
    simp only [collectMarked, List.getElem_toArray]
    exact pairwise_getElem_lt hpw h1 h2 hlt
  · intro idx hidx
    have hm : (collectMarked marked)[idx] ∈ collectMarked marked := Array.getElem_mem hidx
    obtain ⟨hlt, htrue⟩ := (mem_collectMarked_iff marked _).1 hm
    have hlt' : (collectMarked marked)[idx] < t.nodes.size := by omega
    obtain ⟨ha, hb, hc⟩ := markDown_closed hwf t.nodes.size (Nat.le_refl _) init hinit_sz hlt' htrue
    obtain ⟨hba, hbb, hbc, _⟩ := hwf.1 _ hlt'
    have hget : t.nodes[(collectMarked marked)[idx]]! = t.nodes[(collectMarked marked)[idx]] := by
      simp [hlt']
    refine ⟨?_, ?_, ?_⟩
    · intro hnv j hja
      have hjlt : j < (collectMarked marked)[idx] := by
        rw [hget] at hja; rw [hja] at hba; simpa [Arg.before] using hba
      exact (mem_collectMarked_iff marked j).2 ⟨by omega, ha hnv j hja⟩
    · intro j hjb
      have hjlt : j < (collectMarked marked)[idx] := by
        rw [hget] at hjb; rw [hjb] at hbb; simpa [Arg.before] using hbb
      exact (mem_collectMarked_iff marked j).2 ⟨by omega, hb j hjb⟩
    · intro j hjc
      have hjlt : j < (collectMarked marked)[idx] := by
        rw [hget] at hjc; rw [hjc] at hbc; simpa [Arg.before] using hbc
      exact (mem_collectMarked_iff marked j).2 ⟨by omega, hc j hjc⟩
  · intro c hc j hca
    have hbef := hcs c hc
    rw [hca] at hbef
    have hjlt : j < t.nodes.size := by simpa [Arg.before] using hbef
    have h1 : init.getD j false = true :=
      hinit.2.2 c (Array.mem_toList_iff.2 hc) j hca (by simp [hjlt])
    exact (mem_collectMarked_iff marked j).2 ⟨by omega, markDown_mono t.nodes t.nodes.size h1⟩

/-- Executable check that operand `a` (if a `.node`) belongs to `cone`. -/
def argInCone (cone : Array Nat) : Arg → Bool
  | .node j => cone.contains j
  | .imm _ => true

/-- Executable Boolean certificate checker for `ConeOK t cs cone`. -/
def coneOKB (t : Tab) (cs : Array Tm) (cone : Array Nat) : Bool :=
  cone.all (fun i => decide (i < t.nodes.size)) &&
  (List.range (cone.size - 1)).all (fun idx => decide (cone[idx]! < cone[idx + 1]!)) &&
  cone.all (fun i =>
    let n := t.nodes[i]!
    (n.op == .var || argInCone cone n.a) && argInCone cone n.b && argInCone cone n.c) &&
  cs.all (fun c => argInCone cone c.a)

private theorem adj_lt_implies_lt (a : Array Nat)
    (hadj : ∀ k (hk : k + 1 < a.size), a[k] < a[k + 1]) :
    ∀ {i j : Nat} (hi : i < a.size) (hj : j < a.size), i < j → a[i] < a[j] := by
  intro i j hi hj hij
  induction j with
  | zero => omega
  | succ j' ih =>
    by_cases he : i = j'
    · subst he; exact hadj i hj
    · exact Nat.lt_trans (ih (by omega) (by omega)) (hadj j' hj)

private theorem argInCone_iff (cone : Array Nat) (a : Arg) :
    argInCone cone a = true ↔ ∀ j, a = .node j → j ∈ cone := by
  cases a with
  | imm _ => simp [argInCone]
  | node j =>
    simp only [argInCone, Arg.node.injEq, forall_eq', Array.contains_iff_mem]

/-- **Equivalence of executable `coneOKB` and `ConeOK`.** -/
theorem coneOKB_iff (t : Tab) (cs : Array Tm) (cone : Array Nat) :
    coneOKB t cs cone = true ↔ ConeOK t cs cone := by
  unfold coneOKB ConeOK
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    Array.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨hb, hord⟩, hcl⟩, hroots⟩
    refine ⟨hb, ?_, ?_, ?_⟩
    · intro idx1 idx2 h1 h2 hlt
      apply adj_lt_implies_lt cone _ h1 h2 hlt
      intro k hk
      have h := hord k (by omega)
      have hget1 : cone[k]! = cone[k] := by simp [show k < cone.size by omega]
      have hget2 : cone[k + 1]! = cone[k + 1] := by simp [hk]
      rwa [hget1, hget2] at h
    · intro idx hidx
      obtain ⟨⟨ha, hb'⟩, hc⟩ := hcl idx hidx
      refine ⟨fun hnv => ?_, (argInCone_iff cone _).1 hb', (argInCone_iff cone _).1 hc⟩
      rcases ha with hvar | ha
      · exact absurd hvar hnv
      · exact (argInCone_iff cone _).1 ha
    · intro c hc
      obtain ⟨idx, hidx, rfl⟩ := Array.getElem_of_mem hc
      exact (argInCone_iff cone _).1 (hroots idx hidx)
  · rintro ⟨hb, hord, hcl, hroots⟩
    refine ⟨⟨⟨hb, ?_⟩, ?_⟩, ?_⟩
    · intro idx hidx
      have hget1 : cone[idx]! = cone[idx] := by simp [show idx < cone.size by omega]
      have hget2 : cone[idx + 1]! = cone[idx + 1] := by simp [show idx + 1 < cone.size by omega]
      rw [hget1, hget2]
      exact hord idx (idx + 1) (by omega) (by omega) (by omega)
    · intro idx hidx
      obtain ⟨ha, hb', hc⟩ := hcl idx hidx
      refine ⟨⟨?_, (argInCone_iff cone _).2 hb'⟩, (argInCone_iff cone _).2 hc⟩
      by_cases hv : (t.nodes[cone[idx]]!).op = .var
      · exact .inl hv
      · exact .inr ((argInCone_iff cone _).2 (ha hv))
    · intro idx hidx
      exact (argInCone_iff cone _).2 (hroots cs[idx] (Array.getElem_mem hidx))

/-- **End-to-end LRAT soundness of `Tab.query` with executable `coneOKB` certificate.** -/
theorem tabQuery_unsat_of_coneOKB {t : Tab} {cs : Array Tm} (hwf : t.WF)
    (hcone : coneOKB t cs (t.cone cs) = true) (proof : Array LRAT.IntAction)
    (hcheck : LRAT.check proof (t.query cs).1.optProg.1.cnfS = true) :
    ∀ env, ¬ (∀ c, c ∈ cs → (t.evalArg env 1 c.a).getLsbD 0 = true) :=
  tabQuery_unsat_of_check_opt hwf ((coneOKB_iff t cs (t.cone cs)).1 hcone) proof hcheck

/-- **End-to-end entailment soundness of `Tab.query` with executable `coneOKB` certificate.** -/
theorem tabQuery_implies_of_coneOKB {t : Tab} {hyps : Array Tm} {claim nc : Tm}
    (hwf : t.WF) (hcone : coneOKB t (hyps.push nc) (t.cone (hyps.push nc)) = true)
    (hneg : ∀ env, (t.evalArg env 1 nc.a).getLsbD 0 = !(t.evalArg env 1 claim.a).getLsbD 0)
    (proof : Array LRAT.IntAction)
    (hcheck : LRAT.check proof (t.query (hyps.push nc)).1.optProg.1.cnfS = true) :
    ∀ env, (∀ h, h ∈ hyps → (t.evalArg env 1 h.a).getLsbD 0 = true) →
      (t.evalArg env 1 claim.a).getLsbD 0 = true :=
  tabQuery_implies_of_check_opt hwf ((coneOKB_iff t (hyps.push nc) (t.cone (hyps.push nc))).1 hcone)
    hneg proof hcheck

/-- **Effective-width bound of `Tab.zextArg`.** Whenever `t.zextArg x = some a` on a well-formed
table `t` (with node width matching `x.w`), `a` is an earlier narrow term (`a.w ≤ x.w`) whose
unsigned value equals `x`'s and lies strictly below `2 ^ a.w`. -/
theorem tab_zextArg_bound {t : Tab} (hwf : t.WF) {x a : Tm} {i : Nat}
    (hx : x.a = .node i) (hi : i < t.nodes.size) (hw : t.nodes[i].w = x.w)
    (hz : t.zextArg x = some a) :
    a.w ≤ x.w ∧ a.a.before t.nodes.size = true ∧
    ∀ env, (t.evalTm env x).toNat = (t.evalTm env a).toNat ∧ (t.evalTm env x).toNat < 2 ^ a.w := by
  rcases x with ⟨xw, xa⟩
  dsimp only at hx hw ⊢
  subst hx
  unfold Tab.zextArg at hz
  simp only [Bind.bind, Option.bind, Tm.node?, show t.nodes[i]! = t.nodes[i] by simp [hi]] at hz
  split at hz
  · next hop =>
    simp only [Option.some.injEq] at hz
    subst hz
    simp only [beq_iff_eq] at hop
    obtain ⟨ha_bef, _, _, hsh⟩ := hwf.1 i hi
    have haw_le : t.nodes[i].aw ≤ t.nodes[i].w := by
      unfold Node.shapeOK at hsh; rw [hop] at hsh; exact of_decide_eq_true hsh
    have ha_bef' : t.nodes[i].a.before t.nodes.size = true := by
      cases hna : t.nodes[i].a with
      | imm _ => rfl
      | node j =>
        rw [hna] at ha_bef
        simp only [Arg.before, decide_eq_true_eq] at ha_bef ⊢
        omega
    refine ⟨by dsimp only; omega, ha_bef', fun env => ?_⟩
    have hev := tab_eval_node hwf env hi
    have hval : (t.evalTm env ⟨xw, .node i⟩).toNat = (t.evalTm env ⟨t.nodes[i].aw, t.nodes[i].a⟩).toNat := by
      simp only [Tab.evalTm, Tab.evalArg, Arg.val]
      rw [hev]
      dsimp only
      have hsem : (t.nodes[i].sem i env (getA (t.eval env))).toNat =
          (t.nodes[i].a.val (getA (t.eval env)) t.nodes[i].aw).toNat := by
        generalize t.nodes[i] = nd at hop haw_le ⊢
        rcases nd with ⟨op, w, aw, aa, bb, cc⟩
        dsimp only at hop haw_le ⊢
        subst hop
        simp only [Node.sem, BitVec.toNat_setWidth]
        have hlt := (aa.val (getA (t.eval env)) aw).isLt
        have hpow : 2 ^ aw ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) haw_le
        exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt hpow)
      rw [BitVec.toNat_setWidth, hsem]
      have hlt := (t.nodes[i].a.val (getA (t.eval env)) t.nodes[i].aw).isLt
      have hpow : 2 ^ t.nodes[i].aw ≤ 2 ^ xw := Nat.pow_le_pow_right (by omega) (by omega)
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt hpow)
    exact ⟨hval, hval ▸ (t.evalTm env ⟨t.nodes[i].aw, t.nodes[i].a⟩).isLt⟩
  · cases hz

/-- **Soundness of Stage C's `not` builder rules (`notT`).** Both double-negation elimination
(`not (not a) = a`) and fresh `.not` node insertion preserve `Tab.WF`, preserve all existing node
values, and evaluate to `~~~(t.evalArg env 1 x.a)`. -/
theorem tab_not_rule_sound {t : Tab} (hwf : t.WF) {x : Tm}
    (hxb : x.a.before t.nodes.size = true) :
    (∀ i (hi : i < t.nodes.size), x.a = .node i → t.nodes[i].op = .not → t.nodes[i].w = 1 →
      t.nodes[i].a.before t.nodes.size = true ∧
      ∀ env, t.evalArg env 1 t.nodes[i].a = ~~~(t.evalArg env 1 x.a)) ∧
    (let (r, t') := (Search.mk { op := .not, w := 1, a := x.a }).run t
     r.w = 1 ∧ t'.WF ∧
     (∀ env k, k < t.nodes.size → getA (t'.eval env) k = getA (t.eval env) k) ∧
     (∀ env, t'.evalArg env 1 r.a = ~~~(t.evalArg env 1 x.a))) := by
  constructor
  · intro i hi hxa hop hw1
    obtain ⟨ha_bef, _, _, _⟩ := hwf.1 i hi
    have ha_bef' : t.nodes[i].a.before t.nodes.size = true := by
      cases hna : t.nodes[i].a with
      | imm _ => rfl
      | node j =>
        rw [hna] at ha_bef
        simp only [Arg.before, decide_eq_true_eq] at ha_bef ⊢
        omega
    refine ⟨ha_bef', fun env => ?_⟩
    have hev := tab_eval_node hwf env hi
    simp only [Tab.evalArg, hxa, Arg.val]
    rw [hev]
    dsimp only
    generalize t.nodes[i] = nd at hop hw1 ⊢
    rcases nd with ⟨op, w, aw, aa, bb, cc⟩
    dsimp only at hop hw1 ⊢
    subst hop; subst hw1
    simp only [Node.sem, BitVec.setWidth_eq]
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [hk, BitVec.getLsbD_not, decide_true, Bool.true_and, Bool.not_not]
    rfl
  · have hmk := tab_mk_sound hwf { op := .not, w := 1, a := x.a } hxb rfl rfl rfl
    rcases hm : (Search.mk { op := .not, w := 1, a := x.a }).run t with ⟨r, t'⟩
    rw [hm] at hmk
    exact ⟨hmk.1, hmk.2.1, hmk.2.2.1, fun env => by
      rw [hmk.2.2.2 env]
      rfl⟩

/-- **Soundness of Stage C's `zext` builder rules (`zextT`).** Both `zext`-fusion
(`zext (zext a) = zext a`) and direct `.zext` node insertion preserve `Tab.WF`, preserve existing
node values, and evaluate to `(t.evalTm env x).setWidth (x.w + k)`. -/
theorem tab_zext_rule_sound {t : Tab} (hwf : t.WF) {x : Tm} (k : Nat)
    (hxb : x.a.before t.nodes.size = true) :
    (∀ i (hi : i < t.nodes.size), x.a = .node i → t.nodes[i].op = .zext → t.nodes[i].w = x.w →
      let (r, t') := (Search.mk { op := .zext, w := x.w + k, aw := t.nodes[i].aw, a := t.nodes[i].a }).run t
      r.w = x.w + k ∧ t'.WF ∧
      (∀ env j, j < t.nodes.size → getA (t'.eval env) j = getA (t.eval env) j) ∧
      (∀ env, t'.evalArg env (x.w + k) r.a = (t.evalTm env x).setWidth (x.w + k))) ∧
    (let (r, t') := (Search.mk { op := .zext, w := x.w + k, aw := x.w, a := x.a }).run t
     r.w = x.w + k ∧ t'.WF ∧
     (∀ env j, j < t.nodes.size → getA (t'.eval env) j = getA (t.eval env) j) ∧
     (∀ env, t'.evalArg env (x.w + k) r.a = (t.evalTm env x).setWidth (x.w + k))) := by
  constructor
  · intro i hi hxa hop hwx
    obtain ⟨ha_bef, _, _, hsh⟩ := hwf.1 i hi
    have haw_le : t.nodes[i].aw ≤ x.w := by
      unfold Node.shapeOK at hsh; rw [hop] at hsh; have := of_decide_eq_true hsh; omega
    have ha_bef' : t.nodes[i].a.before t.nodes.size = true := by
      cases hna : t.nodes[i].a with
      | imm _ => rfl
      | node j =>
        rw [hna] at ha_bef
        simp only [Arg.before, decide_eq_true_eq] at ha_bef ⊢
        omega
    have hsh' : ({ op := .zext, w := x.w + k, aw := t.nodes[i].aw, a := t.nodes[i].a } : Node).shapeOK = true := by
      simp only [Node.shapeOK, decide_eq_true_eq]; omega
    have hmk := tab_mk_sound hwf { op := .zext, w := x.w + k, aw := t.nodes[i].aw, a := t.nodes[i].a }
      ha_bef' rfl rfl hsh'
    rcases hm : (Search.mk { op := .zext, w := x.w + k, aw := t.nodes[i].aw, a := t.nodes[i].a }).run t with ⟨r, t'⟩
    rw [hm] at hmk
    refine ⟨hmk.1, hmk.2.1, hmk.2.2.1, fun env => ?_⟩
    rw [hmk.2.2.2 env]
    have hev := tab_eval_node hwf env hi
    simp only [Tab.evalTm, Tab.evalArg, hxa, Arg.val]
    rw [hev]
    dsimp only
    generalize t.nodes[i] = nd at hop hwx haw_le ⊢
    rcases nd with ⟨op, w, aw, aa, bb, cc⟩
    dsimp only at hop hwx haw_le ⊢
    subst hop; subst hwx
    simp only [Node.sem, BitVec.setWidth_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    have hlt := (aa.val (getA (t.eval env)) aw).isLt
    have hpow : 2 ^ aw ≤ 2 ^ x.w := Nat.pow_le_pow_right (by omega) haw_le
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt hpow)]
  · have hsh' : ({ op := .zext, w := x.w + k, aw := x.w, a := x.a } : Node).shapeOK = true := by
      simp only [Node.shapeOK, decide_eq_true_eq]; omega
    have hmk := tab_mk_sound hwf { op := .zext, w := x.w + k, aw := x.w, a := x.a } hxb rfl rfl hsh'
    rcases hm : (Search.mk { op := .zext, w := x.w + k, aw := x.w, a := x.a }).run t with ⟨r, t'⟩
    rw [hm] at hmk
    exact ⟨hmk.1, hmk.2.1, hmk.2.2.1, fun env => by rw [hmk.2.2.2 env]; rfl⟩

/-- **Soundness of Stage C's binary node construction (`bin`'s `mk` path).** For any binary
operation `op` (arithmetic, bitwise, shift, or comparison), constructing the node via `Search.mk`
preserves `Tab.WF`, preserves existing node values, and evaluates to `Node.sem`. -/
theorem tab_bin_mk_sound {t : Tab} (hwf : t.WF) (op : Op) {x y : Tm}
    (hop : op = .add ∨ op = .sub ∨ op = .mul ∨ op = .udiv ∨ op = .urem ∨
           op = .sdiv ∨ op = .srem ∨ op = .smod ∨ op = .and ∨ op = .or ∨ op = .xor ∨
           op = .shl ∨ op = .lshr ∨ op = .ashr ∨
           op = .eq ∨ op = .ult ∨ op = .ule ∨ op = .slt ∨ op = .sle)
    (hxb : x.a.before t.nodes.size = true) (hyb : y.a.before t.nodes.size = true) :
    let rw := if isCmp op then 1 else x.w
    let n : Node := { op, w := rw, aw := if isCmp op then x.w else 0, a := x.a, b := y.a }
    let (r, t') := (Search.mk n).run t
    r.w = rw ∧ t'.WF ∧
    (∀ env k, k < t.nodes.size → getA (t'.eval env) k = getA (t.eval env) k) ∧
    (∀ env, t'.evalArg env rw r.a = n.sem (r.node?.getD 0) env (getA (t.eval env))) := by
  let rw := if isCmp op then 1 else x.w
  let n : Node := { op, w := rw, aw := if isCmp op then x.w else 0, a := x.a, b := y.a }
  have hsh : n.shapeOK = true := by
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  exact tab_mk_sound hwf n hxb hyb rfl hsh

/-- **Soundness of Stage C's width-narrowing optimization (`narrow`) lifted to `Tab.evalArg`.**
For every narrowable arithmetic, bitwise, division/remainder, and unsigned-comparison operator,
evaluating the operation at narrowed width `k ≤ w` on zero-extended/bounded `Tab` terms and
extending the result back to `w` matches the wide operation bit-for-bit. -/
theorem tab_narrow_op_sound {t : Tab} (env : Nat → Nat) {x y : Tm} {w ex ey k : Nat}
    (hbx : (t.evalArg env w x.a).toNat < 2 ^ ex)
    (hby : (t.evalArg env w y.a).toNat < 2 ^ ey)
    (hkw : k ≤ w) :
    let u := t.evalArg env w x.a
    let v := t.evalArg env w y.a
    (max ex ey + 1 ≤ k → (u.setWidth k + v.setWidth k).setWidth w = u + v) ∧
    (ex + ey ≤ k → (u.setWidth k * v.setWidth k).setWidth w = u * v) ∧
    (max ex ey ≤ k → v ≠ 0#w → ((u.setWidth k).smtUDiv (v.setWidth k)).setWidth w = u.smtUDiv v) ∧
    (max ex ey ≤ k → (u.setWidth k % v.setWidth k).setWidth w = u % v) ∧
    (max ex ey ≤ k → (u.setWidth k &&& v.setWidth k).setWidth w = u &&& v) ∧
    (max ex ey ≤ k → (u.setWidth k ||| v.setWidth k).setWidth w = u ||| v) ∧
    (max ex ey ≤ k → (u.setWidth k ^^^ v.setWidth k).setWidth w = u ^^^ v) ∧
    (max ex ey ≤ k → (u.setWidth k == v.setWidth k) = (u == v)) ∧
    (max ex ey ≤ k → (u.setWidth k).ult (v.setWidth k) = u.ult v) ∧
    (max ex ey ≤ k → (u.setWidth k).ule (v.setWidth k) = u.ule v) := by
  dsimp only
  have hle_x : ∀ {m}, ex ≤ m → (t.evalArg env w x.a).toNat < 2 ^ m := fun h =>
    Nat.lt_of_lt_of_le hbx (Narrow.pow_le_of_le h)
  have hle_y : ∀ {m}, ey ≤ m → (t.evalArg env w y.a).toNat < 2 ^ m := fun h =>
    Nat.lt_of_lt_of_le hby (Narrow.pow_le_of_le h)
  refine ⟨fun hk => Narrow.narrow_add _ _ hbx hby hk hkw,
    fun hk => Narrow.narrow_mul _ _ hbx hby hk hkw,
    fun hk hne => ?_,
    fun hk => Narrow.narrow_urem _ _ (hle_x (by omega)) (hle_y (by omega)) hkw,
    fun hk => Narrow.narrow_and _ _ (hle_x (by omega)) (hle_y (by omega)) hkw,
    fun hk => Narrow.narrow_or _ _ (hle_x (by omega)) (hle_y (by omega)) hkw,
    fun hk => Narrow.narrow_xor _ _ (hle_x (by omega)) (hle_y (by omega)) hkw,
    fun hk => Narrow.narrow_eq _ _ (hle_x (by omega)) (hle_y (by omega)),
    fun hk => Narrow.narrow_ult _ _ (hle_x (by omega)) (hle_y (by omega)),
    fun hk => Narrow.narrow_ule _ _ (hle_x (by omega)) (hle_y (by omega))⟩
  have hvk : (t.evalArg env w y.a).setWidth k ≠ 0#k := by
    intro h0
    apply hne
    apply BitVec.eq_of_toNat_eq
    have ht := congrArg BitVec.toNat h0
    rw [Narrow.toNat_setWidth_of_lt _ (hle_y (by omega))] at ht
    simpa using ht
  rw [Narrow.smtUDiv_of_ne _ _ hvk, Narrow.smtUDiv_of_ne _ _ hne]
  exact Narrow.narrow_udiv _ _ (hle_x (by omega)) (hle_y (by omega)) hkw

end AIRLean.Symb.TabSound
