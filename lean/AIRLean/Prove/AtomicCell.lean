import AIRLean.Model.Atomics
import AIRLean.Prove.DagSem

/-!
# Element-wise exact `BitVec` atomic reduction cells

Models Metal's 8 integer atomic read-modify-write reduction operations (`atomic_fetch_{add,and,or,
xor,min,max}_explicit`, both unsigned and signed) at arbitrary bit width `w` (e.g. 32-bit and
64-bit) as exact `Dag` terms (`ReducedCell`).

Each `ReducedCell` tracks a base `Arg` and a list of conditional contributions `(cond, val)` from
threads targeting the cell in one barrier epoch. `evalReducedCell` lowers the cell into exact
`Dag` nodes (`Dag.bin` for `add`/`and`/`or`/`xor`, `Dag.cmp` + `Dag.ite` for `umin`/`umax`/
`smin`/`smax`), guarding each contribution with `Dag.ite`.

## Main results
* `AtomicRedOp.eval_comm`, `AtomicRedOp.eval_assoc` -- all 8 operations are commutative and
  associative at every bit width `w : Nat` (including `w = 0`, 32, and 64).
* `AtomicRedOp.eval_ident_left`, `AtomicRedOp.eval_ident_right` -- `AtomicRedOp.ident w op` is a
  two-sided identity for `op.eval` at every bit width `w : Nat`.
* `foldRed_perm` -- folding conditional contributions with `op.eval` from any `base` produces the
  exact same `BitVec w` under any permutation `List.Perm cs1 cs2`.
* `evalReducedCell_val` -- `evalReducedCell` extends the DAG (`Dag.Sub`) and evaluates under any
  consistent valuation `V` to `foldRed cell.op baseVal contribVals`.
* `evalReducedCell_perm_eq` -- any two `ReducedCell`s with permuted contribution lists evaluate to
  the exact same `BitVec` under every consistent valuation `V` (complete schedule independence).
* `atomicOK_of_redOp` -- bridges `AtomicRedOp` directly to `AIRLean.Atomics.atomicOK_of_op`.
-/

namespace AIRLean.Prove
open AIRLean.Symb
open AIRLean.Sem.Group (Loc)

/-- The 8 Metal integer atomic reduction operations at arbitrary bit width `w`. -/
inductive AtomicRedOp where
  | add
  | and
  | or
  | xor
  | umin
  | umax
  | smin
  | smax
  deriving BEq, Repr, Inhabited

/-- Exact `BitVec w` semantics of each `AtomicRedOp`. -/
def AtomicRedOp.eval {w : Nat} : AtomicRedOp → BitVec w → BitVec w → BitVec w
  | .add, x, y => x + y
  | .and, x, y => x &&& y
  | .or, x, y => x ||| y
  | .xor, x, y => x ^^^ y
  | .umin, x, y => if x.ult y then x else y
  | .umax, x, y => if x.ult y then y else x
  | .smin, x, y => if x.slt y then x else y
  | .smax, x, y => if x.slt y then y else x

/-- Two-sided identity element of each `AtomicRedOp` at width `w`:
* `0` for `add`, `or`, `xor`, `umax`;
* `allOnes w` (`2^w - 1`) for `and`, `umin`;
* `2^(w - 1)` (`intMin w`) for `smax`;
* `2^(w - 1) - 1` (`intMax w`) for `smin`.
For `w = 0`, every branch produces `0#0`, the unique element of `BitVec 0`. -/
def AtomicRedOp.ident (w : Nat) : AtomicRedOp → BitVec w
  | .add | .or | .xor | .umax => BitVec.ofNat w 0
  | .and | .umin => BitVec.allOnes w
  | .smax => BitVec.ofNat w (2 ^ (w - 1))
  | .smin => BitVec.ofNat w (2 ^ (w - 1) - 1)

/-- One conditional atomic contribution to a reduction cell: if `cond` holds, fold `val`. -/
structure AtomicContrib where
  cond : Arg
  val : Arg
  deriving BEq, Repr, Inhabited

/-- Symbolic state of an element-wise atomic reduction cell in one barrier epoch. -/
structure ReducedCell where
  width : Nat
  op : AtomicRedOp
  base : Arg
  contribs : List AtomicContrib
  deriving BEq, Repr, Inhabited

/-- Lower `op` on two `w`-bit `Dag` operands into exact `Dag` nodes. -/
def AtomicRedOp.dagApply (d : Dag) (w : Nat) (op : AtomicRedOp) (a b : Arg) : Dag × Arg :=
  match op with
  | .add => d.bin .add w a b
  | .and => d.bin .and w a b
  | .or => d.bin .or w a b
  | .xor => d.bin .xor w a b
  | .umin =>
    let (d, c) := d.cmp .ult w a b
    d.ite w c a b
  | .umax =>
    let (d, c) := d.cmp .ult w a b
    d.ite w c b a
  | .smin =>
    let (d, c) := d.cmp .slt w a b
    d.ite w c a b
  | .smax =>
    let (d, c) := d.cmp .slt w a b
    d.ite w c b a

/-- Fold a single conditional contribution `c` into `acc` in `d`. -/
def applyContrib (d : Dag) (w : Nat) (op : AtomicRedOp) (acc : Arg) (c : AtomicContrib) :
    Dag × Arg :=
  match c.cond with
  | .imm 0 => (d, acc)
  | _ =>
    let (d, next) := op.dagApply d w acc c.val
    d.ite w c.cond next acc

/-- Lower a `ReducedCell` into a `Dag` expression reducing `cell.base` with every conditional
contribution in `cell.contribs`. -/
def evalReducedCell (d : Dag) (cell : ReducedCell) : Dag × Arg :=
  cell.contribs.foldl (fun (d, acc) c => applyContrib d cell.width cell.op acc c) (d, cell.base)

/-- Pure semantic fold of conditional contributions over `BitVec w`. -/
def foldRed {w : Nat} (op : AtomicRedOp) (base : BitVec w) : List (Bool × BitVec w) → BitVec w
  | [] => base
  | (c, v) :: rest => foldRed op (if c then op.eval base v else base) rest

/-- Evaluate a list of symbolic `AtomicContrib`s under valuation `V` at width `w`. -/
def evalContribs (V : Nat → PBV) (w : Nat) (cs : List AtomicContrib) : List (Bool × BitVec w) :=
  cs.map fun c => ((c.cond.val V 1).getLsbD 0, c.val.val V w)

/-! ## Algebraic properties of `AtomicRedOp.eval` at arbitrary width `w` -/

private theorem ult_iff_toNat_lt {w : Nat} (x y : BitVec w) :
    x.ult y = true ↔ x.toNat < y.toNat := by
  simp [BitVec.ult]

private theorem slt_iff_toInt_lt {w : Nat} (x y : BitVec w) :
    x.slt y = true ↔ x.toInt < y.toInt := by
  simp [BitVec.slt]

/-- All 8 Metal integer atomic reduction operations are commutative at every width `w`. -/
theorem AtomicRedOp.eval_comm {w : Nat} (op : AtomicRedOp) (a b : BitVec w) :
    op.eval a b = op.eval b a := by
  cases op <;> simp only [AtomicRedOp.eval]
  · exact BitVec.add_comm a b
  · exact BitVec.and_comm a b
  · exact BitVec.or_comm a b
  · exact BitVec.xor_comm a b
  · by_cases h1 : a.ult b = true <;> by_cases h2 : b.ult a = true
    · rw [ult_iff_toNat_lt] at h1 h2; omega
    · simp [h1, h2]
    · simp [h1, h2]
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      rw [ult_iff_toNat_lt] at h1 h2
      exact BitVec.eq_of_toNat_eq (by omega)
  · by_cases h1 : a.ult b = true <;> by_cases h2 : b.ult a = true
    · rw [ult_iff_toNat_lt] at h1 h2; omega
    · simp [h1, h2]
    · simp [h1, h2]
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      rw [ult_iff_toNat_lt] at h1 h2
      exact BitVec.eq_of_toNat_eq (by omega)
  · by_cases h1 : a.slt b = true <;> by_cases h2 : b.slt a = true
    · rw [slt_iff_toInt_lt] at h1 h2; omega
    · simp [h1, h2]
    · simp [h1, h2]
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      rw [slt_iff_toInt_lt] at h1 h2
      exact BitVec.eq_of_toInt_eq (by omega)
  · by_cases h1 : a.slt b = true <;> by_cases h2 : b.slt a = true
    · rw [slt_iff_toInt_lt] at h1 h2; omega
    · simp [h1, h2]
    · simp [h1, h2]
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      rw [slt_iff_toInt_lt] at h1 h2
      exact BitVec.eq_of_toInt_eq (by omega)

/-- All 8 Metal integer atomic reduction operations are associative at every width `w`. -/
theorem AtomicRedOp.eval_assoc {w : Nat} (op : AtomicRedOp) (a b c : BitVec w) :
    op.eval (op.eval a b) c = op.eval a (op.eval b c) := by
  cases op <;> simp only [AtomicRedOp.eval]
  · exact BitVec.add_assoc a b c
  · exact BitVec.and_assoc a b c
  · exact BitVec.or_assoc a b c
  · exact BitVec.xor_assoc a b c
  · by_cases h1 : a.ult b = true <;> by_cases h2 : b.ult c = true <;> by_cases h3 : a.ult c = true <;>
      simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] <;>
      simp only [ult_iff_toNat_lt] at h1 h2 h3 <;>
      first | rfl | omega | (exact BitVec.eq_of_toNat_eq (by omega))
  · by_cases h1 : a.ult b = true <;> by_cases h2 : b.ult c = true <;> by_cases h3 : a.ult c = true <;>
      simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] <;>
      simp only [ult_iff_toNat_lt] at h1 h2 h3 <;>
      first | rfl | omega | (exact BitVec.eq_of_toNat_eq (by omega))
  · by_cases h1 : a.slt b = true <;> by_cases h2 : b.slt c = true <;> by_cases h3 : a.slt c = true <;>
      simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] <;>
      simp only [slt_iff_toInt_lt] at h1 h2 h3 <;>
      first | rfl | omega | (exact BitVec.eq_of_toInt_eq (by omega))
  · by_cases h1 : a.slt b = true <;> by_cases h2 : b.slt c = true <;> by_cases h3 : a.slt c = true <;>
      simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte] <;>
      simp only [slt_iff_toInt_lt] at h1 h2 h3 <;>
      first | rfl | omega | (exact BitVec.eq_of_toInt_eq (by omega))

private theorem bitvec0_eq (a b : BitVec 0) : a = b := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt
  have hb := b.isLt
  omega

/-- `AtomicRedOp.ident w op` is a left identity for `op.eval` at every width `w` (including `0`). -/
theorem AtomicRedOp.eval_ident_left {w : Nat} (op : AtomicRedOp) (a : BitVec w) :
    op.eval (AtomicRedOp.ident w op) a = a := by
  cases w with
  | zero => exact bitvec0_eq _ _
  | succ n =>
    cases op <;> simp only [AtomicRedOp.eval, AtomicRedOp.ident, Nat.add_sub_cancel]
    · exact BitVec.zero_add a
    · exact BitVec.allOnes_and
    · exact BitVec.zero_or
    · exact BitVec.zero_xor
    · by_cases h : (BitVec.allOnes (n + 1)).ult a = true
      · rw [ult_iff_toNat_lt, BitVec.toNat_allOnes] at h
        have ha := a.isLt
        omega
      · simp [h]
    · by_cases h : (BitVec.ofNat (n + 1) 0).ult a = true
      · simp [h]
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        rw [ult_iff_toNat_lt, BitVec.toNat_ofNat, Nat.zero_mod] at h
        exact BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_ofNat]; omega)
    · have hmax : (BitVec.ofNat (n + 1) (2 ^ n - 1)).toInt = (2 ^ n : Int) - 1 := by
        rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
        have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
        have hlt : 2 ^ n - 1 < 2 ^ (n + 1) := by rw [Nat.pow_succ]; omega
        rw [Nat.mod_eq_of_lt hlt]
        have hmul : 2 * (2 ^ n - 1) < 2 ^ (n + 1) := by rw [Nat.pow_succ]; omega
        simp only [hmul, ↓reduceIte]
        have hsub : ((2 ^ n - 1 : Nat) : Int) = ((2 ^ n : Nat) : Int) - 1 := by omega
        rw [hsub]
        simp
      by_cases h : (BitVec.ofNat (n + 1) (2 ^ n - 1)).slt a = true
      · rw [slt_iff_toInt_lt, hmax] at h
        have ha : a.toInt < (2 ^ (n + 1 - 1) : Int) := BitVec.toInt_lt
        simp only [Nat.add_sub_cancel] at ha
        omega
      · simp [h]
    · have hmin : (BitVec.ofNat (n + 1) (2 ^ n)).toInt = -(2 ^ n : Int) := by
        rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
        have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
        have hlt : 2 ^ n < 2 ^ (n + 1) := by rw [Nat.pow_succ]; omega
        rw [Nat.mod_eq_of_lt hlt]
        have hnot : ¬ (2 * 2 ^ n < 2 ^ (n + 1)) := by rw [Nat.pow_succ]; omega
        simp only [hnot, ↓reduceIte]
        have hpow : ((2 ^ (n + 1) : Nat) : Int) = 2 * ((2 ^ n : Nat) : Int) := by
          rw [Nat.pow_succ]; push_cast; omega
        have hcast : ((2 ^ n : Nat) : Int) = (2 ^ n : Int) := by simp
        omega
      by_cases h : (BitVec.ofNat (n + 1) (2 ^ n)).slt a = true
      · simp [h]
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        rw [slt_iff_toInt_lt, hmin] at h
        have ha : -(2 ^ (n + 1 - 1) : Int) ≤ a.toInt := BitVec.le_toInt a
        simp only [Nat.add_sub_cancel] at ha
        exact BitVec.eq_of_toInt_eq (by rw [hmin]; omega)

/-- `AtomicRedOp.ident w op` is a right identity for `op.eval` at every width `w` (including `0`). -/
theorem AtomicRedOp.eval_ident_right {w : Nat} (op : AtomicRedOp) (a : BitVec w) :
    op.eval a (AtomicRedOp.ident w op) = a := by
  rw [op.eval_comm, op.eval_ident_left]

/-! ## Permutation invariance of `foldRed` -/

/-- **Schedule independence of conditional atomic reductions**: folding conditional contributions
with any `AtomicRedOp` from `base` yields the exact same `BitVec w` under any permutation of the
contribution list. -/
theorem foldRed_perm {w : Nat} (op : AtomicRedOp) {cs1 cs2 : List (Bool × BitVec w)}
    (hperm : List.Perm cs1 cs2) :
    ∀ base : BitVec w, foldRed op base cs1 = foldRed op base cs2 := by
  induction hperm with
  | nil => intro _; rfl
  | cons x _ ih =>
    intro base
    cases x with
    | mk c v =>
      simp only [foldRed]
      exact ih _
  | swap x y l =>
    intro base
    cases x with
    | mk cx vx =>
      cases y with
      | mk cy vy =>
        simp only [foldRed]
        cases cx <;> cases cy <;> simp only [Bool.false_eq_true, ↓reduceIte]
        rw [op.eval_assoc, op.eval_comm vy vx, ← op.eval_assoc]
  | trans _ _ ih1 ih2 =>
    intro base
    exact (ih1 base).trans (ih2 base)

/-! ## Soundness of `Dag` lowering for `AtomicRedOp` and `ReducedCell` -/

private theorem getLsbD_ofBool_setWidth1 (b : Bool) :
    ((BitVec.ofBool b).setWidth 1).getLsbD 0 = b := by
  cases b <;> rfl

/-- `AtomicRedOp.dagApply` extends the DAG (`Dag.Sub`) and computes `op.eval` under every
consistent valuation `V`. -/
theorem AtomicRedOp.dagApply_val {d d' : Dag} {w : Nat} {op : AtomicRedOp} {a b r : Arg}
    (h : op.dagApply d w a b = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf → r.val V w = op.eval (a.val V w) (b.val V w) := by
  cases op with
  | add | and | or | xor =>
    obtain ⟨hs, hv⟩ := bin_val (by simp) h
    exact ⟨hs, fun V m0 mf hc => by simpa [Node.sem, AtomicRedOp.eval] using hv V m0 mf hc⟩
  | umin =>
    unfold AtomicRedOp.dagApply at h
    rcases h1 : d.cmp .ult w a b with ⟨d1, c⟩
    rw [h1] at h; dsimp only at h
    obtain ⟨hs1, hv1⟩ := cmp_val (by simp) h1
    obtain ⟨hs2, hv2⟩ := ite_val h
    refine ⟨hs1.trans hs2, fun V m0 mf hc => ?_⟩
    rw [hv2 V m0 mf hc, hv1 V m0 mf (hc.mono hs2)]
    simp only [Node.sem, getLsbD_ofBool_setWidth1, AtomicRedOp.eval]
    cases (a.val V w).ult (b.val V w) <;> rfl
  | umax =>
    unfold AtomicRedOp.dagApply at h
    rcases h1 : d.cmp .ult w a b with ⟨d1, c⟩
    rw [h1] at h; dsimp only at h
    obtain ⟨hs1, hv1⟩ := cmp_val (by simp) h1
    obtain ⟨hs2, hv2⟩ := ite_val h
    refine ⟨hs1.trans hs2, fun V m0 mf hc => ?_⟩
    rw [hv2 V m0 mf hc, hv1 V m0 mf (hc.mono hs2)]
    simp only [Node.sem, getLsbD_ofBool_setWidth1, AtomicRedOp.eval]
    cases (a.val V w).ult (b.val V w) <;> rfl
  | smin =>
    unfold AtomicRedOp.dagApply at h
    rcases h1 : d.cmp .slt w a b with ⟨d1, c⟩
    rw [h1] at h; dsimp only at h
    obtain ⟨hs1, hv1⟩ := cmp_val (by simp) h1
    obtain ⟨hs2, hv2⟩ := ite_val h
    refine ⟨hs1.trans hs2, fun V m0 mf hc => ?_⟩
    rw [hv2 V m0 mf hc, hv1 V m0 mf (hc.mono hs2)]
    simp only [Node.sem, getLsbD_ofBool_setWidth1, AtomicRedOp.eval]
    cases (a.val V w).slt (b.val V w) <;> rfl
  | smax =>
    unfold AtomicRedOp.dagApply at h
    rcases h1 : d.cmp .slt w a b with ⟨d1, c⟩
    rw [h1] at h; dsimp only at h
    obtain ⟨hs1, hv1⟩ := cmp_val (by simp) h1
    obtain ⟨hs2, hv2⟩ := ite_val h
    refine ⟨hs1.trans hs2, fun V m0 mf hc => ?_⟩
    rw [hv2 V m0 mf hc, hv1 V m0 mf (hc.mono hs2)]
    simp only [Node.sem, getLsbD_ofBool_setWidth1, AtomicRedOp.eval]
    cases (a.val V w).slt (b.val V w) <;> rfl

/-- `applyContrib` extends the DAG (`Dag.Sub`) and conditionally applies `op.eval`. -/
theorem applyContrib_val {d d' : Dag} {w : Nat} {op : AtomicRedOp} {acc r : Arg}
    {c : AtomicContrib} (h : applyContrib d w op acc c = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      r.val V w =
        if (c.cond.val V 1).getLsbD 0 then op.eval (acc.val V w) (c.val.val V w) else acc.val V w := by
  unfold applyContrib at h
  split at h
  · rename_i hzero
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨Dag.Sub.refl _, fun V _ _ _ => ?_⟩
    rw [hzero]
    simp [Arg.val]
  · rcases h1 : op.dagApply d w acc c.val with ⟨d1, next⟩
    rw [h1] at h; dsimp only at h
    obtain ⟨hs1, hv1⟩ := AtomicRedOp.dagApply_val h1
    obtain ⟨hs2, hv2⟩ := ite_val h
    refine ⟨hs1.trans hs2, fun V m0 mf hc => ?_⟩
    rw [hv2 V m0 mf hc, hv1 V m0 mf (hc.mono hs2)]
    cases (c.cond.val V 1).getLsbD 0 <;> rfl

private theorem evalReducedCell_fold_val {w : Nat} {op : AtomicRedOp} :
    ∀ (cs : List AtomicContrib) (d d' : Dag) (acc r : Arg),
      cs.foldl (fun (p : Dag × Arg) c => applyContrib p.1 w op p.2 c) (d, acc) = (d', r) →
      d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
        r.val V w = foldRed op (acc.val V w) (evalContribs V w cs)
  | [], d, d', acc, r, h => by
    simp only [List.foldl_nil, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Dag.Sub.refl _, fun _ _ _ _ => rfl⟩
  | c :: cs, d, d', acc, r, h => by
    simp only [List.foldl_cons] at h
    rcases h1 : applyContrib d w op acc c with ⟨d1, acc1⟩
    rw [h1] at h
    obtain ⟨hs1, hv1⟩ := applyContrib_val h1
    obtain ⟨hs2, hv2⟩ := evalReducedCell_fold_val cs d1 d' acc1 r h
    refine ⟨hs1.trans hs2, fun V m0 mf hc => ?_⟩
    rw [hv2 V m0 mf hc, hv1 V m0 mf (hc.mono hs2)]
    rfl

/-- **Exact evaluation of `evalReducedCell`**: extends the DAG (`Dag.Sub`) and evaluates under any
consistent valuation `V` to `foldRed cell.op baseVal contribVals`. -/
theorem evalReducedCell_val {d d' : Dag} {cell : ReducedCell} {r : Arg}
    (h : evalReducedCell d cell = (d', r)) :
    d.Sub d' ∧ ∀ V m0 mf, d'.Cons V m0 mf →
      r.val V cell.width =
        foldRed cell.op (cell.base.val V cell.width) (evalContribs V cell.width cell.contribs) :=
  evalReducedCell_fold_val cell.contribs d d' cell.base r h

/-- **Complete schedule independence for `ReducedCell`**: if two `ReducedCell`s have the same
`width`, `op`, and `base` and permuted contribution lists `List.Perm c1.contribs c2.contribs`,
then `evalReducedCell` evaluates to the exact same `BitVec` under every consistent valuation `V`. -/
theorem evalReducedCell_perm_eq {d1 d1' d2 d2' : Dag} {c1 c2 : ReducedCell} {r1 r2 : Arg}
    (hw : c1.width = c2.width) (hop : c1.op = c2.op) (hb : c1.base = c2.base)
    (hperm : List.Perm c1.contribs c2.contribs)
    (h1 : evalReducedCell d1 c1 = (d1', r1))
    (h2 : evalReducedCell d2 c2 = (d2', r2))
    {V : Nat → PBV} {m0 mf : Loc → UInt8}
    (hc1 : d1'.Cons V m0 mf) (hc2 : d2'.Cons V m0 mf) :
    r1.val V c1.width = r2.val V c1.width := by
  obtain ⟨-, hv1⟩ := evalReducedCell_val h1
  obtain ⟨-, hv2⟩ := evalReducedCell_val h2
  rw [hv1 V m0 mf hc1, hw, hv2 V m0 mf hc2, hop, hb]
  exact foldRed_perm c2.op (List.Perm.map _ hperm) (c2.base.val V c2.width)

/-! ## Bridge to `AIRLean.Atomics` epoch model -/

/-- Any atomic-only address updated via one `AtomicRedOp` at width `w` whose returned values are
unused satisfies `AIRLean.Atomics.AtomicOK` (hence enters `AIRLean.Atomics.atomic_final_unique`). -/
theorem atomicOK_of_redOp {σ α ι : Type} [DecidableEq α] [DecidableEq ι] {w : Nat}
    (step : σ → AIRLean.Atomics.AAct σ α (BitVec w)) (ids : List ι) (init : ι → σ)
    (m0 : α → BitVec w) {a : α} (op : AtomicRedOp)
    (hnrw : ∀ i ∈ ids,
      ¬ AIRLean.Atomics.Reads step m0 (init i) a ∧ ¬ AIRLean.Atomics.Writes step m0 (init i) a)
    (hk : ∀ i ∈ ids, ∀ j s g f k,
      AIRLean.Atomics.run step m0 (init i) j = some (s, g) → step s = .rmw a f k →
      ∀ x y, k x = k y)
    (hop : ∀ f, AIRLean.Atomics.Upd step ids init m0 a f → ∃ c, f = fun x => op.eval x c) :
    AIRLean.Atomics.AtomicOK step ids init m0 a :=
  AIRLean.Atomics.atomicOK_of_op op.eval op.eval_comm op.eval_assoc hnrw hk hop

end AIRLean.Prove
