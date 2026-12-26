import AIRLean.Symb.Term
import AIRLean.Symb.SVal
import AIRLean.Symb.Exec
import AIRLean.Symb.SolveProofs
import AIRLean.Symb.Narrow
import AIRLean.Symb.ProofUtil
import AIRLean.IR.Lower
import AIRLean.Sem.IntSpec
import AIRLean.Sem.Eval

/-!
# Soundness of Stage C's term table, `Tab.query`, private memory, and vector operations

Closes the Stage C translation soundness gap for `Tab.query` (`Symb/Term.lean`), concrete `SVal`
operations (`Symb/SVal.lean`), `undef-use` (`unreachable`) checks (`Symb/Exec.lean`), private
alloca cell/fill invalidation (`AMem.cut`, `Symb/Engine.lean`), and aggregate/vector operations
(`insPath`, `extractvalue`, `extractelement`, `insertelement`) against `Symb.Formula`,
`Symb.Solve`, `Sem.IntSpec`, and `Sem.Eval`.
-/

namespace AIRLean.Symb.TabSound
open AIRLean.Symb AIRLean.Symb.Search AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval
open Std.Tactic.BVDecide Std.Sat

/-! ## Section 1: `Search.apply` ↔ `Symb.Node.sem` -/

theorem sx_eq_toInt {w : Nat} (x : BitVec w) : sx x.toNat w = x.toInt := by
  unfold sx BitVec.toInt
  by_cases hw : w = 0
  · subst hw; have := x.isLt; simp [show x.toNat = 0 by omega]
  · have hpos : 0 < w := by omega
    rw [ProofUtil.bv_msb_nat_eq hpos x, BitVec.msb_eq_decide]
    have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
    by_cases hlt : 2 * x.toNat < 2 ^ w <;>
      simp [hpos, hlt, show (2 ^ (w - 1) ≤ x.toNat) ↔ ¬(2 * x.toNat < 2 ^ w) by omega]

theorem toW_eq_ofInt {w : Nat} (z : Int) : toW z w = (BitVec.ofInt w z).toNat := by
  unfold toW; rw [BitVec.toNat_ofInt]; rfl

private theorem neg_toNat_eq {w : Nat} (x : BitVec w) :
    (2 ^ w - x.toNat) % 2 ^ w = (-x).toNat :=
  (BitVec.toNat_neg x).symm

private theorem smtUDiv_toNat {w : Nat} (x y : BitVec w) :
    (if y.toNat != 0 then x.toNat / y.toNat else Search.mask w) = (x.smtUDiv y).toNat := by
  unfold BitVec.smtUDiv Search.mask
  by_cases hy : y = 0#w
  · subst hy; simp [BitVec.toNat_allOnes]
  · have hyn : y.toNat ≠ 0 := fun h => hy (BitVec.eq_of_toNat_eq (by simpa using h))
    simp [hy, hyn, BitVec.toNat_udiv]

private theorem umod_toNat_if {w : Nat} (x y : BitVec w) :
    (if y.toNat != 0 then x.toNat % y.toNat else x.toNat) = (x.umod y).toNat := by
  by_cases hy : y.toNat = 0 <;> simp [hy, BitVec.toNat_umod]

private theorem sdivrem_sdiv_eq {w : Nat} (hw : 0 < w) (x y : BitVec w) :
    sdivrem .sdiv x.toNat y.toNat w = (x.smtSDiv y).toNat := by
  unfold sdivrem BitVec.smtSDiv; dsimp only
  rw [ProofUtil.bv_msb_nat_eq hw x, ProofUtil.bv_msb_nat_eq hw y]
  cases hx : x.msb <;> cases hy : y.msb <;>
    simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, bne_self_eq_false,
      show (0 == 1) = false from rfl, show (0 != 1) = true from rfl, show (1 != 0) = true from rfl]
  · exact smtUDiv_toNat x y
  · rw [neg_toNat_eq y, smtUDiv_toNat x (-y), neg_toNat_eq]; rfl
  · rw [neg_toNat_eq x, smtUDiv_toNat (-x) y, neg_toNat_eq]; rfl
  · rw [neg_toNat_eq x, neg_toNat_eq y, smtUDiv_toNat (-x) (-y)]; rfl

private theorem sdivrem_srem_eq {w : Nat} (hw : 0 < w) (x y : BitVec w) :
    sdivrem .srem x.toNat y.toNat w = (x.srem y).toNat := by
  unfold sdivrem; dsimp only
  rw [ProofUtil.bv_msb_nat_eq hw x, ProofUtil.bv_msb_nat_eq hw y, BitVec.srem_eq]
  simp only [← BitVec.umod_eq]
  cases hx : x.msb <;> cases hy : y.msb <;>
    simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, show (0 == 1) = false from rfl]
  · exact umod_toNat_if x y
  · rw [neg_toNat_eq y]; exact umod_toNat_if x (-y)
  · rw [neg_toNat_eq x, umod_toNat_if (-x) y, neg_toNat_eq]
  · rw [neg_toNat_eq x, neg_toNat_eq y, umod_toNat_if (-x) (-y), neg_toNat_eq]

private theorem sdivrem_smod_eq {w : Nat} (hw : 0 < w) (x y : BitVec w) :
    sdivrem .smod x.toNat y.toNat w = (x.smod y).toNat := by
  unfold sdivrem BitVec.smod; dsimp only
  rw [ProofUtil.bv_msb_nat_eq hw x, ProofUtil.bv_msb_nat_eq hw y]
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
    · simp only [hu, BitVec.neg_zero, BitVec.toNat_zero, beq_self_eq_true, ↓reduceIte]
    · have hun : ((-x).umod y).toNat ≠ 0 := fun h => hu (BitVec.eq_of_toNat_eq (by simpa using h))
      simp only [hu, beq_eq_false_iff_ne.2 hun, Bool.false_eq_true, ↓reduceIte]
      rw [BitVec.sub_eq_add_neg, BitVec.toNat_add, Nat.add_comm]
  · rw [neg_toNat_eq x, neg_toNat_eq y, umod_toNat_if (-x) (-y), neg_toNat_eq]

private theorem bitvec_toInt_ofInt_of_bounds {w : Nat} (hw : 0 < w) {z : Int}
    (hlo : -(2 ^ (w - 1) : Int) ≤ z) (hhi : z < (2 ^ (w - 1) : Int)) :
    (BitVec.ofInt w z).toInt = z := by
  have hpow : (2 ^ w : Nat) = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  rw [BitVec.toInt_ofInt]
  apply Int.bmod_eq_of_le <;> (rw [hpow]; push_cast; omega)

private theorem ashr_toNat_eq {w : Nat} (hw : 0 < w) (x y : BitVec w) :
    toW (sx x.toNat w >>> min y.toNat w) w = (x.sshiftRight' y).toNat := by
  rw [sx_eq_toInt, toW_eq_ofInt]
  have hmin : x.sshiftRight' y = x.sshiftRight (min y.toNat w) := by
    change x.sshiftRight y.toNat = _
    by_cases hlt : y.toNat ≤ w
    · rw [Nat.min_eq_left hlt]
    · rw [Nat.min_eq_right (by omega)]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_sshiftRight,
        show ¬(y.toNat + i < w) by omega, show ¬(w + i < w) by omega, ↓reduceIte]
  rw [hmin]
  suffices BitVec.ofInt w (x.toInt >>> min y.toNat w) = x.sshiftRight (min y.toNat w) by rw [this]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight]
  have hsh : x.toInt >>> min y.toNat w = x.toInt / (2 ^ min y.toNat w : Nat) :=
    Int.shiftRight_eq_div_pow x.toInt (min y.toNat w)
  have hpos : (0 : Int) < (2 ^ min y.toNat w : Nat) := Int.natCast_pos.2 (Nat.two_pow_pos _)
  have hge1 : (1 : Int) ≤ (2 ^ min y.toNat w : Nat) := by omega
  have hnn : (0 : Int) ≤ (2 ^ (w - 1) : Int) := by
    have : ((2 ^ (w - 1) : Nat) : Int) = (2 ^ (w - 1) : Int) := by simp
    rw [← this]; exact Int.natCast_nonneg _
  have hxm1 : -(2 ^ (w - 1) : Int) ≤ x.toInt := BitVec.le_toInt (x := x)
  have hxm2 : x.toInt < (2 ^ (w - 1) : Int) := BitVec.toInt_lt (x := x)
  have hlo : -(2 ^ (w - 1) : Int) ≤ x.toInt >>> min y.toNat w := by
    rw [hsh]
    have := Int.mul_le_mul_of_nonpos_left (show -(2 ^ (w - 1) : Int) ≤ 0 by omega) hge1
    exact (Int.le_ediv_iff_mul_le hpos).2 (by omega)
  have hhi : x.toInt >>> min y.toNat w < (2 ^ (w - 1) : Int) := by
    rw [hsh]
    have := Int.mul_le_mul_of_nonneg_left hge1 hnn
    exact (Int.ediv_lt_iff_lt_mul hpos).2 (by omega)
  exact bitvec_toInt_ofInt_of_bounds hw hlo hhi

private theorem sext_toNat_eq {aw w : Nat} (hle : aw ≤ w) (x : BitVec aw) :
    toW (sx x.toNat aw) w = (x.signExtend w).toNat := by
  rw [sx_eq_toInt, toW_eq_ofInt]
  suffices BitVec.ofInt w x.toInt = x.signExtend w by rw [this]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le hle]
  by_cases haw : aw = 0
  · subst haw; have hx0 : x = 0#0 := Subsingleton.elim x 0#0; subst hx0; simp
  · have hpow_le : (2 ^ (aw - 1) : Int) ≤ (2 ^ (w - 1) : Int) := by
      have : ((2 ^ (aw - 1) : Nat) : Int) ≤ ((2 ^ (w - 1) : Nat) : Int) :=
        Int.ofNat_le.2 (Nat.pow_le_pow_right (by omega) (by omega))
      simpa using this
    have := BitVec.le_toInt (x := x); have := BitVec.toInt_lt (x := x)
    exact bitvec_toInt_ofInt_of_bounds (by omega) (by omega) (by omega)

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
  | add | mul | and | or | xor | zext | extract _ =>
    simp [Search.apply, Node.sem, wa, wb, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_and,
      BitVec.toNat_or, BitVec.toNat_xor, BitVec.toNat_setWidth, BitVec.extractLsb']
  | sub =>
    simp only [Search.apply, Node.sem, wa, wb, BitVec.toNat_sub]
    congr 1; have := (b.val get w).isLt; omega
  | udiv => exact smtUDiv_toNat (a.val get w) (b.val get w)
  | urem => exact umod_toNat_if (a.val get w) (b.val get w)
  | sdiv => exact sdivrem_sdiv_eq (hwpos (.inl rfl)) (a.val get w) (b.val get w)
  | srem => exact sdivrem_srem_eq (hwpos (.inr (.inl rfl))) (a.val get w) (b.val get w)
  | smod => exact sdivrem_smod_eq (hwpos (.inr (.inr (.inl rfl)))) (a.val get w) (b.val get w)
  | neg => exact neg_toNat_eq (a.val get w)
  | not =>
    simp only [Search.apply, Node.sem, wa, Search.mask]
    rw [← BitVec.toNat_allOnes, ← BitVec.toNat_xor, BitVec.xor_allOnes]
  | shl =>
    simp only [Search.apply, Node.sem, wa, wb]
    have hshl : (a.val get w <<< b.val get w).toNat = ((a.val get w).toNat <<< (b.val get w).toNat) % 2 ^ w :=
      BitVec.toNat_shiftLeft
    rw [hshl]
    by_cases hlt : (b.val get w).toNat < w
    · simp [hlt]
    · simp only [hlt, ↓reduceIte, Nat.shiftLeft_eq]
      rcases Nat.pow_dvd_pow 2 (show w ≤ (b.val get w).toNat by omega) with ⟨q, hq⟩
      rw [hq, ← Nat.mul_assoc, Nat.mul_comm _ (2 ^ w), Nat.mul_assoc, Nat.mul_mod_right]
  | lshr =>
    simp only [Search.apply, Node.sem, wa, wb]
    have hlshr : (a.val get w >>> b.val get w).toNat = (a.val get w).toNat >>> (b.val get w).toNat :=
      BitVec.toNat_ushiftRight (a.val get w) (b.val get w).toNat
    rw [hlshr]
    by_cases hlt : (b.val get w).toNat < w
    · simp [hlt]
    · simp only [hlt, ↓reduceIte, Nat.shiftRight_eq_div_pow]
      exact (Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (a.val get w).isLt
        (Nat.pow_le_pow_right (by omega) (by omega)))).symm
  | ashr => exact ashr_toNat_eq (hwpos (.inr (.inr (.inr rfl)))) (a.val get w) (b.val get w)
  | sext => exact sext_toNat_eq (of_decide_eq_true hsh) (a.val get aw)
  | concat => simp [Search.apply, Node.sem, wa, wb, BitVec.toNat_setWidth, BitVec.toNat_append]
  | ite =>
    simp only [Search.apply, Node.sem, wa, wb]
    have hlt := (c.val get 1).isLt
    have hbit : ((c.val get 1).toNat % 2 == 1) = (c.val get 1).getLsbD 0 := by
      rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
      rcases (show (c.val get 1).toNat = 0 ∨ (c.val get 1).toNat = 1 by omega) with h | h <;> simp [h]
    rw [hbit]; cases (c.val get 1).getLsbD 0 <;> rfl
  | eq =>
    rcases beq_iff_eq.mp hsh with rfl
    simp only [Search.apply, Node.sem, wa, wb, BitVec.setWidth_eq]
    by_cases he : a.val get aw = b.val get aw
    · simp [he]
    · simp [beq_eq_false_iff_ne.2 he,
        show (a.val get aw).toNat ≠ (b.val get aw).toNat from fun h => he (BitVec.eq_of_toNat_eq h)]
  | ult | ule | slt | sle =>
    rcases beq_iff_eq.mp hsh with rfl
    dsimp only [wa, wb]
    simp only [Search.apply, Node.sem, BitVec.setWidth_eq, sx_eq_toInt,
      BitVec.ult, BitVec.ule, BitVec.slt, BitVec.sle, BitVec.toNat_ofBool]
    split <;> rename_i h <;> simp [h]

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

private theorem run_size_toList (env : Nat → Nat) (ns : Array Node) :
    (AIRLean.Symb.run env ns.toList #[]).size = ns.size := by simp [run_size]

private theorem hashMap_getD_of_get? {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    {m : Std.HashMap α β} {k : α} {v d : β} (h : m.get? k = some v) : m.getD k d = v := by
  rw [Std.HashMap.getD_eq_getD_getElem?, ← Std.HashMap.get?_eq_getElem?, h]; rfl

private abbrev NodeWFAt (k : Nat) (n : Node) : Prop :=
  n.a.before k = true ∧ n.b.before k = true ∧ n.c.before k = true ∧ n.shapeOK = true

private abbrev NodesWF (ns : Array Node) : Prop :=
  ∀ k (hk : k < ns.size), NodeWFAt k ns[k]

private theorem nodesWF_push {ns : Array Node} {n : Node}
    (hwf : NodesWF ns) (hn : NodeWFAt ns.size n) : NodesWF (ns.push n) := by
  intro k hk; simp only [Array.size_push] at hk
  by_cases hlt : k < ns.size
  · rw [Array.getElem_push_lt hlt]; exact hwf k hlt
  · have heq : k = ns.size := by omega
    subst k; rw [Array.getElem_push_eq]; exact hn

private theorem tab_eval_node {t : Tab} (hwf : t.WF) (env : Nat → Nat) {k : Nat}
    (hk : k < t.nodes.size) :
    getA (t.eval env) k = ⟨t.nodes[k].sem k env (getA (t.eval env))⟩ := by
  obtain ⟨pre, hsz, hagree, hval⟩ := run_step env t.nodes.toList #[] k (by simpa using hk)
  simp only [Array.size_empty, Nat.zero_add, Array.getElem_toList] at hsz hval
  unfold Tab.eval; rw [hval]; congr 1
  obtain ⟨ha, hb, hc, _⟩ := hwf.1 k hk
  exact ProofUtil.node_sem_ext _ k env ha hb hc fun j hj => hagree j (by omega)

private theorem run_append_singleton (env : Nat → Nat) (ns : List Node) (n : Node) (acc : Array PBV) :
    AIRLean.Symb.run env (ns ++ [n]) acc =
      let r := AIRLean.Symb.run env ns acc
      r.push ⟨n.sem r.size env (getA r)⟩ := by
  rw [ProofUtil.run_append]; rfl

private theorem getA_push_last (xs : Array PBV) (x : PBV) {k : Nat} (hk : xs.size = k) :
    getA (xs.push x) k = x := by
  subst hk; exact ProofUtil.getA_push_self xs x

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
        let fv := if n.op == .var then #[i] else union (union (argFv t n.a) (argFv t n.b)) (argFv t n.c)
        (⟨n.w, .node i⟩, { t with nodes := t.nodes.push n, map := t.map.insert n i, fv := t.fv.push fv }) := rfl
  rw [hmk]
  cases hget : t.map.get? n with
  | some i =>
    dsimp only; obtain ⟨hi, hni⟩ := hwf.2 n i hget
    refine ⟨rfl, hwf, fun _ _ _ => rfl, fun env => ?_⟩
    simp only [Tab.evalArg, Tm.node?, Option.getD_some, Arg.val]
    rw [tab_eval_node hwf env hi]; subst hni; exact BitVec.setWidth_eq _
  | none =>
    dsimp only
    have heval : ∀ env, ({ t with
          nodes := t.nodes.push n, map := t.map.insert n t.nodes.size,
          fv := t.fv.push (if n.op == .var then #[t.nodes.size]
            else union (union (argFv t n.a) (argFv t n.b)) (argFv t n.c)) } : Tab).eval env =
        (t.eval env).push ⟨n.sem t.nodes.size env (getA (t.eval env))⟩ := fun env => by
      unfold Tab.eval; dsimp only; rw [Array.toList_push, run_append_singleton]; dsimp only; rw [run_size_toList]
    refine ⟨rfl, ⟨nodesWF_push hwf.1 ⟨ha, hb, hc, hsh⟩, ?_⟩, fun env k hk => ?_, fun env => ?_⟩
    · intro m j hm
      rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hm
      by_cases hnm : (n == m) = true
      · simp only [hnm, ↓reduceIte, Option.some.injEq] at hm
        have heq := beq_iff_eq.1 hnm; subst hm heq; exact ⟨by simp, by rw [Array.getElem_push_eq]⟩
      · simp only [hnm, ← Std.HashMap.get?_eq_getElem?] at hm
        obtain ⟨hj, hnj⟩ := hwf.2 m j hm; exact ⟨by simp; omega, by rw [Array.getElem_push_lt hj]; exact hnj⟩
    · rw [heval env]; exact ProofUtil.getA_push_lt _ _ (by rw [Tab.eval, run_size_toList]; exact hk)
    · simp only [Tab.evalArg, Tm.node?, Option.getD_some, Arg.val]
      rw [heval env, getA_push_last _ _ (show (t.eval env).size = t.nodes.size from run_size_toList env t.nodes)]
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
    by_cases h1 : idx' < idx; · exact h1
    by_cases h2 : idx' = idx; · subst h2; omega
    have := hc.2.1 idx idx' hidx hidx' (by omega); omega
  exact ⟨idx', hlt, hval⟩

private theorem array_take_succ {α : Type} (xs : Array α) {k : Nat} (hk : k < xs.size) :
    xs.toList.take (k + 1) = xs.toList.take k ++ [xs[k]] := by
  rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp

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
    simp only [Tab.evalTm, Tab.evalArg, hea, Arg.val, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (himm v hea)).symm
  | node root =>
    rw [← Array.foldl_toList]
    generalize t.cone #[e] = cone at hcone hnodes ⊢
    have hinv : ∀ k (hk : k ≤ cone.size),
        let vals := (cone.toList.take k).foldl (valueStep t env) {}
        ∀ idx (hidx : idx < k),
          vals.get? (cone[idx]'(by omega)) = some (getA (t.eval env) (cone[idx]'(by omega))).bv.toNat := by
      intro k; induction k with
      | zero => intro _ idx hidx; omega
      | succ k ih =>
        intro hk
        rw [array_take_succ cone (by omega), List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hprev := ih (by omega)
        let vals0 := (cone.toList.take k).foldl (valueStep t env) {}
        let i := cone[k]'(by omega)
        have hi_lt : i < t.nodes.size := hcone.1 k (by omega)
        have hni_eq : t.nodes[i]! = t.nodes[i] := by simp [hi_lt]
        have heval_i := tab_eval_node hwf env hi_lt
        have hr_eq : (if t.nodes[i]!.op == .var then env i % 2 ^ t.nodes[i]!.w
            else Search.apply t.nodes[i]! (argVal vals0 (wa t.nodes[i]!) t.nodes[i]!.a)
              (argVal vals0 (wb t.nodes[i]!) t.nodes[i]!.b) (argVal vals0 1 t.nodes[i]!.c)) =
            (getA (t.eval env) i).bv.toNat := by
          rw [hni_eq, heval_i]; dsimp only
          by_cases hvar : t.nodes[i].op = .var
          · simp only [hvar, beq_self_eq_true, ↓reduceIte, Node.sem, BitVec.toNat_ofNat]
          · simp only [beq_eq_false_iff_ne.2 hvar, Bool.false_eq_true, ↓reduceIte]
            have hwf_i := hwf.1 i hi_lt
            have hc_i := hcone.2.2.1 k (by omega); rw [hni_eq] at hc_i
            have harg_eq : ∀ (a : Arg) (w : Nat), a.before i = true → (∀ j, a = .node j → j ∈ cone) →
                argVal vals0 w a = (a.val (getA (t.eval env)) w).toNat := fun a w hab hamem => by
              cases a with
              | imm v => simp [argVal, Arg.val, BitVec.toNat_ofNat]
              | node j =>
                obtain ⟨idx', hidx', hval'⟩ := coneOK_lt_of_mem hcone (by omega : k < cone.size)
                  (hamem j rfl) (ProofUtil.arg_before_node_iff.mp hab)
                have hget := hprev idx' hidx'; rw [hval'] at hget
                simp only [argVal, Arg.val, BitVec.toNat_setWidth, vals0, hashMap_getD_of_get? hget]
            rw [harg_eq _ _ hwf_i.1 (hc_i.1 hvar), harg_eq _ _ hwf_i.2.1 hc_i.2.1,
              harg_eq _ _ hwf_i.2.2.1 hc_i.2.2]
            have hnd := hnodes i (Array.getElem_mem (by omega)); rw [hni_eq] at hnd
            exact apply_eq_nodeSem t.nodes[i] i env (getA (t.eval env)) hvar hnd.1 hwf_i.2.2.2 hnd.2
        dsimp only [valueStep]; intro idx hidx
        rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
        by_cases heq : idx = k
        · subst heq; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq]; exact hr_eq
        · have hne : (cone[k]'(by omega) == cone[idx]'(by omega)) = false :=
            beq_eq_false_iff_ne.2 (by have := hcone.2.1 idx k (by omega) (by omega) (by omega); omega)
          simp only [hne, Bool.false_eq_true, ↓reduceIte, ← Std.HashMap.get?_eq_getElem?]
          exact hprev idx (by omega)
    have hfin := hinv cone.size (Nat.le_refl _)
    rw [List.take_of_length_le (by simp)] at hfin
    obtain ⟨ridx, hridx, hrval⟩ := Array.getElem_of_mem (hcone.2.2.2 e (by simp) root hea)
    have hget_root := hfin ridx hridx; rw [hrval] at hget_root
    simp only [argVal, Tab.evalTm, Tab.evalArg, hea, Arg.val, BitVec.toNat_setWidth,
      hashMap_getD_of_get? hget_root]

/-! ## Section 3: `Tab.query` translation soundness (`Term.lean` ↔ `Formula.lean` ↔ `Solve.lean`) -/

private theorem list_forIn_eq_foldl {α β : Type} (xs : List α) (init : β) (f : β → α → β)
    (body : α → β → Id (ForInStep β)) (hb : ∀ x s, body x s = pure (.yield (f s x))) :
    (forIn (m := Id) xs init body) = xs.foldl f init := by
  have hfun : body = fun x s => .yield (f s x) := funext fun x => funext fun s => hb x s
  rw [hfun]; exact ProofUtil.list_forIn_yield_eq_foldl xs init (fun a b => f b a)

private theorem qStep_fold_prefix {t : Tab} {cs : Array Tm} {cone : Array Nat}
    (hwf : t.WF) (hcone : ConeOK t cs cone) :
    ∀ m (hm : m ≤ cone.size),
      let s := (cone.toList.take m).foldl (qStep t) { num := {}, nodes := #[], ins := #[] }
      s.nodes.size = m ∧
      (∀ idx (h : idx < m), s.num.get? (cone[idx]'(by omega)) = some idx) ∧
      NodesWF s.nodes ∧
      (∀ k v, (k, v) ∈ s.ins → ∃ hk : k < m, cone[k]'(by omega) = v ∧ (t.nodes[v]!).op = .var) ∧
      (∀ idx (h : idx < m), (t.nodes[cone[idx]'(by omega)]!).op = .var → (idx, cone[idx]'(by omega)) ∈ s.ins) ∧
      (∀ env,
        let envQ := fun k => env (cone.getD k 0)
        ∀ idx (h : idx < m),
          getA (AIRLean.Symb.run envQ s.nodes.toList #[]) idx = getA (t.eval env) (cone[idx]'(by omega))) := by
  intro m; induction m with
  | zero =>
    intro _; exact ⟨rfl, fun _ h => by omega, fun _ h => by simp at h,
      fun _ _ h => by simp at h, fun _ h => by omega, fun _ _ h => by omega⟩
  | succ m ih =>
    intro hm
    rw [array_take_succ cone (by omega), List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨hsz, hnum, hnd_wf, hins1, hins2, heval⟩ := ih (by omega)
    let s0 := (cone.toList.take m).foldl (qStep t) { num := {}, nodes := #[], ins := #[] }
    let i := cone[m]'(by omega)
    have hi_lt : i < t.nodes.size := hcone.1 m (by omega)
    have hni_eq : t.nodes[i]! = t.nodes[i] := by simp [hi_lt]
    have hwf_i := hwf.1 i hi_lt
    have hci := hcone.2.2.1 m (by omega); rw [hni_eq] at hci
    let num1 := s0.num.insert i s0.nodes.size
    have hnum1 : ∀ idx (h : idx < m + 1), num1.get? (cone[idx]'(by omega)) = some idx := fun idx hidx => by
      dsimp only [num1]; rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
      by_cases heq : idx = m
      · subst idx; simp [i]; exact hsz
      · have hne : (i == cone[idx]'(by omega)) = false :=
          beq_eq_false_iff_ne.2 (by have := hcone.2.1 idx m (by omega) (by omega) (by omega); omega)
        simp only [hne, Bool.false_eq_true, ↓reduceIte, ← Std.HashMap.get?_eq_getElem?]; exact hnum idx (by omega)
    have hre_lookup : ∀ {j}, j < i → j ∈ cone →
        ∃ idx', ∃ _ : idx' < m, cone[idx']'(by omega) = j ∧ num1.getD j 0 = idx' := fun hjlt hjmem => by
      obtain ⟨idx', hidx', hval'⟩ := coneOK_lt_of_mem hcone (by omega : m < cone.size) hjmem hjlt
      have hg := hnum1 idx' (by omega); rw [hval'] at hg
      exact ⟨idx', hidx', hval', hashMap_getD_of_get? hg⟩
    have hre_before : ∀ (a : Arg), a.before i = true → (∀ j, a = .node j → j ∈ cone) →
        (reArg num1 a).before m = true := fun a hab hamem => by
      cases a with
      | imm _ => rfl
      | node j =>
        obtain ⟨idx', hidx', _, hd⟩ := hre_lookup (ProofUtil.arg_before_node_iff.mp hab) (hamem j rfl)
        simp only [reArg, hd, Arg.before, decide_eq_true_eq]; exact hidx'
    let nNew : Node := { t.nodes[i]! with
      a := if t.nodes[i]!.op == .var then .imm 0 else reArg num1 t.nodes[i]!.a,
      b := reArg num1 t.nodes[i]!.b, c := reArg num1 t.nodes[i]!.c }
    have hnNew_wf : NodeWFAt s0.nodes.size nNew := by
      rw [hsz]; dsimp only [nNew]; rw [hni_eq]
      refine ⟨?_, hre_before _ hwf_i.2.1 hci.2.1, hre_before _ hwf_i.2.2.1 hci.2.2, hwf_i.2.2.2⟩
      by_cases hvar : t.nodes[i].op = .var
      · simp [hvar, Arg.before]
      · simp only [beq_eq_false_iff_ne.2 hvar, Bool.false_eq_true, ↓reduceIte]; exact hre_before _ hwf_i.1 (hci.1 hvar)
    refine ⟨by simp [qStep, hsz], hnum1, nodesWF_push hnd_wf hnNew_wf, ?_, ?_, ?_⟩
    · intro k v hmem; dsimp only [qStep] at hmem
      by_cases hvar : t.nodes[cone[m]'(by omega)]!.op = .var
      · simp only [hvar, beq_self_eq_true, ↓reduceIte] at hmem
        rcases Array.mem_push.1 hmem with h1 | h2
        · obtain ⟨hk, hcv, hop⟩ := hins1 k v h1; exact ⟨by omega, hcv, hop⟩
        · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; exact ⟨by omega, by simp [hsz], hvar⟩
      · simp only [beq_eq_false_iff_ne.2 hvar, Bool.false_eq_true, ↓reduceIte] at hmem
        obtain ⟨hk, hcv, hop⟩ := hins1 k v hmem; exact ⟨by omega, hcv, hop⟩
    · intro idx hidx hvar; dsimp only [qStep]
      by_cases heq : idx = m
      · subst idx; simp only [hvar, beq_self_eq_true, ↓reduceIte, hsz]; exact Array.mem_push.2 (.inr rfl)
      · by_cases hv_m : t.nodes[cone[m]'(by omega)]!.op = .var
        · simp only [hv_m, beq_self_eq_true, ↓reduceIte]; exact Array.mem_push.2 (.inl (hins2 idx (by omega) hvar))
        · simp only [beq_eq_false_iff_ne.2 hv_m, Bool.false_eq_true, ↓reduceIte]; exact hins2 idx (by omega) hvar
    · intro env envQ idx hidx
      change getA (AIRLean.Symb.run envQ (s0.nodes.push nNew).toList #[]) idx = _
      rw [Array.toList_push, run_append_singleton]
      have hrun_sz : (AIRLean.Symb.run envQ s0.nodes.toList #[]).size = m := by rw [run_size_toList, hsz]
      by_cases hlt : idx < m
      · rw [ProofUtil.getA_push_lt _ _ (by rw [hrun_sz]; exact hlt)]; exact heval env idx hlt
      · have heq : idx = m := by omega
        subst idx
        rw [getA_push_last _ _ hrun_sz, hrun_sz, tab_eval_node hwf env hi_lt]
        have harg_sem : ∀ (a : Arg) (w : Nat), a.before i = true → (∀ j, a = .node j → j ∈ cone) →
            (reArg num1 a).val (getA (AIRLean.Symb.run envQ s0.nodes.toList #[])) w =
            a.val (getA (t.eval env)) w := fun a w hab hamem => by
          cases a with
          | imm v => rfl
          | node j =>
            obtain ⟨idx', hidx', hval', hd⟩ := hre_lookup (ProofUtil.arg_before_node_iff.mp hab) (hamem j rfl)
            simp only [reArg, hd, Arg.val]; rw [heval env idx' hidx', hval']
        change (⟨nNew.sem m envQ (getA (AIRLean.Symb.run envQ s0.nodes.toList #[]))⟩ : PBV) = _
        dsimp only [nNew]; rw [hni_eq]; congr 1
        by_cases hvar : t.nodes[i].op = .var
        · unfold Node.sem; simp only [hvar, envQ, Array.getD, show m < cone.size by omega, ↓reduceDIte]; rfl
        · unfold Node.sem; simp only [beq_eq_false_iff_ne.2 hvar, Bool.false_eq_true, ↓reduceIte]
          rw [harg_sem t.nodes[i].a t.nodes[i].w hwf_i.1 (hci.1 hvar),
              harg_sem t.nodes[i].b t.nodes[i].w hwf_i.2.1 hci.2.1,
              harg_sem t.nodes[i].a t.nodes[i].aw hwf_i.1 (hci.1 hvar),
              harg_sem t.nodes[i].b t.nodes[i].aw hwf_i.2.1 hci.2.1,
              harg_sem t.nodes[i].b (t.nodes[i].w - t.nodes[i].aw) hwf_i.2.1 hci.2.1,
              harg_sem t.nodes[i].c 1 hwf_i.2.2.1 hci.2.2]
          cases hop : t.nodes[i].op <;> first | (exact absurd hop hvar) | rfl

private theorem qStep_fold_spec {t : Tab} {cs : Array Tm} (hwf : t.WF)
    (hcone : ConeOK t cs (t.cone cs)) :
    let cone := t.cone cs
    let s := cone.toList.foldl (qStep t) { num := {}, nodes := #[], ins := #[] }
    s.nodes.size = cone.size ∧
    (∀ idx (h : idx < cone.size), s.num.get? cone[idx] = some idx) ∧
    NodesWF s.nodes ∧
    (∀ k v, (k, v) ∈ s.ins → ∃ hk : k < cone.size, cone[k] = v ∧ (t.nodes[v]!).op = .var) ∧
    (∀ idx (h : idx < cone.size), (t.nodes[cone[idx]]!).op = .var → (idx, cone[idx]) ∈ s.ins) ∧
    (∀ env,
      let envQ := fun k => env (cone.getD k 0)
      ∀ idx (h : idx < cone.size),
        getA (AIRLean.Symb.run envQ s.nodes.toList #[]) idx = getA (t.eval env) cone[idx]) := by
  have hf := qStep_fold_prefix hwf hcone (t.cone cs).size (Nat.le_refl _)
  rw [List.take_of_length_le (by simp)] at hf; exact hf

private theorem conjStep_fold_spec {t : Tab} {cs : Array Tm}
    {num : Std.HashMap Nat Nat} {nodes0 : Array Node}
    (hnodes0_wf : NodesWF nodes0)
    (hcs_before : ∀ c, c ∈ cs → (reArg num c.a).before nodes0.size = true)
    (env : Nat → Nat) (envQ : Nat → Nat)
    (hcs_val : ∀ c, c ∈ cs →
      ((reArg num c.a).val (getA (AIRLean.Symb.run envQ nodes0.toList #[])) 1).getLsbD 0 =
        (t.evalArg env 1 c.a).getLsbD 0) :
    let (nodes1, acc) := cs.toList.foldl (conjStep num) (nodes0, .imm 1)
    nodes0.size ≤ nodes1.size ∧ acc.before nodes1.size = true ∧ NodesWF nodes1 ∧
    ((acc.val (getA (AIRLean.Symb.run envQ nodes1.toList #[])) 1).getLsbD 0 = true ↔
      ∀ c, c ∈ cs → (t.evalArg env 1 c.a).getLsbD 0 = true) := by
  have hgen : ∀ (xs : List Tm) (nds : Array Node) (acc0 : Arg),
      nodes0.size ≤ nds.size →
      (∀ k (hk : k < nodes0.size),
        getA (AIRLean.Symb.run envQ nds.toList #[]) k = getA (AIRLean.Symb.run envQ nodes0.toList #[]) k) →
      acc0.before nds.size = true → NodesWF nds → (∀ c, c ∈ xs → c ∈ cs) →
      let (nds', acc') := xs.foldl (conjStep num) (nds, acc0)
      nds.size ≤ nds'.size ∧ acc'.before nds'.size = true ∧ NodesWF nds' ∧
      ((acc'.val (getA (AIRLean.Symb.run envQ nds'.toList #[])) 1).getLsbD 0 = true ↔
        (acc0.val (getA (AIRLean.Symb.run envQ nds.toList #[])) 1).getLsbD 0 = true ∧
        ∀ c, c ∈ xs → (t.evalArg env 1 c.a).getLsbD 0 = true) := by
    intro xs; induction xs with
    | nil => intro nds acc0 _ _ hacc hwf_n _; exact ⟨Nat.le_refl _, hacc, hwf_n, by simp⟩
    | cons c tl ih =>
      intro nds acc0 hle hpre hacc hwf_n hsub
      have hc_mem : c ∈ cs := hsub c (List.mem_cons_self ..)
      have hc_bef0 := hcs_before c hc_mem
      have hc_bef : (reArg num c.a).before nds.size = true := ProofUtil.arg_before_mono hc_bef0 hle
      have hc_val_nds : ((reArg num c.a).val (getA (AIRLean.Symb.run envQ nds.toList #[])) 1).getLsbD 0 =
          (t.evalArg env 1 c.a).getLsbD 0 := by
        rw [← hcs_val c hc_mem]; congr 1; exact ProofUtil.arg_val_congr_before hc_bef0 fun j hj => hpre j hj
      dsimp only [List.foldl_cons, conjStep]
      by_cases h1 : acc0 = .imm 1
      · subst h1; simp only [beq_self_eq_true, ↓reduceIte]
        obtain ⟨h1, h2, h3, h4⟩ := ih nds (reArg num c.a) hle hpre hc_bef hwf_n
          (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        refine ⟨h1, h2, h3, ?_⟩; rw [h4, hc_val_nds]
        simp only [Arg.val, show (BitVec.ofNat 1 1).getLsbD 0 = true from rfl, true_and,
          List.mem_cons, forall_eq_or_imp]
      · simp only [beq_eq_false_iff_ne.2 h1, Bool.false_eq_true, ↓reduceIte]
        let nds1 := nds.push { op := .and, w := 1, a := acc0, b := reArg num c.a }
        have hpre1 : ∀ k (hk : k < nodes0.size),
            getA (AIRLean.Symb.run envQ nds1.toList #[]) k = getA (AIRLean.Symb.run envQ nodes0.toList #[]) k := by
          intro k hk; dsimp only [nds1]; rw [Array.toList_push, run_append_singleton,
            ProofUtil.getA_push_lt _ _ (by rw [run_size_toList]; omega)]; exact hpre k hk
        have hsz1 : nds1.size - 1 = nds.size := by simp [nds1]
        change let (nds', acc') := tl.foldl (conjStep num) (nds1, .node (nds1.size - 1)); _
        rw [hsz1]
        obtain ⟨h1', h2, h3, h4⟩ := ih nds1 (.node nds.size) (by simp [nds1]; omega) hpre1
          (by simp [nds1, Arg.before]) (nodesWF_push hwf_n ⟨hacc, hc_bef, rfl, rfl⟩)
          (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        refine ⟨by simp [nds1] at h1'; omega, h2, h3, ?_⟩; rw [h4]
        have hnode_bit : ((Arg.node nds.size).val (getA (AIRLean.Symb.run envQ nds1.toList #[])) 1).getLsbD 0 = true ↔
            (acc0.val (getA (AIRLean.Symb.run envQ nds.toList #[])) 1).getLsbD 0 = true ∧
            (t.evalArg env 1 c.a).getLsbD 0 = true := by
          dsimp only [nds1]; rw [Array.toList_push, run_append_singleton, Arg.val,
            getA_push_last _ _ (run_size_toList envQ nds)]
          simp only [Node.sem, BitVec.setWidth_eq, BitVec.getLsbD_and, Bool.and_eq_true, hc_val_nds]
        rw [hnode_bit, and_assoc]; simp only [List.mem_cons, forall_eq_or_imp]
  obtain ⟨h1, h2, h3, h4⟩ := hgen cs.toList nodes0 (.imm 1) (Nat.le_refl _)
    (fun _ _ => rfl) rfl hnodes0_wf (fun _ hc => Array.mem_toList_iff.1 hc)
  refine ⟨h1, h2, h3, ?_⟩; rw [h4]
  simp only [Arg.val, show (BitVec.ofNat 1 1).getLsbD 0 = true from rfl, true_and, Array.mem_toList_iff]

private theorem tabQuery_conj_spec {t : Tab} {cs : Array Tm} (hwf : t.WF)
    (hcone : ConeOK t cs (t.cone cs)) (env : Nat → Nat) :
    let s := (t.cone cs).toList.foldl (qStep t) { num := {}, nodes := #[], ins := #[] }
    let (nodes1, acc) := cs.toList.foldl (conjStep s.num) (s.nodes, .imm 1)
    let envQ := fun k => env ((t.cone cs).getD k 0)
    acc.before nodes1.size = true ∧ NodesWF nodes1 ∧
    ((acc.val (getA (AIRLean.Symb.run envQ nodes1.toList #[])) 1).getLsbD 0 = true ↔
      ∀ c, c ∈ cs → (t.evalArg env 1 c.a).getLsbD 0 = true) := by
  obtain ⟨hsz, hnum, hnd_wf, _, _, heval⟩ := qStep_fold_spec hwf hcone
  let s := (t.cone cs).toList.foldl (qStep t) { num := {}, nodes := #[], ins := #[] }
  let envQ := fun k => env ((t.cone cs).getD k 0)
  have hcs_bef : ∀ c, c ∈ cs → (reArg s.num c.a).before s.nodes.size = true := fun c hc => by
    cases hca : c.a with
    | imm _ => rfl
    | node j =>
      obtain ⟨idx, hidx, hval⟩ := Array.getElem_of_mem (hcone.2.2.2 c hc j hca)
      have hg := hnum idx hidx; rw [hval] at hg
      dsimp only [s]; simp only [reArg, hashMap_getD_of_get? hg, Arg.before, decide_eq_true_eq, hsz]; exact hidx
  have hcs_val : ∀ c, c ∈ cs →
      ((reArg s.num c.a).val (getA (AIRLean.Symb.run envQ s.nodes.toList #[])) 1).getLsbD 0 =
        (t.evalArg env 1 c.a).getLsbD 0 := fun c hc => by
    cases hca : c.a with
    | imm _ => rfl
    | node j =>
      obtain ⟨idx, hidx, hval⟩ := Array.getElem_of_mem (hcone.2.2.2 c hc j hca)
      have hg := hnum idx hidx; rw [hval] at hg
      have hev := heval env idx hidx; rw [hval] at hev
      dsimp only [s, envQ]; simp only [reArg, Tab.evalArg, Arg.val, hashMap_getD_of_get? hg]; rw [hev]
  obtain ⟨_, hacc, h1wf, hconj⟩ := conjStep_fold_spec hnd_wf hcs_bef env envQ hcs_val
  exact ⟨hacc, h1wf, hconj⟩

/-- **Well-formedness of `Tab.query`.** For any well-formed term table `t` and valid topological
cone `t.cone cs`, `(t.query cs).1` passes `Prog.wf`. -/
theorem tabQuery_wf {t : Tab} {cs : Array Tm} (hwf : t.WF) (hcone : ConeOK t cs (t.cone cs)) :
    (t.query cs).1.wf = true := by
  unfold Tab.query; dsimp only; rw [← Array.foldl_toList, ← Array.foldl_toList]
  obtain ⟨hacc_bef, h1_wf, _⟩ := tabQuery_conj_spec hwf hcone (fun _ => 0)
  rcases hfold : cs.toList.foldl (conjStep _) _ with ⟨nodes1, acc⟩
  rw [hfold] at hacc_bef h1_wf
  have hwf_all := nodesWF_push h1_wf (n := { op := .not, w := 1, a := acc }) ⟨hacc_bef, rfl, rfl, rfl⟩
  unfold Prog.wf
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range]
  refine ⟨fun k hk => ?_, by simp [Arg.before]⟩
  rw [getElem!_pos _ k hk]
  obtain ⟨h1, h2, h3, h4⟩ := hwf_all k hk; simp [h1, h2, h3, h4]

/-- **Input-mapping specification of `Tab.query`.** `(t.query cs).2` records the exact bijection
between `.var` nodes in the renumbered query `Prog` and `.var` nodes in `t.cone cs`. -/
theorem tabQuery_ins_spec {t : Tab} {cs : Array Tm} (hwf : t.WF) (hcone : ConeOK t cs (t.cone cs)) :
    (∀ k v, (k, v) ∈ (t.query cs).2 →
      ∃ hk : k < (t.cone cs).size, (t.cone cs)[k] = v ∧ (t.nodes[v]!).op = .var) ∧
    (∀ idx (h : idx < (t.cone cs).size),
      (t.nodes[(t.cone cs)[idx]]!).op = .var → (idx, (t.cone cs)[idx]) ∈ (t.query cs).2) := by
  unfold Tab.query; rw [← Array.foldl_toList]
  obtain ⟨_, _, _, hins1, hins2, _⟩ := qStep_fold_spec hwf hcone
  exact ⟨hins1, hins2⟩

/-- **Exact semantic equivalence of `Tab.query`.** Under the lifted environment
`envQ k := env ((t.cone cs).getD k 0)`, the query program `(t.query cs).1` holds iff the conjunction
of `cs` is false in `t` under `env`. -/
theorem tabQuery_eval_iff {t : Tab} {cs : Array Tm} (hwf : t.WF) (hcone : ConeOK t cs (t.cone cs))
    (env : Nat → Nat) :
    let envQ := fun k => env ((t.cone cs).getD k 0)
    (t.query cs).1.holds envQ ↔ ¬ (∀ c, c ∈ cs → (t.evalArg env 1 c.a).getLsbD 0 = true) := by
  intro envQ; unfold Tab.query; dsimp only; rw [← Array.foldl_toList, ← Array.foldl_toList]
  obtain ⟨_, _, hconj⟩ := tabQuery_conj_spec hwf hcone env
  rcases hfold : cs.toList.foldl (conjStep _) _ with ⟨nodes1, acc⟩
  rw [hfold] at hconj
  unfold Prog.holds Prog.goalBit Prog.vals; dsimp only at hconj ⊢
  rw [Array.toList_push, run_append_singleton,
    show (nodes1.push { op := .not, w := 1, a := acc }).size - 1 = nodes1.size by simp,
    Arg.val, getA_push_last _ _ (run_size_toList envQ nodes1)]
  simp only [Node.sem, BitVec.setWidth_eq, BitVec.getLsbD_not, Nat.zero_lt_one, decide_true,
    Bool.true_and, Bool.not_eq_true', Bool.eq_false_iff]
  exact not_congr hconj

/-- **End-to-end LRAT soundness of `Tab.query` (`Symb.Prog.holds_of_check_opt`).** -/
theorem tabQuery_unsat_of_check_opt {t : Tab} {cs : Array Tm} (hwf : t.WF)
    (hcone : ConeOK t cs (t.cone cs)) (proof : Array LRAT.IntAction)
    (hcheck : LRAT.check proof (t.query cs).1.optProg.1.cnfS = true) :
    ∀ env, ¬ (∀ c, c ∈ cs → (t.evalArg env 1 c.a).getLsbD 0 = true) := fun env =>
  (tabQuery_eval_iff hwf hcone env).1
    (Prog.holds_of_check_opt (t.query cs).1 (tabQuery_wf hwf hcone) proof hcheck
      (fun k => env ((t.cone cs).getD k 0)))

/-- **End-to-end constant-true short-circuit soundness of `Tab.query` (`Prog.holds_of_opt_imm`).** -/
theorem tabQuery_unsat_of_opt_imm {t : Tab} {cs : Array Tm} (hwf : t.WF)
    (hcone : ConeOK t cs (t.cone cs)) {v : Nat}
    (hrep : (t.query cs).1.optProg.1.goal.rep (t.query cs).1.optProg.1.simp.reps = .imm v)
    (hv : (v % 2 == 1) = true) :
    ∀ env, ¬ (∀ c, c ∈ cs → (t.evalArg env 1 c.a).getLsbD 0 = true) := fun env =>
  (tabQuery_eval_iff hwf hcone env).1
    (Prog.holds_of_opt_imm (t.query cs).1 (tabQuery_wf hwf hcone) hrep hv
      (fun k => env ((t.cone cs).getD k 0)))

/-- **Soundness of `Search.checkFault`'s entailment query.** -/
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
    exfalso; apply hunsat env; intro c hc
    rcases Array.mem_push.1 hc with hh | rfl
    · exact hhyps c hh
    · rw [hneg env, hcl]; rfl

/-- **Soundness of `Tab.query` SAT counterexample models.** -/
theorem tabQuery_invalid_model_sound {t : Tab} {cs : Array Tm} (hwf : t.WF)
    (hcone : ConeOK t cs (t.cone cs)) (env : Nat → Nat)
    (hfalse : (t.query cs).1.goalBit (fun k => env ((t.cone cs).getD k 0)) = false) :
    ∀ c, c ∈ cs → (t.evalArg env 1 c.a).getLsbD 0 = true := by
  have hnot : ¬ (t.query cs).1.holds (fun k => env ((t.cone cs).getD k 0)) := by
    unfold Prog.holds; rw [hfalse]; exact Bool.false_ne_true
  exact Classical.byContradiction fun h => hnot ((tabQuery_eval_iff hwf hcone env).2 h)

/-! ## Section 4: `undef-use`, `SVal`, private memory (`AMem.cut`), and vectors/aggregates -/

/-- **Soundness of `undef-use` (`unreachable`) checks.** -/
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
  unfold Eval.step; dsimp only
  generalize (p.fns.getD fi default).code.getD pci default = ins at hins hline ⊢
  obtain ⟨op, dst, l, note⟩ := ins; simp only at hins hline; subst hins hline; rfl

/-- **Soundness of Stage C's concrete integer comparisons (`Search.icmpC` ↔ `Sem.IntSpec.icmp`).** -/
theorem sval_icmpC_eq_intSpec (pred : IR.ICmp) {w : Nat} (x y : BitVec w) :
    Search.icmpC pred x.toNat y.toNat w = if IntSpec.icmp pred x y then 1 else 0 := by
  have hcan := IR.Lower.canonICmp_intSpec_eq pred x y
  dsimp only at hcan; rw [← hcan]
  unfold Search.icmpC IR.Lower.canonICmpPair IntSpec.icmp
  cases pred <;>
    simp only [sx_eq_toInt, BitVec.ult, BitVec.ule, BitVec.slt, BitVec.sle]
  case eq | ne =>
    by_cases h : x = y
    · simp [h]
    · simp [h, show x.toNat ≠ y.toNat from fun he => h (BitVec.eq_of_toNat_eq he)]

/-- **Soundness of Stage C's concrete wrapping arithmetic (`Search.conc` ↔ `BitVec`).** -/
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
  refine ⟨by simp [Search.conc, BitVec.toNat_add], ?_, by simp [Search.conc, BitVec.toNat_mul],
    by simp [Search.conc, BitVec.toNat_and], by simp [Search.conc, BitVec.toNat_or],
    by simp [Search.conc, BitVec.toNat_xor],
    fun hlt => by simp [Search.conc, hlt, BitVec.toNat_shiftLeft],
    fun hlt => by simp [Search.conc, hlt, BitVec.toNat_ushiftRight], ?_, ?_, ?_⟩
  · dsimp only [Search.conc, toU, toW]; rw [BitVec.toNat_sub]
    have hy := y.isLt
    have hcast : ((2 ^ w : Nat) : Int) = (2 ^ w : Int) := by simp
    have hadd : ((2 ^ w - y.toNat + x.toNat : Nat) : Int) = ((x.toNat : Int) - (y.toNat : Int)) + (2 ^ w : Int) := by omega
    rw [← Int.add_emod_right _ (2 ^ w : Int), ← hadd, ← hcast, ← Int.natCast_emod, Int.toNat_natCast]
  · intro hlt; unfold Search.conc; simp only [hlt, ↓reduceIte]
    have h := ashr_toNat_eq hw x y
    rw [Nat.min_eq_left (by omega)] at h; exact h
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

private theorem amem_cut_cells_fold (lo hi : Int) (xs : List (Int × Cell))
    (cur : Std.HashMap Int Cell) (o : Int) :
    ((∃ c, (o, c) ∈ xs ∧ o < hi ∧ o + c.n > lo) →
      (xs.foldl (cutCellStep lo hi) cur).get? o = none) ∧
    ((¬ ∃ c, (o, c) ∈ xs ∧ o < hi ∧ o + c.n > lo) →
      (xs.foldl (cutCellStep lo hi) cur).get? o = cur.get? o) := by
  induction xs generalizing cur with
  | nil => exact ⟨fun ⟨_, hm, _⟩ => by simp at hm, fun _ => rfl⟩
  | cons p tl ih =>
    rcases p with ⟨qo, qc⟩; dsimp only [List.foldl_cons]
    obtain ⟨ih1, ih2⟩ := ih (cutCellStep lo hi cur (qo, qc))
    refine ⟨?_, ?_⟩
    · rintro ⟨c, hm, h1, h2⟩
      by_cases htl : ∃ c', (o, c') ∈ tl ∧ o < hi ∧ o + c'.n > lo
      · exact ih1 htl
      · rw [ih2 htl]
        rcases List.mem_cons.1 hm with hpair | hmem
        · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          simp [cutCellStep, h1, h2, Std.HashMap.get?_eq_getElem?]
        · exact absurd ⟨c, hmem, h1, h2⟩ htl
    · intro hno
      rw [ih2 (fun ⟨c', hm', h1, h2⟩ => hno ⟨c', List.mem_cons_of_mem _ hm', h1, h2⟩)]
      unfold cutCellStep; dsimp only
      by_cases hcond : (decide (qo < hi) && decide (qo + qc.n > lo)) = true
      · simp only [hcond, ↓reduceIte]
        symb_norm at hcond
        have hne : qo ≠ o := fun heq => by subst heq; exact hno ⟨qc, List.mem_cons_self .., hcond⟩
        simp [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_erase, beq_eq_false_iff_ne.2 hne]
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]

/-- **Soundness of private-memory cell invalidation (`AMem.cut`).** -/
theorem amem_cut_cells_spec (m : AMem) (lo hi o : Int) :
    (m.cut lo hi).cells.get? o =
      match m.cells.get? o with
      | some c => if o < hi ∧ o + c.n > lo then none else some c
      | none => none := by
  have hcells_eq : (m.cut lo hi).cells = m.cells.toList.foldl (cutCellStep lo hi) m.cells := by
    unfold AMem.cut; dsimp only [Id.run, pure, bind]
    exact list_forIn_eq_foldl m.cells.toList m.cells (cutCellStep lo hi) _ fun ⟨_, _⟩ _ => by
      dsimp only [cutCellStep]; split <;> rfl
  rw [hcells_eq]
  obtain ⟨h1, h2⟩ := amem_cut_cells_fold lo hi m.cells.toList m.cells o
  cases hg : m.cells.get? o with
  | none =>
    rw [h2 (fun ⟨c, hm, _, _⟩ => by
      have := Std.HashMap.mem_toList_iff_getElem?_eq_some.1 hm
      rw [← Std.HashMap.get?_eq_getElem?, hg] at this; cases this), hg]
  | some c =>
    have hmem : (o, c) ∈ m.cells.toList :=
      Std.HashMap.mem_toList_iff_getElem?_eq_some.2 (by rwa [← Std.HashMap.get?_eq_getElem?])
    by_cases hov : o < hi ∧ o + c.n > lo
    · simp only [hov]; exact h1 ⟨c, hmem, hov⟩
    · simp only [hov, ↓reduceIte]
      rw [h2 (fun ⟨c', hm', ha, hb⟩ => by
        have := Std.HashMap.mem_toList_iff_getElem?_eq_some.1 hm'
        rw [← Std.HashMap.get?_eq_getElem?, hg] at this; cases this; exact hov ⟨ha, hb⟩), hg]

private def cutFillStep (lo hi : Int) (nf : Array (Int × Int × Nat)) (f : Int × Int × Nat) :
    Array (Int × Int × Nat) :=
  let (a, b, v) := f
  if b ≤ lo || a ≥ hi then nf.push (a, b, v)
  else
    let nf := if a < lo then nf.push (a, lo, v) else nf
    if b > hi then nf.push (hi, b, v) else nf

/-- **Soundness of private-memory fill interval trimming (`AMem.cut`).** -/
theorem amem_cut_fills_spec (m : AMem) (lo hi x : Int) (v : Nat) :
    (∃ a b, (a, b, v) ∈ (m.cut lo hi).fills ∧ a ≤ x ∧ x < b) ↔
    (¬ (lo ≤ x ∧ x < hi) ∧ ∃ a b, (a, b, v) ∈ m.fills ∧ a ≤ x ∧ x < b) := by
  have hfills_eq : (m.cut lo hi).fills = m.fills.toList.foldl (cutFillStep lo hi) #[] := by
    unfold AMem.cut; dsimp only [Id.run, pure, bind]; rw [← Array.forIn_toList]
    exact list_forIn_eq_foldl m.fills.toList #[] (cutFillStep lo hi) _ fun ⟨a, b, v⟩ nf => by
      dsimp only [cutFillStep]
      by_cases h : (b ≤ lo || a ≥ hi) = true
      · simp only [h, ↓reduceIte]; rfl
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : a < lo <;> by_cases h2 : b > hi <;> simp only [h1, h2, ↓reduceIte] <;> rfl
  rw [hfills_eq]
  have hpush : ∀ (arr : Array (Int × Int × Nat)) (p q : Int) (fv : Nat),
      (∃ a b, (a, b, v) ∈ arr.push (p, q, fv) ∧ a ≤ x ∧ x < b) ↔
      (∃ a b, (a, b, v) ∈ arr ∧ a ≤ x ∧ x < b) ∨ (fv = v ∧ p ≤ x ∧ x < q) := by
    intro arr p q fv; simp only [Array.mem_push, Prod.mk.injEq]
    exact ⟨fun ⟨a, b, h, h1, h2⟩ => h.elim (fun h => .inl ⟨a, b, h, h1, h2⟩)
      (fun ⟨ha, hb, hv⟩ => .inr ⟨hv.symm, ha ▸ h1, hb ▸ h2⟩),
      fun h => h.elim (fun ⟨a, b, h, h1, h2⟩ => ⟨a, b, .inl h, h1, h2⟩)
        (fun ⟨hv, h1, h2⟩ => ⟨p, q, .inr ⟨rfl, rfl, hv.symm⟩, h1, h2⟩)⟩
  suffices hgen : ∀ (xs : List (Int × Int × Nat)) (acc : Array (Int × Int × Nat)),
      (∃ a b, (a, b, v) ∈ xs.foldl (cutFillStep lo hi) acc ∧ a ≤ x ∧ x < b) ↔
      ((∃ a b, (a, b, v) ∈ acc ∧ a ≤ x ∧ x < b) ∨
       (¬ (lo ≤ x ∧ x < hi) ∧ ∃ a b, (a, b, v) ∈ xs ∧ a ≤ x ∧ x < b)) by
    simpa [Array.mem_toList_iff] using hgen m.fills.toList #[]
  intro xs; induction xs with
  | nil => intro acc; simp
  | cons f tl ih =>
    intro acc; rcases f with ⟨fa, fb, fv⟩
    dsimp only [List.foldl_cons]; rw [ih]
    have hstep : (∃ a b, (a, b, v) ∈ cutFillStep lo hi acc (fa, fb, fv) ∧ a ≤ x ∧ x < b) ↔
        ((∃ a b, (a, b, v) ∈ acc ∧ a ≤ x ∧ x < b) ∨
         (¬ (lo ≤ x ∧ x < hi) ∧ fv = v ∧ fa ≤ x ∧ x < fb)) := by
      unfold cutFillStep; dsimp only
      by_cases hdisj : (decide (fb ≤ lo) || decide (fa ≥ hi)) = true
      · simp only [hdisj, ↓reduceIte, hpush]; symb_norm at hdisj; grind
      · simp only [hdisj, Bool.false_eq_true, ↓reduceIte]; symb_norm at hdisj
        by_cases hleft : fa < lo <;> by_cases hright : fb > hi <;>
          simp only [hleft, hright, ↓reduceIte, hpush] <;> grind
    rw [hstep]; simp only [List.mem_cons, Prod.mk.injEq]; grind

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

private theorem svrel_array_set {ses : Array SV} {ves : Array Val}
    (hsz : ses.size = ves.size) (helem : ∀ i (h : i < ses.size), SVRel ses[i] (ves[i]'(by omega)))
    {k : Nat} (hk : k < ves.size) {s : SV} {v : Val} (hs : SVRel s v) :
    ∀ i (hi : i < (ses.set! k s).size), SVRel (ses.set! k s)[i] ((ves.set k v)[i]'(by simp [hsz] at hi ⊢; omega)) := by
  intro i hi
  have hi' : i < ses.size := by simp at hi; exact hi
  by_cases hik : i = k
  · subst hik; simp only [Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds_self, Array.getElem_set_self]; exact hs
  · simp only [Array.set!_eq_setIfInBounds]
    rw [Array.getElem_setIfInBounds_ne (by omega) (Ne.symm hik),
        Array.getElem_set_ne (by omega) (by omega) (Ne.symm hik)]
    exact helem i hi'

/-- **Soundness of Stage C's `insPath` against `Sem.Eval.insertVal`.** -/
theorem insPath_sound : ∀ (path : List Nat) (agg : SV) (vagg : Val) (elem : SV) (velem vout : Val),
    SVRel agg vagg → SVRel elem velem →
    Eval.insertVal vagg path velem = .ok vout →
    SVRel (Search.insPath agg path elem) vout
  | [], _, _, _, _, _, _, he, hins => by
    simp only [Eval.insertVal, pure, Except.pure, Except.ok.injEq] at hins; subst hins; exact he
  | k :: rest, _, _, elem, velem, vout, hagg, he, hins => by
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
          simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hins; subst hins
          have hk' : k < ses.size := by omega
          have hsub_rel : SVRel (Search.insPath (ses.getD k .none) rest elem) x := by
            simp only [Array.getD, hk', ↓reduceDIte]
            exact insPath_sound rest ses[k] ves[k] elem velem x (helem k hk') he hsub
          unfold Search.insPath
          exact SVRel.agg (by simp [hsz]) (svrel_array_set hsz helem hk hsub_rel)
      · simp only [hk, ↓reduceDIte, throw, throwThe, MonadExceptOf.throw] at hins; cases hins

/-- Executable `extractvalue` loop of `Symb/Exec.lean`. -/
def extractPath (a : SV) (path : List Nat) : SV :=
  path.foldl (fun x k => match x with | .t es => es.getD k .none | _ => .none) a

/-- **Soundness of Stage C's `extractvalue` path traversal against `Sem.Eval.extractVal`.** -/
theorem extractVal_sound : ∀ (path : List Nat) (agg : SV) (vagg vout : Val),
    SVRel agg vagg → Eval.extractVal vagg path = .ok vout → SVRel (extractPath agg path) vout
  | [], _, _, _, hagg, hext => by
    simp only [Eval.extractVal, pure, Except.pure, Except.ok.injEq] at hext; subst hext; exact hagg
  | k :: rest, _, _, vout, hagg, hext => by
    cases hagg with
    | int | flt | ptr | vec _ _ => simp [Eval.extractVal, throw, throwThe, MonadExceptOf.throw] at hext
    | agg hsz helem =>
      rename_i ses ves
      unfold Eval.extractVal at hext
      by_cases hk : k < ves.size
      · simp only [hk, ↓reduceDIte] at hext
        have hk' : k < ses.size := by omega
        unfold extractPath; simp only [List.foldl_cons, Array.getD, hk', ↓reduceDIte]
        exact extractVal_sound rest ses[k] ves[k] vout (helem k hk') hext
      · simp only [hk, ↓reduceDIte, throw, throwThe, MonadExceptOf.throw] at hext; cases hext

/-- **Soundness of concrete vector `extractelement` and `insertelement`.** -/
theorem vec_extract_insert_sound {ses : Array SV} {ves : Array Val}
    (hvec : SVRel (.t ses) (.vec ves)) {idx : Nat} (hidx : idx < ves.size)
    {elem : SV} {velem : Val} (he : SVRel elem velem) :
    SVRel (ses[idx]'(by cases hvec with | vec hsz _ => omega)) ves[idx] ∧
    SVRel (.t (ses.set! idx elem)) (.vec (ves.set idx velem)) := by
  cases hvec with
  | vec hsz helem => exact ⟨helem idx (by omega), SVRel.vec (by simp [hsz]) (svrel_array_set hsz helem hidx he)⟩

/-! ## Section 5: Total cone builder, executable `ConeOK` checker, and builder-rule soundness -/

/-- Mark a node operand in a boolean reachability array (reuses `AIRLean.Prove.markArg`). -/
abbrev markArg := AIRLean.Prove.markArg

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
`qsort`). -/
def coneTotal (t : Tab) (cs : Array Tm) : Array Nat :=
  let init := cs.toList.foldl (fun acc c => markArg acc c.a) (Array.replicate t.nodes.size false)
  collectMarked (markDown t.nodes t.nodes.size init)

private theorem getD_eq_true_iff (a : Array Bool) (i : Nat) :
    a.getD i false = true ↔ a[i]? = some true := by
  rw [Array.getD_eq_getD_getElem?]; cases a[i]? with | none => simp | some b => cases b <;> simp

private theorem markArg_mono {need : Array Bool} {a : Arg} {i : Nat}
    (h : need.getD i false = true) : (markArg need a).getD i false = true :=
  (getD_eq_true_iff _ _).2 (AIRLean.Prove.markArg_mono a ((getD_eq_true_iff _ _).1 h))

private theorem markArg_self {need : Array Bool} {j : Nat} (hj : j < need.size) :
    (markArg need (.node j)).getD j false = true := by
  simp [markArg, AIRLean.Prove.markArg, Array.getD_eq_getD_getElem?, hj]

private theorem markArg_ge {need : Array Bool} {a : Arg} {k i : Nat}
    (hb : a.before k = true) (hki : k ≤ i) :
    (markArg need a).getD i false = need.getD i false := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, AIRLean.Prove.markArg_above hb hki]

private theorem size_markNode (nodes : Array Node) (need : Array Bool) (k : Nat) :
    (markNode nodes need k).size = need.size := by
  unfold markNode; split <;> try rfl
  dsimp only; rw [AIRLean.Prove.markArg_size, AIRLean.Prove.markArg_size]
  split <;> simp [AIRLean.Prove.markArg_size]

private theorem markNode_mono {nodes : Array Node} {need : Array Bool} {k i : Nat}
    (h : need.getD i false = true) : (markNode nodes need k).getD i false = true := by
  unfold markNode; split <;> try exact h
  apply markArg_mono; apply markArg_mono; split <;> first | exact h | exact markArg_mono h

private theorem markNode_ge {t : Tab} (hwf : t.WF) {need : Array Bool} {k i : Nat}
    (hk : k < t.nodes.size) (hki : k ≤ i) :
    (markNode t.nodes need k).getD i false = need.getD i false := by
  unfold markNode; split <;> try rfl
  obtain ⟨ha, hb, hc, _⟩ := hwf.1 k hk
  simp only [getElem!_pos t.nodes k hk, markArg_ge hc hki, markArg_ge hb hki]
  split <;> first | rfl | exact markArg_ge ha hki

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
  | m + 1, hm, need, _, hmi => by
    unfold markDown
    rw [markDown_ge hwf m (by omega) _ (by omega), markNode_ge hwf (by omega) (by omega)]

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
      have hpre : need.getD m false = true := by
        rw [← markNode_ge hwf (by omega) (Nat.le_refl m),
          ← markDown_ge hwf m (by omega) _ (Nat.le_refl m)]; exact hmark
      have hget : t.nodes[m]! = t.nodes[m] := by simp [show m < t.nodes.size by omega]
      obtain ⟨ha, hb, hc, _⟩ := hwf.1 m (by omega)
      let n0 := if t.nodes[m].op == .var then need else markArg need t.nodes[m].a
      have hn0_sz : n0.size = t.nodes.size := by dsimp only [n0]; split <;> simp [AIRLean.Prove.markArg_size, hsz]
      have hmn : markNode t.nodes need m = markArg (markArg n0 t.nodes[m].b) t.nodes[m].c := by
        unfold markNode; simp only [hpre, ↓reduceIte, hget, n0]
      refine ⟨fun hnv j hja => ?_, fun j hjb => ?_, fun j hjc => ?_⟩
      · rw [hget] at hnv hja
        have hjlt : j < m := ProofUtil.arg_before_node_iff.mp (hja ▸ ha)
        refine markDown_mono _ _ (hmn ▸ markArg_mono (markArg_mono ?_))
        simp only [n0, beq_eq_false_iff_ne.2 hnv, Bool.false_eq_true, ↓reduceIte, hja]
        exact markArg_self (by omega)
      · rw [hget] at hjb
        have hjlt : j < m := ProofUtil.arg_before_node_iff.mp (hjb ▸ hb)
        exact markDown_mono _ _ (hmn ▸ markArg_mono (hjb ▸ markArg_self (by omega)))
      · rw [hget] at hjc
        have hjlt : j < m := ProofUtil.arg_before_node_iff.mp (hjc ▸ hc)
        exact markDown_mono _ _ (hmn ▸ hjc ▸ markArg_self (by rw [AIRLean.Prove.markArg_size]; omega))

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
    refine ⟨hsz.trans (AIRLean.Prove.markArg_size init c.a), fun i hi => hmono i (markArg_mono hi), fun c' hc' j hj hlt => ?_⟩
    rcases List.mem_cons.1 hc' with rfl | htl
    · exact hmono j (by rw [hj]; exact markArg_self hlt)
    · exact hmem c' htl j hj (by rw [AIRLean.Prove.markArg_size]; exact hlt)

private theorem mem_collectMarked_iff (need : Array Bool) (j : Nat) :
    j ∈ collectMarked need ↔ j < need.size ∧ need.getD j false = true := by
  unfold collectMarked; rw [← Array.mem_toList_iff, List.toList_toArray, List.mem_filter, List.mem_range]

/-- **Total topological cone soundness (`ConeOK`).** -/
theorem coneTotal_ok {t : Tab} (hwf : t.WF) (cs : Array Tm)
    (hcs : ∀ c, c ∈ cs → c.a.before t.nodes.size = true) :
    ConeOK t cs (coneTotal t cs) := by
  unfold coneTotal; dsimp only
  let init := cs.toList.foldl (fun acc c => markArg acc c.a) (Array.replicate t.nodes.size false)
  let marked := markDown t.nodes t.nodes.size init
  change ConeOK t cs (collectMarked marked)
  have hinit := foldl_markArg_spec cs.toList (Array.replicate t.nodes.size false)
  have hinit_sz : init.size = t.nodes.size := by simpa [init, Array.size_replicate] using hinit.1
  have hmarked_sz : marked.size = t.nodes.size := (size_markDown t.nodes t.nodes.size init).trans hinit_sz
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro idx hidx
    have hlt := ((mem_collectMarked_iff marked _).1 (Array.getElem_mem hidx)).1; omega
  · intro idx1 idx2 h1 h2 hlt
    have hpw : ((List.range marked.size).filter (fun i => marked.getD i false)).Pairwise (· < ·) :=
      List.pairwise_lt_range.filter _
    simp only [collectMarked, List.size_toArray] at h1 h2
    simp only [collectMarked, List.getElem_toArray]
    exact List.pairwise_iff_getElem.1 hpw idx1 idx2 h1 h2 hlt
  · intro idx hidx
    obtain ⟨hlt, htrue⟩ := (mem_collectMarked_iff marked _).1 (Array.getElem_mem hidx)
    have hlt' : (collectMarked marked)[idx] < t.nodes.size := by omega
    obtain ⟨ha, hb, hc⟩ := markDown_closed hwf t.nodes.size (Nat.le_refl _) init hinit_sz hlt' htrue
    obtain ⟨hba, hbb, hbc, _⟩ := hwf.1 _ hlt'
    have hget : t.nodes[(collectMarked marked)[idx]]! = t.nodes[(collectMarked marked)[idx]] := by simp [hlt']
    have hclose : ∀ {a : Arg} (j : Nat), a.before (collectMarked marked)[idx] = true → a = .node j →
        marked.getD j false = true → j ∈ collectMarked marked := fun j hba hja hm =>
      (mem_collectMarked_iff marked j).2 ⟨by have := ProofUtil.arg_before_node_iff.mp (hja ▸ hba); omega, hm⟩
    exact ⟨fun hnv j hja => hclose j hba (hget ▸ hja) (ha hnv j hja),
      fun j hjb => hclose j hbb (hget ▸ hjb) (hb j hjb),
      fun j hjc => hclose j hbc (hget ▸ hjc) (hc j hjc)⟩
  · intro c hc j hca
    have hjlt : j < t.nodes.size := ProofUtil.arg_before_node_iff.mp (hca ▸ hcs c hc)
    exact (mem_collectMarked_iff marked j).2
      ⟨by omega, markDown_mono t.nodes t.nodes.size (hinit.2.2 c (Array.mem_toList_iff.2 hc) j hca (by simp [hjlt]))⟩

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
  intro i j hi hj hij; induction j with
  | zero => omega
  | succ j' ih =>
    by_cases he : i = j'
    · subst he; exact hadj i hj
    · exact Nat.lt_trans (ih (by omega) (by omega)) (hadj j' hj)

private theorem argInCone_iff (cone : Array Nat) (a : Arg) :
    argInCone cone a = true ↔ ∀ j, a = .node j → j ∈ cone := by
  cases a with
  | imm _ => simp [argInCone]
  | node j => simp only [argInCone, Arg.node.injEq, forall_eq', Array.contains_iff_mem]

/-- **Equivalence of executable `coneOKB` and `ConeOK`.** -/
theorem coneOKB_iff (t : Tab) (cs : Array Tm) (cone : Array Nat) :
    coneOKB t cs cone = true ↔ ConeOK t cs cone := by
  unfold coneOKB ConeOK
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    Array.all_eq_true, decide_eq_true_eq, argInCone_iff]
  have hget : ∀ k (hk : k < cone.size), cone[k]! = cone[k] := fun k hk => by simp [hk]
  constructor
  · rintro ⟨⟨⟨hb, hord⟩, hcl⟩, hroots⟩
    refine ⟨hb, fun idx1 idx2 h1 h2 hlt => adj_lt_implies_lt cone (fun k hk => by
      have h := hord k (by omega); rwa [hget k (by omega), hget (k + 1) hk] at h) h1 h2 hlt,
      fun idx hidx => by
        obtain ⟨⟨ha, hb'⟩, hc⟩ := hcl idx hidx
        exact ⟨fun hnv => ha.elim (fun hv => absurd hv hnv) id, hb', hc⟩,
      fun c hc => by obtain ⟨idx, hidx, rfl⟩ := Array.getElem_of_mem hc; exact hroots idx hidx⟩
  · rintro ⟨hb, hord, hcl, hroots⟩
    refine ⟨⟨⟨hb, fun idx hidx => by
      rw [hget idx (by omega), hget (idx + 1) (by omega)]; exact hord idx (idx + 1) (by omega) (by omega) (by omega)⟩,
      fun idx hidx => by
        obtain ⟨ha, hb', hc⟩ := hcl idx hidx
        exact ⟨⟨if hv : (t.nodes[cone[idx]]!).op = .var then .inl hv else .inr (ha hv), hb'⟩, hc⟩⟩,
      fun idx hidx => hroots cs[idx] (Array.getElem_mem hidx)⟩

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

/-- **Soundness of Stage C's `not` builder rules (`notT`).** -/
theorem tab_not_rule_sound {t : Tab} (hwf : t.WF) {x : Tm}
    (hxb : x.a.before t.nodes.size = true) :
    (∀ i (hi : i < t.nodes.size), x.a = .node i → t.nodes[i].op = .not → t.nodes[i].w = 1 →
      t.nodes[i].a.before t.nodes.size = true ∧
      ∀ env, t.evalArg env 1 t.nodes[i].a = ~~~(t.evalArg env 1 x.a)) ∧
    (let (r, t') := (Search.mk { op := .not, w := 1, a := x.a }).run t
     r.w = 1 ∧ t'.WF ∧
     (∀ env k, k < t.nodes.size → getA (t'.eval env) k = getA (t.eval env) k) ∧
     (∀ env, t'.evalArg env 1 r.a = ~~~(t.evalArg env 1 x.a))) := by
  refine ⟨fun i hi hxa hop hw1 => ⟨Arg.before_mono (hwf.1 i hi).1 (by omega), fun env => ?_⟩, ?_⟩
  · simp only [Tab.evalArg, hxa, Arg.val]; rw [tab_eval_node hwf env hi]
    cases hnd : t.nodes[i] with
    | mk op w aw aa bb cc =>
      rw [hnd] at hop hw1; dsimp only at hop hw1; subst hop hw1
      simp only [Node.sem, BitVec.setWidth_eq, BitVec.not_not]; rfl
  · have hmk := tab_mk_sound hwf { op := .not, w := 1, a := x.a } hxb rfl rfl rfl
    rcases hm : (Search.mk { op := .not, w := 1, a := x.a }).run t with ⟨r, t'⟩
    rw [hm] at hmk; exact ⟨hmk.1, hmk.2.1, hmk.2.2.1, fun env => by rw [hmk.2.2.2 env]; rfl⟩

/-- **Soundness of Stage C's `zext` builder rules (`zextT`).** -/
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
    have hmk := tab_mk_sound hwf { op := .zext, w := x.w + k, aw := t.nodes[i].aw, a := t.nodes[i].a }
      (Arg.before_mono ha_bef (by omega)) rfl rfl (by simp only [Node.shapeOK, decide_eq_true_eq]; omega)
    rcases hm : (Search.mk { op := .zext, w := x.w + k, aw := t.nodes[i].aw, a := t.nodes[i].a }).run t with ⟨r, t'⟩
    rw [hm] at hmk
    refine ⟨hmk.1, hmk.2.1, hmk.2.2.1, fun env => ?_⟩
    rw [hmk.2.2.2 env]; simp only [Tab.evalTm, Tab.evalArg, hxa, Arg.val]; rw [tab_eval_node hwf env hi]
    cases hnd : t.nodes[i] with
    | mk op w aw aa bb cc =>
      rw [hnd] at hop hwx haw_le; dsimp only at hop hwx haw_le; subst hop hwx
      simp only [Node.sem, BitVec.setWidth_eq]; exact (ProofUtil.bv_setWidth_setWidth_of_le _ haw_le).symm
  · have hmk := tab_mk_sound hwf { op := .zext, w := x.w + k, aw := x.w, a := x.a } hxb rfl rfl
      (by simp only [Node.shapeOK, decide_eq_true_eq]; omega)
    rcases hm : (Search.mk { op := .zext, w := x.w + k, aw := x.w, a := x.a }).run t with ⟨r, t'⟩
    rw [hm] at hmk; exact ⟨hmk.1, hmk.2.1, hmk.2.2.1, fun env => by rw [hmk.2.2.2 env]; rfl⟩

/-- **Soundness of Stage C's binary node construction (`bin`'s `mk` path).** -/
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
    (∀ env, t'.evalArg env rw r.a = n.sem (r.node?.getD 0) env (getA (t.eval env))) :=
  tab_mk_sound hwf _ hxb hyb rfl (by
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)

/-- **Soundness of Stage C's width-narrowing optimization (`narrow`) lifted to `Tab.evalArg`.** -/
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
  have hvk : (t.evalArg env w y.a).setWidth k ≠ 0#k := fun h0 => hne (BitVec.eq_of_toNat_eq (by
    have ht := congrArg BitVec.toNat h0
    rw [Narrow.toNat_setWidth_of_lt _ (hle_y (by omega))] at ht; simpa using ht))
  rw [Narrow.smtUDiv_of_ne _ _ hvk, Narrow.smtUDiv_of_ne _ _ hne]
  exact Narrow.narrow_udiv _ _ (hle_x (by omega)) (hle_y (by omega)) hkw

end AIRLean.Symb.TabSound
