import AIRLean.Symb.SimpDefs
import AIRLean.Symb.Encode
import AIRLean.Symb.Poly
import AIRLean.Overflow.KnownBits
import AIRLean.Symb.ProofUtil

/-!
# Word-level simplification before bit-blasting

`Prog.simp p` walks the nodes in order and gives each one a representative (`SState.reps`): the
node itself, an earlier node with the same value, or an immediate. It folds nodes whose operands
are all immediates (`Node.sem` on them), applies local identities (`Node.rule`: `x + 0`, `x * 1`,
`x &&& 0`, `x - x`, `ite` on a constant, ...) and merges a node with an earlier node that has the
same operation and the same operands after both were replaced by their representatives, the
operands of commutative operations in a fixed order (`Node.canon`). The hash map that finds such
an earlier node is only a hint: the earlier node's operands are compared before it is used.
`add`, `sub`, `mul` and `neg` nodes also get a polynomial in the other nodes (`Symb/Poly.lean`,
`SState.polys`); a node whose normalised polynomial is a constant, a single node or the
polynomial of an earlier node of its width is replaced by it (`SState.polyRep`), which decides
ring identities such as `(x + 1) * y = x * y + y` before bit-blasting. Polynomials of more than
256 monomial factors are not kept (the node is its own atom).

`Prog.encodeS` is `Prog.encode` with every operand replaced by its representative and the
constraints of the replaced nodes left out. `holds_of_unsat_simp`: if it is unsatisfiable, the
goal holds for every environment; `holds_of_check_simp` the same from Lean's LRAT checker on its
CNF. Leaving a constraint out is always sound (fewer constraints, more models), so the proof only
needs that every constraint kept holds for the true node values, and that representatives have
the value of the node they stand for (`Good`).
-/

namespace AIRLean.Symb

open Std.Tactic.BVDecide Std.Sat

/-! ## Values of a well-formed program -/

theorem Arg.val_congr (a : Arg) (w : Nat) {get get' : Nat → PBV}
    (h : ∀ j, a = .node j → get j = get' j) : a.val get w = a.val get' w :=
  ProofUtil.arg_val_congr a w h

/-- A node with other operands that have the same values has the same value. -/
theorem Node.sem_args (n : Node) (a b c : Arg) (k : Nat) (env : Nat → Nat) (get get' : Nat → PBV)
    (ha : ∀ w, a.val get' w = n.a.val get w) (hb : ∀ w, b.val get' w = n.b.val get w)
    (hc : ∀ w, c.val get' w = n.c.val get w) :
    ({ n with a, b, c } : Node).sem k env get' = n.sem k env get := by
  obtain ⟨op, w, aw, a0, b0, c0⟩ := n
  simp only [Node.sem, ha, hb, hc]

theorem Node.sem_index (n : Node) (h : n.op ≠ .var) (k k' : Nat) (env : Nat → Nat)
    (get : Nat → PBV) : n.sem k env get = n.sem k' env get :=
  ProofUtil.node_sem_index_irrel n h k k' env get

theorem Prog.wf_node (p : Prog) (hwf : p.wf = true) (k : Nat) (hk : k < p.nodes.size) :
    p.nodes[k].a.before k = true ∧ p.nodes[k].b.before k = true ∧
    p.nodes[k].c.before k = true ∧ p.nodes[k].shapeOK = true :=
  ProofUtil.prog_wf_node hwf hk

theorem Prog.wf_goal (p : Prog) (hwf : p.wf = true) : p.goal.before p.nodes.size = true :=
  ProofUtil.prog_wf_goal hwf

/-- The value of node `k` is its operation on the values of the other nodes. -/
theorem Prog.vals_eq (p : Prog) (hwf : p.wf = true) (env : Nat → Nat) (k : Nat)
    (hk : k < p.nodes.size) :
    getA (p.vals env) k = ⟨p.nodes[k].sem k env (getA (p.vals env))⟩ := by
  obtain ⟨pre, hsize, hagree, hval⟩ := run_step env p.nodes.toList #[] k (by simpa using hk)
  simp only [Array.size_empty, Nat.zero_add] at hsize hval
  simp only [Prog.vals, hval, Array.getElem_toList]
  obtain ⟨ha, hb, hc, -⟩ := p.wf_node hwf k hk
  have harg : ∀ (x : Arg), x.before k = true → ∀ w,
      x.val (getA (run env p.nodes.toList #[])) w = x.val (getA pre) w := by
    intro x hx w
    apply Arg.val_congr
    intro j hj
    subst hj
    simp only [Arg.before, decide_eq_true_eq] at hx
    exact (hagree j (by omega)).symm
  congr 1
  have := Node.sem_args p.nodes[k] p.nodes[k].a p.nodes[k].b p.nodes[k].c k env (getA pre)
    (getA (run env p.nodes.toList #[])) (harg _ ha) (harg _ hb) (harg _ hc)
  exact this.symm

theorem Prog.width_eq (p : Prog) (hwf : p.wf = true) (env : Nat → Nat) (k : Nat)
    (hk : k < p.nodes.size) : (getA (p.vals env) k).w = p.nodes[k].w := by
  rw [p.vals_eq hwf env k hk]

/-! ## Soundness -/

theorem Arg.val_imm_mod (v w w' : Nat) (get : Nat → PBV) :
    (Arg.imm (v % 2 ^ w)).val get w' = ((Arg.imm v).val get w).setWidth w' := by
  simp only [Arg.val]
  rw [← BitVec.ofNat_toNat, BitVec.toNat_ofNat]

theorem asRep_ok {wOf : Nat → Nat} {w : Nat} {a r : Arg} (h : asRep wOf w a = some r)
    (get : Nat → PBV) (hw : ∀ j, a = .node j → (get j).w = wOf j) :
    ∀ w', r.val get w' = (a.val get w).setWidth w' := by
  intro w'
  cases a with
  | imm v => simp only [asRep, Option.some.injEq] at h; subst h; exact Arg.val_imm_mod v w w' get
  | node j =>
    simp only [asRep] at h
    split at h
    · next hj =>
      simp only [Option.some.injEq] at h
      subst h
      have hw' := hw j rfl
      simp only [Arg.val]
      generalize get j = g at hw' ⊢
      obtain ⟨gw, bv⟩ := g
      simp only at hw' ⊢
      subst hw'
      subst hj
      simp
    · contradiction

theorem asRep_before {wOf : Nat → Nat} {w k : Nat} {a r : Arg} (h : asRep wOf w a = some r)
    (ha : a.before k = true) : r.before k = true := by
  cases a with
  | imm v => simp only [asRep, Option.some.injEq] at h; subst h; rfl
  | node j =>
    simp only [asRep] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; exact ha
    · contradiction

theorem Arg.val_of_immIs {a : Arg} {w v : Nat} (h : a.immIs w v = true) (get : Nat → PBV) :
    a.val get w = BitVec.ofNat w v := by
  cases a with
  | node => simp [Arg.immIs] at h
  | imm u =>
    simp only [Arg.immIs, beq_iff_eq] at h
    apply BitVec.eq_of_toNat_eq
    simp [Arg.val, h]

theorem allOnes_eq_ofNat (w : Nat) : BitVec.allOnes w = BitVec.ofNat w (2 ^ w - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_allOnes, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos w) Nat.one_pos)]

@[simp] theorem Arg.val_imm (v w : Nat) (get : Nat → PBV) : (Arg.imm v).val get w = BitVec.ofNat w v :=
  rfl

theorem getLsbD_ofNat_one (v : Nat) : (BitVec.ofNat 1 v).getLsbD 0 = decide (v % 2 = 1) := by
  rw [BitVec.getLsbD_ofNat]
  simp only [Nat.testBit, Nat.shiftRight_zero, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h]

theorem getElem_ofNat_one (v : Nat) : (BitVec.ofNat 1 v)[0] = decide (v % 2 = 1) := by
  rw [← BitVec.getLsbD_eq_getElem, getLsbD_ofNat_one]

theorem bitvec_extract_self {w : Nat} (x : BitVec w) : x.extractLsb' 0 w = x := by
  ext i hi; simp

theorem Node.rule_ok {m : Node} {r : Arg} (h : m.rule = some r) (k : Nat) (env : Nat → Nat)
    (get : Nat → PBV) : m.sem k env get = r.val get m.w := by
  obtain ⟨op, w, aw, a, b, c⟩ := m
  have z := fun (h : b.immIs w 0 = true) => Arg.val_of_immIs h get
  have one := fun (h : b.immIs w 1 = true) => Arg.val_of_immIs h get
  have ones := fun (h : b.immIs w (2 ^ w - 1) = true) => Arg.val_of_immIs h get
  cases op <;> simp only [Node.rule] at h <;> (repeat' split at h) <;>
    simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp_all [Node.sem, ← allOnes_eq_ofNat, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq',
      BitVec.sshiftRight_eq', getElem_ofNat_one, BitVec.ult, BitVec.ule,
      BitVec.slt, BitVec.sle]
  all_goals
    first
    | (subst_vars; simp)
    | (cases ‹_ ∧ _›; subst_vars; exact bitvec_extract_self _)

theorem Node.rule_mem {m : Node} {r : Arg} (h : m.rule = some r) :
    r = m.a ∨ r = m.b ∨ r.isImm = true := by
  obtain ⟨op, w, aw, a, b, c⟩ := m
  cases op <;> simp only [Node.rule] at h <;> (repeat' split at h) <;>
    simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;> simp [Arg.isImm]

theorem Node.sem_canon (n : Node) (k : Nat) (env : Nat → Nat) (get : Nat → PBV) :
    n.canon.sem k env get = n.sem k env get := by
  simp only [Node.canon]
  by_cases h : (n.comm && n.b.lt n.a) = true
  · have hc := ((Bool.and_eq_true _ _).mp h).1
    rw [ite_eq_left_iff.mpr (fun h' => absurd h h'), ite_eq_left_iff.mpr (fun h' => absurd h h')]
    obtain ⟨op, w, aw, a, b, c⟩ := n
    cases op <;> simp [Node.comm] at hc <;>
      simp [Node.sem, BitVec.add_comm, BitVec.mul_comm, BitVec.and_comm, BitVec.or_comm,
        BitVec.xor_comm, BEq.comm]
  · rw [ite_eq_right_iff.mpr (fun h' => absurd h' h), ite_eq_right_iff.mpr (fun h' => absurd h' h)]

theorem Node.canon_ab (n : Node) :
    (n.canon.a = n.a ∧ n.canon.b = n.b) ∨ (n.canon.a = n.b ∧ n.canon.b = n.a) := by
  by_cases h : (n.comm && n.b.lt n.a) = true <;> simp [Node.canon, h]

theorem Node.sem_imm (m : Node) (h : m.op ≠ .var) (ha : m.a.isImm = true) (hb : m.b.isImm = true)
    (hc : m.c.isImm = true) (k : Nat) (env env' : Nat → Nat) (get get' : Nat → PBV) :
    m.sem k env get = m.sem k env' get' := by
  obtain ⟨op, w, aw, a, b, c⟩ := m
  cases a <;> cases b <;> cases c <;> simp only [Arg.isImm, Bool.false_eq_true] at ha hb hc
  cases op <;> simp_all [Node.sem]

theorem Node.shapeOK_eq {m n : Node} (h1 : m.op = n.op) (h2 : m.w = n.w) (h3 : m.aw = n.aw) :
    m.shapeOK = n.shapeOK := by
  obtain ⟨op, w, aw, a, b, c⟩ := m
  obtain ⟨op', w', aw', a', b', c'⟩ := n
  simp only at h1 h2 h3
  subst h1 h2 h3
  rfl

theorem Arg.before_mono {a : Arg} {j k : Nat} (h : a.before j = true) (hjk : j ≤ k) :
    a.before k = true :=
  ProofUtil.arg_before_mono h hjk

theorem getD_push_lt {α : Type} {xs : Array α} {x d : α} {i : Nat} (h : i < xs.size) :
    (xs.push x).getD i d = xs.getD i d := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_push_lt h,
    Array.getElem?_eq_getElem h]

theorem getD_push_eq {α : Type} {xs : Array α} {x d : α} {i : Nat} (h : xs.size = i) :
    (xs.push x).getD i d = x := by
  subst h; rw [Array.getD_eq_getD_getElem?, Array.getElem?_push_size]; rfl

/-! ### Polynomials -/

theorem argPoly_ok {polys : Array Poly} {wOf : Nat → Nat} {get : Nat → PBV} {k : Nat}
    (hpoly : ∀ i, i < k → (Arg.node i).val get (wOf i) =
      Poly.eval (atomV get (wOf i)) (polys.getD i (Poly.atom i)))
    (w : Nat) (a : Arg) (ha : a.before k = true) :
    a.val get w = Poly.eval (atomV get w) (argPoly polys wOf w a) := by
  cases a with
  | imm v => simp [argPoly, Poly.eval_const]
  | node j =>
    simp only [argPoly]
    split
    · next hw =>
      simp only [Arg.before, decide_eq_true_eq] at ha
      have := hpoly j ha
      rw [hw] at this
      exact this
    · rw [Poly.eval_atom]; rfl

theorem Node.poly_ok {m : Node} {f : Arg → Poly} {P : Poly} (h : m.poly f = some P)
    (x : Nat → BitVec m.w) (k : Nat) (env : Nat → Nat) (get : Nat → PBV)
    (ha : m.a.val get m.w = Poly.eval x (f m.a)) (hb : m.b.val get m.w = Poly.eval x (f m.b)) :
    m.sem k env get = Poly.eval x P := by
  obtain ⟨op, w, aw, a, b, c⟩ := m
  cases op <;> simp only [Node.poly, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp only at ha hb x ⊢ <;>
    simp only [Node.sem, Poly.eval_append, Poly.eval_neg, Poly.eval_mul, ha, hb,
      BitVec.sub_eq_add_neg]

theorem SState.polyOf_ok {st : SState} {wOf : Nat → Nat} {m : Node} {P : Poly}
    (h : st.polyOf wOf m = some P) {get : Nat → PBV} {k : Nat}
    (hpoly : ∀ i, i < k → (Arg.node i).val get (wOf i) =
      Poly.eval (atomV get (wOf i)) (st.polys.getD i (Poly.atom i)))
    (ha : m.a.before k = true) (hb : m.b.before k = true) (k' : Nat) (env : Nat → Nat) :
    Poly.eval (atomV get m.w) P = m.sem k' env get := by
  simp only [SState.polyOf, Option.filter_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨Q, hQ, rfl⟩, -⟩ := h
  rw [Poly.eval_norm, Node.poly_ok hQ (atomV get m.w) k' env get (argPoly_ok hpoly _ _ ha)
    (argPoly_ok hpoly _ _ hb)]

theorem Poly.eval_constOf {w : Nat} (x : Nat → BitVec w) {P : Poly} {c : Nat}
    (h : P.constOf? = some c) : Poly.eval x P = BitVec.ofNat w c := by
  unfold Poly.constOf? at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp [Poly.eval, Mono.eval]

theorem pbv_eq {g : PBV} {w : Nat} (hw : g.w = w) {s : BitVec w} (h : g.bv.setWidth w = s) :
    g = ⟨s⟩ := by
  obtain ⟨gw, bv⟩ := g
  simp only at hw h
  subst hw
  simp only [BitVec.setWidth_eq] at h
  subst h
  rfl

theorem SState.polyRep_ok {st : SState} {wOf : Nat → Nat} {k w : Nat} {P : Poly} {r : Arg}
    (h : st.polyRep wOf k w P = some r) {get : Nat → PBV}
    (hpoly : ∀ i, i < k → (Arg.node i).val get (wOf i) =
      Poly.eval (atomV get (wOf i)) (st.polys.getD i (Poly.atom i)))
    (hnode : ∀ j, j < k → (get j).w = wOf j) {s : BitVec w}
    (hs : Poly.eval (atomV get w) P = s) :
    (∀ w', r.val get w' = s.setWidth w') ∧ r.before k = true := by
  unfold SState.polyRep at h
  split at h
  · next c hc =>
    simp only [Option.some.injEq] at h
    subst h
    rw [Poly.eval_constOf _ hc] at hs
    subst hs
    exact ⟨fun w' => Arg.val_imm_mod c w w' get, rfl⟩
  · generalize st.polyCand k w P = j at h
    split at h
    · next hj =>
      obtain ⟨hjk, hw, hor⟩ := hj
      simp only [Option.some.injEq] at h
      subst h
      have hx : atomV get w j = s := by
        rw [← hs]
        rcases hor with h1 | h1
        · rw [h1, Poly.eval_atom]
        · have := hpoly j hjk; rw [hw, h1] at this; exact this
      have hg := pbv_eq ((hnode j hjk).trans hw) hx
      refine ⟨fun w' => ?_, by simp [Arg.before, hjk]⟩
      simp only [Arg.val]
      rw [hg]
    · contradiction

/-! ### Bit-slice, power-of-2, and tiling rewrites -/

private theorem bitvec_ofNat_mod {w : Nat} (v : Nat) :
    BitVec.ofNat w v = BitVec.ofNat w (v % 2 ^ w) :=
  BitVec.eq_of_toNat_eq (by simp)

theorem exactPow2?_ok {w v j : Nat} (h : exactPow2? w v = some j) :
    j < w ∧ v % 2 ^ w = 2 ^ j := by
  simp only [exactPow2?] at h
  split at h
  · contradiction
  · split at h
    · next hc =>
      simp only [Option.some.injEq] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      exact ⟨h ▸ hc.1, (h ▸ hc.2).symm⟩
    · contradiction

private theorem exactPow2?_toBV {w v j : Nat} (h : exactPow2? w v = some j) :
    j < w ∧ BitVec.ofNat w v = BitVec.ofNat w (2 ^ j) := by
  obtain ⟨hjw, hv⟩ := exactPow2?_ok h
  have hp := (ProofUtil.bv_pow2_lt_bounds hjw).2.1
  exact ⟨hjw, BitVec.eq_of_toNat_eq (by simp [hv, Nat.mod_eq_of_lt hp])⟩

private theorem bitvec_div_mul_add_mod {w : Nat} (x : BitVec w) (d : Nat) :
    BitVec.ofNat w (x.toNat / d * d) + BitVec.ofNat w (x.toNat % d) = x := by
  have hdm : x.toNat / d * d + x.toNat % d = x.toNat := by
    have := Nat.div_add_mod x.toNat d; rw [Nat.mul_comm] at this; exact this
  have hle : x.toNat / d * d < 2 ^ w := by have := x.isLt; omega
  have hmod : x.toNat % d < 2 ^ w := by have := x.isLt; omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hle, Nat.mod_eq_of_lt hmod,
    hdm, Nat.mod_eq_of_lt x.isLt]

theorem bitvec_smtUDiv_pow2 {w j : Nat} (x : BitVec w) (hj : j < w) :
    x.smtUDiv (BitVec.ofNat w (2 ^ j)) = x >>> (BitVec.ofNat w j) := by
  obtain ⟨hjw, hp, _⟩ := ProofUtil.bv_pow2_lt_bounds hj
  rw [ProofUtil.bv_smtUDiv_eq_udiv x (Nat.two_pow_pos j) hp]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_udiv, BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hjw,
    Nat.shiftRight_eq_div_pow]

theorem bitvec_umod_pow2 {w j : Nat} (x : BitVec w) (hj : j < w) :
    x.umod (BitVec.ofNat w (2 ^ j)) = x &&& BitVec.ofNat w (2 ^ j - 1) := by
  obtain ⟨_, hp, hpm⟩ := ProofUtil.bv_pow2_lt_bounds hj
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_umod, BitVec.toNat_and, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hpm,
    Nat.and_two_pow_sub_one_eq_mod]

theorem bitvec_extract_extract {n : Nat} (x : BitVec n) (lo0 w0 lo w : Nat) (h : lo + w ≤ w0) :
    (x.extractLsb' lo0 w0).extractLsb' lo w = x.extractLsb' (lo0 + lo) w := by
  ext i hi; simp [BitVec.getElem_extractLsb', show lo + i < w0 by omega, Nat.add_assoc]

theorem bitvec_extract_zext {n : Nat} (x : BitVec n) (v lo w : Nat) (hv : n ≤ v) (h : lo + w ≤ n) :
    (x.setWidth v).extractLsb' lo w = x.extractLsb' lo w := by
  ext i hi; simp [BitVec.getElem_extractLsb', show lo + i < v by omega]

theorem bitvec_extract_concat_lo {w aw lo rw : Nat} (hi : BitVec aw) (loB : BitVec (w - aw))
    (haw : aw ≤ w) (h : lo + rw ≤ w - aw) :
    ((hi ++ loB).setWidth w).extractLsb' lo rw = loB.extractLsb' lo rw := by
  ext i hi'; simp [BitVec.getElem_extractLsb', show lo + i < w by omega, BitVec.getLsbD_append]; omega

theorem bitvec_extract_concat_hi {w aw lo rw : Nat} (hi : BitVec aw) (loB : BitVec (w - aw))
    (haw : aw ≤ w) (h1 : w - aw ≤ lo) (h2 : lo - (w - aw) + rw ≤ aw) :
    ((hi ++ loB).setWidth w).extractLsb' lo rw = hi.extractLsb' (lo - (w - aw)) rw := by
  ext i hi'
  simp [BitVec.getElem_extractLsb', show lo + i < w by omega, BitVec.getLsbD_append,
    show ¬ lo + i < w - aw by omega]
  congr 1; omega

theorem bitvec_concat_extract {n w aw lo : Nat} (x : BitVec n) (haw : aw ≤ w) :
    ((x.extractLsb' (lo + (w - aw)) aw) ++ (x.extractLsb' lo (w - aw))).setWidth w =
      x.extractLsb' lo w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb']
  by_cases h : i < w - aw
  · simp [h]
  · simp only [h, ↓reduceIte, show i - (w - aw) < aw by omega, decide_true, Bool.true_and]
    congr 1; omega

theorem bitvec_shl_eq_mul_pow2 {w k : Nat} (x : BitVec w) (hk : k < w) :
    (x >>> BitVec.ofNat w k) <<< BitVec.ofNat w k =
      (x >>> BitVec.ofNat w k) * BitVec.ofNat w (2 ^ k) := by
  obtain ⟨hkw, hp, _⟩ := ProofUtil.bv_pow2_lt_bounds hk
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ushiftRight,
    Nat.mod_eq_of_lt hkw, Nat.mod_eq_of_lt hp, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]

theorem bitvec_tile_shl_add {w k : Nat} (x : BitVec w) (hk : k < w) :
    ((x >>> BitVec.ofNat w k) <<< BitVec.ofNat w k) + (x &&& BitVec.ofNat w (2 ^ k - 1)) = x := by
  obtain ⟨hkw, _, hpm⟩ := ProofUtil.bv_pow2_lt_bounds hk
  have hL : (x >>> BitVec.ofNat w k) <<< BitVec.ofNat w k = BitVec.ofNat w (x.toNat / 2 ^ k * 2 ^ k) :=
    BitVec.eq_of_toNat_eq (by
      simp [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.toNat_shiftLeft,
        BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt hkw, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq])
  have hR : x &&& BitVec.ofNat w (2 ^ k - 1) = BitVec.ofNat w (x.toNat % 2 ^ k) :=
    BitVec.eq_of_toNat_eq (by
      have hm : x.toNat % 2 ^ k < 2 ^ w := Nat.lt_of_le_of_lt (Nat.mod_le _ _) x.isLt
      simp [BitVec.toNat_and, Nat.mod_eq_of_lt hpm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hm])
  rw [hL, hR]; exact bitvec_div_mul_add_mod x (2 ^ k)

theorem bitvec_tile_shl_or {w k : Nat} (x : BitVec w) (hk : k < w) :
    ((x >>> BitVec.ofNat w k) <<< BitVec.ofNat w k) ||| (x &&& BitVec.ofNat w (2 ^ k - 1)) = x := by
  have hkw := (ProofUtil.bv_pow2_lt_bounds hk).1
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hkw, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ofNat,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, Nat.testBit_two_pow_sub_one, hi,
    decide_true, Bool.true_and]
  by_cases hik : i < k <;> simp [hik, show ¬ i < k → k + (i - k) = i by omega]

theorem bitvec_tile_udiv_add {w : Nat} (x d : BitVec w) :
    (x.smtUDiv d) * d + (x.umod d) = x := by
  by_cases hd : d = 0
  · subst hd; exact BitVec.eq_of_toNat_eq (by simp [BitVec.umod_eq])
  · simp only [BitVec.smtUDiv, hd, ↓reduceIte, BitVec.udiv_eq]
    have hL : (x / d) * d = BitVec.ofNat w (x.toNat / d.toNat * d.toNat) :=
      BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_mul, BitVec.toNat_udiv])
    have hR : x.umod d = BitVec.ofNat w (x.toNat % d.toNat) :=
      BitVec.eq_of_toNat_eq (by
        have hm : x.toNat % d.toNat < 2 ^ w := Nat.lt_of_le_of_lt (Nat.mod_le _ _) x.isLt
        simp [BitVec.umod_eq, BitVec.toNat_umod, Nat.mod_eq_of_lt hm])
    rw [hL, hR]; exact bitvec_div_mul_add_mod x d.toNat

/-- What the simplifier records for node `i` (representative `r`, node over representatives `m`),
under the node values of `env`. -/
structure Good (p : Prog) (env : Nat → Nat) (i : Nat) (r : Arg) (m : Node) : Prop where
  rep : ∀ w, r.val (getA (p.vals env)) w = (Arg.node i).val (getA (p.vals env)) w
  rep_before : r.before (i + 1) = true
  var_eq : p.nodes[i]!.op = .var → m.op = .var
  shape : m.shapeOK = true
  w : m.w = p.nodes[i]!.w
  a : m.a.before i = true
  b : m.b.before i = true
  c : m.c.before i = true
  sem : (⟨m.sem i env (getA (p.vals env))⟩ : PBV) = getA (p.vals env) i

/-- Soundness of a packed `KnownBits` entry against a `PBV`. -/
def SimpKBSound (p : Σ w, AIRLean.KnownBits w) (v : PBV) : Prop :=
  ∃ h : p.1 = v.w, (h ▸ p.2).Sound v.bv

theorem simpArgKB_sound {kbs : Array (Σ w, AIRLean.KnownBits w)} {getV : Nat → PBV}
    (a : Arg) (w : Nat)
    (h : ∀ i, a = .node i → SimpKBSound (getSimpKB kbs i) (getV i)) :
    (simpArgKB kbs w a).Sound (a.val getV w) := by
  cases a with
  | imm v => exact AIRLean.KnownBits.sound_const (BitVec.ofNat w v)
  | node i =>
    have hi := h i rfl
    simp only [simpArgKB, Arg.val]
    generalize getSimpKB kbs i = p at hi ⊢
    generalize getV i = v at hi ⊢
    cases p with
    | mk pw pkb =>
      cases v with
      | mk vbv =>
        obtain ⟨hw, hs⟩ := hi
        dsimp only at hw hs ⊢
        subst hw
        split
        · next hle => exact AIRLean.KnownBits.sound_zext hle hs
        · next hgt => exact AIRLean.KnownBits.sound_trunc (by omega) hs

theorem kbMulRange_sound {w : Nat} {kx ky : AIRLean.KnownBits w} {x y : BitVec w}
    (hx : kx.Sound x) (hy : ky.Sound y) : (kbMulRange kx ky).Sound (x * y) := by
  unfold kbMulRange
  dsimp only
  split
  · next hlt =>
    have hle : x.toNat * y.toNat ≤ kx.uMax * ky.uMax :=
      Nat.mul_le_mul (AIRLean.KnownBits.sound_uMax hx) (AIRLean.KnownBits.sound_uMax hy)
    have hmod : (x * y).toNat = x.toNat * y.toNat := by
      rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hle hlt)]
    exact AIRLean.KnownBits.sound_ofRange hlt (Nat.zero_le _) (hmod ▸ hle)
  · exact AIRLean.KnownBits.sound_top _

theorem kbMulConst_sound {w : Nat} {kx ky fallback : AIRLean.KnownBits w} {x y : BitVec w}
    (hx : kx.Sound x) (hy : ky.Sound y) (hyc : ky.isConst = true)
    (hfb : fallback.Sound (x * y)) :
    (if ky.oneMask == 0#w then AIRLean.KnownBits.const 0#w
     else match exactPow2? w ky.oneMask.toNat with
       | some k => AIRLean.KnownBits.mulPow2 kx k
       | none => fallback).Sound (x * y) := by
  have hyEq := AIRLean.KnownBits.sound_isConst hy hyc
  split
  · next hy0 => rw [hyEq, beq_iff_eq.mp hy0, BitVec.mul_zero]; exact AIRLean.KnownBits.sound_const _
  · split
    · next k2 hk2 =>
      have hyPow : ky.oneMask = BitVec.ofNat w (2 ^ k2) := by
        rw [← BitVec.setWidth_eq (x := ky.oneMask), ← BitVec.ofNat_toNat]
        exact (exactPow2?_toBV hk2).2
      rw [hyEq, hyPow]; exact AIRLean.KnownBits.sound_mulPow2 k2 hx
    · exact hfb

theorem simpNodeKB_sound {kbs : Array (Σ w, AIRLean.KnownBits w)} {getV : Nat → PBV}
    (m : Node) (k : Nat) (env : Nat → Nat)
    (ha : ∀ i, m.a = .node i → SimpKBSound (getSimpKB kbs i) (getV i))
    (hb : ∀ i, m.b = .node i → SimpKBSound (getSimpKB kbs i) (getV i)) :
    (simpNodeKB kbs m).Sound (m.sem k env getV) := by
  have hx := simpArgKB_sound m.a m.w ha
  have hy := simpArgKB_sound m.b m.w hb
  have hxa := simpArgKB_sound m.a m.aw ha
  cases hop : m.op <;> simp only [simpNodeKB, Node.sem, hop]
  case const => exact AIRLean.KnownBits.sound_const _
  case add => exact AIRLean.KnownBits.sound_add hx hy
  case sub => exact AIRLean.KnownBits.sound_sub hx hy
  case mul =>
    split
    · next hxy =>
      simp only [Bool.and_eq_true] at hxy
      rw [AIRLean.KnownBits.sound_isConst hx hxy.1, AIRLean.KnownBits.sound_isConst hy hxy.2]
      exact AIRLean.KnownBits.sound_const _
    · split
      · next hyc => exact kbMulConst_sound hx hy hyc (kbMulRange_sound hx hy)
      · split
        · next hxc =>
          rw [BitVec.mul_comm]
          exact kbMulConst_sound hy hx hxc (by rw [BitVec.mul_comm]; exact kbMulRange_sound hx hy)
        · exact kbMulRange_sound hx hy
  case neg => rw [← BitVec.zero_sub]; exact AIRLean.KnownBits.sound_sub (AIRLean.KnownBits.sound_const 0#m.w) hx
  case and => exact AIRLean.KnownBits.sound_and hx hy
  case or => exact AIRLean.KnownBits.sound_or hx hy
  case xor => exact AIRLean.KnownBits.sound_xor hx hy
  case not => exact AIRLean.KnownBits.sound_not hx
  case shl =>
    split
    · next hc => rw [AIRLean.KnownBits.sound_isConst hy hc]; exact AIRLean.KnownBits.sound_shl _ hx
    · exact AIRLean.KnownBits.sound_top _
  case lshr =>
    split
    · next hc => rw [AIRLean.KnownBits.sound_isConst hy hc]; exact AIRLean.KnownBits.sound_lshr _ hx
    · exact AIRLean.KnownBits.sound_top _
  case zext =>
    split
    · next hle => exact AIRLean.KnownBits.sound_zext hle hxa
    · next hgt => exact AIRLean.KnownBits.sound_trunc (by omega) hxa
  case sext => exact AIRLean.KnownBits.sound_sext hxa
  case extract => exact AIRLean.KnownBits.sound_extract _ _ hxa
  case concat => exact AIRLean.KnownBits.sound_concatW hxa (simpArgKB_sound m.b (m.w - m.aw) hb)
  case ite =>
    cases ((m.c.val getV 1).getLsbD 0)
    · simpa using AIRLean.KnownBits.sound_join_right hy
    · simpa using AIRLean.KnownBits.sound_join_left hx
  all_goals exact AIRLean.KnownBits.sound_top _

def Inv (p : Prog) (env : Nat → Nat) (k : Nat) (st : SState) : Prop :=
  st.reps.size = k ∧ st.mapped.size = k ∧
    (∀ i, i < k → Good p env i (st.reps.getD i (.node i)) (st.mapped.getD i default)) ∧
    st.polys.size = k ∧
    (∀ i, i < k → (Arg.node i).val (getA (p.vals env)) (p.nodes[i]!.w) =
      Poly.eval (atomV (getA (p.vals env)) p.nodes[i]!.w) (st.polys.getD i (Poly.atom i))) ∧
    st.kbs.size = k ∧
    ∀ i, i < k → SimpKBSound (getSimpKB st.kbs i) (getA (p.vals env) i)

theorem Inv.rep {p : Prog} {env : Nat → Nat} {k : Nat} {st : SState} (hinv : Inv p env k st)
    (a : Arg) (ha : a.before k = true) :
    (∀ w, (a.rep st.reps).val (getA (p.vals env)) w = a.val (getA (p.vals env)) w) ∧
      (a.rep st.reps).before k = true := by
  cases a with
  | imm v => exact ⟨fun _ => rfl, rfl⟩
  | node i =>
    simp only [Arg.before, decide_eq_true_eq] at ha
    have g := hinv.2.2.1 i ha
    exact ⟨g.rep, Arg.before_mono g.rep_before (by omega)⟩

theorem mapped_get_ok {p : Prog} {env : Nat → Nat} {k : Nat} {st : SState}
    (hinv : Inv p env k st) {j : Nat} {d : Node} (hj : st.mapped[j]? = some d) :
    j < k ∧ Good p env j (st.reps.getD j (.node j)) d := by
  obtain ⟨_, hm, hold, _⟩ := hinv
  have hjk : j < k := by
    by_cases h : j < st.mapped.size
    · omega
    · rw [Array.getElem?_eq_none (by omega)] at hj; cases hj
  have hd : st.mapped.getD j default = d := by simp [Array.getD_eq_getD_getElem?, hj]
  exact ⟨hjk, hd ▸ hold j hjk⟩

theorem node_val_eq_sem {p : Prog} {env : Nat → Nat} {j : Nat} {r : Arg} {d : Node}
    (g : Good p env j r d) :
    (Arg.node j).val (getA (p.vals env)) d.w = d.sem j env (getA (p.vals env)) := by
  simp only [Arg.val]
  rw [← g.sem]
  simp

theorem bitvec_extract0_64_32 (v : BitVec 64) : v.extractLsb' 0 32 = v.setWidth 32 := by
  ext i hi; simp

theorem bitvec_extract32_64_32 (v : BitVec 64) : v.extractLsb' 32 32 = (v >>> 32).setWidth 32 := by
  ext i hi
  simp [Nat.add_comm]

theorem bitvec_ushiftRight_ofNat64 (v : BitVec 64) (sh : Nat) (hsh : sh < 64) :
    v >>> BitVec.ofNat 64 sh = v >>> sh := by
  simp [BitVec.ushiftRight_eq', Nat.mod_eq_of_lt (by omega : sh < 2 ^ 64)]

theorem bitvec_ushiftRight_add64 (v : BitVec 64) (a b : Nat) : (v >>> a) >>> b = v >>> (a + b) :=
  BitVec.eq_of_getLsbD_eq fun i _ => by simp only [BitVec.getLsbD_ushiftRight]; congr 1; omega

theorem bitvec_ushiftRight_setWidth32 (v : BitVec 64) (s0 s2 : Nat) (hs2 : s2 < 32) :
    ((v >>> (32 + s0)).setWidth 32) >>> BitVec.ofNat 32 s2 = (v >>> (32 + (s0 + s2))).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.ushiftRight_eq', BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : s2 < 2 ^ 32), BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases h : s2 + i < 32
  · simp only [h, decide_true, Bool.true_and]; congr 1; omega
  · simp only [h, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) (by omega)))).symm

theorem bitvec_smtUDiv_eq_udiv32 {d : Nat} (hd0 : 0 < d) (hd32 : d < 2 ^ 32) (x : BitVec 32) :
    x.smtUDiv (BitVec.ofNat 32 d) = x / BitVec.ofNat 32 d :=
  ProofUtil.bv_smtUDiv_eq_udiv x hd0 hd32

theorem candDiv32_bounds {m s d : Nat} (h : candDiv32 m s = some d) :
    0 < d ∧ d < 2 ^ 32 := by
  unfold candDiv32 at h
  split at h
  · cases h
  · dsimp only at h; split at h
    · next hc =>
      simp only [Option.some.injEq] at h; subst h
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using hc
    · cases h

private theorem candDiv32_check_ok {mv s d : Nat} {x : BitVec 32} {x0 x1 : Arg}
    (h : (match candDiv32 mv s with
          | some d' => if AIRLean.Prove.FastDivmod.fastDivBV32CheckB d' mv s then some (x0, d') else none
          | none => none) = some (x1, d)) :
    x0 = x1 ∧ 0 < d ∧ d < 2 ^ 32 ∧
    ((x.setWidth 64 * BitVec.ofNat 64 mv) >>> (32 + s)).setWidth 32 =
      x.smtUDiv (BitVec.ofNat 32 d) := by
  cases hcd : candDiv32 mv s with
  | none => simp [hcd] at h
  | some d0 =>
    simp only [hcd] at h
    split at h
    · next hchk =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hd0, hd32⟩ := candDiv32_bounds hcd
      refine ⟨rfl, hd0, hd32, ?_⟩
      rw [bitvec_smtUDiv_eq_udiv32 hd0 hd32, ← AIRLean.Prove.FastDivmod.fastDivBV32_sound hchk x]
      rfl
    · cases h

private theorem SState.cse_mapped_some {p : Prog} {env : Nat → Nat} {k : Nat} {st : SState}
    (hinv : Inv p env k st) {target : Node} {α : Type} {f : Nat → Option α} {res : α}
    (h : (match st.cse[target]? with
          | some idx => if st.mapped[idx]? == some target then f idx else none
          | none => none) = some res) :
    ∃ idx, idx < k ∧ Good p env idx (st.reps.getD idx (.node idx)) target ∧
      (Arg.node idx).val (getA (p.vals env)) target.w = target.sem idx env (getA (p.vals env)) ∧
      f idx = some res := by
  cases hcse : st.cse[target]? with
  | none => simp [hcse] at h
  | some idx =>
    simp only [hcse] at h
    split at h
    · next hm =>
      obtain ⟨hk, g⟩ := mapped_get_ok hinv (beq_iff_eq.mp hm)
      exact ⟨idx, hk, g, node_val_eq_sem g, h⟩
    · cases h

private theorem SState.mapped_node_ok {p : Prog} {env : Nat → Nat} {k : Nat} {st : SState}
    (hinv : Inv p env k st) {a : Arg} {α : Type} {f : Node → Option α} {res : α}
    (h : (match a with
          | .node idx => match st.mapped[idx]? with | some n => f n | none => none
          | .imm _ => none) = some res) :
    ∃ idx n, a = .node idx ∧ idx < k ∧ Good p env idx (st.reps.getD idx (.node idx)) n ∧
      (Arg.node idx).val (getA (p.vals env)) n.w = n.sem idx env (getA (p.vals env)) ∧
      f n = some res := by
  cases a with
  | imm _ => cases h
  | node idx =>
    cases hm : st.mapped[idx]? with
    | none => simp [hm] at h
    | some n =>
      simp only [hm] at h
      obtain ⟨hk, g⟩ := mapped_get_ok hinv hm
      exact ⟨idx, n, rfl, hk, g, node_val_eq_sem g, h⟩

theorem mkUDiv32Node_sem (x : Arg) (d k : Nat) (env : Nat → Nat) (get : Nat → PBV) :
    (mkUDiv32Node x d).w = 32 ∧ (mkUDiv32Node x d).shapeOK = true ∧
    (mkUDiv32Node x d).a = x ∧ (mkUDiv32Node x d).b.before k = true ∧
    (mkUDiv32Node x d).c.before k = true ∧
    (⟨(mkUDiv32Node x d).sem k env get⟩ : PBV) =
      ⟨(x.val get 32).smtUDiv (BitVec.ofNat 32 d)⟩ := by
  unfold mkUDiv32Node
  cases hp : exactPow2? 32 d with
  | some j =>
    obtain ⟨hj, hbv⟩ := exactPow2?_toBV hp
    exact ⟨rfl, rfl, rfl, rfl, rfl, congrArg _ (by simp only [Node.sem, Arg.val_imm]; rw [hbv, bitvec_smtUDiv_pow2 _ hj])⟩
  | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SState.matchWideMulPairU32_ok {p : Prog} {env : Nat → Nat} {k : Nat} {st : SState}
    (hinv : Inv p env k st) {zArg mArg x : Arg} {m : Nat}
    (hp : st.matchWideMulPairU32 zArg mArg = some (x, m)) :
    let get := getA (p.vals env)
    x.before k = true ∧ m < 2 ^ 32 ∧
    zArg.val get 64 * mArg.val get 64 = (x.val get 32).setWidth 64 * BitVec.ofNat 64 m := by
  unfold SState.matchWideMulPairU32 at hp
  cases zArg <;> cases mArg <;> try cases hp
  next zIdx mv =>
  dsimp only at hp; split at hp
  · next hm32 =>
    obtain ⟨_, ⟨zop, zw, zaw, za, zb, zc⟩, hidx, hzk, gz, hvz, hp⟩ :=
      st.mapped_node_ok hinv (a := .node zIdx) hp
    cases hidx; simp only at hvz hp; split at hp
    · next hz =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp
      simp only [Bool.and_eq_true, beq_iff_eq] at hz; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hz
      exact ⟨Arg.before_mono gz.a (by omega), hm32, by
        simp only [hvz, Node.sem, Arg.val_imm, bitvec_ofNat_mod (w := 64) mv]⟩
    · cases hp
  · cases hp

theorem SState.matchWideMulU32_ok {p : Prog} {env : Nat → Nat} {k : Nat} {st : SState}
    (hinv : Inv p env k st) {a x : Arg} {m : Nat} (h : st.matchWideMulU32 a = some (x, m)) :
    let get := getA (p.vals env)
    x.before k = true ∧ m < 2 ^ 32 ∧
    a.val get 64 = (x.val get 32).setWidth 64 * BitVec.ofNat 64 m := by
  unfold SState.matchWideMulU32 at h
  obtain ⟨mulIdx, ⟨mop, mw, maw, ma, mb, mc⟩, rfl, _, _, hvm, h⟩ := st.mapped_node_ok hinv h
  simp only at hvm h; split at h
  · next hmul =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hmul; obtain ⟨rfl, rfl⟩ := hmul
    cases h1 : st.matchWideMulPairU32 ma mb with
    | some xm =>
      simp only [h1, Option.some.injEq] at h; subst h
      obtain ⟨hxb, hm32, hval⟩ := st.matchWideMulPairU32_ok hinv h1
      exact ⟨hxb, hm32, by simpa [hvm, Node.sem] using hval⟩
    | none =>
      simp only [h1] at h
      obtain ⟨hxb, hm32, hval⟩ := st.matchWideMulPairU32_ok hinv h
      exact ⟨hxb, hm32, by rw [hvm]; simp only [Node.sem]; rw [BitVec.mul_comm]; exact hval⟩
  · cases h

theorem SState.matchWideShiftDirectU32_ok {p : Prog} {env : Nat → Nat} {k : Nat} {st : SState}
    (hinv : Inv p env k st) {sha x : Arg} {sh m s : Nat}
    (h : st.matchWideShiftDirectU32 sha sh = some (x, m, s)) :
    let get := getA (p.vals env)
    sh < 64 ∧ 32 + s = sh ∧ x.before k = true ∧ m < 2 ^ 32 ∧ s < 32 ∧
    sha.val get 64 = (x.val get 32).setWidth 64 * BitVec.ofNat 64 m := by
  unfold SState.matchWideShiftDirectU32 at h
  split at h
  · next hrange =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrange
    cases hm : st.matchWideMulU32 sha with
    | none => simp [hm] at h
    | some xm =>
      obtain ⟨x0, m0⟩ := xm
      simp only [hm, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨hxb, hm32, hvm⟩ := st.matchWideMulU32_ok hinv hm
      exact ⟨hrange.2, by omega, hxb, hm32, by omega, hvm⟩
  · cases h

private theorem SState.matchWideShiftArgsU32_ok' {p : Prog} {env : Nat → Nat} {k : Nat} {st : SState}
    (hinv : Inv p env k st) {sha x : Arg} {shv mv s : Nat}
    (hm : st.matchWideShiftArgsU32 sha (shv % 2 ^ 64) = some (x, mv, s)) :
    x.before k = true ∧ mv < 2 ^ 32 ∧ s < 32 ∧
    sha.val (getA (p.vals env)) 64 >>> BitVec.ofNat 64 shv =
      ((x.val (getA (p.vals env)) 32).setWidth 64 * BitVec.ofNat 64 mv) >>> (32 + s) := by
  have hsh_bv := bitvec_ofNat_mod (w := 64) shv
  unfold SState.matchWideShiftArgsU32 at hm
  cases hdir : st.matchWideShiftDirectU32 sha (shv % 2 ^ 64) with
  | some res =>
    simp only [hdir, Option.some.injEq] at hm; subst hm
    obtain ⟨hshlt, h32s, hxb, hm32, hslt, hvm⟩ := st.matchWideShiftDirectU32_ok hinv hdir
    exact ⟨hxb, hm32, hslt, by rw [hvm, hsh_bv, bitvec_ushiftRight_ofNat64 _ _ hshlt, h32s]⟩
  | none =>
    simp only [hdir] at hm
    split at hm
    · next hshlt =>
      obtain ⟨_, ⟨sh1op, sh1w, sh1aw, sh1a, sh1b, sh1c⟩, rfl, _, _, hvsh1, hm⟩ :=
        st.mapped_node_ok hinv hm
      simp only at hvsh1 hm; split at hm
      · next hsh1N =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hsh1N; obtain ⟨rfl, rfl⟩ := hsh1N
        cases sh1b with
        | node _ => cases hm
        | imm sh1v =>
          dsimp only at hm; split at hm
          · next hcomb =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcomb
            obtain ⟨⟨hsh1lt, hge32⟩, hlt64⟩ := hcomb
            cases hmul : st.matchWideMulU32 sh1a with
            | none => simp [hmul] at hm
            | some xm =>
              obtain ⟨x0, m0⟩ := xm
              simp only [hmul, Option.some.injEq, Prod.mk.injEq] at hm; obtain ⟨rfl, rfl, rfl⟩ := hm
              obtain ⟨hxb, hm32, hvm⟩ := st.matchWideMulU32_ok hinv hmul
              refine ⟨hxb, hm32, by omega, ?_⟩
              rw [hvsh1]
              simp only [Node.sem, hvm, Arg.val_imm, hsh_bv, bitvec_ofNat_mod (w := 64) sh1v,
                bitvec_ushiftRight_ofNat64 _ _ hshlt, bitvec_ushiftRight_ofNat64 _ _ hsh1lt,
                bitvec_ushiftRight_add64,
                show 32 + (sh1v % 2 ^ 64 + shv % 2 ^ 64 - 32) = sh1v % 2 ^ 64 + shv % 2 ^ 64 by omega]
          · cases hm
      · cases hm
    · cases hm

theorem SState.matchWideShiftMulU32_ok {p : Prog} {env : Nat → Nat} {k : Nat} {st : SState}
    (hinv : Inv p env k st) {a x : Arg} {m s : Nat}
    (h : st.matchWideShiftMulU32 a = some (x, m, s)) :
    let get := getA (p.vals env)
    x.before k = true ∧ m < 2 ^ 32 ∧ s < 32 ∧
    a.val get 64 = ((x.val get 32).setWidth 64 * BitVec.ofNat 64 m) >>> (32 + s) := by
  unfold SState.matchWideShiftMulU32 at h
  obtain ⟨_, ⟨shop, shw, shaw, sha, shb, shc⟩, rfl, _, _, hvsh, h⟩ := st.mapped_node_ok hinv h
  simp only at hvsh h; split at h
  · next hshN =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hshN; obtain ⟨rfl, rfl⟩ := hshN
    cases shb with
    | node _ => cases h
    | imm shv =>
      change st.matchWideShiftArgsU32 sha (shv % 2 ^ 64) = some (x, m, s) at h
      obtain ⟨hxb, hm32, hslt, heq⟩ := st.matchWideShiftArgsU32_ok' hinv h
      exact ⟨hxb, hm32, hslt, by rw [hvsh]; simpa only [Node.sem, Arg.val_imm] using heq⟩
  · cases h

theorem SState.matchMulHiU32_ok {p : Prog} {env : Nat → Nat} {k : Nat} {st : SState}
    (hinv : Inv p env k st) {a x : Arg} {m s0 : Nat}
    (h : st.matchMulHiU32 a = some (x, m, s0)) :
    let get := getA (p.vals env)
    x.before k = true ∧ m < 2 ^ 32 ∧ s0 < 32 ∧
    a.val get 32 = (((x.val get 32).setWidth 64 * BitVec.ofNat 64 m) >>> (32 + s0)).setWidth 32 := by
  unfold SState.matchMulHiU32 at h
  obtain ⟨_, ⟨hop, hw, haw, ha, hb, hc⟩, rfl, _, _, hvh, h⟩ := st.mapped_node_ok hinv h
  simp only at hvh h; split at h
  · next hdims =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hdims; obtain ⟨rfl, rfl⟩ := hdims
    cases hop with
    | extract lo =>
      cases lo with
      | zero =>
        obtain ⟨hxb, hm32, hs0, hvs⟩ := st.matchWideShiftMulU32_ok hinv h
        exact ⟨hxb, hm32, hs0, by rw [hvh]; simp only [Node.sem, hvs, bitvec_extract0_64_32]⟩
      | succ lo' =>
        by_cases heq32 : lo' + 1 = 32
        · rw [heq32] at h hvh
          cases hmul : st.matchWideMulU32 ha with
          | none => simp [hmul] at h
          | some xm =>
            obtain ⟨x0, m0⟩ := xm
            simp only [hmul, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
            obtain ⟨hxb, hm32, hvm⟩ := st.matchWideMulU32_ok hinv hmul
            exact ⟨hxb, hm32, by decide, by rw [hvh]; simp only [Node.sem, hvm, Nat.add_zero, bitvec_extract32_64_32]⟩
        · simp [heq32] at h
    | _ => cases h
  · cases h

theorem SState.matchFastDivAddPairU32_ok {p : Prog} {env : Nat → Nat} {k : Nat} {st : SState}
    (hinv : Inv p env k st) {q0Arg halfArg x : Arg} {sShift d : Nat} (hs : sShift < 31)
    (h : st.matchFastDivAddPairU32 q0Arg halfArg sShift = some (x, d)) :
    let get := getA (p.vals env)
    x.before k = true ∧ 0 < d ∧ d < 2 ^ 32 ∧
    (q0Arg.val get 32 + halfArg.val get 32) >>> BitVec.ofNat 32 sShift =
      (x.val get 32).smtUDiv (BitVec.ofNat 32 d) := by
  unfold SState.matchFastDivAddPairU32 at h
  cases hmh : st.matchMulHiU32 q0Arg with
  | none => simp [hmh] at h
  | some qinfo =>
    obtain ⟨x0, mLow, s0⟩ := qinfo; simp only [hmh] at h
    split at h
    · next hs0 =>
      rcases beq_iff_eq.mp hs0 with rfl
      obtain ⟨_, ⟨hop, hw, haw, ha, hb, hc⟩, rfl, _, _, hvhalf, h1⟩ := st.mapped_node_ok hinv h
      simp only at hvhalf h1; split at h1
      · next hhalf =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hhalf; obtain ⟨⟨rfl, rfl⟩, hb1⟩ := hhalf
        obtain ⟨_, ⟨sop, sw, saw, sa, sb, sc⟩, rfl, _, _, hvsub, h2⟩ := st.mapped_node_ok hinv h1
        simp only at hvsub h2; split at h2
        · next hsub =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hsub; obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hsub
          cases hcd : candDiv32 (2 ^ 32 + mLow) (sShift + 1) with
          | none => simp [hcd] at h2
          | some d0 =>
            simp only [hcd] at h2; split at h2
            · next hchk =>
              simp only [Option.some.injEq, Prod.mk.injEq] at h2; obtain ⟨rfl, rfl⟩ := h2
              obtain ⟨hd0, hd32⟩ := candDiv32_bounds hcd
              obtain ⟨hxb, -, -, hvq0⟩ := st.matchMulHiU32_ok hinv hmh
              have hb1v : hb.val (getA (p.vals env)) 32 = 1#32 := Arg.val_of_immIs hb1 _
              refine ⟨hxb, hd0, hd32, ?_⟩
              rw [bitvec_smtUDiv_eq_udiv32 hd0 hd32,
                ← AIRLean.Prove.FastDivmod.fastDivBV32Add_sound hchk (sa.val (getA (p.vals env)) 32)]
              unfold AIRLean.Prove.FastDivmod.fastDivBV32Add
              simp only [Nat.add_sub_cancel, hvhalf, hvsub, Node.sem, hb1v, hvq0, Nat.add_zero,
                BitVec.ushiftRight_eq', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sShift < 2 ^ 32)]
            · cases h2
        · cases h2
      · cases h1
    · cases h

theorem SState.matchFastDivAddU32_ok {p : Prog} {env : Nat → Nat} {k : Nat} {st : SState}
    (hinv : Inv p env k st) {a x : Arg} {sShift d : Nat}
    (h : st.matchFastDivAddU32 a sShift = some (x, d)) :
    let get := getA (p.vals env)
    x.before k = true ∧ 0 < d ∧ d < 2 ^ 32 ∧
    a.val get 32 >>> BitVec.ofNat 32 sShift = (x.val get 32).smtUDiv (BitVec.ofNat 32 d) := by
  unfold SState.matchFastDivAddU32 at h
  split at h
  · next hs =>
    obtain ⟨_, ⟨aop, aw, aaw, aa, ab, ac⟩, rfl, _, _, hvadd, h⟩ := st.mapped_node_ok hinv h
    simp only at hvadd h; split at h
    · next hadd =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hadd; obtain ⟨rfl, rfl⟩ := hadd
      cases h1 : st.matchFastDivAddPairU32 aa ab sShift with
      | some xd =>
        simp only [h1, Option.some.injEq] at h; subst h
        obtain ⟨hxb, hd0, hd32, hval⟩ := st.matchFastDivAddPairU32_ok hinv hs h1
        exact ⟨hxb, hd0, hd32, by simpa [hvadd, Node.sem] using hval⟩
      | none =>
        simp only [h1] at h
        obtain ⟨hxb, hd0, hd32, hval⟩ := st.matchFastDivAddPairU32_ok hinv hs h
        exact ⟨hxb, hd0, hd32, by rw [hvadd]; simp only [Node.sem]; rw [BitVec.add_comm]; exact hval⟩
    · cases h
  · cases h

theorem SState.matchRecipLshrStdU32_ok {p : Prog} {env : Nat → Nat} {k : Nat} {st : SState}
    (hinv : Inv p env k st) {a x : Arg} {s2 d : Nat}
    (h : st.matchRecipLshrStdU32 a s2 = some (x, d)) :
    let get := getA (p.vals env)
    x.before k = true ∧ 0 < d ∧ d < 2 ^ 32 ∧
    a.val get 32 >>> BitVec.ofNat 32 s2 = (x.val get 32).smtUDiv (BitVec.ofNat 32 d) := by
  unfold SState.matchRecipLshrStdU32 at h
  cases hmh : st.matchMulHiU32 a with
  | none => simp [hmh] at h
  | some res =>
    obtain ⟨x0, mv, s0⟩ := res; simp only [hmh] at h
    split at h
    · next hslt =>
      obtain ⟨rfl, hd0, hd32, hdiv⟩ := candDiv32_check_ok (x := x0.val (getA (p.vals env)) 32) h
      obtain ⟨hxb, -, -, hvmh⟩ := st.matchMulHiU32_ok hinv hmh
      exact ⟨hxb, hd0, hd32, by rw [hvmh, bitvec_ushiftRight_setWidth32 _ s0 s2 (by omega)]; exact hdiv⟩
    · cases h

theorem SState.matchRecipDivU32_ok {p : Prog} {env : Nat → Nat} {k : Nat} {st : SState}
    (hinv : Inv p env k st) {m : Node} {x : Arg} {d : Nat}
    (h : st.matchRecipDivU32 m = some (x, d)) :
    let get := getA (p.vals env)
    m.w = 32 ∧ m.op ≠ .var ∧ x.before k = true ∧ 0 < d ∧ d < 2 ^ 32 ∧
    (⟨m.sem k env get⟩ : PBV) = ⟨(x.val get 32).smtUDiv (BitVec.ofNat 32 d)⟩ := by
  obtain ⟨mop, mw, maw, ma, mb, mc⟩ := m
  unfold SState.matchRecipDivU32 at h; simp only at h
  split at h
  · cases h
  · next hne =>
    have hmw : mw = 32 := by simp at hne; exact hne
    subst hmw
    cases mop with
    | extract lo =>
      simp only at h; split at h
      · cases h
      · next hawn =>
        have hmaw : maw = 64 := by simp at hawn; exact hawn
        subst hmaw; split at h
        · next hlo0 =>
          rcases beq_iff_eq.mp hlo0 with rfl
          cases hws : st.matchWideShiftMulU32 ma with
          | none => simp [hws] at h
          | some res =>
            obtain ⟨x0, mv, s⟩ := res; simp only [hws] at h
            obtain ⟨rfl, hd0, hd32, hdiv⟩ := candDiv32_check_ok (x := x0.val (getA (p.vals env)) 32) h
            obtain ⟨hxb, -, -, hvs⟩ := st.matchWideShiftMulU32_ok hinv hws
            exact ⟨rfl, by simp, hxb, hd0, hd32, congrArg _ (by simp only [Node.sem, hvs, bitvec_extract0_64_32]; exact hdiv)⟩
        · split at h
          · next hlo32 =>
            rcases beq_iff_eq.mp hlo32 with rfl
            cases hwm : st.matchWideMulU32 ma with
            | none => simp [hwm] at h
            | some res =>
              obtain ⟨x0, mv⟩ := res; simp only [hwm] at h
              obtain ⟨rfl, hd0, hd32, hdiv⟩ := candDiv32_check_ok (x := x0.val (getA (p.vals env)) 32) h
              obtain ⟨hxb, -, hvm⟩ := st.matchWideMulU32_ok hinv hwm
              exact ⟨rfl, by simp, hxb, hd0, hd32, congrArg _ (by simp only [Node.sem, hvm, bitvec_extract32_64_32]; simpa only [Nat.add_zero] using hdiv)⟩
          · cases h
    | lshr =>
      simp only at h
      cases mb with
      | node _ => cases h
      | imm sv =>
        dsimp only at h
        have hs2_bv := bitvec_ofNat_mod (w := 32) sv
        cases hstd : st.matchRecipLshrStdU32 ma (sv % 2 ^ 32) with
        | some xd =>
          simp only [hstd, Option.some.injEq] at h; subst h
          obtain ⟨hxb, hd0, hd32, hval⟩ := st.matchRecipLshrStdU32_ok hinv hstd
          exact ⟨rfl, by simp, hxb, hd0, hd32, congrArg _ (by simp only [Node.sem, Arg.val_imm, hs2_bv, hval])⟩
        | none =>
          simp only [hstd] at h
          obtain ⟨hxb, hd0, hd32, hval⟩ := st.matchFastDivAddU32_ok hinv h
          exact ⟨rfl, by simp, hxb, hd0, hd32, congrArg _ (by simp only [Node.sem, Arg.val_imm, hs2_bv, hval])⟩
    | _ => cases h

theorem bitvec_fastDiv64_eq_zext {d m s : Nat}
    (hchk : AIRLean.Prove.FastDivmod.fastDivBV32CheckB d m s = true) (x : BitVec 32) :
    (x.setWidth 64 * BitVec.ofNat 64 m) >>> (32 + s) =
      (x.smtUDiv (BitVec.ofNat 32 d)).setWidth 64 := by
  simp only [AIRLean.Prove.FastDivmod.fastDivBV32CheckB, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hdiv, hd32⟩, hm32⟩, _⟩ := hchk
  have hd0 : 0 < d := by
    simp only [AIRLean.Prove.FastDivmod.fastDivCheckB, Bool.and_eq_true, decide_eq_true_eq] at hdiv
    exact hdiv.1.1
  have hx : x.toNat < 2 ^ 32 := x.isLt
  have hxm64 : x.toNat * m < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hx hm32) (by decide)
  have hm64 : m < 2 ^ 64 := Nat.lt_trans hm32 (by decide)
  have hnat := AIRLean.Prove.FastDivmod.fastDiv_sound hdiv hx
  have hq32 : x.toNat / d < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
  rw [bitvec_smtUDiv_eq_udiv32 hd0 hd32]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, BitVec.toNat_udiv, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (Nat.lt_trans hx (by decide)), Nat.mod_eq_of_lt hm64,
    Nat.mod_eq_of_lt hxm64, hnat, Nat.mod_eq_of_lt hd32,
    Nat.mod_eq_of_lt (Nat.lt_trans hq32 (by decide))]

theorem bitvec_zext_smtUDiv64 {d : Nat} (hd0 : 0 < d) (hd32 : d < 2 ^ 32) (x : BitVec 32) :
    (x.setWidth 64).smtUDiv (BitVec.ofNat 64 d) = (x.smtUDiv (BitVec.ofNat 32 d)).setWidth 64 := by
  have hd64 : d < 2 ^ 64 := Nat.lt_trans hd32 (by decide)
  rw [bitvec_smtUDiv_eq_udiv32 hd0 hd32, ProofUtil.bv_smtUDiv_eq_udiv _ hd0 hd64]
  have hx : x.toNat < 2 ^ 32 := x.isLt
  have hq32 : x.toNat / d < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_udiv, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (Nat.lt_trans hx (by decide)), Nat.mod_eq_of_lt hd64,
    Nat.mod_eq_of_lt hd32, Nat.mod_eq_of_lt (Nat.lt_trans hq32 (by decide))]

theorem mkUDiv64Node_sem {zArg x : Arg} {d k : Nat} {env : Nat → Nat} {get : Nat → PBV}
    (hz : zArg.val get 64 = (x.val get 32).setWidth 64) (hzb : zArg.before k = true)
    (hd0 : 0 < d) (hd32 : d < 2 ^ 32) :
    (mkUDiv64Node zArg d).w = 64 ∧ (mkUDiv64Node zArg d).shapeOK = true ∧
    (mkUDiv64Node zArg d).a.before k = true ∧ (mkUDiv64Node zArg d).b.before k = true ∧
    (mkUDiv64Node zArg d).c.before k = true ∧
    (⟨(mkUDiv64Node zArg d).sem k env get⟩ : PBV) =
      ⟨((x.val get 32).smtUDiv (BitVec.ofNat 32 d)).setWidth 64⟩ := by
  unfold mkUDiv64Node
  cases hp : exactPow2? 32 d with
  | some j =>
    obtain ⟨hj32, hd⟩ := exactPow2?_ok hp
    have hj64 : j < 64 := by omega
    have hbv64 : BitVec.ofNat 64 d = BitVec.ofNat 64 (2 ^ j) := by
      have hpow64 : 2 ^ j < 2 ^ 64 := Nat.lt_trans (Nat.pow_lt_pow_right (by decide) hj32) (by decide)
      have hd_eq : d = 2 ^ j := by rw [← Nat.mod_eq_of_lt hd32]; exact hd
      exact BitVec.eq_of_toNat_eq (by simp [hd_eq, Nat.mod_eq_of_lt hpow64])
    refine ⟨rfl, rfl, hzb, rfl, rfl, congrArg _ ?_⟩
    simp only [Node.sem, Arg.val_imm, hz]
    rw [← bitvec_smtUDiv_pow2 _ hj64, ← hbv64, bitvec_zext_smtUDiv64 hd0 hd32]
  | none =>
    exact ⟨rfl, rfl, hzb, rfl, rfl, congrArg _ (by simp only [Node.sem, Arg.val_imm, hz, bitvec_zext_smtUDiv64 hd0 hd32])⟩

theorem SState.matchWideShiftArgsU32_ok {p : Prog} {env : Nat → Nat} {k : Nat} {st : SState}
    (hinv : Inv p env k st) {sha x : Arg} {shv mv s : Nat}
    (hm : st.matchWideShiftArgsU32 sha (shv % 2 ^ 64) = some (x, mv, s)) :
    sha.val (getA (p.vals env)) 64 >>> BitVec.ofNat 64 shv =
      ((x.val (getA (p.vals env)) 32).setWidth 64 * BitVec.ofNat 64 mv) >>> (32 + s) :=
  (st.matchWideShiftArgsU32_ok' hinv hm).2.2.2

theorem SState.matchRecipDiv64_ok {p : Prog} {env : Nat → Nat} {k : Nat} {st : SState}
    (hinv : Inv p env k st) {m n64 : Node} (h : st.matchRecipDiv64 m = some n64) :
    n64.w = m.w ∧ (m.op = .var → n64.op = .var) ∧
    n64.shapeOK = true ∧ n64.a.before k = true ∧
    n64.b.before k = true ∧ n64.c.before k = true ∧
    (⟨n64.sem k env (getA (p.vals env))⟩ : PBV) =
      ⟨m.sem k env (getA (p.vals env))⟩ := by
  obtain ⟨mop, mw, maw, ma, mb, mc⟩ := m
  unfold SState.matchRecipDiv64 at h; simp only at h
  split at h
  · cases h
  · next hcond =>
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hcond
    obtain ⟨rfl, rfl⟩ := hcond
    cases mb with
    | node _ => cases h
    | imm shv =>
      dsimp only at h
      cases hmeq : st.matchWideShiftArgsU32 ma (shv % 2 ^ 64) with
      | none => simp [hmeq] at h
      | some res =>
        obtain ⟨x, mv, s⟩ := res; simp only [hmeq] at h
        have hval := st.matchWideShiftArgsU32_ok hinv hmeq
        cases hcd : candDiv32 mv s with
        | none => simp [hcd] at h
        | some d =>
          simp only [hcd] at h; split at h
          · next hchk =>
            obtain ⟨hd0, hd32⟩ := candDiv32_bounds hcd
            have hfast64 := bitvec_fastDiv64_eq_zext hchk (x.val (getA (p.vals env)) 32)
            let fb := (let zNode : Node := { op := .zext, w := 64, aw := 32, a := x }
              match st.cse[zNode]? with
              | some zIdx => if st.mapped[zIdx]? == some zNode then some (mkUDiv64Node (.node zIdx) d) else none
              | none => none)
            have hfb : fb = some n64 →
                n64.w = 64 ∧ (Op.lshr = .var → n64.op = .var) ∧
                n64.shapeOK = true ∧ n64.a.before k = true ∧
                n64.b.before k = true ∧ n64.c.before k = true ∧
                (⟨n64.sem k env (getA (p.vals env))⟩ : PBV) =
                  ⟨(⟨Op.lshr, 64, maw, ma, .imm shv, mc⟩ : Node).sem k env (getA (p.vals env))⟩ := fun hfb' => by
              obtain ⟨zIdx, hzk, _, hvz, hf⟩ := st.cse_mapped_some hinv hfb'
              simp only [Option.some.injEq] at hf; subst hf
              simp only [Node.sem] at hvz
              obtain ⟨hw, hsh', ha', hb', hc', hsem64⟩ :=
                mkUDiv64Node_sem (env := env) (k := k) hvz (by simp [Arg.before, hzk]) hd0 hd32
              exact ⟨hw, by simp, hsh', ha', hb', hc', by
                rw [hsem64]; congr 1; simp only [Node.sem, Arg.val_imm, hval, hfast64]⟩
            cases hcseu : st.cse[(mkUDiv32Node x d).canon]? with
            | none => simp only [hcseu] at h; exact hfb h
            | some uIdx =>
              simp only [hcseu] at h; split at h
              · next hmu =>
                simp only [Option.some.injEq] at h; subst h
                obtain ⟨huk, gu⟩ := mapped_get_ok hinv (beq_iff_eq.mp hmu)
                have hvu := node_val_eq_sem gu
                have hucw : (mkUDiv32Node x d).canon.w = 32 := by
                  simp [Node.canon, (mkUDiv32Node_sem x d uIdx env (getA (p.vals env))).1]
                have hucsem : (⟨(mkUDiv32Node x d).canon.sem uIdx env (getA (p.vals env))⟩ : PBV) =
                    ⟨(x.val (getA (p.vals env)) 32).smtUDiv (BitVec.ofNat 32 d)⟩ := by
                  rw [Node.sem_canon]; exact (mkUDiv32Node_sem x d uIdx env (getA (p.vals env))).2.2.2.2.2
                have hu32 : (Arg.node uIdx).val (getA (p.vals env)) 32 =
                    (x.val (getA (p.vals env)) 32).smtUDiv (BitVec.ofNat 32 d) := by
                  have h1 : (⟨(Arg.node uIdx).val (getA (p.vals env)) (mkUDiv32Node x d).canon.w⟩ : PBV) =
                      ⟨(x.val (getA (p.vals env)) 32).smtUDiv (BitVec.ofNat 32 d)⟩ := by rw [hvu]; exact hucsem
                  have h2 := congrArg (fun pb : PBV => pb.bv.setWidth 32) h1
                  rw [hucw] at h2; simpa using h2
                exact ⟨rfl, by simp, by simp [Node.shapeOK], by simp [Arg.before, huk], rfl, rfl,
                  congrArg _ (by simp only [Node.sem, Arg.val_imm, hu32, hval, hfast64])⟩
              · exact hfb h
          · cases h

theorem SState.matchUDiv32From64_ok {p : Prog} {env : Nat → Nat} {k : Nat} {st : SState}
    (hinv : Inv p env k st) {m eNode : Node} (h : st.matchUDiv32From64 m = some eNode) :
    eNode.w = m.w ∧ (m.op = .var → eNode.op = .var) ∧
    eNode.shapeOK = true ∧ eNode.a.before k = true ∧
    eNode.b.before k = true ∧ eNode.c.before k = true ∧
    (⟨eNode.sem k env (getA (p.vals env))⟩ : PBV) =
      ⟨m.sem k env (getA (p.vals env))⟩ := by
  obtain ⟨mop, mw, maw, ma, mb, mc⟩ := m
  unfold SState.matchUDiv32From64 at h; simp only at h
  split at h
  · cases h
  · next hcond =>
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hcond
    obtain ⟨rfl, rfl⟩ := hcond
    cases mb with
    | node _ => cases h
    | imm v =>
      dsimp only at h; split at h
      · next hd0 =>
        obtain ⟨zIdx, _, _, hvz, h⟩ := st.cse_mapped_some hinv h
        obtain ⟨u64Idx, hu64k, _, hvu64, h⟩ := st.cse_mapped_some hinv h
        simp only [Option.some.injEq] at h; subst h
        simp only [Node.sem, Arg.val_imm] at hvz hvu64
        have hd32 : v % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt v (by decide)
        exact ⟨rfl, by simp, by simp [Node.shapeOK], by simp [Arg.before, hu64k], rfl, rfl,
          congrArg _ (by simp only [Node.sem, Arg.val_imm, bitvec_ofNat_mod (w := 32) v, hvu64, hvz,
            bitvec_zext_smtUDiv64 hd0 hd32, bitvec_extract0_64_32,
            BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq])⟩
      · cases h

private theorem simpArgKB_sound_of_before {p : Prog} {env : Nat → Nat} {k : Nat} {st : SState}
    (hinv : Inv p env k st) (a : Arg) (w : Nat) {j : Nat} (hj : j ≤ k) (ha : a.before j = true) :
    (simpArgKB st.kbs w a).Sound (a.val (getA (p.vals env)) w) :=
  simpArgKB_sound a w fun i hi => by
    rw [hi] at ha; exact hinv.2.2.2.2.2.2 i (Nat.lt_of_lt_of_le (ProofUtil.arg_before_node_iff.mp ha) hj)

theorem SState.rewriteNode_ok {p : Prog} {env : Nat → Nat} {k : Nat} {st : SState}
    (hinv : Inv p env k st) (m : Node)
    (hsh : m.shapeOK = true) (ha : m.a.before k = true) (hb : m.b.before k = true)
    (hc : m.c.before k = true) :
    (st.rewriteNode m).w = m.w ∧ (m.op = .var → (st.rewriteNode m).op = .var) ∧
    (st.rewriteNode m).shapeOK = true ∧ (st.rewriteNode m).a.before k = true ∧
    (st.rewriteNode m).b.before k = true ∧ (st.rewriteNode m).c.before k = true ∧
    (⟨(st.rewriteNode m).sem k env (getA (p.vals env))⟩ : PBV) =
      ⟨m.sem k env (getA (p.vals env))⟩ := by
  obtain ⟨mop, mw, maw, ma, mb, mc⟩ := m
  suffices ∀ m', st.rewriteNode ⟨mop, mw, maw, ma, mb, mc⟩ = m' →
      m'.w = mw ∧ (mop = .var → m'.op = .var) ∧
      m'.shapeOK = true ∧ m'.a.before k = true ∧
      m'.b.before k = true ∧ m'.c.before k = true ∧
      (⟨m'.sem k env (getA (p.vals env))⟩ : PBV) =
        ⟨(⟨mop, mw, maw, ma, mb, mc⟩ : Node).sem k env (getA (p.vals env))⟩ by
    exact this _ rfl
  intro m' hrew
  have hbase : mw = mw ∧ (mop = .var → mop = .var) ∧ (⟨mop, mw, maw, ma, mb, mc⟩ : Node).shapeOK = true ∧
      ma.before k = true ∧ mb.before k = true ∧ mc.before k = true ∧
      (⟨(⟨mop, mw, maw, ma, mb, mc⟩ : Node).sem k env (getA (p.vals env))⟩ : PBV) =
        ⟨(⟨mop, mw, maw, ma, mb, mc⟩ : Node).sem k env (getA (p.vals env))⟩ :=
    ⟨rfl, id, hsh, ha, hb, hc, rfl⟩
  unfold SState.rewriteNode at hrew; simp only at hrew
  cases hrec : st.matchRecipDivU32 ⟨mop, mw, maw, ma, mb, mc⟩ with
  | some xd =>
    obtain ⟨x, d⟩ := xd; simp only [hrec] at hrew
    obtain ⟨hmw, hnevar, hxb, _, _, hsem⟩ := st.matchRecipDivU32_ok hinv hrec
    obtain ⟨hw, hsh', ha', hb', hc', hmk⟩ := mkUDiv32Node_sem x d k env (getA (p.vals env))
    cases h64 : st.matchUDiv32From64 (mkUDiv32Node x d) with
    | some eNode =>
      simp only [h64] at hrew; subst hrew
      obtain ⟨ew, -, esh, ea, eb, ec, esem⟩ := st.matchUDiv32From64_ok hinv h64
      exact ⟨ew.trans (hw.trans hmw.symm), fun hv => absurd hv hnevar, esh, ea, eb, ec,
        esem.trans (hmk.trans hsem.symm)⟩
    | none =>
      simp only [h64] at hrew; subst hrew
      exact ⟨hw.trans hmw.symm, fun hv => absurd hv hnevar, hsh', by rw [ha']; exact hxb, hb', hc',
        hmk.trans hsem.symm⟩
  | none =>
  simp only [hrec] at hrew
  cases hrec64 : st.matchRecipDiv64 ⟨mop, mw, maw, ma, mb, mc⟩ with
  | some n64 => simp only [hrec64] at hrew; subst hrew; exact st.matchRecipDiv64_ok hinv hrec64
  | none =>
  simp only [hrec64] at hrew
  split at hrew <;> try (subst hrew; exact hbase)
  · split at hrew <;> try (subst hrew; exact hbase)
    next v =>
    split at hrew
    · next j hp2 =>
      subst hrew; obtain ⟨hjw, hbv⟩ := exactPow2?_toBV hp2
      exact ⟨rfl, by simp, rfl, ha, rfl, hc, congrArg _ (by simp only [Node.sem, Arg.val]; rw [hbv, bitvec_smtUDiv_pow2 _ hjw])⟩
    · cases h64 : st.matchUDiv32From64 ⟨Op.udiv, mw, maw, ma, .imm v, mc⟩ with
      | some eNode => simp only [h64] at hrew; subst hrew; exact st.matchUDiv32From64_ok hinv h64
      | none => simp only [h64] at hrew; subst hrew; exact hbase
  · split at hrew <;> try (subst hrew; exact hbase)
    next v =>
    split at hrew <;> try (subst hrew; exact hbase)
    next j hp2 =>
    subst hrew; obtain ⟨hjw, hbv⟩ := exactPow2?_toBV hp2
    exact ⟨rfl, by simp, rfl, ha, rfl, hc, congrArg _ (by simp only [Node.sem, Arg.val]; rw [hbv, bitvec_umod_pow2 _ hjw])⟩
  · split at hrew <;> try (subst hrew; exact hbase)
    next hdisj =>
    subst hrew
    have haKB := simpArgKB_sound_of_before hinv ma mw (Nat.le_refl k) ha
    have hbKB := simpArgKB_sound_of_before hinv mb mw (Nat.le_refl k) hb
    exact ⟨rfl, by simp, rfl, ha, hb, hc,
      congrArg _ (by simp only [Node.sem]; exact (AIRLean.KnownBits.disjoint_or_eq_add (beq_iff_eq.mp hdisj) haKB hbKB).symm)⟩
  · next lo =>
    split at hrew <;> try (subst hrew; exact hbase)
    next j =>
    split at hrew <;> try (subst hrew; exact hbase)
    next d hmj =>
    obtain ⟨dop, dw, daw, da, db, dc⟩ := d
    obtain ⟨hjk, gd⟩ := mapped_get_ok hinv hmj
    have hjval := node_val_eq_sem gd; simp only at hjval hrew
    split at hrew <;> try (subst hrew; exact hbase)
    next hdw =>
    rcases beq_iff_eq.mp hdw with rfl
    split at hrew <;> try (subst hrew; exact hbase)
    · next lo0 =>
      split at hrew <;> try (subst hrew; exact hbase)
      next hcond =>
      subst hrew; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨rfl, by simp, by simp [Node.shapeOK], Arg.before_mono gd.a (by omega), hb, hc,
        congrArg _ (by simp only [Node.sem, hjval]; exact (bitvec_extract_extract _ lo0 dw lo mw hcond.1).symm)⟩
    · split at hrew <;> try (subst hrew; exact hbase)
      next hcond =>
      subst hrew; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨rfl, by simp, by simp [Node.shapeOK], Arg.before_mono gd.a (by omega), hb, hc,
        congrArg _ (by simp only [Node.sem, hjval]; exact (bitvec_extract_zext _ dw lo mw hcond.1 hcond.2).symm)⟩
    · split at hrew <;> try (subst hrew; exact hbase)
      next hda =>
      split at hrew
      · next hlo =>
        subst hrew
        exact ⟨rfl, by simp, by simp [Node.shapeOK], Arg.before_mono gd.b (by omega), hb, hc,
          congrArg _ (by simp only [Node.sem, hjval]; exact (bitvec_extract_concat_lo _ _ hda hlo).symm)⟩
      · split at hrew <;> try (subst hrew; exact hbase)
        next hhi =>
        subst hrew; simp only [Bool.and_eq_true, decide_eq_true_eq] at hhi
        exact ⟨rfl, by simp, by simp [Node.shapeOK], Arg.before_mono gd.a (by omega), hb, hc,
          congrArg _ (by simp only [Node.sem, hjval]; exact (bitvec_extract_concat_hi _ _ hda hhi.1 hhi.2).symm)⟩
  · split at hrew <;> try (subst hrew; exact hbase)
    next haw =>
    split at hrew <;> try (subst hrew; exact hbase)
    next j1 j2 =>
    split at hrew <;> try (subst hrew; exact hbase)
    next d1 d2 hm1 hm2 =>
    obtain ⟨d1op, d1w, d1aw, d1a, d1b, d1c⟩ := d1
    obtain ⟨d2op, d2w, d2aw, d2a, d2b, d2c⟩ := d2
    simp only at hrew
    split at hrew <;> try (subst hrew; exact hbase)
    next lo1 lo2 =>
    split at hrew <;> try (subst hrew; exact hbase)
    next hcnd =>
    subst hrew
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcnd
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, _⟩ := hcnd
    obtain ⟨hj1k, gd1⟩ := mapped_get_ok hinv hm1
    obtain ⟨hj2k, gd2⟩ := mapped_get_ok hinv hm2
    have hv1 := node_val_eq_sem gd1; have hv2 := node_val_eq_sem gd2; simp only at hv1 hv2
    exact ⟨rfl, by simp, by simp [Node.shapeOK], Arg.before_mono gd2.a (by omega), rfl, hc,
      congrArg _ (by simp only [Node.sem, hv1, hv2]; exact (bitvec_concat_extract _ haw).symm)⟩

private theorem tile_shift_finish {w k : Nat} (isAdd : Bool) (x : BitVec w) (hk : k < w) :
    (if isAdd then ((x >>> BitVec.ofNat w k) <<< BitVec.ofNat w k) + (x &&& BitVec.ofNat w (2 ^ k - 1))
     else ((x >>> BitVec.ofNat w k) <<< BitVec.ofNat w k) ||| (x &&& BitVec.ofNat w (2 ^ k - 1))) = x := by
  cases isAdd
  · exact bitvec_tile_shl_or x hk
  · exact bitvec_tile_shl_add x hk

private theorem bitvec_ofNat_eq_of_mod_lt {w v t : Nat} (ht : t < 2 ^ w) (h : v % 2 ^ w = t) :
    BitVec.ofNat w v = BitVec.ofNat w t :=
  BitVec.eq_of_toNat_eq (by simp [h, Nat.mod_eq_of_lt ht])

theorem SState.checkTileShl_ok {p : Prog} {env : Nat → Nat} {k w : Nat} {st : SState}
    (hinv : Inv p env k st) {isAdd : Bool} {hiNode loNode : Node} {r : Arg}
    (h : st.checkTileShl w hiNode loNode = some r)
    {i j : Nat} (hi : st.mapped[i]? = some hiNode) (hj : st.mapped[j]? = some loNode) :
    let get := getA (p.vals env)
    r.before k = true ∧
    (if isAdd then (Arg.node i).val get w + (Arg.node j).val get w
     else (Arg.node i).val get w ||| (Arg.node j).val get w) = r.val get w := by
  obtain ⟨hi_op, hi_w, hi_aw, hi_a, hi_b, hi_c⟩ := hiNode
  obtain ⟨lo_op, lo_w, lo_aw, lo_a, lo_b, lo_c⟩ := loNode
  obtain ⟨hik, gi⟩ := mapped_get_ok hinv hi; obtain ⟨hjk, gj⟩ := mapped_get_ok hinv hj
  have hvi := node_val_eq_sem gi; have hvj := node_val_eq_sem gj; simp only at hvi hvj
  unfold SState.checkTileShl at h; simp only at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hc; obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hc
    cases lo_b <;> cases hi_a <;> cases hi_b <;> simp only at h <;> try cases h
    next maskV qIdx k1 =>
    obtain ⟨_, ⟨q_op, q_w, q_aw, q_a, q_b, q_c⟩, hidx, _, _, hvq, h⟩ :=
      st.mapped_node_ok hinv (a := .node qIdx) h
    cases hidx
    cases q_b with
    | node _ => cases h
    | imm k2 =>
      simp only at hvq h; split at h
      · next hcnd =>
        simp only [Option.some.injEq] at h; subst h
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcnd
        obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hk2⟩, hkw⟩, hmask⟩ := hcnd
        have hm_eq := bitvec_ofNat_eq_of_mod_lt (ProofUtil.bv_pow2_lt_bounds hkw).2.2 hmask
        have hk2_eq : BitVec.ofNat q_w k2 = BitVec.ofNat q_w (k1 % 2 ^ q_w) :=
          BitVec.eq_of_toNat_eq (by simp [hk2])
        refine ⟨Arg.before_mono gj.a (by omega), ?_⟩
        simp only [hvi, hvj, Node.sem, hvq, Arg.val_imm, bitvec_ofNat_mod (w := q_w) k1, hk2_eq, hm_eq]
        exact tile_shift_finish isAdd _ hkw
      · cases h
  · cases h

theorem SState.checkTileMul_ok {p : Prog} {env : Nat → Nat} {k w : Nat} {st : SState}
    (hinv : Inv p env k st) {isAdd : Bool} {hiNode loNode : Node} {r : Arg}
    (h : st.checkTileMul w hiNode loNode = some r)
    {i j : Nat} (hi : st.mapped[i]? = some hiNode) (hj : st.mapped[j]? = some loNode) :
    let get := getA (p.vals env)
    r.before k = true ∧
    (if isAdd then (Arg.node i).val get w + (Arg.node j).val get w
     else (Arg.node i).val get w ||| (Arg.node j).val get w) = r.val get w := by
  obtain ⟨hi_op, hi_w, hi_aw, hi_a, hi_b, hi_c⟩ := hiNode
  obtain ⟨lo_op, lo_w, lo_aw, lo_a, lo_b, lo_c⟩ := loNode
  obtain ⟨hik, gi⟩ := mapped_get_ok hinv hi; obtain ⟨hjk, gj⟩ := mapped_get_ok hinv hj
  have hvi := node_val_eq_sem gi; have hvj := node_val_eq_sem gj; simp only at hvi hvj
  unfold SState.checkTileMul at h; simp only at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hc; obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hc
    cases lo_b <;> cases hi_a <;> cases hi_b <;> simp only at h <;> try cases h
    next maskV qIdx mulV =>
    obtain ⟨_, ⟨q_op, q_w, q_aw, q_a, q_b, q_c⟩, hidx, _, _, hvq, h⟩ :=
      st.mapped_node_ok hinv (a := .node qIdx) h
    cases hidx
    cases q_b with
    | node _ => cases h
    | imm k1 =>
      simp only at hvq h; split at h
      · next hcnd =>
        simp only [Option.some.injEq] at h; subst h
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcnd
        obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hkw⟩, hmul⟩, hmask⟩ := hcnd
        obtain ⟨_, hp, hpm⟩ := ProofUtil.bv_pow2_lt_bounds hkw
        have hmul_eq := bitvec_ofNat_eq_of_mod_lt hp hmul
        have hm_eq := bitvec_ofNat_eq_of_mod_lt hpm hmask
        refine ⟨Arg.before_mono gj.a (by omega), ?_⟩
        simp only [hvi, hvj, Node.sem, hvq, Arg.val_imm, bitvec_ofNat_mod (w := q_w) k1, hmul_eq, hm_eq,
          ← bitvec_shl_eq_mul_pow2 _ hkw]
        exact tile_shift_finish isAdd _ hkw
      · cases h
  · cases h

theorem SState.checkTileDiv_ok {p : Prog} {env : Nat → Nat} {k w : Nat} {st : SState}
    (hinv : Inv p env k st) {hiNode loNode : Node} {r : Arg}
    (h : st.checkTileDiv w hiNode loNode = some r)
    {i j : Nat} (hi : st.mapped[i]? = some hiNode) (hj : st.mapped[j]? = some loNode) :
    let get := getA (p.vals env)
    r.before k = true ∧
    (Arg.node i).val get w + (Arg.node j).val get w = r.val get w := by
  obtain ⟨hi_op, hi_w, hi_aw, hi_a, hi_b, hi_c⟩ := hiNode
  obtain ⟨lo_op, lo_w, lo_aw, lo_a, lo_b, lo_c⟩ := loNode
  obtain ⟨hik, gi⟩ := mapped_get_ok hinv hi; obtain ⟨hjk, gj⟩ := mapped_get_ok hinv hj
  have hvi := node_val_eq_sem gi; have hvj := node_val_eq_sem gj; simp only at hvi hvj
  unfold SState.checkTileDiv at h; simp only at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hc; obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hc
    let f (qArg otherArg : Arg) : Option Arg :=
      if otherArg == lo_b then
        match qArg with
        | .node qIdx => match st.mapped[qIdx]? with
          | some qNode =>
            if qNode.op == .udiv && qNode.w == hi_w && qNode.a == lo_a && qNode.b == lo_b
            then some lo_a else none
          | none => none
        | .imm _ => none
      else none
    have hcheck : ∀ qArg otherArg, f qArg otherArg = some r →
        r = lo_a ∧ qArg.val (getA (p.vals env)) hi_w * otherArg.val (getA (p.vals env)) hi_w +
          (lo_a.val (getA (p.vals env)) hi_w).umod (lo_b.val (getA (p.vals env)) hi_w) =
          lo_a.val (getA (p.vals env)) hi_w := fun qArg otherArg hc2 => by
      dsimp only [f] at hc2; split at hc2
      · next heq =>
        rcases beq_iff_eq.mp heq with rfl
        obtain ⟨_, ⟨q_op, q_w, q_aw, q_a, q_b, q_c⟩, rfl, _, _, hvq, hc3⟩ :=
          st.mapped_node_ok hinv hc2
        simp only at hvq hc3; split at hc3
        · next hq =>
          simp only [Option.some.injEq] at hc3
          simp only [Bool.and_eq_true, beq_iff_eq] at hq; obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hq
          exact ⟨hc3.symm, by simp only [hvq, Node.sem]; exact bitvec_tile_udiv_add _ _⟩
        · cases hc3
      · cases hc2
    change (f hi_a hi_b).orElse (fun _ => f hi_b hi_a) = some r at h
    cases h1 : f hi_a hi_b with
    | some r1 =>
      simp only [h1, Option.orElse_some, Option.some.injEq] at h; subst h
      obtain ⟨rfl, hval⟩ := hcheck hi_a hi_b h1
      exact ⟨Arg.before_mono gj.a (by omega), by simpa only [hvi, hvj, Node.sem] using hval⟩
    | none =>
      simp only [h1, Option.orElse_none] at h
      obtain ⟨rfl, hval⟩ := hcheck hi_b hi_a h
      exact ⟨Arg.before_mono gj.a (by omega), by simp only [hvi, hvj, Node.sem]; rw [BitVec.mul_comm]; exact hval⟩
  · cases h

theorem SState.checkTilePair_ok {p : Prog} {env : Nat → Nat} {k w : Nat} {st : SState}
    (hinv : Inv p env k st) {isAdd : Bool} {hiNode loNode : Node} {r : Arg}
    (h : st.checkTilePair w isAdd hiNode loNode = some r)
    {i j : Nat} (hi : st.mapped[i]? = some hiNode) (hj : st.mapped[j]? = some loNode) :
    let get := getA (p.vals env)
    r.before k = true ∧
    (if isAdd then (Arg.node i).val get w + (Arg.node j).val get w
     else (Arg.node i).val get w ||| (Arg.node j).val get w) = r.val get w := by
  unfold SState.checkTilePair at h
  cases h1 : st.checkTileShl w hiNode loNode with
  | some r1 =>
    simp only [h1, Option.orElse_some, Option.some.injEq] at h; subst h
    exact st.checkTileShl_ok hinv h1 hi hj
  | none =>
    simp only [h1, Option.orElse_none] at h
    cases h2 : st.checkTileMul w hiNode loNode with
    | some r2 =>
      simp only [h2, Option.orElse_some, Option.some.injEq] at h; subst h
      exact st.checkTileMul_ok hinv h2 hi hj
    | none =>
      simp only [h2, Option.orElse_none] at h
      cases isAdd with
      | false => cases h
      | true => simp only [↓reduceIte] at h ⊢; exact st.checkTileDiv_ok hinv h hi hj

theorem SState.tileRule_ok {p : Prog} {env : Nat → Nat} {k : Nat} {st : SState}
    (hinv : Inv p env k st) {m : Node} {r : Arg} (h : st.tileRule m = some r) :
    r.before k = true ∧ m.sem k env (getA (p.vals env)) = r.val (getA (p.vals env)) m.w := by
  unfold SState.tileRule at h
  cases hma : m.a <;> cases hmb : m.b <;> simp only [hma, hmb] at h
  case node.node i j =>
    have hpair : ∀ (isAdd : Bool),
        (match st.mapped[i]?, st.mapped[j]? with
         | some ni, some nj =>
           (st.checkTilePair m.w isAdd ni nj).orElse fun _ => st.checkTilePair m.w isAdd nj ni
         | _, _ => none) = some r →
        r.before k = true ∧
        (if isAdd then (Arg.node i).val (getA (p.vals env)) m.w + (Arg.node j).val (getA (p.vals env)) m.w
         else (Arg.node i).val (getA (p.vals env)) m.w ||| (Arg.node j).val (getA (p.vals env)) m.w) =
          r.val (getA (p.vals env)) m.w := fun isAdd hp => by
      cases hmi : st.mapped[i]? <;> cases hmj : st.mapped[j]? <;> simp only [hmi, hmj] at hp <;> try cases hp
      next ni nj =>
      cases h1 : st.checkTilePair m.w isAdd ni nj with
      | some r1 =>
        simp only [h1, Option.orElse_some, Option.some.injEq] at hp; subst hp
        exact st.checkTilePair_ok hinv h1 hmi hmj
      | none =>
        simp only [h1, Option.orElse_none] at hp
        obtain ⟨hb, hv⟩ := st.checkTilePair_ok hinv hp hmj hmi
        refine ⟨hb, ?_⟩
        cases isAdd <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv ⊢
        · rw [BitVec.or_comm]; exact hv
        · rw [BitVec.add_comm]; exact hv
    cases hop : m.op <;> simp only [hop] at h <;> try cases h
    · obtain ⟨hb, hv⟩ := hpair true h; exact ⟨hb, by simp only [Node.sem, hop, hma, hmb]; simpa using hv⟩
    · obtain ⟨hb, hv⟩ := hpair false h; exact ⟨hb, by simp only [Node.sem, hop, hma, hmb]; simpa using hv⟩
  all_goals (cases hop : m.op <;> simp only [hop] at h <;> cases h)

theorem bitvec_signExtend_of_lt_half {w v : Nat} (hw : 0 < w) (x : BitVec w)
    (hlt : x.toNat < 2 ^ (w - 1)) : x.signExtend v = x.setWidth v := by
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    cases w with | zero => omega | succ w' => simp [Nat.pow_succ, Nat.mul_comm]
  have hmsb : x.msb = false := by rw [BitVec.msb_eq_decide, decide_eq_false_iff_not]; omega
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth]
  simp only [hi, decide_true, Bool.true_and, hmsb]
  split
  · rfl
  · exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega)))).symm

private theorem bitvec_binop_setWidth_noOvf {w v : Nat} (hwv : w ≤ v) (x y : BitVec w)
    (bvop : ∀ {n}, BitVec n → BitVec n → BitVec n) (nop : Nat → Nat → Nat)
    (htoNat : ∀ {n} (a b : BitVec n), (bvop a b).toNat = nop a.toNat b.toNat % 2 ^ n)
    (hno : nop x.toNat y.toNat < 2 ^ w) :
    bvop (x.setWidth v) (y.setWidth v) = (bvop x y).setWidth v := by
  have hpow : 2 ^ w ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) hwv
  apply BitVec.eq_of_toNat_eq
  simp only [htoNat, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt hpow),
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le y.isLt hpow),
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hno hpow),
    Nat.mod_eq_of_lt hno, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hno hpow)]

theorem bitvec_mul_setWidth_noOvf {w v : Nat} (hwv : w ≤ v) (x y : BitVec w)
    (hno : x.toNat * y.toNat < 2 ^ w) :
    x.setWidth v * y.setWidth v = (x * y).setWidth v :=
  bitvec_binop_setWidth_noOvf hwv x y (· * ·) (· * ·) (fun a b => BitVec.toNat_mul a b) hno

theorem bitvec_add_setWidth_noOvf {w v : Nat} (hwv : w ≤ v) (x y : BitVec w)
    (hno : x.toNat + y.toNat < 2 ^ w) :
    x.setWidth v + y.setWidth v = (x + y).setWidth v :=
  bitvec_binop_setWidth_noOvf hwv x y (· + ·) (· + ·) (fun a b => BitVec.toNat_add a b) hno

private theorem bitvec_ofNat_setWidth_eq {w v mv nv : Nat} (hwv : w ≤ v)
    (h : mv % 2 ^ v = nv % 2 ^ w) :
    BitVec.ofNat v mv = (BitVec.ofNat w nv).setWidth v := by
  have hpow : 2 ^ w ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) hwv
  exact BitVec.eq_of_toNat_eq (by
    simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
    rw [h, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt nv (Nat.two_pow_pos w)) hpow)])

private theorem SState.argIsExt_node_ok {p : Prog} {env : Nat → Nat} {k w v i : Nat} {st : SState}
    (hinv : Inv p env k st) {op : Op} (hop : op = .zext ∨ op = .sext) {narrowArg : Arg}
    (h : (match st.mapped[i]? with
          | some n => n.op == op && n.w == v && n.aw == w && n.a == narrowArg
          | none => false) = true) :
    (Arg.node i).val (getA (p.vals env)) v =
      ({ op, w := v, aw := w, a := narrowArg } : Node).sem i env (getA (p.vals env)) := by
  cases hmi : st.mapped[i]? with
  | none => simp [hmi] at h
  | some n =>
    obtain ⟨nop, nw, naw, na, nb, nc⟩ := n
    simp only [hmi, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
    obtain ⟨-, gi⟩ := mapped_get_ok hinv hmi
    rcases hop with rfl | rfl <;> simpa [Node.sem] using node_val_eq_sem gi

theorem SState.argIsZext_ok {p : Prog} {env : Nat → Nat} {k w v : Nat} {st : SState}
    (hinv : Inv p env k st) (hwv : w ≤ v) {wideArg narrowArg : Arg}
    (h : st.argIsZext w v wideArg narrowArg = true) :
    wideArg.val (getA (p.vals env)) v = (narrowArg.val (getA (p.vals env)) w).setWidth v := by
  unfold SState.argIsZext at h
  cases wideArg with
  | node i => simpa [Node.sem] using st.argIsExt_node_ok hinv (Or.inl rfl) h
  | imm mv =>
    cases narrowArg with
    | node _ => simp at h
    | imm nv => exact bitvec_ofNat_setWidth_eq hwv (beq_iff_eq.mp h)

theorem SState.argIsSextNonNeg_ok {p : Prog} {env : Nat → Nat} {k w v : Nat} {st : SState}
    (hinv : Inv p env k st) (hwv : w ≤ v) {wideArg narrowArg : Arg}
    (h : st.argIsSextNonNeg w v wideArg narrowArg = true) :
    wideArg.val (getA (p.vals env)) v = (narrowArg.val (getA (p.vals env)) w).signExtend v := by
  unfold SState.argIsSextNonNeg at h
  cases wideArg with
  | node i => simpa [Node.sem] using st.argIsExt_node_ok hinv (Or.inr rfl) h
  | imm mv =>
    cases narrowArg with
    | node _ => simp at h
    | imm nv =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨⟨hw0, hlt⟩, hmod⟩ := h
      rw [bitvec_signExtend_of_lt_half hw0 _ (by simpa [Arg.val_imm, BitVec.toNat_ofNat] using hlt)]
      exact bitvec_ofNat_setWidth_eq hwv hmod

theorem SState.checkNoOvfEqPair_ok {p : Prog} {env : Nat → Nat} {k v : Nat} {st : SState}
    (hinv : Inv p env k st) {weArg reArg : Arg}
    (h : st.checkNoOvfEqPair v weArg reArg = true) :
    weArg.val (getA (p.vals env)) v = reArg.val (getA (p.vals env)) v := by
  unfold SState.checkNoOvfEqPair at h
  cases weArg with | imm _ => simp at h | node weIdx =>
  cases reArg with | imm _ => simp at h | node reIdx =>
  cases hmwe : st.mapped[weIdx]? with | none => simp [hmwe] at h | some weN =>
  cases hmre : st.mapped[reIdx]? with | none => simp [hmwe, hmre] at h | some reN =>
  obtain ⟨weop, wew, weaw, wea, web, wec⟩ := weN
  obtain ⟨reop, rew, reaw, rea, reb, rec_⟩ := reN
  simp only [hmwe, hmre] at h
  split at h
  · next hdims =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hdims
    obtain ⟨⟨⟨rfl, rfl⟩, hwv⟩, hop⟩ := hdims
    cases rea with | imm _ => simp at h | node rIdx =>
    cases hmr : st.mapped[rIdx]? with | none => simp [hmr] at h | some rN =>
    obtain ⟨rop, rw_, raw, ra, rb, rc⟩ := rN
    simp only [hmr] at h; split at h
    · next hrdims =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hrdims; obtain ⟨rfl, rfl⟩ := hrdims
      obtain ⟨_, gwe⟩ := mapped_get_ok hinv hmwe
      obtain ⟨_, gre⟩ := mapped_get_ok hinv hmre
      obtain ⟨hrk, gr⟩ := mapped_get_ok hinv hmr
      have hvwe := node_val_eq_sem gwe; have hvre := node_val_eq_sem gre; have hvr := node_val_eq_sem gr
      simp only at hvwe hvre hvr
      have haMax := AIRLean.KnownBits.sound_uMax (simpArgKB_sound_of_before hinv ra rw_ (by omega) gr.a)
      have hbMax := AIRLean.KnownBits.sound_uMax (simpArgKB_sound_of_before hinv rb rw_ (by omega) gr.b)
      let get := getA (p.vals env)
      have hcomm : ∀ (f : BitVec rew → BitVec rew → BitVec rew) (a1 b1 x1 y1 : BitVec rew),
          (∀ u u', f u u' = f u' u) → ((a1 = x1 ∧ b1 = y1) ∨ (a1 = y1 ∧ b1 = x1)) →
          f a1 b1 = f x1 y1 := fun f _ _ _ _ hc hord => by
        rcases hord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact hc _ _
      cases reop with
      | zext =>
        simp only [Bool.and_eq_true, Bool.or_eq_true] at h; obtain ⟨hargs, hno⟩ := h
        have hwe_args :
            (wea.val get rew = (ra.val get rw_).setWidth rew ∧ web.val get rew = (rb.val get rw_).setWidth rew) ∨
            (wea.val get rew = (rb.val get rw_).setWidth rew ∧ web.val get rew = (ra.val get rw_).setWidth rew) :=
          hargs.imp (fun ⟨h1, h2⟩ => ⟨st.argIsZext_ok hinv hwv h1, st.argIsZext_ok hinv hwv h2⟩)
            (fun ⟨h1, h2⟩ => ⟨st.argIsZext_ok hinv hwv h1, st.argIsZext_ok hinv hwv h2⟩)
        rw [hvwe, hvre]; simp only [Node.sem, hvr]
        rcases hop with rfl | rfl
        · simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hno
          rw [hcomm (· * ·) _ _ _ _ BitVec.mul_comm hwe_args]
          exact bitvec_mul_setWidth_noOvf hwv _ _ (Nat.lt_of_le_of_lt (Nat.mul_le_mul haMax hbMax) hno)
        · simp only [show (Op.add == Op.mul) = false by decide, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hno
          rw [hcomm (· + ·) _ _ _ _ BitVec.add_comm hwe_args]
          exact bitvec_add_setWidth_noOvf hwv _ _ (Nat.lt_of_le_of_lt (Nat.add_le_add haMax hbMax) hno)
      | sext =>
        simp only at h; split at h
        · next hw0 =>
          simp only [decide_eq_true_eq] at hw0
          simp only [Bool.and_eq_true, Bool.or_eq_true] at h; obtain ⟨hargs, hno⟩ := h
          have hpow : 2 ^ (rw_ - 1) < 2 ^ rw_ := Nat.pow_lt_pow_right (by decide) (by omega)
          have hwe_args :
              (wea.val get rew = (ra.val get rw_).signExtend rew ∧ web.val get rew = (rb.val get rw_).signExtend rew) ∨
              (wea.val get rew = (rb.val get rw_).signExtend rew ∧ web.val get rew = (ra.val get rw_).signExtend rew) :=
            hargs.imp (fun ⟨h1, h2⟩ => ⟨st.argIsSextNonNeg_ok hinv hwv h1, st.argIsSextNonNeg_ok hinv hwv h2⟩)
              (fun ⟨h1, h2⟩ => ⟨st.argIsSextNonNeg_ok hinv hwv h1, st.argIsSextNonNeg_ok hinv hwv h2⟩)
          rw [hvwe, hvre]; simp only [Node.sem, hvr]
          rcases hop with rfl | rfl
          · simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hno
            obtain ⟨⟨haH, hbH⟩, hprodH⟩ := hno
            have hprodHalf := Nat.lt_of_le_of_lt (Nat.mul_le_mul haMax hbMax) hprodH
            have hprodW := Nat.lt_trans hprodHalf hpow
            rw [hcomm (· * ·) _ _ _ _ BitVec.mul_comm hwe_args,
              bitvec_signExtend_of_lt_half hw0 _ (Nat.lt_of_le_of_lt haMax haH),
              bitvec_signExtend_of_lt_half hw0 _ (Nat.lt_of_le_of_lt hbMax hbH),
              bitvec_signExtend_of_lt_half hw0 _ (by rw [BitVec.toNat_mul, Nat.mod_eq_of_lt hprodW]; exact hprodHalf)]
            exact bitvec_mul_setWidth_noOvf hwv _ _ hprodW
          · simp only [show (Op.add == Op.mul) = false by decide, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hno
            have hsumHalf := Nat.lt_of_le_of_lt (Nat.add_le_add haMax hbMax) hno
            have hsumW := Nat.lt_trans hsumHalf hpow
            rw [hcomm (· + ·) _ _ _ _ BitVec.add_comm hwe_args,
              bitvec_signExtend_of_lt_half hw0 _ (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hsumHalf),
              bitvec_signExtend_of_lt_half hw0 _ (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hsumHalf),
              bitvec_signExtend_of_lt_half hw0 _ (by rw [BitVec.toNat_add, Nat.mod_eq_of_lt hsumW]; exact hsumHalf)]
            exact bitvec_add_setWidth_noOvf hwv _ _ hsumW
        · simp at h
      | _ => simp at h
    · simp at h
  · simp at h

theorem SState.kbRule_ok {p : Prog} {env : Nat → Nat} {k : Nat} {st : SState}
    (hinv : Inv p env k st) {m : Node} {r : Arg} (h : st.kbRule m = some r)
    (ha : m.a.before k = true) (hb : m.b.before k = true) :
    r.before k = true ∧ m.sem k env (getA (p.vals env)) = r.val (getA (p.vals env)) m.w := by
  have haKB := simpArgKB_sound_of_before hinv m.a m.w (Nat.le_refl k) ha
  have hbKB := simpArgKB_sound_of_before hinv m.b m.w (Nat.le_refl k) hb
  unfold SState.kbRule at h
  cases hop : m.op <;> simp only [hop] at h <;> try cases h
  · split at h
    · next hcov =>
      simp only [Option.some.injEq] at h; subst h
      exact ⟨ha, by simp only [Node.sem, hop]; exact AIRLean.KnownBits.and_redundant_right (beq_iff_eq.mp hcov) haKB hbKB⟩
    · split at h
      · next hcov =>
        simp only [Option.some.injEq] at h; subst h
        exact ⟨hb, by simp only [Node.sem, hop]; rw [BitVec.and_comm]; exact AIRLean.KnownBits.and_redundant_right (beq_iff_eq.mp hcov) hbKB haKB⟩
      · cases h
  · split at h
    · next hc =>
      simp only [Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc; obtain ⟨hmw, heq⟩ := hc
      have hval : m.a.val (getA (p.vals env)) m.aw = m.b.val (getA (p.vals env)) m.aw :=
        heq.elim (st.checkNoOvfEqPair_ok hinv) fun h1 => (st.checkNoOvfEqPair_ok hinv h1).symm
      exact ⟨rfl, by simp only [Node.sem, hop, hval, beq_self_eq_true, BitVec.ofBool_true, Arg.val_imm]; rw [hmw]; rfl⟩
    · cases h

theorem Inv.step {p : Prog} (hwf : p.wf = true) {env : Nat → Nat} {k : Nat} {st : SState}
    (hinv : Inv p env k st) (hk : k < p.nodes.size) :
    Inv p env (k + 1) (st.step (fun j => p.nodes[j]!.w) p.nodes[k]) := by
  have hinv' := hinv
  obtain ⟨hr, hm, hold, hps, hpoly, hkbs, hkb⟩ := hinv
  let n := p.nodes[k]
  let m0 := (n.mapArgs (Arg.rep st.reps)).canon
  let m1 := st.rewriteNode m0
  let m := m1.canon
  let wOf : Nat → Nat := fun j => p.nodes[j]!.w
  have hn : p.nodes[k]! = n := getElem!_pos p.nodes k hk
  obtain ⟨wa, wb, wc, wsh⟩ := p.wf_node hwf k hk
  obtain ⟨ra, ra'⟩ := Inv.rep hinv' n.a wa
  obtain ⟨rb, rb'⟩ := Inv.rep hinv' n.b wb
  obtain ⟨rc, rc'⟩ := Inv.rep hinv' n.c wc
  have hsem0 : m0.sem k env (getA (p.vals env)) = n.sem k env (getA (p.vals env)) := by
    simp only [m0, Node.sem_canon, Node.mapArgs]
    exact Node.sem_args n _ _ _ k env (getA (p.vals env)) (getA (p.vals env)) ra rb rc
  have hm0a : m0.a.before k = true ∧ m0.b.before k = true := by
    rcases (n.mapArgs (Arg.rep st.reps)).canon_ab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by simp only [m0]; rw [h1]; exact ra', by simp only [m0]; rw [h2]; exact rb'⟩
    · exact ⟨by simp only [m0]; rw [h1]; exact rb', by simp only [m0]; rw [h2]; exact ra'⟩
  have hm0sh : m0.shapeOK = true := by rw [Node.shapeOK_eq (m := m0) (n := n) rfl rfl rfl]; exact wsh
  obtain ⟨hm1w, hm1var, hm1sh, hm1a, hm1b, hm1c, hm1sem⟩ :=
    st.rewriteNode_ok hinv' m0 hm0sh hm0a.1 hm0a.2 rc'
  have hma : m.a.before k = true ∧ m.b.before k = true := by
    rcases m1.canon_ab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by simp only [m]; rw [h1]; exact hm1a, by simp only [m]; rw [h2]; exact hm1b⟩
    · exact ⟨by simp only [m]; rw [h1]; exact hm1b, by simp only [m]; rw [h2]; exact hm1a⟩
  have hmsh : m.shapeOK = true := by rw [Node.shapeOK_eq (m := m) (n := m1) rfl rfl rfl]; exact hm1sh
  have hmw : m.w = p.nodes[k]!.w := by rw [hn]; exact hm1w
  have hmvar : p.nodes[k]!.op = .var → m.op = .var := fun hv => by rw [hn] at hv; exact hm1var hv
  have hval : (⟨m.sem k env (getA (p.vals env))⟩ : PBV) = (getA (p.vals env)) k := by
    have h1 : (⟨m.sem k env (getA (p.vals env))⟩ : PBV) = ⟨m1.sem k env (getA (p.vals env))⟩ :=
      congrArg (fun x => (⟨x⟩ : PBV)) (Node.sem_canon m1 k env (getA (p.vals env)))
    rw [h1, hm1sem, hsem0]; exact (p.vals_eq hwf env k hk).symm
  have hnode : ∀ j, j < k → ((getA (p.vals env)) j).w = p.nodes[j]!.w := fun j hj => by
    rw [getElem!_pos p.nodes j (by omega)]; exact p.width_eq hwf env j (by omega)
  have hP : ∀ P, st.polyOf wOf m = some P →
      Poly.eval (atomV (getA (p.vals env)) m.w) P = m.sem k env (getA (p.vals env)) :=
    fun P h => SState.polyOf_ok h hpoly hma.1 hma.2 k env
  have hkb_m : (simpNodeKB st.kbs m).Sound (m.sem k env (getA (p.vals env))) :=
    simpNodeKB_sound m k env
      (fun i hi => by have := hma.1; rw [hi] at this; exact hkb i (ProofUtil.arg_before_node_iff.mp this))
      (fun i hi => by have := hma.2; rw [hi] at this; exact hkb i (ProofUtil.arg_before_node_iff.mp this))
  have hpick : (∀ w', (st.pick wOf k m (st.polyOf wOf m) (simpNodeKB st.kbs m)).val (getA (p.vals env)) w' =
        (Arg.node k).val (getA (p.vals env)) w') ∧
      (st.pick wOf k m (st.polyOf wOf m) (simpNodeKB st.kbs m)).before (k + 1) = true := by
    have hfromRule : ∀ {r0 r : Arg}, r0.before k = true →
        m.sem k env (getA (p.vals env)) = r0.val (getA (p.vals env)) m.w →
        asRep wOf m.w r0 = some r →
        (∀ w', r.val (getA (p.vals env)) w' = (Arg.node k).val (getA (p.vals env)) w') ∧
        r.before (k + 1) = true := fun {r0 r} hrb hrv h1 =>
      ⟨fun w' => by
        have hw : ∀ j, r0 = .node j → ((getA (p.vals env)) j).w = wOf j := fun j hj =>
          hnode j (ProofUtil.arg_before_node_iff.mp (hj ▸ hrb))
        rw [asRep_ok h1 (getA (p.vals env)) hw w', ← hrv]; simp only [Arg.val]; rw [← hval],
       Arg.before_mono (asRep_before h1 hrb) (by omega)⟩
    unfold SState.pick
    split
    · exact ⟨fun _ => rfl, by simp [Arg.before]⟩
    split
    · next hop himm =>
      simp only [Bool.and_eq_true] at himm
      exact ⟨fun _ => by
        simp only [Arg.val]
        rw [← hval, Node.sem_imm m hop himm.1.1 himm.1.2 himm.2 k (fun _ => 0) env _
          (getA (p.vals env)), BitVec.ofNat_toNat], rfl⟩
    split
    · next hc =>
      exact ⟨fun _ => by
        simp only [Arg.val]; rw [← hval, AIRLean.KnownBits.sound_isConst hkb_m hc, BitVec.ofNat_toNat], rfl⟩
    split
    · next hop _ _ r hr =>
      obtain ⟨r0, h0, h1⟩ := Option.bind_eq_some_iff.mp hr
      have hrb : r0.before k = true := by
        rcases Node.rule_mem h0 with h | h | h
        · rw [h]; exact hma.1
        · rw [h]; exact hma.2
        · cases r0 <;> simp_all [Arg.isImm, Arg.before]
      exact hfromRule hrb (Node.rule_ok h0 k env (getA (p.vals env))) h1
    split
    · next hop _ _ _ r hr =>
      obtain ⟨r0, h0, h1⟩ := Option.bind_eq_some_iff.mp hr
      obtain ⟨hrb, hrv⟩ := st.kbRule_ok hinv' h0 hma.1 hma.2
      exact hfromRule hrb hrv h1
    split
    · next hop _ _ _ _ r hr =>
      obtain ⟨r0, h0, h1⟩ := Option.bind_eq_some_iff.mp hr
      obtain ⟨hrb, hrv⟩ := st.tileRule_ok hinv' h0
      exact hfromRule hrb hrv h1
    split
    · next r hr =>
      obtain ⟨P, hP0, h1⟩ := Option.bind_eq_some_iff.mp hr
      obtain ⟨hv, hb⟩ := SState.polyRep_ok h1 hpoly hnode (hP P hP0)
      exact ⟨fun w' => by rw [hv w']; simp only [Arg.val]; rw [← hval], Arg.before_mono hb (by omega)⟩
    split
    · split
      · next j _ hj =>
        obtain ⟨hjk, hmj⟩ := hj
        have g := hold j hjk
        have hmj' : st.mapped.getD j default = m := by simp [Array.getD_eq_getD_getElem?, hmj]
        rw [hmj'] at g
        exact ⟨fun _ => by
          simp only [Arg.val]; rw [← g.sem, ← hval, Node.sem_index m (by assumption) j k env (getA (p.vals env))],
          by simp [Arg.before]; omega⟩
      · exact ⟨fun _ => rfl, by simp [Arg.before]⟩
    · exact ⟨fun _ => rfl, by simp [Arg.before]⟩
  have good : Good p env k (st.pick wOf k m (st.polyOf wOf m) (simpNodeKB st.kbs m)) m :=
    ⟨hpick.1, hpick.2, hmvar, hmsh, hmw, hma.1, hma.2, hm1c, hval⟩
  refine ⟨by simp [SState.step, hr], by simp [SState.step, hm, hr], ?_,
    by simp [SState.step, hps, hr], ?_, by simp [SState.step, hkbs, hr], ?_⟩
  · intro i hi; simp only [SState.step]
    by_cases hik : i < k
    · rw [getD_push_lt (by omega), getD_push_lt (by omega)]; exact hold i hik
    · have hik' : i = k := by omega
      subst hik'; rw [getD_push_eq hr, getD_push_eq hm, hr]; exact good
  · intro i hi; simp only [SState.step]
    by_cases hik : i < k
    · rw [getD_push_lt (by omega)]; exact hpoly i hik
    · have hik' : i = k := by omega
      subst hik'; rw [getD_push_eq hps, hr]
      change _ = Poly.eval _ ((st.polyOf wOf m).getD _)
      cases hPk : st.polyOf wOf m with
      | none => simp only [Option.getD_none, Poly.eval_atom]; rfl
      | some P =>
        simp only [Option.getD_some]; rw [hmw.symm, hP P hPk]; simp only [Arg.val]; rw [← hval]; simp
  · intro i hi; simp only [SState.step, getSimpKB]
    by_cases hik : i < k
    · rw [getD_push_lt (by omega)]; exact hkb i hik
    · have hik' : i = k := by omega
      subst hik'; rw [getD_push_eq hkbs, ← hval]; exact ⟨rfl, hkb_m⟩

theorem Prog.simp_inv (p : Prog) (hwf : p.wf = true) (env : Nat → Nat) :
    Inv p env p.nodes.size p.simp := by
  apply Array.foldl_induction (motive := fun k st => Inv p env k st)
  · exact ⟨rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i), rfl,
      fun i hi => absurd hi (Nat.not_lt_zero i), rfl,
      fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  · intro i st h; exact Inv.step hwf h i.2

/-- If the simplified encoding is unsatisfiable, the goal holds for every environment. -/
theorem holds_of_unsat_simp (p : Prog) (hwf : p.wf = true) (h : (p.encodeS p.simp).Unsat) :
    ∀ env, p.holds env := fun env => by
  have hinv := p.simp_inv hwf env
  have hinv' := hinv
  obtain ⟨_, _, hgood, -⟩ := hinv
  let V := p.vals env
  let ρ : BVExpr.Assignment := lin (getA V) 0 p.nodes.size
  have hρ : ∀ i, i ≤ p.nodes.size → ρ.get i = getA V i := fun i hi =>
    lin_get (getA V) _ 0 i (Nat.zero_le _) (by omega)
  obtain ⟨hgv, hgb⟩ := Inv.rep hinv' p.goal (p.wf_goal hwf)
  refine holds_of_lin_unsat p env _ (p.goal.rep p.simp.reps) h (fun k hk => ?_) ?_
  · split
    · have g := hgood k hk
      have harg : ∀ (x : Arg), x.before k = true → ∀ j, x = .node j → ρ.get j = getA V j :=
        fun x hx j hj => by subst hj; exact hρ j (by have := ProofUtil.arg_before_node_iff.mp hx; omega)
      exact Node.constraint_ok _ k env (getA V) ρ (by rw [hρ k (by omega)]; exact g.sem.symm)
        (harg _ g.a) (harg _ g.b) (harg _ g.c) g.shape
    · rfl
  · rw [Arg.eval_expr _ _ (getA V) ρ (fun j hj =>
      hρ j (by rw [hj] at hgb; have := ProofUtil.arg_before_node_iff.mp hgb; omega))]
    exact hgv 1

/-- If simplification reduces the goal representative directly to a constant `1` (odd immediate),
the goal holds for every environment without invoking a SAT solver or LRAT proof. -/
theorem holds_of_simp_imm (p : Prog) (hwf : p.wf = true) {v : Nat}
    (hrep : p.goal.rep p.simp.reps = .imm v) (hv : (v % 2 == 1) = true) : ∀ env, p.holds env := by
  intro env
  have hgoal := p.wf_goal hwf
  obtain ⟨hgv, _⟩ := Inv.rep (p.simp_inv hwf env) p.goal hgoal
  have h1 := hgv 1
  rw [hrep] at h1
  unfold Prog.holds Prog.goalBit
  rw [← h1]
  simp only [Arg.val, BitVec.getLsbD_ofNat, Nat.zero_lt_one, Nat.testBit_zero]
  simpa using hv

/-- The materialized simplified program `p.simpProg` is well formed. -/
theorem Prog.simpProg_wf (p : Prog) (hwf : p.wf = true) : p.simpProg.wf = true := by
  have hinv := p.simp_inv hwf (fun _ => 0)
  have hgoal := p.wf_goal hwf
  obtain ⟨_, hgb⟩ := Inv.rep hinv p.goal hgoal
  obtain ⟨_, hm, hgood, -⟩ := hinv
  simp only [Prog.simpProg, Prog.wf, Bool.and_eq_true, List.all_eq_true, List.mem_range, hm]
  refine ⟨fun k hk => ?_, hgb⟩
  have g := hgood k hk
  have hget : p.simp.mapped[k]! = p.simp.mapped.getD k default := by
    rw [getElem!_pos p.simp.mapped k (by omega), Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem (by omega)]
    rfl
  rw [hget]
  exact ⟨⟨⟨g.a, g.b⟩, g.c⟩, g.shape⟩

/-- Every node of `p.simpProg` evaluates to the same value as in `p`. -/
theorem Prog.vals_simpProg (p : Prog) (hwf : p.wf = true) (env : Nat → Nat) :
    ∀ k, k < p.nodes.size → getA (p.simpProg.vals env) k = getA (p.vals env) k := by
  have hinv := p.simp_inv hwf env
  obtain ⟨_, hm, hgood, -⟩ := hinv
  have hwf' := p.simpProg_wf hwf
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    have hk' : k < p.simpProg.nodes.size := by simp [Prog.simpProg, hm, hk]
    rw [p.simpProg.vals_eq hwf' env k hk']
    have g := hgood k hk
    have hnd : p.simpProg.nodes[k] = p.simp.mapped.getD k default := by
      simp [Prog.simpProg, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega : k < p.simp.mapped.size)]
    rw [hnd]
    have harg : ∀ (x : Arg), x.before k = true → ∀ w,
        x.val (getA (p.simpProg.vals env)) w = x.val (getA (p.vals env)) w := by
      intro x hx w
      apply Arg.val_congr
      intro j hj
      subst hj
      simp only [Arg.before, decide_eq_true_eq] at hx
      exact ih j hx (by omega)
    have hsem := Node.sem_args (p.simp.mapped.getD k default)
      (p.simp.mapped.getD k default).a (p.simp.mapped.getD k default).b
      (p.simp.mapped.getD k default).c k env (getA (p.vals env)) (getA (p.simpProg.vals env))
      (harg _ g.a) (harg _ g.b) (harg _ g.c)
    rw [hsem]
    exact g.sem

/-- Validity of `p.simpProg` implies validity of `p`. -/
theorem Prog.holds_of_simpProg (p : Prog) (hwf : p.wf = true) (env : Nat → Nat)
    (h : p.simpProg.holds env) : p.holds env := by
  have hinv := p.simp_inv hwf env
  have hgoal := p.wf_goal hwf
  obtain ⟨hgv, hgb⟩ := Inv.rep hinv p.goal hgoal
  unfold Prog.holds Prog.goalBit at h ⊢
  have harg : (p.goal.rep p.simp.reps).val (getA (p.simpProg.vals env)) 1 =
      (p.goal.rep p.simp.reps).val (getA (p.vals env)) 1 := by
    apply Arg.val_congr
    intro j hj
    rw [hj] at hgb
    simp only [Arg.before, decide_eq_true_eq] at hgb
    exact p.vals_simpProg hwf env j hgb
  change ((p.goal.rep p.simp.reps).val (getA (p.simpProg.vals env)) 1).getLsbD 0 = true at h
  rw [harg, hgv 1] at h
  exact h

/-- `symbcheck`'s `valid`: Lean's LRAT checker accepted a proof for the CNF of the simplified
encoding, so the goal holds for every environment. -/
theorem holds_of_check_simp (p : Prog) (hwf : p.wf = true) (proof : Array LRAT.IntAction)
    (h : LRAT.check proof p.cnfS = true) : ∀ env, p.holds env :=
  holds_of_unsat_simp p hwf (unsat_of_lrat_check (p.encodeS p.simp) proof h)

end AIRLean.Symb
