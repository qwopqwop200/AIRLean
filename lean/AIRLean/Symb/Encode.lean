import AIRLean.Symb.EncodeDefs
import AIRLean.Symb.ProofUtil

/-!
# From a formula to a checked UNSAT proof

Soundness proofs for `Prog.encode` (`holds_of_unsat`, `holds_of_check`, `holds_of_verify`) and
post-lowering IR flavor gates (`checkProgFlavor_wf`, `checkProgFlavor_sound`,
`holds_of_check_flavor`, `holds_of_verify_flavor`, `encodeChecked_some_holds`). Runtime encoding
and model decoding definitions live in `AIRLean.Symb.EncodeDefs`.

The chain of library theorems used: `LRAT.check_sound` (the checker),
`AIG.toCNF_equisat` (Tseitin), `AIG.Entrypoint.relabelNat_unsat_iff` and
`BVLogicalExpr.unsat_of_bitblast` (the bitblaster), all in Lean's `Std`.
-/

namespace AIRLean.Symb

open Std.Tactic.BVDecide Std.Sat

/-! ## Soundness -/

theorem Arg.eval_expr (a : Arg) (w : Nat) (get : Nat → PBV) (ρ : BVExpr.Assignment)
    (h : ∀ j, a = .node j → ρ.get j = get j) : (a.expr w).eval ρ = a.val get w := by
  cases a with
  | node j => simp only [Arg.expr, Arg.val, BVExpr.eval_var, BitVec.truncate]; rw [h j rfl]
  | imm v => simp [Arg.expr, Arg.val, BVExpr.eval_const]

theorem cast_eq_setWidth {m w : Nat} (h : w = m) (z : BitVec m) : (h ▸ z : BitVec w) = z.setWidth w := by subst h; simp

theorem cast_eq_setWidth' {m w : Nat} (h : m = w) (z : BitVec m) : BitVec.cast h z = z.setWidth w := by subst h; simp

theorem setWidth_zero_append {aw w : Nat} (h : aw ≤ w) (x : BitVec aw) :
    (0#(w - aw) ++ x).setWidth w = x.setWidth w := by
  rw [BitVec.setWidth_eq_append h, ← cast_eq_setWidth' (by omega)]

theorem signExtend_cases {aw w : Nat} (h : aw ≤ w) (x : BitVec aw) :
    x.signExtend w = ((if x.msb then BitVec.allOnes (w - aw) else 0#(w - aw)) ++ x).setWidth w := by
  rw [BitVec.signExtend_eq_append_of_le h, cast_eq_setWidth']

theorem sshiftRight_sign {w : Nat} (x : BitVec w) :
    x.sshiftRight (w - 1) = if x.msb then BitVec.allOnes w else 0#w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; rw [BitVec.getLsbD_sshiftRight]
  by_cases h : w - 1 + i < w
  · have : i = 0 := by omega
    subst this; cases hm : x.msb <;> simp_all [BitVec.msb_eq_getLsbD_last] <;> omega
  · cases hm : x.msb <;> simp [hi, h]

private theorem eval_eqE {w : Nat} (ρ : BVExpr.Assignment) (x y : BVExpr w) :
    (eqE x y).eval ρ = (x.eval ρ == y.eval ρ) := by
  simp only [eqE, BVLogicalExpr.eval_literal, BVPred.eval_bin, BVBinPred.eval]

private theorem eval_negE {w : Nat} (ρ : BVExpr.Assignment) (x : BVExpr w) :
    (negE x).eval ρ = -(x.eval ρ) := by
  simp only [negE, BVExpr.eval_bin, BVExpr.eval_un, BVExpr.eval_const, BVBinOp.eval, BVUnOp.eval,
    ← BitVec.neg_eq_not_add]

theorem eval_condNegE {w : Nat} (ρ : BVExpr.Assignment) (s q : BVExpr w) :
    (condNegE s q).eval ρ = if (s.eval ρ).msb then -(q.eval ρ) else q.eval ρ := by
  simp only [condNegE, BVExpr.eval_bin, BVExpr.eval_un, BVBinOp.eval, BVUnOp.eval,
    eval_negE, sshiftRight_sign]
  split <;> simp [BitVec.neg_eq_not_add]
  have h := BitVec.neg_eq_not_add (0#w); simp at h; simp [← h]

theorem eval_msbE {w : Nat} (ρ : BVExpr.Assignment) (x : BVExpr w) :
    (msbE x).eval ρ = (x.eval ρ).msb := by
  simp only [msbE, BVLogicalExpr.eval_literal, BVPred.eval_getLsbD, BitVec.msb_eq_getLsbD_last]

theorem eval_udivEq {w : Nat} (ρ : BVExpr.Assignment) (v a b : BVExpr w) :
    (udivEq v a b).eval ρ = (v.eval ρ == (a.eval ρ).smtUDiv (b.eval ρ)) := by
  by_cases h : b.eval ρ = 0#w <;>
    simp [udivEq, eval_eqE, BVExpr.eval_bin, BVExpr.eval_const, BVBinOp.eval, BitVec.smtUDiv, h] <;> rfl

theorem eval_append {l r w : Nat} (ρ : BVExpr.Assignment) (x : BVExpr l) (y : BVExpr r)
    (h : w = l + r) : (BVExpr.append x y h).eval ρ = (x.eval ρ ++ y.eval ρ).setWidth w := by
  simp only [BVExpr.eval]; exact cast_eq_setWidth h _

theorem sltE_eval {w : Nat} (ρ : BVExpr.Assignment) (x y : BVExpr w) :
    (sltE x y).eval ρ = (x.eval ρ).slt (y.eval ρ) := by
  simp [sltE, eval_msbE, BitVec.slt_eq_ult, BVPred.eval_bin, Gate.eval]

/-- Every node's constraint holds when variable `k` has the node's value and the operands
their values. -/
theorem Node.constraint_ok (n : Node) (k : Nat) (env : Nat → Nat) (get : Nat → PBV)
    (ρ : BVExpr.Assignment) (hk : ρ.get k = ⟨n.sem k env get⟩)
    (ha : ∀ j, n.a = .node j → ρ.get j = get j) (hb : ∀ j, n.b = .node j → ρ.get j = get j)
    (hc : ∀ j, n.c = .node j → ρ.get j = get j) (hs : n.shapeOK = true) :
    (n.constraint k).eval ρ = true := by
  have hv : (BVExpr.var k : BVExpr n.w).eval ρ = n.sem k env get := by rw [BVExpr.eval_var, hk]; simp
  have ea := fun w => Arg.eval_expr n.a w get ρ ha
  have eb := fun w => Arg.eval_expr n.b w get ρ hb
  have ec := fun w => Arg.eval_expr n.c w get ρ hc
  obtain ⟨op, w, aw, a, b, c⟩ := n; simp only at hv ea eb ec hs
  cases op with
  | var => rfl
  | const _ | add | sub | mul | udiv | urem | neg | and | or | xor | not | shl | lshr | ashr | extract _ =>
    simp only [Node.constraint, eval_eqE, eval_negE, eval_udivEq, BVExpr.eval_bin, BVExpr.eval_un,
      BVExpr.eval_const, BVExpr.eval_extract, BVExpr.eval_shiftLeft, BVExpr.eval_shiftRight,
      BVExpr.eval_arithShiftRight, BVBinOp.eval, BVUnOp.eval, hv, ea, eb, Node.sem,
      BitVec.sub_eq_add_neg, BitVec.umod_eq, beq_self_eq_true]
  | sdiv =>
    simp only [Node.constraint, Node.sem] at hv ⊢
    simp only [BVLogicalExpr.eval_ite, eval_eqE, eval_condNegE, BVExpr.eval_bin, BVExpr.eval_const, BVBinOp.eval, hv, ea, eb]
    by_cases hy0 : b.val get w = 0#w <;> cases hx : (a.val get w).msb <;> cases hy : (b.val get w).msb <;>
      simp [BitVec.smtSDiv, BitVec.smtUDiv, BitVec.neg_eq, hx, hy, hy0, BitVec.neg_eq_zero_iff]
  | srem =>
    simp only [Node.constraint, Node.sem] at hv ⊢
    simp only [eval_eqE, eval_condNegE, BVExpr.eval_bin, BVBinOp.eval, hv, ea, eb]
    cases hx : (a.val get w).msb <;> cases hy : (b.val get w).msb <;>
      simp [BitVec.srem, BitVec.neg_eq, BitVec.umod_eq, hx, hy]
  | smod =>
    simp only [Node.constraint, Node.sem] at hv ⊢
    simp only [BVLogicalExpr.eval_ite, eval_eqE, eval_msbE, eval_negE, eval_condNegE,
      BVExpr.eval_bin, BVExpr.eval_const, BVBinOp.eval, hv, ea, eb]
    cases hx : (a.val get w).msb <;> cases hy : (b.val get w).msb <;>
      simp [BitVec.smod, BitVec.neg_eq, BitVec.umod_eq, BitVec.sub_eq_add_neg, hx, hy] <;> split <;> simp_all
  | zext | concat =>
    simp only [Node.shapeOK, decide_eq_true_eq] at hs
    simp only [Node.constraint, hs, ↓reduceDIte, eval_eqE, eval_append, BVExpr.eval_const, hv, ea, eb,
      Node.sem, setWidth_zero_append hs, beq_self_eq_true]
  | sext =>
    simp only [Node.shapeOK, decide_eq_true_eq] at hs
    simp only [Node.constraint, hs, ↓reduceDIte, BVLogicalExpr.eval_ite, eval_msbE, eval_eqE,
      eval_append, BVExpr.eval_const, hv, ea, Node.sem, signExtend_cases hs]
    cases (a.val get aw).msb <;> simp
  | ite =>
    simp only [Node.constraint, BVLogicalExpr.eval_ite, BVLogicalExpr.eval_literal, BVPred.eval_getLsbD,
      eval_eqE, hv, ea, eb, ec, Node.sem]
    cases (c.val get 1).getLsbD 0 <;> simp
  | eq | ult | ule | slt | sle =>
    simp only [Node.shapeOK, beq_iff_eq] at hs; subst hs
    simp only [Node.constraint, BVLogicalExpr.eval_gate, BVLogicalExpr.eval_not,
      BVLogicalExpr.eval_literal, BVPred.eval_getLsbD, BVPred.eval_bin, BVBinPred.eval, sltE_eval,
      Gate.eval, hv, ea, eb, Node.sem, ProofUtil.bv_getLsbD_setWidth_ofBool_zero,
      BitVec.ule_eq_not_ult, BitVec.sle_eq_not_slt, beq_self_eq_true]

theorem eval_conj (ρ : BVExpr.Assignment) (f : Nat → L) (lo n : Nat)
    (h : ∀ i, lo ≤ i → i < lo + n → (f i).eval ρ = true) : (conj f lo n).eval ρ = true := by
  induction n using Nat.strongRecOn generalizing lo with
  | ind n ih =>
    rw [conj]; split; · rfl
    split; · exact h lo (Nat.le_refl _) (by omega)
    simp only [BVLogicalExpr.eval_gate, Gate.eval, Bool.and_eq_true]
    exact ⟨ih _ (by omega) _ (fun i h1 h2 => h i h1 (by omega)),
      ih _ (by omega) _ (fun i h1 h2 => h i (by omega) (by omega))⟩

/-- An assignment with `get i = f i` for `k ≤ i ≤ k + m`. -/
def lin (f : Nat → PBV) (k : Nat) : Nat → Lean.RArray PBV
  | 0 => .leaf (f k)
  | m + 1 => .branch (k + 1) (.leaf (f k)) (lin f (k + 1) m)

theorem lin_get (f : Nat → PBV) (m : Nat) :
    ∀ k i, k ≤ i → i ≤ k + m → (lin f k m).get i = f i := by
  induction m with
  | zero => intro k i h1 h2; simp [lin, Lean.RArray.get_eq_getImpl, Lean.RArray.getImpl]; congr; omega
  | succ m ih =>
    intro k i h1 h2; simp only [lin, Lean.RArray.get_eq_getImpl, Lean.RArray.getImpl]
    split; · congr; omega
    · rw [← Lean.RArray.get_eq_getImpl]; exact ih (k + 1) i (by omega) (by omega)

theorem run_size (env : Nat → Nat) (ns : List Node) (acc : Array PBV) :
    (run env ns acc).size = acc.size + ns.length := ProofUtil.run_size env ns acc

theorem run_prefix (env : Nat → Nat) (ns : List Node) (acc : Array PBV) (i : Nat)
    (h : i < acc.size) : getA (run env ns acc) i = getA acc i := ProofUtil.run_prefix env ns acc h

/-- Node `k` of the run was computed from an array that agrees with the final one below `k`. -/
theorem run_step (env : Nat → Nat) (ns : List Node) (acc : Array PBV) (k : Nat)
    (hk : k < ns.length) : ∃ pre : Array PBV, pre.size = acc.size + k ∧
      (∀ i, i < pre.size → getA pre i = getA (run env ns acc) i) ∧
      getA (run env ns acc) (acc.size + k) = ⟨ns[k].sem (acc.size + k) env (getA pre)⟩ := by
  induction ns generalizing acc k with
  | nil => simp at hk
  | cons n ns ih =>
    cases k with
    | zero =>
      refine ⟨acc, by simp, fun i hi => (run_prefix env (n :: ns) acc i hi).symm, ?_⟩
      simp only [run, List.getElem_cons_zero, Nat.add_zero]
      rw [run_prefix _ _ _ _ (by simp), ProofUtil.getA_push_self]
    | succ k =>
      obtain ⟨pre, h1, h2, h3⟩ := ih (acc.push ⟨n.sem acc.size env (getA acc)⟩) k (by simp at hk; omega)
      refine ⟨pre, by simp at h1; omega, fun i hi => by simp only [run]; exact h2 i hi, ?_⟩
      simp only [run, List.getElem_cons_succ, Array.size_push] at h3 ⊢
      rwa [show acc.size + (k + 1) = acc.size + 1 + k by omega]

/-- Shared bridge from LRAT check acceptance to `BVLogicalExpr.Unsat`. -/
theorem unsat_of_lrat_check (e : L) (proof : Array LRAT.IntAction)
    (h : LRAT.check proof (AIG.toCNF e.bitblast.relabelNat) = true) : e.Unsat := by
  apply BVLogicalExpr.unsat_of_bitblast
  rw [← AIG.Entrypoint.relabelNat_unsat_iff, ← AIG.toCNF_equisat]
  exact LRAT.check_sound _ _ h

/-- Shared linear-assignment soundness bridge for `Prog.encode` and `Prog.encodeS`. -/
theorem holds_of_lin_unsat (p : Prog) (env : Nat → Nat) (f : Nat → L) (g : Arg)
    (h : BVLogicalExpr.Unsat (.gate .and (.not (.literal (.getLsbD (g.expr 1) 0)))
      (conj f 0 p.nodes.size)))
    (hcons : ∀ k, k < p.nodes.size → (f k).eval (lin (getA (p.vals env)) 0 p.nodes.size) = true)
    (hgoal : (g.expr 1).eval (lin (getA (p.vals env)) 0 p.nodes.size) =
      p.goal.val (getA (p.vals env)) 1) : p.holds env := by
  have := h (lin (getA (p.vals env)) 0 p.nodes.size)
  simp only [BVLogicalExpr.eval_gate, BVLogicalExpr.eval_not, BVLogicalExpr.eval_literal,
    BVPred.eval_getLsbD, hgoal, eval_conj _ _ 0 p.nodes.size (fun k _ hk => hcons k (by omega)),
    Gate.eval, Bool.and_true, Bool.not_eq_false'] at this
  exact this

/-- If the encoding is unsatisfiable, the goal holds for every environment. -/
theorem holds_of_unsat (p : Prog) (hwf : p.wf = true) (h : p.encode.Unsat) :
    ∀ env, p.holds env := fun env => by
  let V := p.vals env
  let ρ : BVExpr.Assignment := lin (getA V) 0 p.nodes.size
  have hρ : ∀ i, i ≤ p.nodes.size → ρ.get i = getA V i := fun i hi =>
    lin_get (getA V) _ 0 i (Nat.zero_le _) (by omega)
  have harg : ∀ (a : Arg) k (pre : Array PBV), k ≤ p.nodes.size → pre.size = k →
      (∀ i, i < k → getA pre i = getA V i) → a.before k = true →
      ∀ j, a = .node j → ρ.get j = getA pre j := fun a k pre hk hpre hagree hb j hj => by
    subst hj; rw [hρ j (by have := ProofUtil.arg_before_node_iff.mp hb; omega),
      hagree j (ProofUtil.arg_before_node_iff.mp hb)]
  refine holds_of_lin_unsat p env _ p.goal h (fun k hk => ?_) (Arg.eval_expr _ _ _ _ fun j hj =>
    hρ j (by have := ProofUtil.prog_wf_goal hwf; rw [hj] at this; have := ProofUtil.arg_before_node_iff.mp this; omega))
  obtain ⟨pre, hpre, hagree, hval⟩ := run_step env p.nodes.toList #[] k (by simpa using hk)
  simp only [Array.size_empty, Nat.zero_add] at hpre hval
  obtain ⟨ha, hb, hc, hs⟩ := ProofUtil.prog_wf_node hwf hk
  have hagree' : ∀ i, i < k → getA pre i = getA V i := fun i hi => hagree i (by omega)
  rw [getElem!_pos p.nodes k hk]
  exact Node.constraint_ok _ k env (getA pre) ρ (by rw [hρ k (by omega)]; simpa [V, Prog.vals] using hval)
    (harg _ k pre (by omega) hpre hagree' ha) (harg _ k pre (by omega) hpre hagree' hb)
    (harg _ k pre (by omega) hpre hagree' hc) hs

/-- Lean's LRAT checker accepted a list of proof steps for the CNF of the encoding (any list:
`symbcheck --plain` checks CaDiCaL's proof after trimming it). -/
theorem holds_of_check (p : Prog) (hwf : p.wf = true) (proof : Array LRAT.IntAction)
    (h : LRAT.check proof p.cnf = true) : ∀ env, p.holds env :=
  holds_of_unsat p hwf (unsat_of_lrat_check p.encode proof h)

/-- Lean's LRAT checker accepted a proof for the CNF of the encoding, so the goal holds for
every environment. -/
theorem holds_of_verify (p : Prog) (hwf : p.wf = true) (proof : ByteArray)
    (h : verifyCnf p.cnf proof = true) : ∀ env, p.holds env := by
  unfold verifyCnf at h; split at h; · exact holds_of_check p hwf _ h
  · contradiction

/-! ## Post-lowering IR flavor gate soundness -/

/-- Any node passing `checkNodeFlavor` satisfies DAG ordering (`before`) and `Node.shapeOK`. -/
theorem checkNodeFlavor_shapeOK {nodes : Array Node} {k : Nat} {n : Node}
    (h : checkNodeFlavor nodes k n = true) :
    n.a.before k = true ∧ n.b.before k = true ∧ n.c.before k = true ∧ n.shapeOK = true := by
  unfold checkNodeFlavor at h; simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2⟩

/-- Any `Prog` passing the post-lowering flavor gate `checkProgFlavor` is well-formed (`Prog.wf`). -/
theorem checkProgFlavor_wf {p : Prog} (h : checkProgFlavor p = true) : p.wf = true := by
  simp only [checkProgFlavor, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  simp only [Prog.wf, Bool.and_eq_true, List.all_eq_true, List.mem_range]
  refine ⟨fun k hk => ?_, h.1.2⟩
  obtain ⟨ha, hb, hc, hs⟩ := checkNodeFlavor_shapeOK (h.1.1 k hk); exact ⟨⟨⟨ha, hb⟩, hc⟩, hs⟩

/-- **Soundness of `checkProgFlavor`**: if a program passes the post-lowering flavor gate and its
encoding is unsatisfiable, then the goal holds under every environment. -/
theorem checkProgFlavor_sound (p : Prog) (hfl : checkProgFlavor p = true) (hunsat : p.encode.Unsat) :
    ∀ env, p.holds env := holds_of_unsat p (checkProgFlavor_wf hfl) hunsat

/-- Soundness of the fail-closed `Prog.encodeChecked` gate: if encoding succeeds and the resulting
`BVLogicalExpr` is unsatisfiable, then `p.holds` for every environment. -/
theorem encodeChecked_some_holds (p : Prog) (e : L) (hck : p.encodeChecked = some e)
    (hunsat : e.Unsat) : ∀ env, p.holds env := by
  unfold Prog.encodeChecked at hck; split at hck
  · cases hck; exact checkProgFlavor_sound p ‹_› hunsat
  · cases hck

end AIRLean.Symb
