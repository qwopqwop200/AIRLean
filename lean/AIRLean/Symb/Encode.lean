import AIRLean.Symb.EncodeDefs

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

theorem cast_eq_setWidth {m w : Nat} (h : w = m) (z : BitVec m) : (h ▸ z : BitVec w) = z.setWidth w := by
  subst h; simp

theorem cast_eq_setWidth' {m w : Nat} (h : m = w) (z : BitVec m) :
    BitVec.cast h z = z.setWidth w := by
  subst h; simp

theorem setWidth_zero_append {aw w : Nat} (h : aw ≤ w) (x : BitVec aw) :
    (0#(w - aw) ++ x).setWidth w = x.setWidth w := by
  rw [BitVec.setWidth_eq_append h, ← cast_eq_setWidth' (by omega)]

theorem signExtend_cases {aw w : Nat} (h : aw ≤ w) (x : BitVec aw) :
    x.signExtend w = ((if x.msb then BitVec.allOnes (w - aw) else 0#(w - aw)) ++ x).setWidth w := by
  rw [BitVec.signExtend_eq_append_of_le h, cast_eq_setWidth']

theorem sshiftRight_sign {w : Nat} (x : BitVec w) :
    x.sshiftRight (w - 1) = if x.msb then BitVec.allOnes w else 0#w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight]
  by_cases h : w - 1 + i < w
  · have : i = 0 := by omega
    subst this
    cases hm : x.msb <;> simp_all [BitVec.msb_eq_getLsbD_last] <;> omega
  · cases hm : x.msb <;> simp [hi, h]

theorem eval_condNegE {w : Nat} (ρ : BVExpr.Assignment) (s q : BVExpr w) :
    (condNegE s q).eval ρ = if (s.eval ρ).msb then -(q.eval ρ) else q.eval ρ := by
  simp only [condNegE, BVExpr.eval_bin, BVExpr.eval_un, BVExpr.eval_const, BVBinOp.eval,
    BVUnOp.eval, sshiftRight_sign]
  split
  · simp [BitVec.neg_eq_not_add]
  · have h := BitVec.neg_eq_not_add (0#w)
    simp at h
    simp [← h]

theorem not_add_one_eq_zero {w : Nat} (x : BitVec w) : (~~~x + 1#w = 0#w) = (x = 0#w) := by
  rw [← BitVec.neg_eq_not_add, BitVec.neg_eq_zero_iff]

theorem eval_msbE {w : Nat} (ρ : BVExpr.Assignment) (x : BVExpr w) :
    (msbE x).eval ρ = (x.eval ρ).msb := by
  simp [msbE, BVPred.eval_getLsbD, BitVec.msb_eq_getLsbD_last]

theorem eval_udivEq {w : Nat} (ρ : BVExpr.Assignment) (v a b : BVExpr w) :
    (udivEq v a b).eval ρ = (v.eval ρ == (a.eval ρ).smtUDiv (b.eval ρ)) := by
  by_cases h : b.eval ρ = 0#w <;>
    simp [udivEq, eqE, BVPred.eval_bin, BVExpr.eval_bin, BVExpr.eval_const, BVBinOp.eval,
      BitVec.smtUDiv, h] <;> rfl

theorem eval_append {l r w : Nat} (ρ : BVExpr.Assignment) (x : BVExpr l) (y : BVExpr r)
    (h : w = l + r) : (BVExpr.append x y h).eval ρ = (x.eval ρ ++ y.eval ρ).setWidth w := by
  simp only [BVExpr.eval]; exact cast_eq_setWidth h _

theorem sltE_eval {w : Nat} (ρ : BVExpr.Assignment) (x y : BVExpr w) :
    (sltE x y).eval ρ = (x.eval ρ).slt (y.eval ρ) := by
  simp [sltE, msbE, BitVec.slt_eq_ult, BitVec.msb_eq_getLsbD_last, BVPred.eval_getLsbD,
    BVPred.eval_bin, Gate.eval]

/-- Every node's constraint holds when variable `k` has the node's value and the operands
their values. -/
theorem Node.constraint_ok (n : Node) (k : Nat) (env : Nat → Nat) (get : Nat → PBV)
    (ρ : BVExpr.Assignment) (hk : ρ.get k = ⟨n.sem k env get⟩)
    (ha : ∀ j, n.a = .node j → ρ.get j = get j) (hb : ∀ j, n.b = .node j → ρ.get j = get j)
    (hc : ∀ j, n.c = .node j → ρ.get j = get j) (hs : n.shapeOK = true) :
    (n.constraint k).eval ρ = true := by
  have hv : (BVExpr.var k : BVExpr n.w).eval ρ = n.sem k env get := by
    rw [BVExpr.eval_var, hk]; simp
  have ea := fun w => Arg.eval_expr n.a w get ρ ha
  have eb := fun w => Arg.eval_expr n.b w get ρ hb
  have ec := fun w => Arg.eval_expr n.c w get ρ hc
  obtain ⟨op, w, aw, a, b, c⟩ := n
  simp only at hv ea eb ec hs
  cases op <;>
    simp_all [Node.constraint, Node.sem, Node.shapeOK, eqE, BVPred.eval_bin, BVExpr.eval_bin,
      BVExpr.eval_un, BVExpr.eval_const, BVExpr.eval_extract, BVExpr.eval_shiftLeft,
      BVExpr.eval_shiftRight, BVExpr.eval_arithShiftRight, BVPred.eval_getLsbD, eval_append,
      sltE_eval, BVBinOp.eval, BVUnOp.eval, Gate.eval, BitVec.sub_eq_add_neg,
      BitVec.neg_eq_not_add, BitVec.ule_eq_not_ult, BitVec.sle_eq_not_slt, setWidth_zero_append,
      eval_msbE, eval_udivEq, eval_condNegE]
  case sdiv =>
    by_cases hy0 : b.val get w = 0#w <;>
    cases hx : (a.val get w).msb <;> cases hy : (b.val get w).msb <;>
      simp_all [BitVec.smtSDiv, BitVec.smtUDiv, BitVec.neg_eq, BitVec.neg_eq_not_add,
        BitVec.slt_zero_eq_msb, not_add_one_eq_zero]
  case srem =>
    cases hx : (a.val get w).msb <;> cases hy : (b.val get w).msb <;>
      simp_all [BitVec.srem, BitVec.neg_eq, BitVec.umod_eq, BitVec.neg_eq_not_add]
  case smod =>
    cases hx : (a.val get w).msb <;> cases hy : (b.val get w).msb <;>
      simp_all [BitVec.smod, BitVec.neg_eq, BitVec.umod_eq, BitVec.neg_eq_not_add] <;>
      intro <;> rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  case sext =>
    rw [signExtend_cases hs]
    split <;> simp_all [setWidth_zero_append hs]

theorem eval_conj (ρ : BVExpr.Assignment) (f : Nat → L) (lo n : Nat)
    (h : ∀ i, lo ≤ i → i < lo + n → (f i).eval ρ = true) : (conj f lo n).eval ρ = true := by
  induction n using Nat.strongRecOn generalizing lo with
  | ind n ih =>
    rw [conj]
    split
    · rfl
    split
    · exact h lo (Nat.le_refl _) (by omega)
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
    intro k i h1 h2
    simp only [lin, Lean.RArray.get_eq_getImpl, Lean.RArray.getImpl]
    split
    · congr; omega
    · rw [← Lean.RArray.get_eq_getImpl]; exact ih (k + 1) i (by omega) (by omega)

theorem run_size (env : Nat → Nat) (ns : List Node) (acc : Array PBV) :
    (run env ns acc).size = acc.size + ns.length := by
  induction ns generalizing acc with
  | nil => simp [run]
  | cons n ns ih => simp [run, ih]; omega

theorem run_prefix (env : Nat → Nat) (ns : List Node) (acc : Array PBV) (i : Nat)
    (h : i < acc.size) : getA (run env ns acc) i = getA acc i := by
  induction ns generalizing acc with
  | nil => rfl
  | cons n ns ih =>
    simp only [run]
    rw [ih _ (by simp; omega)]
    simp [getA, Array.getD, Array.getElem_push, h]
    intro; omega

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
      rw [run_prefix _ _ _ _ (by simp)]
      simp [getA, Array.getD]
    | succ k =>
      obtain ⟨pre, h1, h2, h3⟩ := ih (acc.push ⟨n.sem acc.size env (getA acc)⟩) k
        (by simp at hk; omega)
      refine ⟨pre, by simp at h1; omega, fun i hi => by simp only [run]; exact h2 i hi, ?_⟩
      simp only [run, List.getElem_cons_succ]
      simp only [Array.size_push] at h3
      rw [show acc.size + (k + 1) = acc.size + 1 + k by omega]
      exact h3

/-- If the encoding is unsatisfiable, the goal holds for every environment. -/
theorem holds_of_unsat (p : Prog) (hwf : p.wf = true) (h : p.encode.Unsat) :
    ∀ env, p.holds env := by
  intro env
  have hall := hwf
  simp only [Prog.wf, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hall
  obtain ⟨hnodes, hgoal⟩ := hall
  let V := p.vals env
  have hsize : V.size = p.nodes.size := by simp [V, Prog.vals, run_size]
  let ρ : BVExpr.Assignment := lin (getA V) 0 p.nodes.size
  have hρ : ∀ i, i ≤ p.nodes.size → ρ.get i = getA V i := fun i hi =>
    lin_get (getA V) _ 0 i (Nat.zero_le _) (by omega)
  -- operands of node k are nodes below k
  have harg : ∀ (a : Arg) k (pre : Array PBV), k ≤ p.nodes.size → pre.size = k →
      (∀ i, i < k → getA pre i = getA V i) → a.before k = true →
      ∀ j, a = .node j → ρ.get j = getA pre j := by
    intro a k pre hk hpre hagree hb j hj
    subst hj
    simp only [Arg.before, decide_eq_true_eq] at hb
    rw [hρ j (by omega), hagree j hb]
  have hcons : ∀ k, 0 ≤ k → k < 0 + p.nodes.size →
      (Node.constraint (p.nodes[k]!) k).eval ρ = true := by
    intro k _ hk
    simp only [Nat.zero_add] at hk
    obtain ⟨pre, hpre, hagree, hval⟩ := run_step env p.nodes.toList #[] k (by simpa using hk)
    simp only [Array.size_empty, Nat.zero_add] at hpre hval
    have hn := hnodes k hk
    obtain ⟨⟨⟨ha, hb⟩, hc⟩, hs⟩ := hn
    have hagree' : ∀ i, i < k → getA pre i = getA V i := fun i hi => hagree i (by omega)
    have hnode : p.nodes[k]! = p.nodes.toList[k]'(by simpa using hk) := by
      simp [hk]
    rw [hnode] at ha hb hc hs ⊢
    apply Node.constraint_ok _ k env (getA pre) ρ _ (harg _ k pre (by omega) hpre hagree' ha)
      (harg _ k pre (by omega) hpre hagree' hb) (harg _ k pre (by omega) hpre hagree' hc) hs
    rw [hρ k (by omega)]
    exact hval
  have hgoalv : (p.goal.expr 1).eval ρ = p.goal.val (getA V) 1 :=
    Arg.eval_expr _ _ _ _ (fun j hj => by
      rw [hj] at hgoal; simp only [Arg.before, decide_eq_true_eq] at hgoal; exact hρ j (by omega))
  have := h ρ
  simp only [Prog.encode, BVLogicalExpr.eval_gate, BVLogicalExpr.eval_not, BVLogicalExpr.eval_literal,
    BVPred.eval_getLsbD, hgoalv, eval_conj ρ _ 0 _ hcons, Gate.eval, Bool.and_true,
    Bool.not_eq_false'] at this
  exact this

/-- Lean's LRAT checker accepted a list of proof steps for the CNF of the encoding (any list:
`symbcheck --plain` checks CaDiCaL's proof after trimming it). -/
theorem holds_of_check (p : Prog) (hwf : p.wf = true) (proof : Array LRAT.IntAction)
    (h : LRAT.check proof p.cnf = true) : ∀ env, p.holds env := by
  apply holds_of_unsat p hwf
  apply BVLogicalExpr.unsat_of_bitblast
  rw [← AIG.Entrypoint.relabelNat_unsat_iff, ← AIG.toCNF_equisat]
  exact LRAT.check_sound _ _ h

/-- Lean's LRAT checker accepted a proof for the CNF of the encoding, so the goal holds for
every environment. -/
theorem holds_of_verify (p : Prog) (hwf : p.wf = true) (proof : ByteArray)
    (h : verifyCnf p.cnf proof = true) : ∀ env, p.holds env := by
  apply holds_of_unsat p hwf
  apply BVLogicalExpr.unsat_of_bitblast
  rw [← AIG.Entrypoint.relabelNat_unsat_iff, ← AIG.toCNF_equisat]
  unfold verifyCnf at h
  split at h
  · exact LRAT.check_sound _ _ h
  · contradiction

/-! ## Post-lowering IR flavor gate soundness -/

/-- Any node passing `checkNodeFlavor` satisfies DAG ordering (`before`) and `Node.shapeOK`. -/
theorem checkNodeFlavor_shapeOK {nodes : Array Node} {k : Nat} {n : Node}
    (h : checkNodeFlavor nodes k n = true) :
    n.a.before k = true ∧ n.b.before k = true ∧ n.c.before k = true ∧ n.shapeOK = true := by
  unfold checkNodeFlavor at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨_, ha⟩, hb⟩, hc⟩, hop⟩ := h
  refine ⟨ha, hb, hc, ?_⟩
  cases h_op : n.op <;> simp [h_op, Node.shapeOK] at hop ⊢
  · exact hop.1.2
  · exact hop.1.2
  · exact Nat.le_of_lt hop.1.1.2
  · exact hop.1.1.1
  · exact hop.1.1.1
  · exact hop.1.1.1
  · exact hop.1.1.1
  · exact hop.1.1.1

/-- Any `Prog` passing the post-lowering flavor gate `checkProgFlavor` is well-formed (`Prog.wf`). -/
theorem checkProgFlavor_wf {p : Prog} (h : checkProgFlavor p = true) : p.wf = true := by
  simp only [checkProgFlavor, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hnodes, hgoal⟩, _⟩ := h
  simp only [Prog.wf, Bool.and_eq_true, List.all_eq_true, List.mem_range]
  refine ⟨fun k hk => ?_, hgoal⟩
  obtain ⟨ha, hb, hc, hs⟩ := checkNodeFlavor_shapeOK (hnodes k hk)
  exact ⟨⟨⟨ha, hb⟩, hc⟩, hs⟩

/-- **Soundness of `checkProgFlavor`**: if a program passes the post-lowering flavor gate and its
encoding is unsatisfiable, then the goal holds under every environment. -/
theorem checkProgFlavor_sound (p : Prog) (hfl : checkProgFlavor p = true) (hunsat : p.encode.Unsat) :
    ∀ env, p.holds env :=
  holds_of_unsat p (checkProgFlavor_wf hfl) hunsat

/-- **End-to-end flavor-gated LRAT soundness** (`holds_of_check_flavor`): if `checkProgFlavor p`
accepts the program and Lean's verified LRAT checker accepts `proof` for `p.cnf`, then `p.holds`
for every environment. -/
theorem holds_of_check_flavor (p : Prog) (hfl : checkProgFlavor p = true)
    (proof : Array LRAT.IntAction) (h : LRAT.check proof p.cnf = true) : ∀ env, p.holds env :=
  holds_of_check p (checkProgFlavor_wf hfl) proof h

/-- End-to-end flavor-gated `verifyCnf` soundness. -/
theorem holds_of_verify_flavor (p : Prog) (hfl : checkProgFlavor p = true)
    (proof : ByteArray) (h : verifyCnf p.cnf proof = true) : ∀ env, p.holds env :=
  holds_of_verify p (checkProgFlavor_wf hfl) proof h

/-- Soundness of the fail-closed `Prog.encodeChecked` gate: if encoding succeeds and the resulting
`BVLogicalExpr` is unsatisfiable, then `p.holds` for every environment. -/
theorem encodeChecked_some_holds (p : Prog) (e : L) (hck : p.encodeChecked = some e)
    (hunsat : e.Unsat) : ∀ env, p.holds env := by
  unfold Prog.encodeChecked at hck
  split at hck
  · next hfl =>
    cases hck
    exact checkProgFlavor_sound p hfl hunsat
  · cases hck

end AIRLean.Symb
