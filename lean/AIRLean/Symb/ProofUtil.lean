import AIRLean.Symb.Formula

/-!
# Proof utilities for `AIRLean/Symb/`

Lightweight, acyclic proof combinators, `BitVec`/`Formula`/`Option`/`Except` normalization lemmas,
and domain tactic macros shared across `AIRLean/Symb/` proofs. Imports only `AIRLean.Symb.Formula`
(zero `regularInitAttr` hooks) so every `Symb/` proof module can import it without circular
dependencies and pass `AxiomAudit.lean` and `StatementsAudit.lean`.
-/

namespace AIRLean.Symb.ProofUtil
open AIRLean.Symb

/-! ## `Formula` / `Arg` / `Node` / `Prog` well-formedness & monotonicity -/

theorem arg_before_imm (v k : Nat) : (Arg.imm v).before k = true := rfl
theorem arg_before_node (i k : Nat) : (Arg.node i).before k = decide (i < k) := rfl
theorem arg_before_node_iff {i k : Nat} : (Arg.node i).before k = true ↔ i < k := by
  simp [Arg.before]
theorem arg_before_mono {a : Arg} {j k : Nat} (h : a.before j = true) (hjk : j ≤ k) :
    a.before k = true := by
  cases a with | imm _ => rfl | node _ => simp only [Arg.before, decide_eq_true_eq] at h ⊢; omega

theorem arg_val_imm (get : Nat → PBV) (w v : Nat) : (Arg.imm v).val get w = BitVec.ofNat w v := rfl
theorem arg_val_node (get : Nat → PBV) (w i : Nat) :
    (Arg.node i).val get w = (get i).bv.setWidth w := rfl
theorem arg_val_congr (a : Arg) (w : Nat) {get get' : Nat → PBV}
    (h : ∀ j, a = .node j → get j = get' j) : a.val get w = a.val get' w := by
  cases a with | node j => simp only [Arg.val]; rw [h j rfl] | imm _ => rfl
theorem arg_val_congr_before {a : Arg} {k w : Nat} {get get' : Nat → PBV}
    (hb : a.before k = true) (h : ∀ j, j < k → get j = get' j) : a.val get w = a.val get' w :=
  arg_val_congr a w fun j hj => by subst hj; exact h j (arg_before_node_iff.mp hb)

theorem node_sem_ext (n : Node) (k : Nat) (env : Nat → Nat) {get get' : Nat → PBV}
    (ha : n.a.before k = true) (hb : n.b.before k = true) (hc : n.c.before k = true)
    (h : ∀ j, j < k → get j = get' j) : n.sem k env get = n.sem k env get' := by
  have hva : ∀ w, n.a.val get w = n.a.val get' w := fun _ => arg_val_congr_before ha h
  have hvb : ∀ w, n.b.val get w = n.b.val get' w := fun _ => arg_val_congr_before hb h
  have hvc : ∀ w, n.c.val get w = n.c.val get' w := fun _ => arg_val_congr_before hc h
  obtain ⟨op, w, aw, a, b, c⟩ := n
  simp only [Node.sem, hva, hvb, hvc]

theorem node_sem_index_irrel (n : Node) (h : n.op ≠ .var) (k k' : Nat) (env : Nat → Nat)
    (get : Nat → PBV) : n.sem k env get = n.sem k' env get := by
  obtain ⟨op, w, aw, a, b, c⟩ := n; cases op <;> simp_all [Node.sem]

theorem getA_push_lt (vals : Array PBV) (x : PBV) {i : Nat} (hi : i < vals.size) :
    getA (vals.push x) i = getA vals i := by
  simp [getA, Array.getD, hi, show i < vals.size + 1 by omega, Array.getElem_push_lt]
theorem getA_push_self (vals : Array PBV) (x : PBV) : getA (vals.push x) vals.size = x := by
  simp [getA, Array.getD]

theorem run_size (env : Nat → Nat) (ns : List Node) (acc : Array PBV) :
    (run env ns acc).size = acc.size + ns.length := by
  induction ns generalizing acc with | nil => simp [run] | cons _ _ ih => simp [run, ih]; omega
theorem run_append (env : Nat → Nat) (ns ms : List Node) (acc : Array PBV) :
    run env (ns ++ ms) acc = run env ms (run env ns acc) := by
  induction ns generalizing acc with | nil => rfl | cons _ _ ih => exact ih _
theorem run_prefix (env : Nat → Nat) (ns : List Node) (acc : Array PBV) {i : Nat}
    (hi : i < acc.size) : getA (run env ns acc) i = getA acc i := by
  induction ns generalizing acc with
  | nil => rfl
  | cons _ _ ih => simp only [run]; rw [ih _ (by simp; omega), getA_push_lt acc _ hi]

theorem prog_wf_node {p : Prog} (hwf : p.wf = true) {k : Nat} (hk : k < p.nodes.size) :
    p.nodes[k].a.before k = true ∧ p.nodes[k].b.before k = true ∧
    p.nodes[k].c.before k = true ∧ p.nodes[k].shapeOK = true := by
  simp only [Prog.wf, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hwf
  have h := hwf.1 k hk; rw [getElem!_pos p.nodes k hk] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem prog_wf_goal {p : Prog} (hwf : p.wf = true) : p.goal.before p.nodes.size = true :=
  (Bool.and_eq_true _ _ |>.mp hwf).2

theorem prog_wf_append {p : Prog} (hwf : p.wf = true) (ns : Array Node) (g : Arg)
    (hns : ∀ t (ht : t < ns.size),
      ns[t].a.before (p.nodes.size + t) = true ∧ ns[t].b.before (p.nodes.size + t) = true ∧
      ns[t].c.before (p.nodes.size + t) = true ∧ ns[t].shapeOK = true)
    (hg : g.before (p.nodes.size + ns.size) = true) :
    ({ nodes := p.nodes ++ ns, goal := g } : Prog).wf = true := by
  simp only [Prog.wf, Bool.and_eq_true, List.all_eq_true, List.mem_range, Array.size_append]
  refine ⟨fun k hk => ?_, hg⟩
  rw [getElem!_pos (p.nodes ++ ns) k (by simp; omega)]
  by_cases hkN : k < p.nodes.size
  · rw [Array.getElem_append_left hkN]
    obtain ⟨ha, hb, hc, hs⟩ := prog_wf_node hwf hkN; exact ⟨⟨⟨ha, hb⟩, hc⟩, hs⟩
  · rw [Array.getElem_append_right (by omega)]
    obtain ⟨ha, hb, hc, hs⟩ := hns (k - p.nodes.size) (by omega)
    rw [show p.nodes.size + (k - p.nodes.size) = k by omega] at ha hb hc
    exact ⟨⟨⟨ha, hb⟩, hc⟩, hs⟩

theorem prog_vals_append (p : Prog) (ns : Array Node) (g : Arg) (env : Nat → Nat) {i : Nat}
    (hi : i < p.nodes.size) :
    getA (({ nodes := p.nodes ++ ns, goal := g } : Prog).vals env) i = getA (p.vals env) i := by
  simp only [Prog.vals, Array.toList_append, run_append]
  exact run_prefix env ns.toList (run env p.nodes.toList #[]) (by simp [run_size, hi])

/-! ## `BitVec` & modular arithmetic normalization lemmas -/

theorem bv_toNat_setWidth_of_lt {w k : Nat} (x : BitVec w) (h : x.toNat < 2 ^ k) :
    (x.setWidth k).toNat = x.toNat := by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h]
theorem bv_toNat_setWidth_of_le {w k : Nat} (x : BitVec w) (h : w ≤ k) :
    (x.setWidth k).toNat = x.toNat :=
  bv_toNat_setWidth_of_lt x (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) h))
theorem bv_setWidth_setWidth_of_le {w m k : Nat} (x : BitVec w) (hm : w ≤ m) :
    (x.setWidth m).setWidth k = x.setWidth k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, bv_toNat_setWidth_of_le x hm, BitVec.toNat_setWidth]
theorem bv_toNat_ofNat_of_lt {w v : Nat} (h : v < 2 ^ w) : (BitVec.ofNat w v).toNat = v := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem bv_getLsbD_ofBool_zero (b : Bool) : (BitVec.ofBool b).getLsbD 0 = b := by cases b <;> rfl
theorem bv_getLsbD_setWidth_ofBool_zero (b : Bool) :
    ((BitVec.ofBool b).setWidth 1).getLsbD 0 = b := by cases b <;> rfl
theorem bv_not_ofBool_lsb (b : Bool) : (~~~(BitVec.ofBool b)).getLsbD 0 = !b := by cases b <;> rfl
theorem bv_and_ofBool_lsb (a b : Bool) :
    (BitVec.ofBool a &&& BitVec.ofBool b).getLsbD 0 = (a && b) := by cases a <;> cases b <;> rfl
theorem bv_or_ofBool_lsb (a b : Bool) :
    (BitVec.ofBool a ||| BitVec.ofBool b).getLsbD 0 = (a || b) := by cases a <;> cases b <;> rfl
theorem bv_signExtend_self {w : Nat} (x : BitVec w) : x.signExtend w = x := by
  simp [BitVec.signExtend_eq_setWidth_of_le]
theorem bv_msb_nat_eq {w : Nat} (hw : 0 < w) (x : BitVec w) :
    x.toNat >>> (w - 1) % 2 = if x.msb then 1 else 0 := by
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hdiv_lt : x.toNat / 2 ^ (w - 1) < 2 := by
    have := x.isLt; exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (w - 1))).2 (by omega)
  rw [Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hdiv_lt, BitVec.msb_eq_decide]
  by_cases hge : 2 ^ (w - 1) ≤ x.toNat
  · have : 1 ≤ x.toNat / 2 ^ (w - 1) :=
      (Nat.le_div_iff_mul_le (Nat.two_pow_pos (w - 1))).2 (by omega)
    simp [hge]; omega
  · have : x.toNat / 2 ^ (w - 1) = 0 := Nat.div_eq_of_lt (by omega)
    simp [hge, this]

theorem bv_smtUDiv_eq_udiv {w d : Nat} (x : BitVec w) (hd0 : 0 < d) (hdw : d < 2 ^ w) :
    x.smtUDiv (BitVec.ofNat w d) = x / BitVec.ofNat w d := by
  have hnz : BitVec.ofNat w d ≠ 0#w := fun h => by
    have h0 := congrArg BitVec.toNat h
    rw [bv_toNat_ofNat_of_lt hdw, BitVec.toNat_zero] at h0; omega
  simp [BitVec.smtUDiv, hnz]

theorem bv_pow2_lt_bounds {w k : Nat} (hk : k < w) :
    k < 2 ^ w ∧ 2 ^ k < 2 ^ w ∧ 2 ^ k - 1 < 2 ^ w := by
  have hp : 2 ^ k < 2 ^ w := Nat.pow_lt_pow_right (by decide) hk
  exact ⟨Nat.lt_trans hk Nat.lt_two_pow_self, hp, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hp⟩

theorem bv_toNat_add_of_lt {w : Nat} {u v : BitVec w} (h : u.toNat + v.toNat < 2 ^ w) :
    (u + v).toNat = u.toNat + v.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
theorem bv_toNat_sub_of_le {w : Nat} {u v : BitVec w} (h : v.toNat ≤ u.toNat) :
    (u - v).toNat = u.toNat - v.toNat := BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)
theorem nat_mod_two_pow_le {n k w : Nat} (h : k ≤ w) : n % 2 ^ k ≤ n % 2 ^ w := by
  rw [← Nat.mod_mod_of_dvd n (Nat.pow_dvd_pow 2 h)]; exact Nat.mod_le _ _

theorem int_emod_le_of_eq_add_mul {m a b k : Int} (hm : 0 < m) (hb : 0 ≤ b)
    (heq : b = a + k * m) : a % m ≤ b := by
  have hmod : b % m = a % m := by rw [heq, Int.add_mul_emod_self_right]
  have hdm := Int.mul_ediv_add_emod b m
  have hmul : 0 ≤ m * (b / m) :=
    Int.mul_nonneg (Int.le_of_lt hm) (Int.ediv_nonneg hb (Int.le_of_lt hm))
  omega

/-! ## `Option` / `Except` / `Array` / `forIn` inversion helpers -/

theorem array_getElem?_eq_some_elim {α : Type _} {xs : Array α} {i : Nat} {a : α}
    (h : xs[i]? = some a) : ∃ hi : i < xs.size, xs[i] = a := Array.getElem?_eq_some_iff.mp h
theorem array_getElem_append_add {α : Type _} (xs ys : Array α) (t : Nat)
    (h1 : xs.size + t < (xs ++ ys).size) (h2 : t < ys.size) :
    (xs ++ ys)[xs.size + t] = ys[t] := by rw [Array.getElem_append_right (by omega)]; simp
theorem list_forIn_yield_eq_foldl {α β : Type _} (xs : List α) (init : β) (f : α → β → β) :
    (forIn (m := Id) xs init (fun a b => .yield (f a b))) = xs.foldl (fun b a => f a b) init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih => simp only [List.forIn_cons, List.foldl_cons]; exact ih (f x init)

/-! ## Domain tactic macros (`symb_norm`, `symb_bind_cases`, `symb_wf_tac`, `symb_bv_grind`) -/

/-- Curated `Symb/` normalization tactic (`simp only [...]`, never global `simp [*]`). -/
syntax "symb_norm" (" [" Lean.Parser.Tactic.simpArg,* "]")? (Lean.Parser.Tactic.location)? : tactic

macro_rules
  | `(tactic| symb_norm $[$loc:location]?) => `(tactic| symb_norm [] $[$loc:location]?)
  | `(tactic| symb_norm [$args,*] $[$loc:location]?) =>
    `(tactic| simp only [
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false',
      beq_iff_eq, bne_iff_ne, decide_eq_true_eq, decide_eq_false_iff_not,
      AIRLean.Symb.ProofUtil.arg_before_imm, AIRLean.Symb.ProofUtil.arg_before_node,
      AIRLean.Symb.ProofUtil.arg_val_imm, AIRLean.Symb.ProofUtil.arg_val_node,
      AIRLean.Symb.ProofUtil.getA_push_self, AIRLean.Symb.ProofUtil.bv_getLsbD_ofBool_zero,
      AIRLean.Symb.ProofUtil.bv_getLsbD_setWidth_ofBool_zero, AIRLean.Symb.ProofUtil.bv_not_ofBool_lsb,
      AIRLean.Symb.ProofUtil.bv_and_ofBool_lsb, AIRLean.Symb.ProofUtil.bv_or_ofBool_lsb,
      AIRLean.Symb.ProofUtil.bv_signExtend_self,
      Option.some.injEq, Except.ok.injEq, Except.error.injEq, Prod.mk.injEq, $args,*] $[$loc:location]?)

/-- Split a `match`/`if`/`Option`/`Except` hypothesis `h`, closing impossible branches and
normalizing surviving ones. -/
macro "symb_bind_cases " h:ident : tactic =>
  `(tactic| (split at $h:ident <;> first | (cases $h:ident; done) | (try symb_norm at $h:ident)))

/-- Close `Arg.before`, `Node.shapeOK`, and `Prog.wf` side-conditions. -/
macro "symb_wf_tac" : tactic =>
  `(tactic| (
    (try simp only [AIRLean.Symb.Node.shapeOK, AIRLean.Symb.ProofUtil.arg_before_imm,
      AIRLean.Symb.ProofUtil.arg_before_node, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq])
    <;> first | rfl | assumption | omega))

/-- Normalize `BitVec`/boolean expressions with `symb_norm` and discharge by `omega` or `grind`. -/
macro "symb_bv_grind" : tactic =>
  `(tactic| ((try symb_norm) <;> first | rfl | omega | grind))

end AIRLean.Symb.ProofUtil
