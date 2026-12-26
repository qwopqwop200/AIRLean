import AIRLean.Symb.Formula
import AIRLean.Symb.SolveProofs

/-!
# Proved Pure-Lean SAT & Symbolic Solver Optimizations

Three proved solver optimizations ported cleanly into pure Lean 4 (zero `sorry`, zero `partial def`,
standard 3 axioms only):

1. **ESBMC BV-only extremum facts (`Prog.withExtremumFacts`)**:
   Detects pure bit-vector `min`/`max` `ite` nodes (`ite (ult/ule/slt/sle a b) b a` and
   `ite (ult/ule/slt/sle a b) a b`, strictly integer `BitVec` nodes) and appends proved valid
   extremum bound facts (`a ≤ max(a, b) ∧ b ≤ max(a, b)`, `min(a, b) ≤ a ∧ min(a, b) ≤ b`) to
   `Prog` before bit-blasting, with soundness theorem `Prog.holds_of_withExtremumFacts`.

2. **Alive2 `DisjointExpr::factor` common-factor extraction (`factorCommonConjuncts`)**:
   Extracts shared conjuncts `C` from `(C ∧ A) ∨ (C ∧ B)` into `C ∧ (A ∨ B)` (plus an n-ary
   generalization `factorCommonAll`), with exact equivalence theorems `factorCommonConjuncts_equiv`,
   `factorCommonConjuncts_disjoint`, and `factorCommonAll_equiv`.

3. **Verus `block_to_assert` linear-size continuation-label WP encoding (`MiniStmt`, `lowerLinear`)**:
   Lowers a structured control-flow IR (`assume`, `assert`, `seq`, `branch`) to a linear-size VC by
   introducing one fresh boolean continuation label per merge point instead of duplicating the
   postcondition `P`, with soundness (`lowerLinear_sound`), completeness (`lowerLinear_valid_iff`),
   and linear size bound (`lowerLinear_size_linear`).
-/

namespace AIRLean.Symb

/-! ## 1. ESBMC BV-only `withExtremumFacts` (`symex_symmetry.cpp`) -/

/-- The four pure bit-vector extremum forms recognized on `ite` over comparison nodes. -/
inductive ExtremumKind where
  | umax
  | umin
  | smax
  | smin
  deriving Repr, DecidableEq, Inhabited

/-- Comparison opcode encoding the impossible (violated-bound) direction for an extremum:
for `umax`/`umin` we use unsigned `<` (`ult`); for `smax`/`smin` we use signed `<` (`slt`). -/
def ExtremumKind.ltOp : ExtremumKind → Op
  | .umax | .umin => .ult
  | .smax | .smin => .slt

def ExtremumKind.isMax : ExtremumKind → Bool
  | .umax | .smax => true
  | .umin | .smin => false

/-- Classify `(cmpOp, iteA, iteB, cmpA, cmpB)` into an `ExtremumKind` if it is a pure BV
`min`/`max` `ite` pattern (`ult`/`ule`/`slt`/`sle`). -/
def classifyExtremum (cmpOp : Op) (iteA iteB cmpA cmpB : Arg) : Option ExtremumKind :=
  match cmpOp with
  | .ult | .ule =>
    if iteA == cmpB && iteB == cmpA then some .umax
    else if iteA == cmpA && iteB == cmpB then some .umin
    else none
  | .slt | .sle =>
    if iteA == cmpB && iteB == cmpA then some .smax
    else if iteA == cmpA && iteB == cmpB then some .smin
    else none
  | _ => none

/-- Detect whether node `k` of `p` is a pure BV `min`/`max` `ite` node:
`ite (cmp x y) y x` (max) or `ite (cmp x y) x y` (min) where `cmp ∈ {ult, ule, slt, sle}` has
operand width `cmp.aw == n.w` and result width `cmp.w == 1`. Strictly integer `BitVec` nodes. -/
def Prog.detectExtremum (p : Prog) (k : Nat) : Option (ExtremumKind × Arg × Arg) :=
  match p.nodes[k]? with
  | some n =>
    if n.op == .ite then
      match n.c with
      | .node ci =>
        match p.nodes[ci]? with
        | some cmp =>
          if cmp.w == 1 && cmp.aw == n.w then
            match classifyExtremum cmp.op n.a n.b cmp.a cmp.b with
            | some kind => some (kind, cmp.a, cmp.b)
            | none => none
          else none
        | none => none
      | .imm _ => none
    else none
  | none => none

/-- Semantic property of a detected extremum at node `k`:
* `umax`: `r <u x` is false and `r <u y` is false (i.e., `x ≤u r ∧ y ≤u r`)
* `umin`: `x <u r` is false and `y <u r` is false (i.e., `r ≤u x ∧ r ≤u y`)
* `smax`: `r <s x` is false and `r <s y` is false (i.e., `x ≤s r ∧ y ≤s r`)
* `smin`: `x <s r` is false and `y <s r` is false (i.e., `r ≤s x ∧ r ≤s y`) -/
def extremumHolds {w : Nat} (kind : ExtremumKind) (r x y : BitVec w) : Prop :=
  match kind with
  | .umax => r.ult x = false ∧ r.ult y = false
  | .umin => x.ult r = false ∧ y.ult r = false
  | .smax => r.slt x = false ∧ r.slt y = false
  | .smin => x.slt r = false ∧ y.slt r = false

private theorem bv_extremum_ult_max {w : Nat} (x y : BitVec w) :
    extremumHolds .umax (bif x.ult y then y else x) x y := by
  simp only [extremumHolds, BitVec.ult]
  by_cases h : x.toNat < y.toNat <;> simp [h] <;> omega

private theorem bv_extremum_ule_max {w : Nat} (x y : BitVec w) :
    extremumHolds .umax (bif x.ule y then y else x) x y := by
  simp only [extremumHolds, BitVec.ult, BitVec.ule]
  by_cases h : x.toNat ≤ y.toNat <;> simp [h] <;> omega

private theorem bv_extremum_ult_min {w : Nat} (x y : BitVec w) :
    extremumHolds .umin (bif x.ult y then x else y) x y := by
  simp only [extremumHolds, BitVec.ult]
  by_cases h : x.toNat < y.toNat <;> simp [h] <;> omega

private theorem bv_extremum_ule_min {w : Nat} (x y : BitVec w) :
    extremumHolds .umin (bif x.ule y then x else y) x y := by
  simp only [extremumHolds, BitVec.ult, BitVec.ule]
  by_cases h : x.toNat ≤ y.toNat <;> simp [h] <;> omega

private theorem bv_extremum_slt_max {w : Nat} (x y : BitVec w) :
    extremumHolds .smax (bif x.slt y then y else x) x y := by
  simp only [extremumHolds, BitVec.slt]
  by_cases h : x.toInt < y.toInt <;> simp [h] <;> omega

private theorem bv_extremum_sle_max {w : Nat} (x y : BitVec w) :
    extremumHolds .smax (bif x.sle y then y else x) x y := by
  simp only [extremumHolds, BitVec.slt, BitVec.sle]
  by_cases h : x.toInt ≤ y.toInt <;> simp [h] <;> omega

private theorem bv_extremum_slt_min {w : Nat} (x y : BitVec w) :
    extremumHolds .smin (bif x.slt y then x else y) x y := by
  simp only [extremumHolds, BitVec.slt]
  by_cases h : x.toInt < y.toInt <;> simp [h] <;> omega

private theorem bv_extremum_sle_min {w : Nat} (x y : BitVec w) :
    extremumHolds .smin (bif x.sle y then x else y) x y := by
  simp only [extremumHolds, BitVec.slt, BitVec.sle]
  by_cases h : x.toInt ≤ y.toInt <;> simp [h] <;> omega

private theorem classifyExtremum_ok {cmp : Node} {n : Node} {ci : Nat} {env : Nat → Nat}
    {get : Nat → PBV} {kind : ExtremumKind}
    (hcw : cmp.w = 1) (hcaw : cmp.aw = n.w)
    (hcls : classifyExtremum cmp.op n.a n.b cmp.a cmp.b = some kind) :
    extremumHolds kind
      (bif ((cmp.sem ci env get).setWidth 1).getLsbD 0 then n.a.val get n.w else n.b.val get n.w)
      (cmp.a.val get n.w) (cmp.b.val get n.w) := by
  rcases cmp with ⟨cop, cw, caw, ca, cb, cc⟩
  dsimp only at hcw hcaw hcls
  subst hcw; subst hcaw
  unfold classifyExtremum at hcls
  cases cop <;> simp only at hcls
  all_goals try cases hcls
  · -- ult
    split at hcls
    · rename_i hab; simp only [Bool.and_eq_true, beq_iff_eq] at hab; cases hcls
      simp only [Node.sem, hab.1, hab.2, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBool,
        Nat.zero_lt_one, decide_true, Bool.true_and]
      exact bv_extremum_ult_max _ _
    · split at hcls
      · rename_i hab; simp only [Bool.and_eq_true, beq_iff_eq] at hab; cases hcls
        simp only [Node.sem, hab.1, hab.2, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBool,
          Nat.zero_lt_one, decide_true, Bool.true_and]
        exact bv_extremum_ult_min _ _
      · cases hcls
  · -- ule
    split at hcls
    · rename_i hab; simp only [Bool.and_eq_true, beq_iff_eq] at hab; cases hcls
      simp only [Node.sem, hab.1, hab.2, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBool,
        Nat.zero_lt_one, decide_true, Bool.true_and]
      exact bv_extremum_ule_max _ _
    · split at hcls
      · rename_i hab; simp only [Bool.and_eq_true, beq_iff_eq] at hab; cases hcls
        simp only [Node.sem, hab.1, hab.2, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBool,
          Nat.zero_lt_one, decide_true, Bool.true_and]
        exact bv_extremum_ule_min _ _
      · cases hcls
  · -- slt
    split at hcls
    · rename_i hab; simp only [Bool.and_eq_true, beq_iff_eq] at hab; cases hcls
      simp only [Node.sem, hab.1, hab.2, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBool,
        Nat.zero_lt_one, decide_true, Bool.true_and]
      exact bv_extremum_slt_max _ _
    · split at hcls
      · rename_i hab; simp only [Bool.and_eq_true, beq_iff_eq] at hab; cases hcls
        simp only [Node.sem, hab.1, hab.2, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBool,
          Nat.zero_lt_one, decide_true, Bool.true_and]
        exact bv_extremum_slt_min _ _
      · cases hcls
  · -- sle
    split at hcls
    · rename_i hab; simp only [Bool.and_eq_true, beq_iff_eq] at hab; cases hcls
      simp only [Node.sem, hab.1, hab.2, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBool,
        Nat.zero_lt_one, decide_true, Bool.true_and]
      exact bv_extremum_sle_max _ _
    · split at hcls
      · rename_i hab; simp only [Bool.and_eq_true, beq_iff_eq] at hab; cases hcls
        simp only [Node.sem, hab.1, hab.2, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBool,
          Nat.zero_lt_one, decide_true, Bool.true_and]
        exact bv_extremum_sle_min _ _
      · cases hcls

/-- Soundness of `Prog.detectExtremum`: whenever node `k` is recognized as an extremum of `(x, y)`,
its evaluated `BitVec` satisfies `extremumHolds` for every environment `env`. -/
theorem Prog.detectExtremum_ok (p : Prog) (hwf : p.wf = true) (env : Nat → Nat) {k : Nat}
    {kind : ExtremumKind} {x y : Arg} (h : p.detectExtremum k = some (kind, x, y)) :
    ∃ hk : k < p.nodes.size,
      extremumHolds kind ((getA (p.vals env) k).bv.setWidth p.nodes[k].w)
        (x.val (getA (p.vals env)) p.nodes[k].w)
        (y.val (getA (p.vals env)) p.nodes[k].w) := by
  unfold Prog.detectExtremum at h
  cases hnk : p.nodes[k]? with
  | none => rw [hnk] at h; cases h
  | some n =>
    rw [hnk] at h
    have hk : k < p.nodes.size := by
      by_cases hk : k < p.nodes.size
      · exact hk
      · rw [Array.getElem?_eq_none (by omega)] at hnk; cases hnk
    rw [Array.getElem?_eq_getElem hk] at hnk
    cases hnk
    refine ⟨hk, ?_⟩
    dsimp only at h
    split at h
    · rename_i hite
      have hop : p.nodes[k].op = .ite := beq_iff_eq.mp hite
      cases hnc : p.nodes[k].c with
      | imm _ => rw [hnc] at h; cases h
      | node ci =>
        rw [hnc] at h; dsimp only at h
        cases hci : p.nodes[ci]? with
        | none => rw [hci] at h; cases h
        | some cmp =>
          rw [hci] at h
          have hciLt : ci < p.nodes.size := by
            by_cases hlt : ci < p.nodes.size
            · exact hlt
            · rw [Array.getElem?_eq_none (by omega)] at hci; cases hci
          rw [Array.getElem?_eq_getElem hciLt] at hci
          cases hci
          dsimp only at h
          split at h
          · rename_i hw
            simp only [Bool.and_eq_true, beq_iff_eq] at hw
            cases hcls : classifyExtremum p.nodes[ci].op p.nodes[k].a p.nodes[k].b
                p.nodes[ci].a p.nodes[ci].b with
            | none => rw [hcls] at h; cases h
            | some knd =>
              rw [hcls] at h; cases h
              rw [p.vals_eq hwf env k hk]
              simp only [Node.sem, hop, hnc, Arg.val_node, BitVec.setWidth_eq]
              rw [p.vals_eq hwf env ci hciLt]
              exact classifyExtremum_ok hw.1 hw.2 hcls
          · cases h
    · cases h

/-- The 4 appended nodes encoding `((r < x) ∨ (r < y)) ∨ g` (for max) or
`((x < r) ∨ (y < r)) ∨ g` (for min) at width `w`, where `r = .node k`.
Since the left disjunct is always `0` on every environment, the new goal holds iff `g` holds,
while the negated CNF gains `x ≤ r ∧ y ≤ r` (or `r ≤ x ∧ r ≤ y`) as unit assumptions. -/
def extremumFactNodes (N k w : Nat) (kind : ExtremumKind) (x y g : Arg) : Array Node :=
  let op := kind.ltOp
  let (a0, b0, a1, b1) :=
    if kind.isMax then (.node k, x, .node k, y)
    else (x, .node k, y, .node k)
  #[
    { op, w := 1, aw := w, a := a0, b := b0 },
    { op, w := 1, aw := w, a := a1, b := b1 },
    { op := .or, w := 1, a := .node N, b := .node (N + 1) },
    { op := .or, w := 1, a := .node (N + 2), b := g }
  ]

theorem extremumFactNodes_size (N k w : Nat) (kind : ExtremumKind) (x y g : Arg) :
    (extremumFactNodes N k w kind x y g).size = 4 := rfl

/-- `p` extended with the 4 extremum fact nodes for node `k`. -/
def Prog.extremumFactProg (p : Prog) (k : Nat) (hk : k < p.nodes.size)
    (kind : ExtremumKind) (x y : Arg) : Prog :=
  { nodes := p.nodes ++ extremumFactNodes p.nodes.size k p.nodes[k].w kind x y p.goal,
    goal := .node (p.nodes.size + 3) }

/-- Conditionally append the extremum fact for node `k` if all operand references and widths
are well-formed (matching the node's own width so `bv_decide` shares operand bits and
`checkProgFlavor` is preserved). -/
def Prog.addExtremumFact (p : Prog) (k : Nat) (kind : ExtremumKind) (x y : Arg) : Prog :=
  if h : k < p.nodes.size then
    if 0 < p.nodes[k].w &&
        x.before p.nodes.size && y.before p.nodes.size && p.goal.before p.nodes.size &&
        p.widthOf p.nodes[k].w x == p.nodes[k].w &&
        p.widthOf p.nodes[k].w y == p.nodes[k].w then
      p.extremumFactProg k h kind x y
    else p
  else p

/-- Detect and append extremum bound facts for node `k`, if it is a BV `min`/`max` `ite`. -/
def Prog.addExtremumFactFor (p : Prog) (k : Nat) : Prog :=
  match p.detectExtremum k with
  | some (kind, x, y) => p.addExtremumFact k kind x y
  | none => p

/-- ESBMC BV-only extremum fact augmentation (`symex_symmetry.cpp` pattern):
scans all original nodes `0 .. p.nodes.size - 1` for pure BV `min`/`max` `ite` nodes and
appends proved valid extremum bound facts (`a ≤ max(a,b) ∧ b ≤ max(a,b)`,
`min(a,b) ≤ a ∧ min(a,b) ≤ b`). -/
def Prog.withExtremumFacts (p : Prog) : Prog :=
  (List.range p.nodes.size).foldl (fun q k => q.addExtremumFactFor k) p

private theorem Prog.extremumFactProg_node (p : Prog) (k : Nat) (hk : k < p.nodes.size)
    (kind : ExtremumKind) (x y : Arg) (t : Nat)
    (h1 : p.nodes.size + t < (p.extremumFactProg k hk kind x y).nodes.size) (ht : t < 4) :
    (p.extremumFactProg k hk kind x y).nodes[p.nodes.size + t] =
      (extremumFactNodes p.nodes.size k p.nodes[k].w kind x y p.goal)[t]'(by
        rw [extremumFactNodes_size]; exact ht) :=
  getElem_append_add _ _ _ h1 _

private theorem extremumFactNodes_wf (N k w : Nat) (kind : ExtremumKind) (x y g : Arg)
    (hk : k < N) (hx : x.before N = true) (hy : y.before N = true) (hg : g.before N = true) :
    ∀ t (ht : t < (extremumFactNodes N k w kind x y g).size),
      (extremumFactNodes N k w kind x y g)[t].a.before (N + t) = true ∧
      (extremumFactNodes N k w kind x y g)[t].b.before (N + t) = true ∧
      (extremumFactNodes N k w kind x y g)[t].c.before (N + t) = true ∧
      (extremumFactNodes N k w kind x y g)[t].shapeOK = true := by
  intro t ht
  rw [extremumFactNodes_size] at ht
  match t, ht with
  | 0, _ =>
    cases kind <;> simp only [extremumFactNodes, ExtremumKind.isMax, ExtremumKind.ltOp,
      ↓reduceIte, Bool.false_eq_true, List.getElem_toArray, List.getElem_cons_zero]
    · exact ⟨by simp [Arg.before_node]; omega, Arg.before_mono hx (by omega), rfl, rfl⟩
    · exact ⟨Arg.before_mono hx (by omega), by simp [Arg.before_node]; omega, rfl, rfl⟩
    · exact ⟨by simp [Arg.before_node]; omega, Arg.before_mono hx (by omega), rfl, rfl⟩
    · exact ⟨Arg.before_mono hx (by omega), by simp [Arg.before_node]; omega, rfl, rfl⟩
  | 1, _ =>
    cases kind <;> simp only [extremumFactNodes, ExtremumKind.isMax, ExtremumKind.ltOp,
      ↓reduceIte, Bool.false_eq_true, List.getElem_toArray, List.getElem_cons_succ,
      List.getElem_cons_zero]
    · exact ⟨by simp [Arg.before_node]; omega, Arg.before_mono hy (by omega), rfl, rfl⟩
    · exact ⟨Arg.before_mono hy (by omega), by simp [Arg.before_node]; omega, rfl, rfl⟩
    · exact ⟨by simp [Arg.before_node]; omega, Arg.before_mono hy (by omega), rfl, rfl⟩
    · exact ⟨Arg.before_mono hy (by omega), by simp [Arg.before_node]; omega, rfl, rfl⟩
  | 2, _ =>
    simp only [extremumFactNodes, List.getElem_toArray, List.getElem_cons_succ,
      List.getElem_cons_zero]
    exact ⟨by simp [Arg.before_node], by simp [Arg.before_node], rfl, rfl⟩
  | 3, _ =>
    simp only [extremumFactNodes, List.getElem_toArray, List.getElem_cons_succ,
      List.getElem_cons_zero]
    exact ⟨by simp [Arg.before_node], Arg.before_mono hg (by omega), rfl, rfl⟩

private theorem extremumFact_pair_false (N k w : Nat) (kind : ExtremumKind) (x y g : Arg)
    (env : Nat → Nat) (get : Nat → PBV)
    (he : extremumHolds kind ((get k).bv.setWidth w) (x.val get w) (y.val get w)) :
    let ns := extremumFactNodes N k w kind x y g
    (((ns[0]'(by rw [extremumFactNodes_size]; omega)).sem N env get).setWidth 1).getLsbD 0 = false ∧
    (((ns[1]'(by rw [extremumFactNodes_size]; omega)).sem (N + 1) env get).setWidth 1).getLsbD 0 = false := by
  cases kind <;>
    simp only [extremumFactNodes, ExtremumKind.isMax, ExtremumKind.ltOp, extremumHolds,
      ↓reduceIte, Bool.false_eq_true, List.getElem_toArray, List.getElem_cons_zero,
      List.getElem_cons_succ, Node.sem, Arg.val_node, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ofBool, Nat.zero_lt_one, decide_true, Bool.true_and] at he ⊢ <;>
    exact he

theorem Prog.addExtremumFact_sound (p : Prog) (k : Nat) (kind : ExtremumKind) (x y : Arg)
    (hwf : p.wf = true)
    (hext : ∀ env, ∃ hk : k < p.nodes.size,
      extremumHolds kind ((getA (p.vals env) k).bv.setWidth p.nodes[k].w)
        (x.val (getA (p.vals env)) p.nodes[k].w)
        (y.val (getA (p.vals env)) p.nodes[k].w)) :
    (p.addExtremumFact k kind x y).wf = true ∧
      ∀ env, (p.addExtremumFact k kind x y).holds env → p.holds env := by
  unfold Prog.addExtremumFact
  split
  · rename_i hk
    split
    · rename_i hb
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
      obtain ⟨⟨⟨⟨⟨_hwpos, hx⟩, hy⟩, hg⟩, _hwx⟩, _hwy⟩ := hb
      have hqwf : (p.extremumFactProg k hk kind x y).wf = true := by
        apply Prog.wf_append p _ _ hwf
        · exact extremumFactNodes_wf p.nodes.size k p.nodes[k].w kind x y p.goal hk hx hy hg
        · simp [extremumFactNodes, Arg.before_node]
      refine ⟨hqwf, fun env hq => ?_⟩
      obtain ⟨_, he⟩ := hext env
      let q := p.extremumFactProg k hk kind x y
      let getQ := getA (q.vals env)
      have hold : ∀ (z : Arg), z.before p.nodes.size = true → ∀ w,
          z.val getQ w = z.val (getA (p.vals env)) w := by
        intro z hz w
        apply Arg.val_congr
        intro r hr
        subst hr
        simp only [Arg.before, decide_eq_true_eq] at hz
        exact p.vals_append _ _ env r hz
      have hk' : getQ k = getA (p.vals env) k := p.vals_append _ _ env k hk
      have heQ : extremumHolds kind ((getQ k).bv.setWidth p.nodes[k].w)
          (x.val getQ p.nodes[k].w) (y.val getQ p.nodes[k].w) := by
        rw [hk', hold x hx, hold y hy]; exact he
      have hpair := extremumFact_pair_false p.nodes.size k p.nodes[k].w kind x y p.goal env getQ heQ
      have hsz : q.nodes.size = p.nodes.size + 4 := by
        simp only [q, Prog.extremumFactProg, Array.size_append, extremumFactNodes_size]
      have hval : ∀ t (ht : t < 4) (n : Node),
          (extremumFactNodes p.nodes.size k p.nodes[k].w kind x y p.goal)[t]'(by
            rw [extremumFactNodes_size]; exact ht) = n →
          getQ (p.nodes.size + t) = ⟨n.sem (p.nodes.size + t) env getQ⟩ := by
        intro t ht n hn
        change getA (q.vals env) (p.nodes.size + t) = _
        rw [q.vals_eq hqwf env (p.nodes.size + t) (by omega),
          Prog.extremumFactProg_node p k hk kind x y t (by
            simp only [Prog.extremumFactProg, Array.size_append, extremumFactNodes_size]; omega) ht, hn]
      have b0 : ((getQ p.nodes.size).bv.setWidth 1).getLsbD 0 = false := by
        have hv0 := hval 0 (by omega) _ rfl
        rw [Nat.add_zero] at hv0
        rw [hv0]
        exact hpair.1
      have b1 : ((getQ (p.nodes.size + 1)).bv.setWidth 1).getLsbD 0 = false := by
        rw [hval 1 (by omega) _ rfl]
        exact hpair.2
      have b2 : ((getQ (p.nodes.size + 2)).bv.setWidth 1).getLsbD 0 = false := by
        rw [hval 2 (by omega) { op := .or, w := 1, a := .node p.nodes.size, b := .node (p.nodes.size + 1) } rfl]
        simp only [Node.sem, Arg.val_node, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
          Nat.zero_lt_one, decide_true, Bool.true_and]
        simp only [BitVec.getLsbD_setWidth, Nat.zero_lt_one, decide_true, Bool.true_and] at b0 b1
        rw [b0, b1]; rfl
      have hq' : ((getQ (p.nodes.size + 3)).bv.setWidth 1).getLsbD 0 = true := hq
      rw [hval 3 (by omega) { op := .or, w := 1, a := .node (p.nodes.size + 2), b := p.goal } rfl] at hq'
      simp only [Node.sem, Arg.val_node, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
        Nat.zero_lt_one, decide_true, Bool.true_and] at hq'
      simp only [BitVec.getLsbD_setWidth, Nat.zero_lt_one, decide_true, Bool.true_and] at b2
      rw [b2, Bool.false_or, hold p.goal hg] at hq'
      exact hq'
    · exact ⟨hwf, fun _ h => h⟩
  · exact ⟨hwf, fun _ h => h⟩

theorem Prog.addExtremumFactFor_sound (p : Prog) (k : Nat) (hwf : p.wf = true) :
    (p.addExtremumFactFor k).wf = true ∧
      ∀ env, (p.addExtremumFactFor k).holds env → p.holds env := by
  unfold Prog.addExtremumFactFor
  cases hd : p.detectExtremum k with
  | none => exact ⟨hwf, fun _ h => h⟩
  | some r =>
    rcases r with ⟨kind, x, y⟩
    exact p.addExtremumFact_sound k kind x y hwf (fun env => p.detectExtremum_ok hwf env hd)

private theorem Prog.foldl_extremumFacts_sound (l : List Nat) (p : Prog) (hwf : p.wf = true) :
    (l.foldl (fun q k => q.addExtremumFactFor k) p).wf = true ∧
      ∀ env, (l.foldl (fun q k => q.addExtremumFactFor k) p).holds env → p.holds env := by
  induction l generalizing p with
  | nil => exact ⟨hwf, fun _ h => h⟩
  | cons k l ih =>
    obtain ⟨w1, h1⟩ := p.addExtremumFactFor_sound k hwf
    obtain ⟨w2, h2⟩ := ih _ w1
    exact ⟨w2, fun env h => h1 env (h2 env h)⟩

/-- **Headline soundness theorem for ESBMC BV-only extremum facts**:
`p.withExtremumFacts` preserves well-formedness, and its goal holding under `env` implies
`p.holds env` (`p.withExtremumFacts.holds env → p.holds env`). -/
theorem Prog.holds_of_withExtremumFacts (p : Prog) (hwf : p.wf = true) :
    p.withExtremumFacts.wf = true ∧ ∀ env, p.withExtremumFacts.holds env → p.holds env :=
  Prog.foldl_extremumFacts_sound _ p hwf

/-- End-to-end LRAT soundness when bit-blasting `p.withExtremumFacts`. -/
theorem Prog.holds_of_check_extremumFacts (p : Prog) (hwf : p.wf = true)
    (proof : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (h : Std.Tactic.BVDecide.LRAT.check proof p.withExtremumFacts.cnfS = true) :
    ∀ env, p.holds env := by
  obtain ⟨hw, hh⟩ := p.holds_of_withExtremumFacts hwf
  exact fun env => hh env (holds_of_check_simp _ hw proof h env)

/-! ## 2. Alive2 `DisjointExpr::factor` Common-Factor Extraction -/

/-- Order-preserving deduplication of a list of conjunct IDs. -/
def dedupNat (xs : List Nat) : List Nat :=
  xs.foldr (fun x acc => if acc.contains x then acc else x :: acc) []

theorem mem_dedupNat {xs : List Nat} : ∀ {x : Nat}, x ∈ dedupNat xs ↔ x ∈ xs := by
  induction xs with
  | nil => intro x; simp [dedupNat]
  | cons y ys ih =>
    intro x
    simp only [dedupNat, List.foldr_cons]
    split
    · rename_i hc
      have hy : y ∈ ys := ih.mp (List.contains_iff_mem.mp hc)
      constructor
      · intro hx; exact List.mem_cons_of_mem y (ih.mp hx)
      · intro hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact ih.mpr hy
        · exact ih.mpr hmem
    · constructor
      · intro hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact List.mem_cons.mpr (.inl rfl)
        · exact List.mem_cons_of_mem y (ih.mp hmem)
      · intro hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact List.mem_cons.mpr (.inl rfl)
        · exact List.mem_cons_of_mem y (ih.mpr hmem)

private theorem not_contains_iff_not_mem {x : Nat} {xs : List Nat} :
    (!xs.contains x) = true ↔ x ∉ xs := by
  cases hc : xs.contains x with
  | true =>
    have hm : x ∈ xs := List.contains_iff_mem.mp hc
    simp [hm]
  | false =>
    have hnm : x ∉ xs := fun hm => by
      have := List.contains_iff_mem.mpr hm
      rw [hc] at this; cases this
    simp [hnm]

/-- Boolean conjunction evaluation of a list of conjunct IDs under `eval`. -/
def evalConj (eval : Nat → Bool) (xs : List Nat) : Bool :=
  xs.all eval

/-- Alive2 `DisjointExpr::factor`: extract shared conjuncts `C` from `(C ∧ A) ∨ (C ∧ B)` into
`(C, A, B)` representing `C ∧ (A ∨ B)`. -/
def factorCommonConjuncts (a b : List Nat) : List Nat × List Nat × List Nat :=
  let common := dedupNat (a.filter (fun x => b.contains x))
  let remA := a.filter (fun x => !b.contains x)
  let remB := b.filter (fun x => !a.contains x)
  (common, remA, remB)

/-- Disjointness of factored parts: no element of `common` appears in `remA` or `remB`,
and `remA` and `remB` share no elements. -/
theorem factorCommonConjuncts_disjoint (a b : List Nat) :
    let (common, remA, remB) := factorCommonConjuncts a b
    (∀ x ∈ common, x ∉ remA ∧ x ∉ remB) ∧ (∀ x ∈ remA, x ∉ remB) := by
  simp only [factorCommonConjuncts, mem_dedupNat, List.mem_filter, List.contains_iff_mem,
    not_contains_iff_not_mem]
  refine ⟨?_, ?_⟩
  · intro x ⟨hxa, hxb⟩
    exact ⟨fun ⟨_, hnb⟩ => hnb hxb, fun ⟨_, hna⟩ => hna hxa⟩
  · intro x ⟨hxa, _hnb⟩ ⟨_, hna⟩
    exact hna hxa

private theorem evalConj_split_left (eval : Nat → Bool) (a b : List Nat) :
    evalConj eval a =
      (evalConj eval (dedupNat (a.filter (fun x => b.contains x))) &&
        evalConj eval (a.filter (fun x => !b.contains x))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [evalConj, Bool.and_eq_true, List.all_eq_true, mem_dedupNat, List.mem_filter,
    List.contains_iff_mem, not_contains_iff_not_mem]
  constructor
  · intro ha
    exact ⟨fun x ⟨hxa, _⟩ => ha x hxa, fun x ⟨hxa, _⟩ => ha x hxa⟩
  · intro ⟨hc, hr⟩ x hxa
    by_cases hxb : x ∈ b
    · exact hc x ⟨hxa, hxb⟩
    · exact hr x ⟨hxa, hxb⟩

private theorem evalConj_split_right (eval : Nat → Bool) (a b : List Nat) :
    evalConj eval b =
      (evalConj eval (dedupNat (a.filter (fun x => b.contains x))) &&
        evalConj eval (b.filter (fun x => !a.contains x))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [evalConj, Bool.and_eq_true, List.all_eq_true, mem_dedupNat, List.mem_filter,
    List.contains_iff_mem, not_contains_iff_not_mem]
  constructor
  · intro hb
    exact ⟨fun x ⟨_, hxb⟩ => hb x hxb, fun x ⟨hxb, _⟩ => hb x hxb⟩
  · intro ⟨hc, hr⟩ x hxb
    by_cases hxa : x ∈ a
    · exact hc x ⟨hxa, hxb⟩
    · exact hr x ⟨hxb, hxa⟩

/-- **Equivalence theorem for Alive2 `DisjointExpr::factor`**:
`(A_full ∨ B_full) ↔ C ∧ (A_rem ∨ B_rem)` for every Boolean interpretation `eval`. -/
theorem factorCommonConjuncts_equiv (eval : Nat → Bool) (a b : List Nat) :
    let (common, remA, remB) := factorCommonConjuncts a b
    (evalConj eval a || evalConj eval b) =
      (evalConj eval common && (evalConj eval remA || evalConj eval remB)) := by
  simp only [factorCommonConjuncts]
  rw [evalConj_split_left eval a b, evalConj_split_right eval a b]
  cases evalConj eval (dedupNat (a.filter (fun x => b.contains x))) <;>
    cases evalConj eval (a.filter (fun x => !b.contains x)) <;>
    cases evalConj eval (b.filter (fun x => !a.contains x)) <;> rfl

/-- N-ary generalization of `factorCommonConjuncts` over a list of disjuncts `⋁_i (⋀ ds[i])`. -/
def factorCommonAll : List (List Nat) → List Nat × List (List Nat)
  | [] => ([], [])
  | d :: ds =>
    let common := dedupNat (d.filter (fun x => ds.all (fun other => other.contains x)))
    let rems := (d :: ds).map (fun branch => branch.filter (fun x => !common.contains x))
    (common, rems)

/-- Equivalence theorem for n-ary common-factor extraction `factorCommonAll`. -/
theorem factorCommonAll_equiv (eval : Nat → Bool) (ds : List (List Nat)) :
    let (common, rems) := factorCommonAll ds
    (ds.any (evalConj eval)) = (evalConj eval common && rems.any (evalConj eval)) := by
  cases ds with
  | nil => simp [factorCommonAll, evalConj]
  | cons d rest =>
    simp only [factorCommonAll]
    let common := dedupNat (d.filter (fun x => rest.all (fun other => other.contains x)))
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, Bool.and_eq_true, evalConj, List.all_eq_true, List.mem_map]
    constructor
    · intro ⟨br, hbr, hbrTrue⟩
      refine ⟨?_, br.filter (fun x => !common.contains x), ⟨br, hbr, rfl⟩, ?_⟩
      · intro x hx
        have hx' : x ∈ d ∧ ∀ o ∈ rest, x ∈ o := by
          have := mem_dedupNat.mp hx
          simp only [List.mem_filter, List.all_eq_true, List.contains_iff_mem] at this
          exact this
        rcases List.mem_cons.mp hbr with rfl | hmem
        · exact hbrTrue x hx'.1
        · exact hbrTrue x (hx'.2 br hmem)
      · intro x hx
        exact hbrTrue x (List.mem_filter.mp hx).1
    · intro ⟨hcommon, _, ⟨br, hbr, rfl⟩, hrem⟩
      refine ⟨br, hbr, fun x hx => ?_⟩
      by_cases hxc : x ∈ common
      · exact hcommon x hxc
      · exact hrem x (List.mem_filter.mpr ⟨hx, not_contains_iff_not_mem.mpr hxc⟩)

/-! ## 3. Verus `block_to_assert` Linear-Size Continuation-Label WP Encoding -/

/-- Pure Boolean / predicate formula language with program atoms (`atom`) and fresh continuation
labels (`label`). -/
inductive BoolExpr where
  | tt
  | ff
  | atom (id : Nat)
  | label (k : Nat)
  | not (e : BoolExpr)
  | and (a b : BoolExpr)
  | or (a b : BoolExpr)
  | imp (a b : BoolExpr)
  deriving Repr, DecidableEq, Inhabited

/-- AST node count of a `BoolExpr`. -/
def BoolExpr.size : BoolExpr → Nat
  | .tt | .ff | .atom _ | .label _ => 1
  | .not e => 1 + e.size
  | .and a b | .or a b | .imp a b => 1 + a.size + b.size

/-- Evaluate `BoolExpr` under program predicate valuation `st` and continuation label valuation `lbl`. -/
def BoolExpr.eval (st : Nat → Bool) (lbl : Nat → Bool) : BoolExpr → Bool
  | .tt => true
  | .ff => false
  | .atom id => st id
  | .label k => lbl k
  | .not e => !e.eval st lbl
  | .and a b => a.eval st lbl && b.eval st lbl
  | .or a b => a.eval st lbl || b.eval st lbl
  | .imp a b => !a.eval st lbl || b.eval st lbl

/-- All continuation labels appearing in `e` are strictly below `bound`. -/
def BoolExpr.labelsLt (bound : Nat) : BoolExpr → Bool
  | .tt | .ff | .atom _ => true
  | .label k => decide (k < bound)
  | .not e => e.labelsLt bound
  | .and a b | .or a b | .imp a b => a.labelsLt bound && b.labelsLt bound

/-- A formula is label-free iff all its labels are `< 0` (i.e., it contains no `.label` nodes). -/
def BoolExpr.labelFree (e : BoolExpr) : Bool := e.labelsLt 0

theorem BoolExpr.labelsLt_mono {e : BoolExpr} {m n : Nat} (h : e.labelsLt m = true) (hle : m ≤ n) :
    e.labelsLt n = true := by
  induction e with
  | tt | ff | atom _ => rfl
  | label k =>
    simp only [labelsLt, decide_eq_true_eq] at h ⊢
    omega
  | not e ih => exact ih h
  | and a b iha ihb | or a b iha ihb | imp a b iha ihb =>
    simp only [labelsLt, Bool.and_eq_true] at h ⊢
    exact ⟨iha h.1, ihb h.2⟩

theorem BoolExpr.eval_congr_lbl {e : BoolExpr} {bound : Nat} (st lbl1 lbl2 : Nat → Bool)
    (hlt : e.labelsLt bound = true) (hagree : ∀ k < bound, lbl1 k = lbl2 k) :
    e.eval st lbl1 = e.eval st lbl2 := by
  induction e with
  | tt | ff | atom _ => rfl
  | label k =>
    simp only [labelsLt, decide_eq_true_eq] at hlt
    exact hagree k hlt
  | not e ih =>
    simp only [eval]
    rw [ih hlt]
  | and a b iha ihb | or a b iha ihb | imp a b iha ihb =>
    simp only [labelsLt, Bool.and_eq_true] at hlt
    simp only [eval, iha hlt.1, ihb hlt.2]

/-- Structured control-flow IR (`MiniStmt`) for Verus `block_to_assert` WP encoding. -/
inductive MiniStmt where
  | assume (cond : BoolExpr)
  | assert (cond : BoolExpr)
  | seq (s1 s2 : MiniStmt)
  | branch (cond : BoolExpr) (tBranch eBranch : MiniStmt)
  deriving Repr, DecidableEq, Inhabited

/-- AST size of a `MiniStmt`. -/
def MiniStmt.size : MiniStmt → Nat
  | .assume c => c.size + 1
  | .assert c => c.size + 1
  | .seq s1 s2 => s1.size + s2.size + 1
  | .branch c t e => c.size + t.size + e.size + 1

/-- Whether all expressions embedded in `s` have labels `< bound`. -/
def MiniStmt.labelsLt (bound : Nat) : MiniStmt → Bool
  | .assume c | .assert c => c.labelsLt bound
  | .seq s1 s2 => s1.labelsLt bound && s2.labelsLt bound
  | .branch c t e => c.labelsLt bound && t.labelsLt bound && e.labelsLt bound

/-- Whether `s` contains no continuation labels. -/
def MiniStmt.labelFree (s : MiniStmt) : Bool := s.labelsLt 0

theorem MiniStmt.labelsLt_mono {s : MiniStmt} {m n : Nat} (h : s.labelsLt m = true) (hle : m ≤ n) :
    s.labelsLt n = true := by
  induction s with
  | assume c | assert c => exact BoolExpr.labelsLt_mono h hle
  | seq s1 s2 ih1 ih2 =>
    simp only [labelsLt, Bool.and_eq_true] at h ⊢
    exact ⟨ih1 h.1, ih2 h.2⟩
  | branch c t e iht ihe =>
    simp only [labelsLt, Bool.and_eq_true] at h ⊢
    exact ⟨⟨BoolExpr.labelsLt_mono h.1.1 hle, iht h.1.2⟩, ihe h.2⟩

/-- Standard (potentially exponential-size) weakest-precondition semantics of `MiniStmt`:
`branch` duplicates `post` across both arms. -/
def MiniStmt.wp : MiniStmt → BoolExpr → BoolExpr
  | .assume c, post => .imp c post
  | .assert c, post => .and c post
  | .seq s1 s2, post => s1.wp (s2.wp post)
  | .branch c t e, post => .and (.imp c (t.wp post)) (.imp (.not c) (e.wp post))

theorem MiniStmt.wp_labelsLt {s : MiniStmt} {post : BoolExpr} {bound : Nat}
    (hs : s.labelsLt bound = true) (hp : post.labelsLt bound = true) :
    (s.wp post).labelsLt bound = true := by
  induction s generalizing post with
  | assume c | assert c =>
    simp only [MiniStmt.labelsLt] at hs
    simp [MiniStmt.wp, BoolExpr.labelsLt, hs, hp]
  | seq s1 s2 ih1 ih2 =>
    simp only [MiniStmt.labelsLt, Bool.and_eq_true] at hs
    exact ih1 hs.1 (ih2 hs.2 hp)
  | branch c t e iht ihe =>
    simp only [MiniStmt.labelsLt, Bool.and_eq_true] at hs
    simp [MiniStmt.wp, BoolExpr.labelsLt, hs.1.1, iht hs.1.2 hp, ihe hs.2 hp]

/-- Output of linear-size continuation-label WP lowering:
* `vc`: the top-level verification condition referencing continuation labels;
* `defs`: topological list of `(k, body)` definitions (`label k ↔ body`), each referencing only
  labels strictly `< k`;
* `nextLabel`: next unused continuation label ID. -/
structure LinearVC where
  vc : BoolExpr
  defs : List (Nat × BoolExpr)
  nextLabel : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Sum of AST sizes of all continuation-label bodies. -/
def defsSize : List (Nat × BoolExpr) → Nat
  | [] => 0
  | (_, b) :: ds => b.size + defsSize ds

private theorem defsSize_append (d1 d2 : List (Nat × BoolExpr)) :
    defsSize (d1 ++ d2) = defsSize d1 + defsSize d2 := by
  induction d1 with
  | nil => simp [defsSize]
  | cons p ps ih =>
    rcases p with ⟨k, b⟩
    simp [defsSize, ih, Nat.add_assoc]

/-- Total expression size of a `LinearVC` (the VC plus all continuation-label bodies). -/
def LinearVC.totalSize (r : LinearVC) : Nat :=
  r.vc.size + defsSize r.defs

/-- Linear-size continuation-label WP lowering (Verus `block_to_assert` pattern):
at every `branch` merge point, allocates ONE fresh continuation label `k` bound to `post` and
passes `.label k` (size 1) into both arms instead of duplicating `post`. -/
def lowerLinearAux : MiniStmt → BoolExpr → Nat → LinearVC
  | .assume c, post, next =>
    { vc := .imp c post, defs := [], nextLabel := next }
  | .assert c, post, next =>
    { vc := .and c post, defs := [], nextLabel := next }
  | .seq s1 s2, post, next =>
    let r2 := lowerLinearAux s2 post next
    let r1 := lowerLinearAux s1 r2.vc r2.nextLabel
    { vc := r1.vc, defs := r2.defs ++ r1.defs, nextLabel := r1.nextLabel }
  | .branch c t e, post, next =>
    let k := next
    let rT := lowerLinearAux t (.label k) (k + 1)
    let rE := lowerLinearAux e (.label k) rT.nextLabel
    { vc := .and (.imp c rT.vc) (.imp (.not c) rE.vc),
      defs := (k, post) :: (rT.defs ++ rE.defs),
      nextLabel := rE.nextLabel }

/-- Entrypoint: lower `s` with postcondition `post` starting fresh labels from 0. -/
def lowerLinear (s : MiniStmt) (post : BoolExpr) : LinearVC :=
  lowerLinearAux s post 0

/-- Combine `defs` and `vc` into a single closed `BoolExpr`:
`(⋀ (k, body) ∈ defs, label k ↔ body) → vc`. -/
def LinearVC.toFormula (r : LinearVC) : BoolExpr :=
  r.defs.foldr (fun (k, body) acc =>
    .imp (.and (.imp (.label k) body) (.imp body (.label k))) acc) r.vc

/-- Whether `lbl` satisfies every `(k, body)` definition in `defs` under state `st`. -/
def defsSatisfied (st lbl : Nat → Bool) : List (Nat × BoolExpr) → Prop
  | [] => True
  | (k, body) :: ds => lbl k = body.eval st lbl ∧ defsSatisfied st lbl ds

private theorem defsSatisfied_append {st lbl : Nat → Bool} {d1 d2 : List (Nat × BoolExpr)} :
    defsSatisfied st lbl (d1 ++ d2) ↔ defsSatisfied st lbl d1 ∧ defsSatisfied st lbl d2 := by
  induction d1 with
  | nil => simp [defsSatisfied]
  | cons p ps ih =>
    rcases p with ⟨k, body⟩
    simp only [List.cons_append, defsSatisfied, ih, and_assoc]

/-- Canonical label environment constructed by evaluating `defs` in topological order. -/
def buildLblEnv (st : Nat → Bool) : List (Nat × BoolExpr) → (Nat → Bool) → (Nat → Bool)
  | [], lbl => lbl
  | (k, body) :: ds, lbl =>
    let v := body.eval st lbl
    let lbl' := fun j => if j == k then v else lbl j
    buildLblEnv st ds lbl'

/-- Structural invariant on `defs`: every `(k, body)` has `lo ≤ k < hi`, `body.labelsLt k`,
and the list is strictly increasing in `k`. -/
def defsWf (lo hi : Nat) : List (Nat × BoolExpr) → Prop
  | [] => lo ≤ hi
  | (k, body) :: ds => lo ≤ k ∧ k < hi ∧ body.labelsLt k = true ∧ defsWf (k + 1) hi ds

private theorem defsWf_le {lo hi : Nat} {ds : List (Nat × BoolExpr)} (h : defsWf lo hi ds) :
    lo ≤ hi := by
  induction ds generalizing lo with
  | nil => exact h
  | cons p ps ih =>
    rcases p with ⟨k, body⟩
    rcases h with ⟨hlo, hhi, _, hrest⟩
    have := ih hrest
    omega

private theorem defsWf_append {lo mid hi : Nat} {d1 d2 : List (Nat × BoolExpr)}
    (h1 : defsWf lo mid d1) (h2 : defsWf mid hi d2) : defsWf lo hi (d1 ++ d2) := by
  induction d1 generalizing lo with
  | nil =>
    cases d2 with
    | nil => exact Nat.le_trans h1 h2
    | cons p ps =>
      rcases p with ⟨k, body⟩
      rcases h2 with ⟨hlo, hhi, hlt, hrest⟩
      exact ⟨Nat.le_trans h1 hlo, hhi, hlt, hrest⟩
  | cons p ps ih =>
    rcases p with ⟨k, body⟩
    rcases h1 with ⟨hlo, hhi, hlt, hrest⟩
    have hmid : mid ≤ hi := defsWf_le h2
    exact ⟨hlo, Nat.lt_of_lt_of_le hhi hmid, hlt, ih hrest⟩

private theorem buildLblEnv_lt {st : Nat → Bool} {lo hi : Nat} {ds : List (Nat × BoolExpr)}
    (hwf : defsWf lo hi ds) (lbl : Nat → Bool) {j : Nat} (hj : j < lo) :
    buildLblEnv st ds lbl j = lbl j := by
  induction ds generalizing lo lbl with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨k, body⟩
    rcases hwf with ⟨hlo, _hhi, _hlt, hrest⟩
    have hjk : (j == k) = false := beq_false_of_ne (by omega)
    simp only [buildLblEnv]
    rw [ih hrest _ (by omega)]
    simp [hjk]

private theorem buildLblEnv_satisfies {st : Nat → Bool} {lo hi : Nat} {ds : List (Nat × BoolExpr)}
    (hwf : defsWf lo hi ds) (lbl : Nat → Bool) :
    defsSatisfied st (buildLblEnv st ds lbl) ds := by
  induction ds generalizing lo lbl with
  | nil => trivial
  | cons p ps ih =>
    rcases p with ⟨k, body⟩
    rcases hwf with ⟨hlo, _hhi, hlt, hrest⟩
    simp only [buildLblEnv, defsSatisfied]
    let v := body.eval st lbl
    let lbl' := fun j => if j == k then v else lbl j
    have hrestSat := ih hrest lbl'
    refine ⟨?_, hrestSat⟩
    have hkl : buildLblEnv st ps lbl' k = lbl' k := buildLblEnv_lt hrest lbl' (by omega)
    have hbody : body.eval st (buildLblEnv st ps lbl') = body.eval st lbl := by
      apply BoolExpr.eval_congr_lbl st (buildLblEnv st ps lbl') lbl hlt
      intro j hj
      rw [buildLblEnv_lt hrest lbl' (by omega)]
      simp [lbl', show j ≠ k by omega]
    rw [hkl, hbody]
    simp [lbl', v]

private theorem toFormula_eval_of_defsSatisfied (r : LinearVC) (st lbl : Nat → Bool)
    (hsat : defsSatisfied st lbl r.defs) :
    r.toFormula.eval st lbl = r.vc.eval st lbl := by
  unfold LinearVC.toFormula
  rcases r with ⟨vc, defs, nextLabel⟩
  dsimp only at hsat ⊢
  induction defs with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨k, body⟩
    simp only [defsSatisfied] at hsat
    simp only [List.foldr_cons, BoolExpr.eval, hsat.1]
    have hiff : ((!body.eval st lbl || body.eval st lbl) && (!body.eval st lbl || body.eval st lbl)) = true := by
      cases body.eval st lbl <;> rfl
    rw [hiff]
    exact ih hsat.2

private theorem toFormula_eval_true_of_not_defsSatisfied (r : LinearVC) (st lbl : Nat → Bool)
    (himp : defsSatisfied st lbl r.defs → r.vc.eval st lbl = true) :
    r.toFormula.eval st lbl = true := by
  unfold LinearVC.toFormula
  rcases r with ⟨vc, defs, nextLabel⟩
  dsimp only at himp ⊢
  induction defs with
  | nil => exact himp trivial
  | cons p ps ih =>
    rcases p with ⟨k, body⟩
    simp only [List.foldr_cons, BoolExpr.eval]
    by_cases heq : lbl k = body.eval st lbl
    · have hiff : ((!lbl k || body.eval st lbl) && (!body.eval st lbl || lbl k)) = true := by
        rw [heq]; cases body.eval st lbl <;> rfl
      rw [hiff]
      exact ih (fun hs => himp ⟨heq, hs⟩)
    · have hiff : ((!lbl k || body.eval st lbl) && (!body.eval st lbl || lbl k)) = false := by
        cases h1 : lbl k <;> cases h2 : body.eval st lbl <;> simp_all
      rw [hiff]
      rfl

private theorem wp_congr_post (s : MiniStmt) (st lbl : Nat → Bool) (p1 p2 : BoolExpr)
    (h : p1.eval st lbl = p2.eval st lbl) :
    (s.wp p1).eval st lbl = (s.wp p2).eval st lbl := by
  induction s generalizing p1 p2 with
  | assume c => simp [MiniStmt.wp, BoolExpr.eval, h]
  | assert c => simp [MiniStmt.wp, BoolExpr.eval, h]
  | seq a b iha ihb => exact iha _ _ (ihb _ _ h)
  | branch c t e iht ihe =>
    simp [MiniStmt.wp, BoolExpr.eval, iht _ _ h, ihe _ _ h]

/-- Main inductive invariant of `lowerLinearAux`:
1. `next ≤ r.nextLabel`;
2. `r.defs` is strictly topologically well-formed in `[next, r.nextLabel)`;
3. `r.vc.labelsLt r.nextLabel = true`;
4. Under ANY `lbl` satisfying `r.defs`, `r.vc.eval st lbl = (s.wp post).eval st lbl`. -/
theorem lowerLinearAux_inv (s : MiniStmt) (post : BoolExpr) (next : Nat)
    (hs : s.labelsLt next = true) (hp : post.labelsLt next = true) :
    let r := lowerLinearAux s post next
    next ≤ r.nextLabel ∧
    defsWf next r.nextLabel r.defs ∧
    r.vc.labelsLt r.nextLabel = true ∧
    ∀ st lbl, defsSatisfied st lbl r.defs → r.vc.eval st lbl = (s.wp post).eval st lbl := by
  induction s generalizing post next with
  | assume c =>
    simp only [lowerLinearAux, MiniStmt.wp, defsWf, BoolExpr.labelsLt, Bool.and_eq_true]
    exact ⟨Nat.le_refl _, Nat.le_refl _, ⟨hs, hp⟩, fun _ _ _ => trivial⟩
  | assert c =>
    simp only [lowerLinearAux, MiniStmt.wp, defsWf, BoolExpr.labelsLt, Bool.and_eq_true]
    exact ⟨Nat.le_refl _, Nat.le_refl _, ⟨hs, hp⟩, fun _ _ _ => trivial⟩
  | seq s1 s2 ih1 ih2 =>
    simp only [MiniStmt.labelsLt, Bool.and_eq_true] at hs
    obtain ⟨h2le, h2wf, h2vc, h2eq⟩ := ih2 post next hs.2 hp
    have hs1' : s1.labelsLt (lowerLinearAux s2 post next).nextLabel = true :=
      MiniStmt.labelsLt_mono hs.1 h2le
    obtain ⟨h1le, h1wf, h1vc, h1eq⟩ := ih1 (lowerLinearAux s2 post next).vc
      (lowerLinearAux s2 post next).nextLabel hs1' h2vc
    refine ⟨Nat.le_trans h2le h1le, defsWf_append h2wf h1wf, h1vc, fun st lbl hsat => ?_⟩
    simp only [lowerLinearAux] at hsat ⊢
    rw [defsSatisfied_append] at hsat
    rw [h1eq st lbl hsat.2]
    exact wp_congr_post s1 st lbl _ _ (h2eq st lbl hsat.1)
  | branch c t e iht ihe =>
    simp only [MiniStmt.labelsLt, Bool.and_eq_true] at hs
    have hlk : (BoolExpr.label next).labelsLt (next + 1) = true := by
      simp [BoolExpr.labelsLt]
    have ht' : t.labelsLt (next + 1) = true := MiniStmt.labelsLt_mono hs.1.2 (by omega)
    obtain ⟨hTle, hTwf, hTvc, hTeq⟩ := iht (.label next) (next + 1) ht' hlk
    have he' : e.labelsLt (lowerLinearAux t (.label next) (next + 1)).nextLabel = true :=
      MiniStmt.labelsLt_mono hs.2 (by omega)
    have hlk' : (BoolExpr.label next).labelsLt
        (lowerLinearAux t (.label next) (next + 1)).nextLabel = true :=
      BoolExpr.labelsLt_mono hlk hTle
    obtain ⟨hEle, hEwf, hEvc, hEeq⟩ := ihe (.label next)
      (lowerLinearAux t (.label next) (next + 1)).nextLabel he' hlk'
    have hfinLe : next < (lowerLinearAux e (.label next)
        (lowerLinearAux t (.label next) (next + 1)).nextLabel).nextLabel := by omega
    simp only [lowerLinearAux]
    refine ⟨by omega, ⟨Nat.le_refl _, hfinLe, hp, defsWf_append hTwf hEwf⟩, ?_, ?_⟩
    · simp only [BoolExpr.labelsLt, Bool.and_eq_true]
      have hc' : c.labelsLt (lowerLinearAux e (.label next)
          (lowerLinearAux t (.label next) (next + 1)).nextLabel).nextLabel = true :=
        BoolExpr.labelsLt_mono hs.1.1 (by omega)
      have hTvc' : (lowerLinearAux t (.label next) (next + 1)).vc.labelsLt
          (lowerLinearAux e (.label next)
            (lowerLinearAux t (.label next) (next + 1)).nextLabel).nextLabel = true :=
        BoolExpr.labelsLt_mono hTvc hEle
      exact ⟨⟨hc', hTvc'⟩, ⟨hc', hEvc⟩⟩
    · intro st lbl hsat
      simp only [lowerLinearAux, defsSatisfied, defsSatisfied_append] at hsat
      obtain ⟨hkEq, hTsat, hEsat⟩ := hsat
      simp only [lowerLinearAux, MiniStmt.wp, BoolExpr.eval]
      rw [hTeq st lbl hTsat, hEeq st lbl hEsat,
        wp_congr_post t st lbl (.label next) post hkEq,
        wp_congr_post e st lbl (.label next) post hkEq]

/-- **Headline soundness theorem for Verus `block_to_assert` linear-size WP lowering**:
if the lowered continuation-label formula `(lowerLinear s post).toFormula` holds for all state and
label valuations, then the standard weakest precondition `s.wp post` holds for every state `st`. -/
theorem lowerLinear_sound (s : MiniStmt) (post : BoolExpr)
    (hs : s.labelFree = true) (hp : post.labelFree = true)
    (hvalid : ∀ st lbl, (lowerLinear s post).toFormula.eval st lbl = true) :
    ∀ st, (s.wp post).eval st (fun _ => false) = true := by
  intro st
  unfold lowerLinear at hvalid
  obtain ⟨_, hwf, _, heq⟩ := lowerLinearAux_inv s post 0 hs hp
  let lbl := buildLblEnv st (lowerLinearAux s post 0).defs (fun _ => false)
  have hsat : defsSatisfied st lbl (lowerLinearAux s post 0).defs :=
    buildLblEnv_satisfies hwf (fun _ => false)
  have hvc : (lowerLinearAux s post 0).vc.eval st lbl = true := by
    have hv := hvalid st lbl
    rw [toFormula_eval_of_defsSatisfied _ st lbl hsat] at hv
    exact hv
  have hwp : (s.wp post).eval st lbl = true := by
    rw [← heq st lbl hsat]; exact hvc
  have hwpFree : (s.wp post).labelsLt 0 = true := MiniStmt.wp_labelsLt hs hp
  rw [BoolExpr.eval_congr_lbl st (fun _ => false) lbl hwpFree (fun _ hk => by omega)]
  exact hwp

/-- **Exact validity equivalence** of `lowerLinear` and standard `MiniStmt.wp` (both sound and
complete). -/
theorem lowerLinear_valid_iff (s : MiniStmt) (post : BoolExpr)
    (hs : s.labelFree = true) (hp : post.labelFree = true) :
    (∀ st lbl, (lowerLinear s post).toFormula.eval st lbl = true) ↔
      (∀ st, (s.wp post).eval st (fun _ => false) = true) := by
  constructor
  · exact lowerLinear_sound s post hs hp
  · intro hwp st lbl
    unfold lowerLinear
    obtain ⟨_, _, _, heq⟩ := lowerLinearAux_inv s post 0 hs hp
    apply toFormula_eval_true_of_not_defsSatisfied
    intro hsat
    rw [heq st lbl hsat]
    have hwpFree : (s.wp post).labelsLt 0 = true := MiniStmt.wp_labelsLt hs hp
    rw [BoolExpr.eval_congr_lbl st lbl (fun _ => false) hwpFree (fun _ hk => by omega)]
    exact hwp st

/-- **Linear-size guarantee** of `lowerLinearAux`: total size of `vc` + all continuation-label
definitions is bounded by `6 * s.size + post.size` (preventing the `O(2^n)` blowup of naive
`MiniStmt.wp` on sequential branches). -/
theorem lowerLinearAux_size_linear (s : MiniStmt) (post : BoolExpr) (next : Nat) :
    (lowerLinearAux s post next).totalSize ≤ 6 * s.size + post.size := by
  induction s generalizing post next with
  | assume c | assert c =>
    simp only [lowerLinearAux, LinearVC.totalSize, BoolExpr.size, MiniStmt.size, defsSize,
      Nat.add_zero]
    omega
  | seq s1 s2 ih1 ih2 =>
    simp only [lowerLinearAux, LinearVC.totalSize, MiniStmt.size, defsSize_append]
    have h2 := ih2 post next
    have h1 := ih1 (lowerLinearAux s2 post next).vc (lowerLinearAux s2 post next).nextLabel
    simp only [LinearVC.totalSize] at h1 h2
    omega
  | branch c t e iht ihe =>
    simp only [lowerLinearAux, LinearVC.totalSize, BoolExpr.size, MiniStmt.size, defsSize,
      defsSize_append]
    have hT := iht (.label next) (next + 1)
    have hE := ihe (.label next) (lowerLinearAux t (.label next) (next + 1)).nextLabel
    simp only [LinearVC.totalSize, BoolExpr.size] at hT hE
    omega

/-- Linear-size corollary for `lowerLinear`. -/
theorem lowerLinear_size_linear (s : MiniStmt) (post : BoolExpr) :
    (lowerLinear s post).totalSize ≤ 6 * s.size + post.size :=
  lowerLinearAux_size_linear s post 0

end AIRLean.Symb
