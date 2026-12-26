import AIRLean.Symb.Formula
import AIRLean.Symb.SolveProofs
import AIRLean.Symb.ProofUtil

/-!
# Proved Pure-Lean SAT & Symbolic Solver Optimizations

1. ESBMC BV-only extremum facts (`Prog.withExtremumFacts`, `Prog.holds_of_withExtremumFacts`).
2. Alive2 common-factor extraction (`factorCommonConjuncts`, `factorCommonAll`).
3. Verus linear-size continuation-label WP lowering (`MiniStmt`, `lowerLinear`).
-/

namespace AIRLean.Symb

/-! ## 1. ESBMC BV-only `withExtremumFacts` -/

inductive ExtremumKind where | umax | umin | smax | smin deriving Repr, DecidableEq, Inhabited

def ExtremumKind.ltOp : ExtremumKind → Op | .umax | .umin => .ult | .smax | .smin => .slt
def ExtremumKind.isMax : ExtremumKind → Bool | .umax | .smax => true | .umin | .smin => false

def classifyExtremum (cmpOp : Op) (iteA iteB cmpA cmpB : Arg) : Option ExtremumKind :=
  match cmpOp with
  | .ult | .ule => if iteA == cmpB && iteB == cmpA then some .umax else if iteA == cmpA && iteB == cmpB then some .umin else none
  | .slt | .sle => if iteA == cmpB && iteB == cmpA then some .smax else if iteA == cmpA && iteB == cmpB then some .smin else none
  | _ => none

def Prog.detectExtremum (p : Prog) (k : Nat) : Option (ExtremumKind × Arg × Arg) := do
  let n ← p.nodes[k]?
  guard (n.op == .ite)
  let .node ci := n.c | none
  let cmp ← p.nodes[ci]?
  guard (cmp.w == 1 && cmp.aw == n.w)
  return (← classifyExtremum cmp.op n.a n.b cmp.a cmp.b, cmp.a, cmp.b)

def extremumHolds {w : Nat} (kind : ExtremumKind) (r x y : BitVec w) : Prop := match kind with
  | .umax => r.ult x = false ∧ r.ult y = false | .umin => x.ult r = false ∧ y.ult r = false
  | .smax => r.slt x = false ∧ r.slt y = false | .smin => x.slt r = false ∧ y.slt r = false

private theorem classifyExtremum_ok {cmp n : Node} {ci : Nat} {env : Nat → Nat} {get : Nat → PBV}
    {kind : ExtremumKind} (hcw : cmp.w = 1) (hcaw : cmp.aw = n.w)
    (hcls : classifyExtremum cmp.op n.a n.b cmp.a cmp.b = some kind) :
    extremumHolds kind (bif ((cmp.sem ci env get).setWidth 1).getLsbD 0 then n.a.val get n.w else n.b.val get n.w)
      (cmp.a.val get n.w) (cmp.b.val get n.w) := by
  rcases cmp with ⟨cop, cw, caw, ca, cb, cc⟩; dsimp only at hcw hcaw hcls; subst hcw hcaw
  unfold classifyExtremum at hcls
  cases cop <;> simp only at hcls <;> try cases hcls
  all_goals
    (repeat' split at hcls) <;> try cases hcls
    all_goals
      rename_i hab; simp only [Bool.and_eq_true, beq_iff_eq] at hab
      simp only [Node.sem, hab.1, hab.2, BitVec.setWidth_eq, BitVec.getLsbD_ofBool, decide_true, Bool.true_and, cond_eq_ite]
      split <;> simp only [extremumHolds, BitVec.ult, BitVec.ule, BitVec.slt, BitVec.sle,
        decide_eq_true_eq, decide_eq_false_iff_not] at * <;> constructor <;> omega

theorem Prog.detectExtremum_ok (p : Prog) (hwf : p.wf = true) (env : Nat → Nat) {k : Nat}
    {kind : ExtremumKind} {x y : Arg} (h : p.detectExtremum k = some (kind, x, y)) :
    ∃ hk : k < p.nodes.size,
      extremumHolds kind ((getA (p.vals env) k).bv.setWidth p.nodes[k].w)
        (x.val (getA (p.vals env)) p.nodes[k].w) (y.val (getA (p.vals env)) p.nodes[k].w) := by
  unfold Prog.detectExtremum at h
  simp only [bind, Option.bind, pure, guard, Option.guard, failure] at h
  cases hnk : p.nodes[k]? with
  | none => simp [hnk] at h
  | some n =>
    obtain ⟨hk, rfl⟩ := Array.getElem?_eq_some_iff.mp hnk
    simp only [hnk] at h
    split at h <;> try cases h
    rename_i hite
    cases hnc : p.nodes[k].c with
    | imm _ => simp [hnc] at h
    | node ci =>
      simp only [hnc] at h
      cases hci : p.nodes[ci]? with
      | none => simp [hci] at h
      | some cmp =>
        obtain ⟨hciLt, rfl⟩ := Array.getElem?_eq_some_iff.mp hci
        simp only [hci] at h
        split at h <;> try cases h
        rename_i hcw
        cases hcls : classifyExtremum p.nodes[ci].op p.nodes[k].a p.nodes[k].b p.nodes[ci].a p.nodes[ci].b with
        | none => simp [hcls] at h
        | some knd =>
          simp only [hcls, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          split at hite <;> try cases hite
          split at hcw <;> try cases hcw
          rename_i hite' hcw'
          simp only [Bool.and_eq_true, beq_iff_eq] at hite' hcw'
          refine ⟨hk, ?_⟩
          rw [p.vals_eq hwf env k hk]
          simp only [Node.sem, hite', hnc, Arg.val, BitVec.setWidth_eq]
          rw [p.vals_eq hwf env ci hciLt]
          exact classifyExtremum_ok hcw'.1 hcw'.2 hcls

def extremumFactNodes (N k w : Nat) (kind : ExtremumKind) (x y g : Arg) : Array Node :=
  let (a0, b0, a1, b1) := if kind.isMax then (.node k, x, .node k, y) else (x, .node k, y, .node k)
  #[{ op := kind.ltOp, w := 1, aw := w, a := a0, b := b0 },
    { op := kind.ltOp, w := 1, aw := w, a := a1, b := b1 },
    { op := .or, w := 1, a := .node N, b := .node (N + 1) },
    { op := .or, w := 1, a := .node (N + 2), b := g }]

theorem extremumFactNodes_size (N k w : Nat) (kind : ExtremumKind) (x y g : Arg) :
    (extremumFactNodes N k w kind x y g).size = 4 := rfl

def Prog.extremumFactProg (p : Prog) (k : Nat) (hk : k < p.nodes.size) (kind : ExtremumKind) (x y : Arg) : Prog :=
  { nodes := p.nodes ++ extremumFactNodes p.nodes.size k p.nodes[k].w kind x y p.goal,
    goal := .node (p.nodes.size + 3) }

def Prog.addExtremumFact (p : Prog) (k : Nat) (kind : ExtremumKind) (x y : Arg) : Prog :=
  if h : k < p.nodes.size then
    if 0 < p.nodes[k].w && x.before p.nodes.size && y.before p.nodes.size && p.goal.before p.nodes.size &&
        p.widthOf p.nodes[k].w x == p.nodes[k].w && p.widthOf p.nodes[k].w y == p.nodes[k].w then
      p.extremumFactProg k h kind x y else p
  else p

def Prog.addExtremumFactFor (p : Prog) (k : Nat) : Prog :=
  match p.detectExtremum k with | some (kind, x, y) => p.addExtremumFact k kind x y | none => p

def Prog.withExtremumFacts (p : Prog) : Prog :=
  (List.range p.nodes.size).foldl (fun q k => q.addExtremumFactFor k) p

private theorem extremumFactNodes_wf (N k w : Nat) (kind : ExtremumKind) (x y g : Arg)
    (hk : k < N) (hx : x.before N = true) (hy : y.before N = true) (hg : g.before N = true) :
    ∀ t (ht : t < (extremumFactNodes N k w kind x y g).size),
      (extremumFactNodes N k w kind x y g)[t].a.before (N + t) = true ∧
      (extremumFactNodes N k w kind x y g)[t].b.before (N + t) = true ∧
      (extremumFactNodes N k w kind x y g)[t].c.before (N + t) = true ∧
      (extremumFactNodes N k w kind x y g)[t].shapeOK = true := by
  intro t ht; rw [extremumFactNodes_size] at ht
  have hy1 := Arg.before_mono hy (by omega : N ≤ N + 1)
  have hg3 := Arg.before_mono hg (by omega : N ≤ N + 3)
  have himm : ∀ n, Arg.before n (.imm 0) = true := fun _ => rfl
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by omega) with rfl | rfl | rfl | rfl <;> cases kind <;>
    simp [extremumFactNodes, ExtremumKind.isMax, ExtremumKind.ltOp, Arg.before_node, himm, Node.shapeOK,
      hx, hy1, hg3, hk, show k < N + 1 by omega, show N < N + 2 by omega, show N + 1 < N + 2 by omega, show N + 2 < N + 3 by omega]

theorem Prog.addExtremumFact_sound (p : Prog) (k : Nat) (kind : ExtremumKind) (x y : Arg)
    (hwf : p.wf = true)
    (hext : ∀ env, ∃ hk : k < p.nodes.size,
      extremumHolds kind ((getA (p.vals env) k).bv.setWidth p.nodes[k].w)
        (x.val (getA (p.vals env)) p.nodes[k].w) (y.val (getA (p.vals env)) p.nodes[k].w)) :
    (p.addExtremumFact k kind x y).wf = true ∧ ∀ env, (p.addExtremumFact k kind x y).holds env → p.holds env := by
  unfold Prog.addExtremumFact
  split <;> try exact ⟨hwf, fun _ h => h⟩
  rename_i hk; split <;> try exact ⟨hwf, fun _ h => h⟩
  rename_i hb; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
  obtain ⟨⟨⟨⟨⟨_, hx⟩, hy⟩, hg⟩, _⟩, _⟩ := hb
  have hqwf : (p.extremumFactProg k hk kind x y).wf = true :=
    Prog.wf_append p _ _ hwf (extremumFactNodes_wf p.nodes.size k p.nodes[k].w kind x y p.goal hk hx hy hg)
      (by simp [extremumFactNodes, Arg.before])
  refine ⟨hqwf, fun env hq => ?_⟩
  obtain ⟨_, he⟩ := hext env
  let q := p.extremumFactProg k hk kind x y; let getQ := getA (q.vals env)
  have hgetQ_lt : ∀ r < p.nodes.size, getQ r = getA (p.vals env) r := fun r hr => p.vals_append _ _ env r hr
  have hold : ∀ (z : Arg), z.before p.nodes.size = true → ∀ w, z.val getQ w = z.val (getA (p.vals env)) w :=
    fun z hz _ => ProofUtil.arg_val_congr_before hz hgetQ_lt
  have heQ : extremumHolds kind ((getQ k).bv.setWidth p.nodes[k].w) (x.val getQ p.nodes[k].w) (y.val getQ p.nodes[k].w) := by
    rw [hgetQ_lt k hk, hold x hx, hold y hy]; exact he
  have hpair : let ns := extremumFactNodes p.nodes.size k p.nodes[k].w kind x y p.goal
      (((ns[0]'(by rw [extremumFactNodes_size]; omega)).sem p.nodes.size env getQ).setWidth 1).getLsbD 0 = false ∧
      (((ns[1]'(by rw [extremumFactNodes_size]; omega)).sem (p.nodes.size + 1) env getQ).setWidth 1).getLsbD 0 = false := by
    cases kind <;> (simp [extremumFactNodes, ExtremumKind.isMax, ExtremumKind.ltOp, extremumHolds,
      Node.sem, Arg.val, ProofUtil.bv_getLsbD_setWidth_ofBool_zero] at heQ ⊢; exact heQ)
  have hsz : q.nodes.size = p.nodes.size + 4 := by simp only [q, Prog.extremumFactProg, Array.size_append, extremumFactNodes_size]
  have hval : ∀ t (ht : t < 4) (n : Node),
      (extremumFactNodes p.nodes.size k p.nodes[k].w kind x y p.goal)[t]'(by rw [extremumFactNodes_size]; exact ht) = n →
      getQ (p.nodes.size + t) = ⟨n.sem (p.nodes.size + t) env getQ⟩ := fun t ht n hn => by
    change getA (q.vals env) (p.nodes.size + t) = _
    rw [q.vals_eq hqwf env (p.nodes.size + t) (by omega)]
    have hqn : q.nodes[p.nodes.size + t]'(by omega) = n := by
      simpa only [q, Prog.extremumFactProg, hn] using
        getElem_append_add p.nodes (extremumFactNodes p.nodes.size k p.nodes[k].w kind x y p.goal) t
          (by simp only [Array.size_append, extremumFactNodes_size]; omega) (by rw [extremumFactNodes_size]; exact ht)
    generalize q.nodes[p.nodes.size + t]'(by omega) = m at hqn ⊢; subst hqn; rfl
  have hlsb : ∀ {w} (v : BitVec w), (v.setWidth 1).getLsbD 0 = v.getLsbD 0 := fun v => by simp [BitVec.getLsbD_setWidth]
  have b0 : (getQ p.nodes.size).bv.getLsbD 0 = false := by
    have hv0 := hval 0 (by omega) _ rfl; rw [Nat.add_zero] at hv0; rw [← hlsb, hv0]; exact hpair.1
  have b1 : (getQ (p.nodes.size + 1)).bv.getLsbD 0 = false := by rw [← hlsb, hval 1 (by omega) _ rfl]; exact hpair.2
  have b2 : (getQ (p.nodes.size + 2)).bv.getLsbD 0 = false := by
    rw [hval 2 (by omega) { op := .or, w := 1, a := .node p.nodes.size, b := .node (p.nodes.size + 1) } rfl]
    simp only [Node.sem, Arg.val_node, BitVec.getLsbD_or, hlsb, b0, b1, Bool.false_or]
  unfold Prog.holds Prog.goalBit at hq ⊢; simp only [Prog.extremumFactProg, Arg.val_node] at hq
  change ((getQ (p.nodes.size + 3)).bv.setWidth 1).getLsbD 0 = true at hq
  rw [hval 3 (by omega) { op := .or, w := 1, a := .node (p.nodes.size + 2), b := p.goal } rfl] at hq
  simpa only [Node.sem, Arg.val_node, BitVec.getLsbD_or, hlsb, b2, Bool.false_or, hold p.goal hg] using hq

theorem Prog.addExtremumFactFor_sound (p : Prog) (k : Nat) (hwf : p.wf = true) :
    (p.addExtremumFactFor k).wf = true ∧ ∀ env, (p.addExtremumFactFor k).holds env → p.holds env := by
  unfold Prog.addExtremumFactFor
  cases hd : p.detectExtremum k with
  | none => exact ⟨hwf, fun _ h => h⟩
  | some r => exact p.addExtremumFact_sound k r.1 r.2.1 r.2.2 hwf (fun env => p.detectExtremum_ok hwf env hd)

theorem Prog.holds_of_withExtremumFacts (p : Prog) (hwf : p.wf = true) :
    p.withExtremumFacts.wf = true ∧ ∀ env, p.withExtremumFacts.holds env → p.holds env := by
  have go : ∀ (l : List Nat) (q : Prog), q.wf = true →
      (l.foldl (fun q k => q.addExtremumFactFor k) q).wf = true ∧
      ∀ env, (l.foldl (fun q k => q.addExtremumFactFor k) q).holds env → q.holds env := fun l => by
    induction l with
    | nil => intro q hq; exact ⟨hq, fun _ h => h⟩
    | cons k l ih =>
      intro q hq; obtain ⟨w1, h1⟩ := q.addExtremumFactFor_sound k hq; obtain ⟨w2, h2⟩ := ih _ w1
      exact ⟨w2, fun env h => h1 env (h2 env h)⟩
  exact go _ p hwf

theorem Prog.holds_of_check_extremumFacts (p : Prog) (hwf : p.wf = true)
    (proof : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (h : Std.Tactic.BVDecide.LRAT.check proof p.withExtremumFacts.cnfS = true) : ∀ env, p.holds env :=
  let ⟨hw, hh⟩ := p.holds_of_withExtremumFacts hwf
  fun env => hh env (holds_of_check_simp _ hw proof h env)

/-! ## 2. Alive2 Common-Factor Extraction -/

def dedupNat (xs : List Nat) : List Nat :=
  xs.foldr (fun x acc => if acc.contains x then acc else x :: acc) []

theorem mem_dedupNat {xs : List Nat} : ∀ {x : Nat}, x ∈ dedupNat xs ↔ x ∈ xs := by
  induction xs with
  | nil => intro x; simp [dedupNat]
  | cons y ys ih =>
    intro x; simp only [dedupNat, List.foldr_cons]
    change x ∈ (if (dedupNat ys).contains y then dedupNat ys else y :: dedupNat ys) ↔ x ∈ y :: ys
    split <;> rename_i hc <;> simp only [List.contains_iff_mem] at hc
    · rw [ih, List.mem_cons]; exact ⟨Or.inr, fun h => h.elim (fun heq => heq ▸ (@ih y).mp hc) id⟩
    · simp only [List.mem_cons, ih]

def evalConj (eval : Nat → Bool) (xs : List Nat) : Bool := xs.all eval

def factorCommonConjuncts (a b : List Nat) : List Nat × List Nat × List Nat :=
  (dedupNat (a.filter (b.contains ·)), a.filter (!b.contains ·), b.filter (!a.contains ·))

private theorem evalConj_split (eval : Nat → Bool) (xs common rem : List Nat)
    (hc : ∀ x ∈ common, x ∈ xs) (hr : ∀ x ∈ rem, x ∈ xs) (hcov : ∀ x ∈ xs, x ∈ common ∨ x ∈ rem) :
    evalConj eval xs = (evalConj eval common && evalConj eval rem) := by
  apply Bool.eq_iff_iff.mpr; simp only [evalConj, Bool.and_eq_true, List.all_eq_true]
  exact ⟨fun h => ⟨fun x hx => h x (hc x hx), fun x hx => h x (hr x hx)⟩,
    fun ⟨h1, h2⟩ x hx => (hcov x hx).elim (h1 x) (h2 x)⟩

theorem factorCommonConjuncts_equiv (eval : Nat → Bool) (a b : List Nat) :
    let (common, remA, remB) := factorCommonConjuncts a b
    (evalConj eval a || evalConj eval b) = (evalConj eval common && (evalConj eval remA || evalConj eval remB)) := by
  simp only [factorCommonConjuncts]
  have ha := evalConj_split eval a (dedupNat (a.filter (b.contains ·))) (a.filter (!b.contains ·))
    (fun _ h => by simp only [mem_dedupNat, List.mem_filter] at h; exact h.1)
    (fun _ h => (List.mem_filter.mp h).1)
    (fun x hx => by by_cases h : x ∈ b <;> simp [mem_dedupNat, List.contains_iff_mem, hx, h])
  have hb := evalConj_split eval b (dedupNat (a.filter (b.contains ·))) (b.filter (!a.contains ·))
    (fun _ h => by simp only [mem_dedupNat, List.mem_filter, List.contains_iff_mem] at h; exact h.2)
    (fun _ h => (List.mem_filter.mp h).1)
    (fun x hx => by by_cases h : x ∈ a <;> simp [mem_dedupNat, List.contains_iff_mem, hx, h])
  rw [ha, hb, Bool.and_or_distrib_left]

def factorCommonAll : List (List Nat) → List Nat × List (List Nat)
  | [] => ([], [])
  | d :: ds =>
    let common := dedupNat (d.filter fun x => ds.all (·.contains x))
    (common, (d :: ds).map fun br => br.filter (!common.contains ·))

theorem factorCommonAll_equiv (eval : Nat → Bool) (ds : List (List Nat)) :
    let (common, rems) := factorCommonAll ds
    (ds.any (evalConj eval)) = (evalConj eval common && rems.any (evalConj eval)) := by
  cases ds with
  | nil => simp [factorCommonAll, evalConj]
  | cons d rest =>
    apply Bool.eq_iff_iff.mpr
    simp only [factorCommonAll, List.any_eq_true, Bool.and_eq_true, evalConj, List.all_eq_true,
      List.mem_map, mem_dedupNat, List.mem_filter, List.contains_iff_mem, Bool.not_eq_true', Bool.eq_false_iff, List.mem_cons]
    constructor
    · rintro ⟨br, hbr, hT⟩
      refine ⟨fun x ⟨hxd, hxr⟩ => hbr.elim (fun h => hT x (h ▸ hxd)) (fun h => hT x (hxr br h)),
        _, ⟨br, hbr, rfl⟩, fun x hx => hT x (List.mem_filter.mp hx).1⟩
    · rintro ⟨hc, _, ⟨br, hbr, rfl⟩, hr⟩
      refine ⟨br, hbr, fun x hx => ?_⟩
      by_cases h : x ∈ d ∧ ∀ o ∈ rest, x ∈ o
      · exact hc x h
      · exact hr x (List.mem_filter.mpr ⟨hx, by simp [mem_dedupNat, List.contains_iff_mem, h]⟩)

/-! ## 3. Verus Linear-Size Continuation-Label WP Encoding -/

inductive BoolExpr where
  | tt | ff | atom (id : Nat) | label (k : Nat) | not (e : BoolExpr)
  | and (a b : BoolExpr) | or (a b : BoolExpr) | imp (a b : BoolExpr)
  deriving Repr, DecidableEq, Inhabited

def BoolExpr.size : BoolExpr → Nat
  | .tt | .ff | .atom _ | .label _ => 1 | .not e => 1 + e.size
  | .and a b | .or a b | .imp a b => 1 + a.size + b.size

def BoolExpr.eval (st lbl : Nat → Bool) : BoolExpr → Bool
  | .tt => true | .ff => false | .atom id => st id | .label k => lbl k
  | .not e => !e.eval st lbl | .and a b => a.eval st lbl && b.eval st lbl
  | .or a b => a.eval st lbl || b.eval st lbl | .imp a b => !a.eval st lbl || b.eval st lbl

def BoolExpr.labelsLt (bound : Nat) : BoolExpr → Bool
  | .tt | .ff | .atom _ => true | .label k => decide (k < bound)
  | .not e => e.labelsLt bound | .and a b | .or a b | .imp a b => a.labelsLt bound && b.labelsLt bound

def BoolExpr.labelFree (e : BoolExpr) : Bool := e.labelsLt 0

theorem BoolExpr.labelsLt_mono {e : BoolExpr} {m n : Nat} (h : e.labelsLt m = true) (hle : m ≤ n) :
    e.labelsLt n = true := by induction e <;> simp_all [labelsLt] <;> omega

theorem BoolExpr.eval_congr_lbl {e : BoolExpr} {bound : Nat} (st lbl1 lbl2 : Nat → Bool)
    (hlt : e.labelsLt bound = true) (hagree : ∀ k < bound, lbl1 k = lbl2 k) :
    e.eval st lbl1 = e.eval st lbl2 := by induction e <;> simp_all [labelsLt, eval]

inductive MiniStmt where
  | assume (cond : BoolExpr) | assert (cond : BoolExpr)
  | seq (s1 s2 : MiniStmt) | branch (cond : BoolExpr) (tBranch eBranch : MiniStmt)
  deriving Repr, DecidableEq, Inhabited

def MiniStmt.size : MiniStmt → Nat
  | .assume c | .assert c => c.size + 1 | .seq s1 s2 => s1.size + s2.size + 1
  | .branch c t e => c.size + t.size + e.size + 1

def MiniStmt.labelsLt (bound : Nat) : MiniStmt → Bool
  | .assume c | .assert c => c.labelsLt bound
  | .seq s1 s2 => s1.labelsLt bound && s2.labelsLt bound
  | .branch c t e => c.labelsLt bound && t.labelsLt bound && e.labelsLt bound

def MiniStmt.labelFree (s : MiniStmt) : Bool := s.labelsLt 0

theorem MiniStmt.labelsLt_mono {s : MiniStmt} {m n : Nat} (h : s.labelsLt m = true) (hle : m ≤ n) :
    s.labelsLt n = true := by
  induction s with
  | assume _ | assert _ => exact BoolExpr.labelsLt_mono h hle
  | seq _ _ ih1 ih2 => simp only [labelsLt, Bool.and_eq_true] at h ⊢; exact ⟨ih1 h.1, ih2 h.2⟩
  | branch _ _ _ iht ihe => simp only [labelsLt, Bool.and_eq_true] at h ⊢; exact ⟨⟨BoolExpr.labelsLt_mono h.1.1 hle, iht h.1.2⟩, ihe h.2⟩

def MiniStmt.wp : MiniStmt → BoolExpr → BoolExpr
  | .assume c, post => .imp c post | .assert c, post => .and c post
  | .seq s1 s2, post => s1.wp (s2.wp post)
  | .branch c t e, post => .and (.imp c (t.wp post)) (.imp (.not c) (e.wp post))

theorem MiniStmt.wp_labelsLt {s : MiniStmt} {post : BoolExpr} {bound : Nat}
    (hs : s.labelsLt bound = true) (hp : post.labelsLt bound = true) : (s.wp post).labelsLt bound = true := by
  induction s generalizing post <;> simp_all [MiniStmt.labelsLt, MiniStmt.wp, BoolExpr.labelsLt]

structure LinearVC where
  vc : BoolExpr
  defs : List (Nat × BoolExpr)
  nextLabel : Nat
  deriving Repr, DecidableEq, Inhabited

def defsSize : List (Nat × BoolExpr) → Nat | [] => 0 | (_, b) :: ds => b.size + defsSize ds

private theorem defsSize_append (d1 d2 : List (Nat × BoolExpr)) : defsSize (d1 ++ d2) = defsSize d1 + defsSize d2 := by
  induction d1 with | nil => simp [defsSize] | cons p _ ih => simp [defsSize, ih, Nat.add_assoc]

def LinearVC.totalSize (r : LinearVC) : Nat := r.vc.size + defsSize r.defs

def lowerLinearAux : MiniStmt → BoolExpr → Nat → LinearVC
  | .assume c, post, next => { vc := .imp c post, defs := [], nextLabel := next }
  | .assert c, post, next => { vc := .and c post, defs := [], nextLabel := next }
  | .seq s1 s2, post, next =>
    let r2 := lowerLinearAux s2 post next; let r1 := lowerLinearAux s1 r2.vc r2.nextLabel
    { vc := r1.vc, defs := r2.defs ++ r1.defs, nextLabel := r1.nextLabel }
  | .branch c t e, post, next =>
    let rT := lowerLinearAux t (.label next) (next + 1); let rE := lowerLinearAux e (.label next) rT.nextLabel
    { vc := .and (.imp c rT.vc) (.imp (.not c) rE.vc), defs := (next, post) :: (rT.defs ++ rE.defs), nextLabel := rE.nextLabel }

def lowerLinear (s : MiniStmt) (post : BoolExpr) : LinearVC := lowerLinearAux s post 0

def LinearVC.toFormula (r : LinearVC) : BoolExpr :=
  r.defs.foldr (fun (k, body) acc => .imp (.and (.imp (.label k) body) (.imp body (.label k))) acc) r.vc

def defsSatisfied (st lbl : Nat → Bool) : List (Nat × BoolExpr) → Prop
  | [] => True | (k, body) :: ds => lbl k = body.eval st lbl ∧ defsSatisfied st lbl ds

private theorem defsSatisfied_append {st lbl : Nat → Bool} {d1 d2 : List (Nat × BoolExpr)} :
    defsSatisfied st lbl (d1 ++ d2) ↔ defsSatisfied st lbl d1 ∧ defsSatisfied st lbl d2 := by
  induction d1 with | nil => simp [defsSatisfied] | cons _ _ ih => simp only [List.cons_append, defsSatisfied, ih, and_assoc]

def buildLblEnv (st : Nat → Bool) : List (Nat × BoolExpr) → (Nat → Bool) → (Nat → Bool)
  | [], lbl => lbl
  | (k, body) :: ds, lbl => buildLblEnv st ds (fun j => if j == k then body.eval st lbl else lbl j)

def defsWf (lo hi : Nat) : List (Nat × BoolExpr) → Prop
  | [] => lo ≤ hi | (k, body) :: ds => lo ≤ k ∧ k < hi ∧ body.labelsLt k = true ∧ defsWf (k + 1) hi ds

private theorem defsWf_le {lo hi : Nat} {ds : List (Nat × BoolExpr)} (h : defsWf lo hi ds) : lo ≤ hi := by
  induction ds generalizing lo with
  | nil => exact h
  | cons p _ ih => rcases h with ⟨h1, h2, _, h3⟩; have := ih h3; omega

private theorem defsWf_append {lo mid hi : Nat} {d1 d2 : List (Nat × BoolExpr)}
    (h1 : defsWf lo mid d1) (h2 : defsWf mid hi d2) : defsWf lo hi (d1 ++ d2) := by
  induction d1 generalizing lo with
  | nil => cases d2 with | nil => exact Nat.le_trans h1 h2 | cons _ _ => exact ⟨Nat.le_trans h1 h2.1, h2.2⟩
  | cons _ _ ih => rcases h1 with ⟨ha, hb, hc, hd⟩; have := defsWf_le h2; exact ⟨ha, by omega, hc, ih hd⟩

private theorem buildLblEnv_lt {st : Nat → Bool} {lo hi : Nat} {ds : List (Nat × BoolExpr)}
    (hwf : defsWf lo hi ds) (lbl : Nat → Bool) {j : Nat} (hj : j < lo) : buildLblEnv st ds lbl j = lbl j := by
  induction ds generalizing lo lbl with
  | nil => rfl
  | cons p _ ih =>
    rcases hwf with ⟨h1, _, _, h2⟩; simp only [buildLblEnv]
    rw [ih h2 _ (by omega), ite_eq_right_iff.mpr fun h => by simp [beq_iff_eq] at h; omega]

private theorem buildLblEnv_satisfies {st : Nat → Bool} {lo hi : Nat} {ds : List (Nat × BoolExpr)}
    (hwf : defsWf lo hi ds) (lbl : Nat → Bool) : defsSatisfied st (buildLblEnv st ds lbl) ds := by
  induction ds generalizing lo lbl with
  | nil => trivial
  | cons p ps ih =>
    rcases p with ⟨k, body⟩; rcases hwf with ⟨_, _, hlt, hrest⟩
    let lbl' := fun j => if j == k then body.eval st lbl else lbl j
    refine ⟨?_, ih hrest lbl'⟩
    simp only [buildLblEnv]
    rw [buildLblEnv_lt hrest lbl' (by omega),
      BoolExpr.eval_congr_lbl st (buildLblEnv st ps lbl') lbl hlt fun j hj => by
        rw [buildLblEnv_lt hrest lbl' (by omega)]; simp [lbl', beq_iff_eq, show j ≠ k by omega]]
    simp [lbl']

private theorem toFormula_eval_eq_true_iff (r : LinearVC) (st lbl : Nat → Bool) :
    r.toFormula.eval st lbl = true ↔ (defsSatisfied st lbl r.defs → r.vc.eval st lbl = true) := by
  unfold LinearVC.toFormula; rcases r with ⟨vc, defs, nextLabel⟩; dsimp only
  induction defs with
  | nil => simp [defsSatisfied]
  | cons p _ ih => simp only [List.foldr_cons, BoolExpr.eval, defsSatisfied]; cases lbl p.1 <;> cases p.2.eval st lbl <;> simp [ih]

private theorem wp_congr_post (s : MiniStmt) (st lbl : Nat → Bool) (p1 p2 : BoolExpr)
    (h : p1.eval st lbl = p2.eval st lbl) : (s.wp p1).eval st lbl = (s.wp p2).eval st lbl := by
  induction s generalizing p1 p2 with
  | assume _ | assert _ => simp [MiniStmt.wp, BoolExpr.eval, h]
  | seq _ _ ih1 ih2 => exact ih1 _ _ (ih2 _ _ h)
  | branch _ _ _ iht ihe => simp only [MiniStmt.wp, BoolExpr.eval]; rw [iht _ _ h, ihe _ _ h]

theorem lowerLinearAux_inv (s : MiniStmt) (post : BoolExpr) (next : Nat)
    (hs : s.labelsLt next = true) (hp : post.labelsLt next = true) :
    let r := lowerLinearAux s post next
    next ≤ r.nextLabel ∧ defsWf next r.nextLabel r.defs ∧ r.vc.labelsLt r.nextLabel = true ∧
    ∀ st lbl, defsSatisfied st lbl r.defs → r.vc.eval st lbl = (s.wp post).eval st lbl := by
  induction s generalizing post next with
  | assume _ | assert _ =>
    simp only [lowerLinearAux, MiniStmt.wp, MiniStmt.labelsLt, BoolExpr.labelsLt, Bool.and_eq_true] at hs ⊢
    exact ⟨Nat.le_refl _, Nat.le_refl _, ⟨hs, hp⟩, fun _ _ _ => trivial⟩
  | seq s1 s2 ih1 ih2 =>
    simp only [MiniStmt.labelsLt, Bool.and_eq_true] at hs
    obtain ⟨h2le, h2wf, h2vc, h2eq⟩ := ih2 post next hs.2 hp
    obtain ⟨h1le, h1wf, h1vc, h1eq⟩ := ih1 _ _ (MiniStmt.labelsLt_mono hs.1 h2le) h2vc
    refine ⟨Nat.le_trans h2le h1le, defsWf_append h2wf h1wf, h1vc, fun st lbl hsat => ?_⟩
    simp only [lowerLinearAux, defsSatisfied_append] at hsat ⊢
    rw [h1eq st lbl hsat.2, wp_congr_post s1 st lbl _ _ (h2eq st lbl hsat.1)]; rfl
  | branch c t e iht ihe =>
    simp only [MiniStmt.labelsLt, Bool.and_eq_true] at hs
    have hlk : (BoolExpr.label next).labelsLt (next + 1) = true := by simp [BoolExpr.labelsLt]
    obtain ⟨hTle, hTwf, hTvc, hTeq⟩ := iht (.label next) (next + 1) (MiniStmt.labelsLt_mono hs.1.2 (by omega)) hlk
    obtain ⟨hEle, hEwf, hEvc, hEeq⟩ := ihe (.label next) _ (MiniStmt.labelsLt_mono hs.2 (by omega)) (BoolExpr.labelsLt_mono hlk hTle)
    simp only [lowerLinearAux]
    refine ⟨by omega, ⟨Nat.le_refl _, by omega, hp, defsWf_append hTwf hEwf⟩,
      by simp only [BoolExpr.labelsLt, Bool.and_eq_true]
         exact ⟨⟨BoolExpr.labelsLt_mono hs.1.1 (by omega), BoolExpr.labelsLt_mono hTvc hEle⟩,
           ⟨BoolExpr.labelsLt_mono hs.1.1 (by omega), hEvc⟩⟩,
      fun st lbl hsat => ?_⟩
    simp only [lowerLinearAux, defsSatisfied, defsSatisfied_append] at hsat
    obtain ⟨hkEq, hTsat, hEsat⟩ := hsat
    have hkEq' : (BoolExpr.label next).eval st lbl = post.eval st lbl := hkEq
    simp only [lowerLinearAux, MiniStmt.wp, BoolExpr.eval]
    rw [hTeq st lbl hTsat, hEeq st lbl hEsat, wp_congr_post t st lbl _ _ hkEq', wp_congr_post e st lbl _ _ hkEq']

theorem lowerLinear_valid_iff (s : MiniStmt) (post : BoolExpr) (hs : s.labelFree = true) (hp : post.labelFree = true) :
    (∀ st lbl, (lowerLinear s post).toFormula.eval st lbl = true) ↔ (∀ st, (s.wp post).eval st (fun _ => false) = true) := by
  obtain ⟨_, hwf, _, heq⟩ := lowerLinearAux_inv s post 0 hs hp
  have hwpFree := MiniStmt.wp_labelsLt hs hp; unfold lowerLinear
  constructor
  · intro hvalid st
    let lbl := buildLblEnv st (lowerLinearAux s post 0).defs (fun _ => false)
    have hsat := buildLblEnv_satisfies (st := st) hwf (fun _ => false)
    rw [BoolExpr.eval_congr_lbl st _ lbl hwpFree (fun _ hk => by omega), ← heq st lbl hsat]
    exact (toFormula_eval_eq_true_iff _ st lbl).mp (hvalid st lbl) hsat
  · intro hwp st lbl
    refine (toFormula_eval_eq_true_iff _ st lbl).mpr fun hsat => ?_
    rw [heq st lbl hsat, BoolExpr.eval_congr_lbl st lbl _ hwpFree (fun _ hk => by omega)]; exact hwp st

theorem lowerLinear_sound (s : MiniStmt) (post : BoolExpr) (hs : s.labelFree = true) (hp : post.labelFree = true)
    (hvalid : ∀ st lbl, (lowerLinear s post).toFormula.eval st lbl = true) :
    ∀ st, (s.wp post).eval st (fun _ => false) = true := (lowerLinear_valid_iff s post hs hp).mp hvalid

theorem lowerLinearAux_size_linear (s : MiniStmt) (post : BoolExpr) (next : Nat) :
    (lowerLinearAux s post next).totalSize ≤ 6 * s.size + post.size := by
  induction s generalizing post next with
  | assume _ | assert _ => simp only [lowerLinearAux, LinearVC.totalSize, BoolExpr.size, MiniStmt.size, defsSize, Nat.add_zero]; omega
  | seq s1 s2 ih1 ih2 =>
    have h2 := ih2 post next; have h1 := ih1 (lowerLinearAux s2 post next).vc (lowerLinearAux s2 post next).nextLabel
    simp only [lowerLinearAux, LinearVC.totalSize, MiniStmt.size, defsSize_append] at h1 h2 ⊢; omega
  | branch _ t e iht ihe =>
    have hT := iht (.label next) (next + 1); have hE := ihe (.label next) (lowerLinearAux t (.label next) (next + 1)).nextLabel
    simp only [lowerLinearAux, LinearVC.totalSize, BoolExpr.size, MiniStmt.size, defsSize, defsSize_append] at hT hE ⊢; omega

theorem lowerLinear_size_linear (s : MiniStmt) (post : BoolExpr) :
    (lowerLinear s post).totalSize ≤ 6 * s.size + post.size := lowerLinearAux_size_linear s post 0

end AIRLean.Symb
