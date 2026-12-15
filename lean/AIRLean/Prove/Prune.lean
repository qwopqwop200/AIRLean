import AIRLean.Symb.Simp

/-!
# Pruning prove mode's formula

`prune nodes goal` keeps the nodes of prove mode's DAG (`Prove.Dag`) that the goal depends on,
renumbered in their order, and turns every `var` node into a plain `{ op := .var, w }`: an
opaque operation's operands are not needed, since the node is an unknown of the formula. It also
returns the old number of each kept node. It runs in two linear passes: a backward pass marks
the needed nodes (`needed`), a forward pass copies them (`keep`).

`prune_sound`: if the pruned program holds for every environment (what `symbcheck`'s checker
establishes, `Symb.holds_of_check_simp`), the goal is true under every valuation of the full DAG
that gives each non-`var` node the value of its operation (any value for the `var` nodes, at
their width). The environment used is the valuation's value at each kept node's old number.
`prune_wf`: the pruned program is well formed when the DAG reads only earlier nodes, its goal is
a node of the DAG or an immediate, and every node has its local shape (`Node.shapeOK`).
-/

namespace AIRLean.Prove
open AIRLean.Symb

/-! ## The pruning -/

/-- Mark the node an operand names as needed. -/
def markArg (need : Array Bool) : Arg → Array Bool
  | .node i => need.setIfInBounds i true
  | .imm _ => need

/-- Mark the operands of node `j` when it is needed and is not a `var`. -/
def markArgs (nodes : Array Node) (need : Array Bool) (j : Nat) : Array Bool :=
  match nodes[j]? with
  | some nd =>
    if need.getD j false && nd.op != .var then markArg (markArg (markArg need nd.a) nd.b) nd.c
    else need
  | none => need

/-- Process nodes `m - 1` down to `0`. -/
def needed (nodes : Array Node) : Nat → Array Bool → Array Bool
  | 0, need => need
  | m + 1, need => needed nodes m (markArgs nodes need m)

/-- The goal's node, marked. -/
def needGoal (n : Nat) : Arg → Array Bool
  | .node g => (Array.replicate n false).setIfInBounds g true
  | .imm _ => Array.replicate n false

/-- An operand renumbered. -/
def renum (newOf : Array Nat) : Arg → Arg
  | .node i => .node (newOf.getD i 0)
  | a => a

/-- Copy node `j` when it is needed: state (new number of each old node, kept nodes, old number
of each kept node). -/
def keep (nodes : Array Node) (need : Array Bool) (s : Array Nat × Array Node × Array Nat)
    (j : Nat) : Array Nat × Array Node × Array Nat :=
  match nodes[j]? with
  | some nd =>
    if need.getD j false then
      let (newOf, ns, old) := s
      let nd' := if nd.op = .var then { op := .var, w := nd.w } else nd.mapArgs (renum newOf)
      (newOf.setIfInBounds j ns.size, ns.push nd', old.push j)
    else s
  | none => s

/-- The nodes the goal depends on, renumbered (an opaque node's operands are not needed: it is
an unknown of the formula). Also the old number of each new node. -/
def prune (nodes : Array Node) (goal : Arg) : Prog × Array Nat :=
  let need := needed nodes nodes.size (needGoal nodes.size goal)
  let s := (List.range nodes.size).foldl (keep nodes need) (Array.replicate nodes.size 0, #[], #[])
  ({ nodes := s.2.1, goal := renum s.1 goal }, s.2.2)

/-! ## The backward pass -/

/-- The node an operand names is marked. -/
def NeedArg (need : Array Bool) : Arg → Prop
  | .node i => need[i]? = some true
  | .imm _ => True

/-- Every needed non-`var` node from `m` on has its operands needed. -/
def NeedClosed (nodes : Array Node) (need : Array Bool) (m : Nat) : Prop :=
  ∀ j (hj : j < nodes.size), m ≤ j → need[j]? = some true → nodes[j].op ≠ .var →
    NeedArg need nodes[j].a ∧ NeedArg need nodes[j].b ∧ NeedArg need nodes[j].c

theorem getD_false {need : Array Bool} {j : Nat} :
    need.getD j false = true ↔ need[j]? = some true := by
  simp only [Array.getD_eq_getD_getElem?]
  cases need[j]? <;> simp

theorem markArg_size (need : Array Bool) (x : Arg) : (markArg need x).size = need.size := by
  cases x <;> simp [markArg]

theorem markArg_mono {need : Array Bool} {i : Nat} (x : Arg) (h : need[i]? = some true) :
    (markArg need x)[i]? = some true := by
  cases x with
  | imm => simpa [markArg]
  | node k =>
    simp only [markArg]
    by_cases hk : k = i
    · subst hk
      have : k < need.size := by
        rcases Array.getElem?_eq_some_iff.mp h with ⟨hk, -⟩; exact hk
      simp [this]
    · rw [Array.getElem?_setIfInBounds_ne hk]; exact h

theorem markArg_above {need : Array Bool} {x : Arg} {m j : Nat} (hx : x.before m = true)
    (hj : m ≤ j) : (markArg need x)[j]? = need[j]? := by
  cases x with
  | imm => rfl
  | node k =>
    simp only [Arg.before, decide_eq_true_eq] at hx
    simp only [markArg]
    rw [Array.getElem?_setIfInBounds_ne (by omega)]

theorem markArg_sets {need : Array Bool} {x : Arg} (hx : x.before need.size = true) :
    NeedArg (markArg need x) x := by
  cases x with
  | imm => trivial
  | node k =>
    simp only [Arg.before, decide_eq_true_eq] at hx
    simp [NeedArg, markArg, hx]

theorem NeedArg.mono {need need' : Array Bool} {x : Arg} (h : NeedArg need x)
    (hm : ∀ i : Nat, need[i]? = some true → need'[i]? = some true) : NeedArg need' x := by
  cases x with
  | imm => trivial
  | node k => exact hm k h

theorem markArgs_size (nodes : Array Node) (need : Array Bool) (j : Nat) :
    (markArgs nodes need j).size = need.size := by
  unfold markArgs
  split
  · split <;> simp [markArg_size]
  · rfl

theorem markArgs_mono (nodes : Array Node) {need : Array Bool} (j : Nat) {i : Nat}
    (h : need[i]? = some true) : (markArgs nodes need j)[i]? = some true := by
  unfold markArgs
  split
  · split
    · exact markArg_mono _ (markArg_mono _ (markArg_mono _ h))
    · exact h
  · exact h

theorem markArgs_above (nodes : Array Node) (need : Array Bool) (j : Nat) (hj : j < nodes.size)
    (hb : nodes[j].a.before j = true ∧ nodes[j].b.before j = true ∧ nodes[j].c.before j = true)
    {j2 : Nat} (h2 : j ≤ j2) : (markArgs nodes need j)[j2]? = need[j2]? := by
  unfold markArgs
  rw [Array.getElem?_eq_getElem hj]
  dsimp only
  split
  · rw [markArg_above hb.2.2 h2, markArg_above hb.2.1 h2, markArg_above hb.1 h2]
  · rfl

theorem markArgs_closes (nodes : Array Node) (need : Array Bool) (j : Nat) (hj : j < nodes.size)
    (hsize : need.size = nodes.size)
    (hb : nodes[j].a.before j = true ∧ nodes[j].b.before j = true ∧ nodes[j].c.before j = true)
    (hn : need[j]? = some true) (hv : nodes[j].op ≠ .var) :
    NeedArg (markArgs nodes need j) nodes[j].a ∧ NeedArg (markArgs nodes need j) nodes[j].b ∧
      NeedArg (markArgs nodes need j) nodes[j].c := by
  have hlt : ∀ x : Arg, x.before j = true → x.before need.size = true :=
    fun x hx => Arg.before_mono hx (by omega)
  have hm : markArgs nodes need j =
      markArg (markArg (markArg need nodes[j].a) nodes[j].b) nodes[j].c := by
    unfold markArgs
    rw [Array.getElem?_eq_getElem hj]
    dsimp only
    simp [getD_false.mpr hn, hv]
  rw [hm]
  refine ⟨?_, ?_, ?_⟩
  · exact NeedArg.mono (markArg_sets (hlt _ hb.1)) fun i h => markArg_mono _ (markArg_mono _ h)
  · exact NeedArg.mono (markArg_sets (by rw [markArg_size]; exact hlt _ hb.2.1))
      fun i h => markArg_mono _ h
  · exact markArg_sets (by rw [markArg_size, markArg_size]; exact hlt _ hb.2.2)

theorem needed_spec (nodes : Array Node)
    (hbefore : ∀ k (h : k < nodes.size), nodes[k].a.before k ∧ nodes[k].b.before k ∧
      nodes[k].c.before k) :
    ∀ m (need : Array Bool), m ≤ nodes.size → need.size = nodes.size →
      NeedClosed nodes need m →
      NeedClosed nodes (needed nodes m need) 0 ∧
        ∀ i : Nat, need[i]? = some true → (needed nodes m need)[i]? = some true := by
  intro m
  induction m with
  | zero => intro need _ _ hc; exact ⟨hc, fun _ h => h⟩
  | succ m ih =>
    intro need hm hsize hc
    have hb := hbefore m (by omega)
    have hc' : NeedClosed nodes (markArgs nodes need m) m := by
      intro j hj hmj hn hv
      by_cases hjm : j = m
      · subst hjm
        rw [markArgs_above nodes need j hj hb (Nat.le_refl j)] at hn
        exact markArgs_closes nodes need j hj hsize hb hn hv
      · rw [markArgs_above nodes need m (by omega) hb (by omega)] at hn
        obtain ⟨ha, hb', hc''⟩ := hc j hj (by omega) hn hv
        exact ⟨NeedArg.mono ha fun _ => markArgs_mono nodes m,
          NeedArg.mono hb' fun _ => markArgs_mono nodes m,
          NeedArg.mono hc'' fun _ => markArgs_mono nodes m⟩
    obtain ⟨h1, h2⟩ := ih (markArgs nodes need m) (by omega)
      (by rw [markArgs_size]; exact hsize) hc'
    exact ⟨h1, fun i h => h2 i (markArgs_mono nodes m h)⟩

/-! ## The forward pass -/

/-- Operand `x'` of a kept node (new number below `bound`) stands for operand `x` of the old
node. -/
def ArgRel (old : Array Nat) (bound : Nat) (x' : Arg) : Arg → Prop
  | .imm v => x' = .imm v
  | .node i => ∃ i', x' = .node i' ∧ i' < bound ∧ old[i']? = some i

/-- Kept node `j'` is its old node, a plain `var` or with renumbered operands. -/
def NodeOK (nodes : Array Node) (old : Array Nat) (ns : Array Node) (j' : Nat) : Prop :=
  ∃ j nd nd', old[j']? = some j ∧ nodes[j]? = some nd ∧ ns[j']? = some nd' ∧
    (nd.op = .var ∧ nd' = { op := .var, w := nd.w } ∨
     nd.op ≠ .var ∧ ∃ a b c, nd' = { nd with a, b, c } ∧ ArgRel old j' a nd.a ∧
       ArgRel old j' b nd.b ∧ ArgRel old j' c nd.c)

structure KeepInv (nodes : Array Node) (need : Array Bool) (m : Nat)
    (s : Array Nat × Array Node × Array Nat) : Prop where
  size_newOf : s.1.size = nodes.size
  size_ns : s.2.1.size = s.2.2.size
  ok : ∀ j', j' < s.2.2.size → NodeOK nodes s.2.2 s.2.1 j'
  newOf : ∀ j, j < m → need[j]? = some true →
    ∃ j', s.1[j]? = some j' ∧ j' < s.2.2.size ∧ s.2.2[j']? = some j

theorem ArgRel.push {old : Array Nat} {bound : Nat} {x' x : Arg} (h : ArgRel old bound x' x)
    (hb : bound ≤ old.size) (y : Nat) : ArgRel (old.push y) bound x' x := by
  cases x with
  | imm => exact h
  | node i =>
    obtain ⟨i', h1, h2, h3⟩ := h
    exact ⟨i', h1, h2, by simp [Array.getElem?_push, show i' ≠ old.size by omega, h3]⟩

theorem renum_rel {need : Array Bool} {newOf old : Array Nat} {m : Nat} {x : Arg}
    (hx : x.before m = true) (hneed : NeedArg need x)
    (hnew : ∀ j, j < m → need[j]? = some true →
      ∃ j', newOf[j]? = some j' ∧ j' < old.size ∧ old[j']? = some j) :
    ArgRel old old.size (renum newOf x) x := by
  cases x with
  | imm v => rfl
  | node i =>
    simp only [Arg.before, decide_eq_true_eq] at hx
    obtain ⟨j', h1, h2, h3⟩ := hnew i hx hneed
    exact ⟨j', by simp [renum, h1], h2, h3⟩

theorem keep_inv (nodes : Array Node) (need : Array Bool)
    (hbefore : ∀ k (h : k < nodes.size), nodes[k].a.before k ∧ nodes[k].b.before k ∧
      nodes[k].c.before k)
    (hclosed : NeedClosed nodes need 0) (m : Nat) (hm : m < nodes.size)
    (s : Array Nat × Array Node × Array Nat) (hs : KeepInv nodes need m s) :
    KeepInv nodes need (m + 1) (keep nodes need s m) := by
  obtain ⟨newOf, ns, old⟩ := s
  obtain ⟨hsz1, hsz2, hok, hnew⟩ := hs
  simp only at hsz1 hsz2 hok hnew
  unfold keep
  rw [Array.getElem?_eq_getElem hm]
  by_cases hn : need[m]? = some true
  · simp only [getD_false.mpr hn, ↓reduceIte]
    refine ⟨by simp [hsz1], by simp [hsz2], ?_, ?_⟩
    · intro j' hj'
      simp only [Array.size_push] at hj'
      by_cases hlt : j' < old.size
      · obtain ⟨j, nd, nd', h1, h2, h3, h4⟩ := hok j' hlt
        refine ⟨j, nd, nd', by simp [Array.getElem?_push, show j' ≠ old.size by omega, h1], h2,
          by simp [Array.getElem?_push, show j' ≠ ns.size by omega, h3], ?_⟩
        rcases h4 with h4 | ⟨hv, a, b, c, he, ha, hb, hc⟩
        · exact .inl h4
        · exact .inr ⟨hv, a, b, c, he, ha.push (by omega) m, hb.push (by omega) m,
            hc.push (by omega) m⟩
      · have hj : j' = old.size := by omega
        subst hj
        refine ⟨m, nodes[m], _, Array.getElem?_push_size, Array.getElem?_eq_getElem hm,
          by rw [← hsz2]; exact Array.getElem?_push_size, ?_⟩
        by_cases hv : nodes[m].op = .var
        · exact .inl ⟨hv, by simp [hv]⟩
        · have hcl := hclosed m hm (Nat.zero_le _) hn hv
          have hb := hbefore m hm
          refine .inr ⟨hv, _, _, _, by simp only [hv, ↓reduceIte]; rfl,
            (renum_rel hb.1 hcl.1 hnew).push (Nat.le_refl _) m,
            (renum_rel hb.2.1 hcl.2.1 hnew).push (Nat.le_refl _) m,
            (renum_rel hb.2.2 hcl.2.2 hnew).push (Nat.le_refl _) m⟩
    · intro j hj hnj
      by_cases hjm : j = m
      · subst hjm
        refine ⟨old.size, by simp [hsz1, hm, hsz2], by simp, Array.getElem?_push_size⟩
      · obtain ⟨j', h1, h2, h3⟩ := hnew j (by omega) hnj
        refine ⟨j', by rw [Array.getElem?_setIfInBounds_ne (Ne.symm hjm)]; exact h1,
          by simp; omega, by simp [Array.getElem?_push, show j' ≠ old.size by omega, h3]⟩
  · have : need.getD m false = false := by
      cases h : need.getD m false
      · rfl
      · exact absurd (getD_false.mp h) hn
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hsz1, hsz2, hok, fun j hj hnj => hnew j ?_ hnj⟩
    by_cases hjm : j = m
    · subst hjm; exact absurd hnj hn
    · omega

theorem keep_fold (nodes : Array Node) (need : Array Bool)
    (hbefore : ∀ k (h : k < nodes.size), nodes[k].a.before k ∧ nodes[k].b.before k ∧
      nodes[k].c.before k)
    (hclosed : NeedClosed nodes need 0) :
    ∀ m, m ≤ nodes.size →
      KeepInv nodes need m
        ((List.range m).foldl (keep nodes need) (Array.replicate nodes.size 0, #[], #[])) := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨by simp, rfl, fun j' h => by simp at h, fun j h => by omega⟩
  | succ m ih =>
    intro hm
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact keep_inv nodes need hbefore hclosed m (by omega) _ (ih (by omega))

/-- What the pruning gives: every kept node stands for its old node, and the new goal for the
old goal. -/
theorem prune_spec (nodes : Array Node) (goal : Arg)
    (hbefore : ∀ k (h : k < nodes.size), nodes[k].a.before k ∧ nodes[k].b.before k ∧
      nodes[k].c.before k)
    (hgoal : goal.before nodes.size) :
    (prune nodes goal).1.nodes.size = (prune nodes goal).2.size ∧
    (∀ j', j' < (prune nodes goal).2.size →
      NodeOK nodes (prune nodes goal).2 (prune nodes goal).1.nodes j') ∧
    ArgRel (prune nodes goal).2 (prune nodes goal).2.size (prune nodes goal).1.goal goal := by
  have hsz0 : (needGoal nodes.size goal).size = nodes.size := by
    cases goal <;> simp [needGoal]
  obtain ⟨hcl, hmono⟩ := needed_spec nodes hbefore nodes.size (needGoal nodes.size goal)
    (Nat.le_refl _) hsz0 (fun j hj hle => absurd hj (by omega))
  have inv := keep_fold nodes _ hbefore hcl nodes.size (Nat.le_refl _)
  refine ⟨inv.size_ns, inv.ok, ?_⟩
  have hneed : NeedArg (needed nodes nodes.size (needGoal nodes.size goal)) goal := by
    cases goal with
    | imm => trivial
    | node g =>
      simp only [Arg.before, decide_eq_true_eq] at hgoal
      exact hmono g (by simp [needGoal, hgoal])
  exact renum_rel hgoal hneed inv.newOf

/-! ## Soundness -/

/-- `Prog.vals_eq` from the order of the operands of one node only. -/
theorem vals_eq_of_before (p : Prog) (env : Nat → Nat) (k : Nat) (hk : k < p.nodes.size)
    (ha : p.nodes[k].a.before k = true) (hb : p.nodes[k].b.before k = true)
    (hc : p.nodes[k].c.before k = true) :
    getA (p.vals env) k = ⟨p.nodes[k].sem k env (getA (p.vals env))⟩ := by
  obtain ⟨pre, hsize, hagree, hval⟩ := run_step env p.nodes.toList #[] k (by simpa using hk)
  simp only [Array.size_empty, Nat.zero_add] at hsize hval
  simp only [Prog.vals, hval, Array.getElem_toList]
  have harg : ∀ (x : Arg), x.before k = true → ∀ w,
      x.val (getA (run env p.nodes.toList #[])) w = x.val (getA pre) w := by
    intro x hx w
    apply Arg.val_congr
    intro j hj
    subst hj
    simp only [Arg.before, decide_eq_true_eq] at hx
    exact (hagree j (by omega)).symm
  congr 1
  exact (Node.sem_args p.nodes[k] p.nodes[k].a p.nodes[k].b p.nodes[k].c k env (getA pre)
    (getA (run env p.nodes.toList #[])) (harg _ ha) (harg _ hb) (harg _ hc)).symm

/-- A non-`var` node's value depends neither on its number nor on the environment. -/
theorem Node.sem_env (n : Node) (h : n.op ≠ .var) (k k' : Nat) (env env' : Nat → Nat)
    (get : Nat → PBV) : n.sem k env get = n.sem k' env' get := by
  obtain ⟨op, w, aw, a, b, c⟩ := n
  cases op <;> simp_all [Node.sem]

theorem ArgRel.val {old : Array Nat} {bound : Nat} {x' x : Arg} (h : ArgRel old bound x' x)
    {get' get : Nat → PBV} (hget : ∀ i' i, i' < bound → old[i']? = some i → get' i' = get i)
    (w : Nat) : x'.val get' w = x.val get w := by
  cases x with
  | imm v => cases h; rfl
  | node i =>
    obtain ⟨i', rfl, h2, h3⟩ := h
    simp only [Arg.val]
    rw [hget i' i h2 h3]

theorem ArgRel.before {old : Array Nat} {bound : Nat} {x' x : Arg} (h : ArgRel old bound x' x) :
    x'.before bound = true := by
  cases x with
  | imm v => cases h; rfl
  | node i =>
    obtain ⟨i', rfl, h2, -⟩ := h
    simpa [Arg.before] using h2

/-- Validity of the pruned program gives the goal under any valuation `V` of the DAG that gives
each non-`var` node the value of its operation. -/
theorem prune_sound (nodes : Array Node) (goal : Arg) (V : Nat → PBV)
    (hbefore : ∀ k (h : k < nodes.size), nodes[k].a.before k ∧ nodes[k].b.before k ∧
      nodes[k].c.before k)
    (hgoal : goal.before nodes.size)
    (hw : ∀ k (h : k < nodes.size), (V k).w = nodes[k].w)
    (hV : ∀ k (h : k < nodes.size), nodes[k].op ≠ .var →
      V k = ⟨nodes[k].sem k (fun _ => 0) V⟩)
    (hall : ∀ env, (prune nodes goal).1.holds env) :
    (goal.val V 1).getLsbD 0 = true := by
  obtain ⟨hsize, hok, hg⟩ := prune_spec nodes goal hbefore hgoal
  generalize prune nodes goal = r at hsize hok hg hall
  obtain ⟨p, old⟩ := r
  simp only at hsize hok hg hall
  let env : Nat → Nat := fun j => (V (old.getD j 0)).bv.toNat
  have key : ∀ j', j' < old.size → ∀ j, old[j']? = some j → getA (p.vals env) j' = V j := by
    intro j'
    induction j' using Nat.strongRecOn with
    | ind j' ih =>
      intro hj' j hold
      obtain ⟨j0, nd, nd', h1, h2, h3, h4⟩ := hok j' hj'
      rw [h1] at hold
      cases hold
      obtain ⟨hjn, rfl⟩ := Array.getElem?_eq_some_iff.mp h2
      obtain ⟨hjp, hnd'⟩ := Array.getElem?_eq_some_iff.mp h3
      rcases h4 with ⟨hv, he⟩ | ⟨hv, a, b, c, he, ha, hb, hc⟩
      · rw [he] at hnd'
        rw [vals_eq_of_before p env j' hjp (by rw [hnd']; rfl) (by rw [hnd']; rfl)
          (by rw [hnd']; rfl)]
        have hval : env j' = (V j).bv.toNat := by
          show (V (old.getD j' 0)).bv.toNat = _
          rw [Array.getD_eq_getD_getElem?, h1]; rfl
        rw [hnd']
        refine (pbv_eq (hw j hjn) ?_).symm
        simp only [Node.sem, hval, BitVec.ofNat_toNat]
      · rw [he] at hnd'
        have hget : ∀ i' i, i' < j' → old[i']? = some i → getA (p.vals env) i' = V i :=
          fun i' i hi hi' => ih i' hi (by omega) i hi'
        rw [vals_eq_of_before p env j' hjp (by rw [hnd']; exact ha.before)
          (by rw [hnd']; exact hb.before) (by rw [hnd']; exact hc.before)]
        rw [hV j hjn hv]
        have := Node.sem_args nodes[j] a b c j' env V (getA (p.vals env))
          (ha.val hget) (hb.val hget) (hc.val hget)
        rw [hnd', this, Node.sem_env nodes[j] hv j' j env (fun _ => 0)]
  have := hall env
  simp only [Prog.holds, Prog.goalBit] at this
  rwa [hg.val fun i' i hi hi' => key i' hi i hi'] at this

/-- The pruned program is well formed when the DAG's nodes have their local shape. -/
theorem prune_wf (nodes : Array Node) (goal : Arg)
    (hbefore : ∀ k (h : k < nodes.size), nodes[k].a.before k ∧ nodes[k].b.before k ∧
      nodes[k].c.before k)
    (hgoal : goal.before nodes.size)
    (hshape : ∀ k (h : k < nodes.size), nodes[k].shapeOK) :
    (prune nodes goal).1.wf = true := by
  obtain ⟨hsize, hok, hg⟩ := prune_spec nodes goal hbefore hgoal
  generalize prune nodes goal = r at hsize hok hg
  obtain ⟨p, old⟩ := r
  simp only at hsize hok hg
  simp only [Prog.wf, Bool.and_eq_true, List.all_eq_true, List.mem_range]
  refine ⟨fun k hk => ?_, by rw [hsize]; exact hg.before⟩
  rw [getElem!_pos p.nodes k hk]
  obtain ⟨j, nd, nd', -, h2, h3, h4⟩ := hok k (by omega)
  obtain ⟨hjn, rfl⟩ := Array.getElem?_eq_some_iff.mp h2
  obtain ⟨_, hnd'⟩ := Array.getElem?_eq_some_iff.mp h3
  rw [hnd']
  rcases h4 with ⟨-, rfl⟩ | ⟨-, a, b, c, rfl, ha, hb, hc⟩
  · simp [Arg.before, Node.shapeOK]
  · refine ⟨⟨⟨ha.before, hb.before⟩, hc.before⟩, ?_⟩
    rw [Node.shapeOK_eq rfl rfl rfl]
    exact hshape j hjn

end AIRLean.Prove
