import AIRLean.Symb.Simp

/-!
# Facts about quotients of products, added before bit-blasting

A quotient `x * y / m` with `x < m` is below `y`, or `y` is 0: the source index of
nearest-neighbour resampling, `gid * n / m` with `gid < m`, stays below `n`. A product that
wraps is smaller, so this holds for every product computed at a width no wider than the
quotient. CaDiCaL does not find it through the multiplier and divider circuits of 64-bit values
(tests/test_symb.py's `resample_u64` query is `unknown` after 100,000 conflicts); with the fact
as one more constraint it answers in under a second.

`Prog.withDivFacts p` appends, for each `udiv` node `q` whose dividend is a `mul` node, or the
zero extension of one, no wider than `q`, the nodes of `(x < m ∧ y ≤ q ∧ 0 < y) ∨ g` for the
factors `(x, y)` in both orders, `m` the divisor and `g` the previous goal, and makes that the
goal. The left side is false for every environment, so a `valid` answer for the new program is
one for the old (`Prog.holds_of_withDivFacts`, `Prog.holds_of_check_divFacts`). The node shapes
are checked when the facts are built, not trusted. The operands are read at their own width and
zero-extended by new nodes: `bv_decide`'s bit-blaster gives a node read at another width other
bits.
-/

namespace AIRLean.Symb

/-- An operand's value as a natural number, before it is read at a width. -/
def Arg.nat (get : Nat → PBV) : Arg → Nat
  | .node i => (get i).bv.toNat
  | .imm v => v

theorem Arg.toNat_val (get : Nat → PBV) (w : Nat) (a : Arg) :
    (a.val get w).toNat = a.nat get % 2 ^ w := by
  cases a with
  | node i => simp [Arg.val, Arg.nat, BitVec.toNat_setWidth]
  | imm v => simp [Arg.val, Arg.nat, BitVec.toNat_ofNat]

theorem mod_two_pow_le {n k w : Nat} (h : k ≤ w) : n % 2 ^ k ≤ n % 2 ^ w := by
  have hd : 2 ^ k ∣ 2 ^ w := Nat.pow_dvd_pow 2 h
  rw [← Nat.mod_mod_of_dvd n hd]
  exact Nat.mod_le _ _

/-- The operands of `mul` node `i` if it is at most `w` bits wide. -/
def Prog.mulOf (p : Prog) (i w : Nat) : Option (Arg × Arg) :=
  match p.nodes[i]? with
  | some n => if n.op = .mul ∧ n.w ≤ w then some (n.a, n.b) else none
  | none => none

theorem Prog.mulOf_ok (p : Prog) (hwf : p.wf = true) (env : Nat → Nat) {i w : Nat}
    {a b : Arg} (h : p.mulOf i w = some (a, b)) :
    (getA (p.vals env) i).bv.toNat ≤
      (a.val (getA (p.vals env)) w).toNat * (b.val (getA (p.vals env)) w).toNat := by
  unfold Prog.mulOf at h
  split at h
  · rename_i n hn
    split at h
    · rename_i hc
      obtain ⟨hop, hw⟩ := hc
      cases h
      have hi : i < p.nodes.size := by
        by_cases hi : i < p.nodes.size
        · exact hi
        · rw [Array.getElem?_eq_none (by omega)] at hn; cases hn
      rw [Array.getElem?_eq_getElem hi] at hn
      cases hn
      rw [p.vals_eq hwf env i hi]
      simp only [Node.sem, hop, BitVec.toNat_mul, Arg.toNat_val]
      exact Nat.le_trans (Nat.mod_le _ _)
        (Nat.mul_le_mul (mod_two_pow_le hw) (mod_two_pow_le hw))
    · cases h
  · cases h

/-- The factors of the dividend of `udiv` node `k` if it is a product no wider than the
quotient, or the zero extension of one. -/
def Prog.factors (p : Prog) (k : Nat) : Option (Arg × Arg) :=
  match p.nodes[k]? with
  | some d =>
    if d.op = .udiv then
      match d.a with
      | .node i =>
        match p.nodes[i]? with
        | some n =>
          if n.op = .zext then
            match n.a with
            | .node j => p.mulOf j d.w
            | .imm _ => none
          else p.mulOf i d.w
        | none => none
      | .imm _ => none
    else none
  | none => none

theorem Prog.factors_ok (p : Prog) (hwf : p.wf = true) (env : Nat → Nat) {k : Nat}
    {a b : Arg} (h : p.factors k = some (a, b)) :
    ∃ hk : k < p.nodes.size, p.nodes[k].op = .udiv ∧
      (p.nodes[k].a.val (getA (p.vals env)) p.nodes[k].w).toNat ≤
        (a.val (getA (p.vals env)) p.nodes[k].w).toNat *
          (b.val (getA (p.vals env)) p.nodes[k].w).toNat := by
  unfold Prog.factors at h
  split at h
  · rename_i d hd
    have hk : k < p.nodes.size := by
      by_cases hk : k < p.nodes.size
      · exact hk
      · rw [Array.getElem?_eq_none (by omega)] at hd; cases hd
    rw [Array.getElem?_eq_getElem hk] at hd
    cases hd
    refine ⟨hk, ?_⟩
    split at h
    · rename_i hop
      refine ⟨hop, ?_⟩
      split at h
      · rename_i i hdi
        rw [hdi, Arg.toNat_val]
        change (getA (p.vals env) i).bv.toNat % 2 ^ p.nodes[k].w ≤ _
        refine Nat.le_trans (Nat.mod_le _ _) ?_
        split at h
        · rename_i n hn
          have hi : i < p.nodes.size := by
            by_cases hi : i < p.nodes.size
            · exact hi
            · rw [Array.getElem?_eq_none (by omega)] at hn; cases hn
          rw [Array.getElem?_eq_getElem hi] at hn
          cases hn
          split at h
          · rename_i hz
            split at h
            · rename_i j hj
              rw [p.vals_eq hwf env i hi]
              simp only [Node.sem, hz, hj, BitVec.toNat_setWidth, Arg.val]
              exact Nat.le_trans (Nat.mod_le _ _)
                (Nat.le_trans (Nat.mod_le _ _) (p.mulOf_ok hwf env h))
            · cases h
          · exact p.mulOf_ok hwf env h
        · cases h
      · cases h
    · cases h
  · cases h

/-- The width an operand is read at by the facts: a node's own width (the encoding's bit-blaster
has one set of bits per node and width), `w` for an immediate. -/
def Prog.widthOf (p : Prog) (w : Nat) : Arg → Nat
  | .node i => (p.nodes[i]?.map (·.w)).getD w
  | .imm _ => w

/-- The nodes of `(x < m ∧ y ≤ q ∧ 0 < y) ∨ g` at width `w`, `q` node `k`, numbered from `N`;
`x`, `y` and `m` are zero-extended from their widths `ax`, `ay`, `am`. -/
def divFactNodes (N k w ax ay am : Nat) (x y m g : Arg) : Array Node := #[
  { op := .zext, w, aw := ax, a := x },
  { op := .zext, w, aw := ay, a := y },
  { op := .zext, w, aw := am, a := m },
  { op := .ult, w := 1, aw := w, a := .node N, b := .node (N + 2) },
  { op := .ule, w := 1, aw := w, a := .node (N + 1), b := .node k },
  { op := .ult, w := 1, aw := w, a := .imm 0, b := .node (N + 1) },
  { op := .and, w := 1, a := .node (N + 4), b := .node (N + 5) },
  { op := .and, w := 1, a := .node (N + 3), b := .node (N + 6) },
  { op := .or, w := 1, a := .node (N + 7), b := g }]

/-- `p` with the nodes of the fact for node `k`, whose goal is the new goal. -/
def Prog.factProg (p : Prog) (k : Nat) (hk : k < p.nodes.size) (x y : Arg) : Prog :=
  { nodes := p.nodes ++ divFactNodes p.nodes.size k p.nodes[k].w (p.widthOf p.nodes[k].w x)
      (p.widthOf p.nodes[k].w y) (p.widthOf p.nodes[k].w p.nodes[k].b) x y p.nodes[k].b p.goal,
    goal := .node (p.nodes.size + 8) }

/-- `p` with the fact for `udiv` node `k` and factors `x`, `y` of its dividend; `p` itself if
an operand is not an earlier node. -/
def Prog.addFact (p : Prog) (k : Nat) (x y : Arg) : Prog :=
  if h : k < p.nodes.size then
    if x.before p.nodes.size && y.before p.nodes.size && p.nodes[k].b.before p.nodes.size &&
        p.goal.before p.nodes.size && p.widthOf p.nodes[k].w x ≤ p.nodes[k].w &&
        p.widthOf p.nodes[k].w y ≤ p.nodes[k].w &&
        p.widthOf p.nodes[k].w p.nodes[k].b ≤ p.nodes[k].w then
      p.factProg k h x y
    else p
  else p

/-- `p` with the fact for `udiv` node `k`, `x` its dividend's first factor (the second if
`swap`); `p` itself if node `k` is not a quotient of a product (`Prog.factors`). -/
def Prog.addDivFact (p : Prog) (k : Nat) (swap : Bool) : Prog :=
  match p.factors k with
  | some (a, b) => if swap then p.addFact k b a else p.addFact k a b
  | none => p

/-- `p` with the facts of every quotient of a product. -/
def Prog.withDivFacts (p : Prog) : Prog :=
  (List.range p.nodes.size).foldl (fun q k => (q.addDivFact k false).addDivFact k true) p

/-! ## Soundness -/

theorem run_append (env : Nat → Nat) (ns ms : List Node) (acc : Array PBV) :
    run env (ns ++ ms) acc = run env ms (run env ns acc) := by
  induction ns generalizing acc with
  | nil => rfl
  | cons n ns ih => exact ih _

theorem Prog.wf_append (p : Prog) (ns : Array Node) (g : Arg) (hwf : p.wf = true)
    (hns : ∀ t (ht : t < ns.size), ns[t].a.before (p.nodes.size + t) = true ∧
      ns[t].b.before (p.nodes.size + t) = true ∧ ns[t].c.before (p.nodes.size + t) = true ∧
      ns[t].shapeOK = true)
    (hg : g.before (p.nodes.size + ns.size) = true) :
    ({ nodes := p.nodes ++ ns, goal := g } : Prog).wf = true := by
  simp only [Prog.wf, Bool.and_eq_true, List.all_eq_true, List.mem_range, Array.size_append]
  refine ⟨fun k hk => ?_, hg⟩
  rw [getElem!_pos (p.nodes ++ ns) k (by simp; omega)]
  by_cases hkN : k < p.nodes.size
  · rw [Array.getElem_append_left hkN]
    obtain ⟨ha, hb, hc, hs⟩ := p.wf_node hwf k hkN
    exact ⟨⟨⟨ha, hb⟩, hc⟩, hs⟩
  · rw [Array.getElem_append_right (by omega)]
    obtain ⟨ha, hb, hc, hs⟩ := hns (k - p.nodes.size) (by omega)
    rw [show p.nodes.size + (k - p.nodes.size) = k by omega] at ha hb hc
    exact ⟨⟨⟨ha, hb⟩, hc⟩, hs⟩

theorem Prog.vals_append (p : Prog) (ns : Array Node) (g : Arg) (env : Nat → Nat) (i : Nat)
    (hi : i < p.nodes.size) :
    getA (({ nodes := p.nodes ++ ns, goal := g } : Prog).vals env) i = getA (p.vals env) i := by
  simp only [Prog.vals, Array.toList_append, run_append]
  apply run_prefix
  simp [run_size, hi]

/-- The facts `Prog.addFact` needs about node `k`: a quotient whose dividend is at most `x * y`,
both read at the quotient's width. -/
def Prog.DivOf (p : Prog) (k : Nat) (x y : Arg) : Prop :=
  ∀ env, ∃ hk : k < p.nodes.size, p.nodes[k].op = .udiv ∧
    (p.nodes[k].a.val (getA (p.vals env)) p.nodes[k].w).toNat ≤
      (x.val (getA (p.vals env)) p.nodes[k].w).toNat * (y.val (getA (p.vals env)) p.nodes[k].w).toNat

/-- `x < m` and `0 < y` give `x * y / m < y`. -/
theorem div_lt_of_lt {x y m : Nat} (hx : x < m) (hy : 0 < y) : x * y / m < y := by
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  rw [Nat.mul_comm y m]
  exact Nat.mul_lt_mul_of_pos_right hx hy

theorem divFactNodes_size (N k w ax ay am : Nat) (x y m g : Arg) :
    (divFactNodes N k w ax ay am x y m g).size = 9 := rfl

theorem getElem_append_add {α : Type} (xs ys : Array α) (t : Nat)
    (h1 : xs.size + t < (xs ++ ys).size) (h2 : t < ys.size) : (xs ++ ys)[xs.size + t] = ys[t] := by
  rw [Array.getElem_append_right (by omega)]
  simp

theorem Arg.before_node (i k : Nat) : (Arg.node i).before k = decide (i < k) := rfl

theorem Arg.val_node (get : Nat → PBV) (i w : Nat) :
    (Arg.node i).val get w = (get i).bv.setWidth w := rfl

/-- An operand read at its width (`Prog.widthOf`) and zero-extended to `w` is the operand read at
`w`. -/
theorem Prog.nat_mod_widthOf (p : Prog) (hwf : p.wf = true) (env : Nat → Nat) (w : Nat)
    (a : Arg) : a.nat (getA (p.vals env)) % 2 ^ p.widthOf w a % 2 ^ w =
      a.nat (getA (p.vals env)) % 2 ^ w := by
  cases a with
  | imm v => simp [Prog.widthOf, Arg.nat]
  | node i =>
    simp only [Prog.widthOf, Arg.nat]
    by_cases hi : i < p.nodes.size
    · rw [Array.getElem?_eq_getElem hi]
      simp only [Option.map_some, Option.getD_some]
      have h1 := (getA (p.vals env) i).bv.isLt
      have h2 : 2 ^ (getA (p.vals env) i).w = 2 ^ p.nodes[i].w := by
        rw [p.width_eq hwf env i hi]
      have h3 : (getA (p.vals env) i).bv.toNat % 2 ^ p.nodes[i].w =
          (getA (p.vals env) i).bv.toNat := Nat.mod_eq_of_lt (by omega)
      rw [h3]
    · rw [Array.getElem?_eq_none (by omega)]
      simp

theorem Prog.factProg_node (p : Prog) (k : Nat) (hk : k < p.nodes.size) (x y : Arg) (t : Nat)
    (h1 : p.nodes.size + t < (p.factProg k hk x y).nodes.size) (ht : t < 9) :
    (p.factProg k hk x y).nodes[p.nodes.size + t] =
      (divFactNodes p.nodes.size k p.nodes[k].w (p.widthOf p.nodes[k].w x)
        (p.widthOf p.nodes[k].w y) (p.widthOf p.nodes[k].w p.nodes[k].b) x y p.nodes[k].b
        p.goal)[t]'(by rw [divFactNodes_size]; exact ht) :=
  getElem_append_add _ _ _ h1 _

theorem Prog.addFact_sound (p : Prog) (k : Nat) (x y : Arg) (hwf : p.wf = true)
    (hd : p.DivOf k x y) :
    (p.addFact k x y).wf = true ∧ ∀ env, (p.addFact k x y).holds env → p.holds env := by
  unfold Prog.addFact
  split
  · rename_i hk
    split
    · rename_i hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      obtain ⟨⟨⟨⟨⟨⟨hx, hy⟩, hm⟩, hg⟩, hwx⟩, hwy⟩, hwm⟩ := hb
      have hqwf : (p.factProg k hk x y).wf = true := by
        apply Prog.wf_append p _ _ hwf
        · intro t ht
          simp only [divFactNodes, List.size_toArray, List.length_cons, List.length_nil] at ht
          match t, ht with
          | 0, _ => exact ⟨Arg.before_mono hx (by omega), rfl, rfl, by
              simp [divFactNodes, Node.shapeOK, hwx]⟩
          | 1, _ => exact ⟨Arg.before_mono hy (by omega), rfl, rfl, by
              simp [divFactNodes, Node.shapeOK, hwy]⟩
          | 2, _ => exact ⟨Arg.before_mono hm (by omega), rfl, rfl, by
              simp [divFactNodes, Node.shapeOK, hwm]⟩
          | 3, _ => exact ⟨by simp [divFactNodes, Arg.before_node],
              by simp [divFactNodes, Arg.before_node], rfl, rfl⟩
          | 4, _ => exact ⟨by simp [divFactNodes, Arg.before_node],
              by simp [divFactNodes, Arg.before_node]; omega, rfl, rfl⟩
          | 5, _ => exact ⟨rfl, by simp [divFactNodes, Arg.before_node], rfl, rfl⟩
          | 6, _ => exact ⟨by simp [divFactNodes, Arg.before_node],
              by simp [divFactNodes, Arg.before_node], rfl, rfl⟩
          | 7, _ => exact ⟨by simp [divFactNodes, Arg.before_node],
              by simp [divFactNodes, Arg.before_node], rfl, rfl⟩
          | 8, _ => exact ⟨by simp [divFactNodes, Arg.before_node],
              Arg.before_mono hg (by omega), rfl, rfl⟩
        · simp [divFactNodes, Arg.before_node]
      refine ⟨hqwf, fun env hq => ?_⟩
      obtain ⟨_, hop, hdiv⟩ := hd env
      have hold : ∀ (z : Arg), z.before p.nodes.size = true → ∀ w,
          z.val (getA ((p.factProg k hk x y).vals env)) w = z.val (getA (p.vals env)) w := by
        intro z hz w
        apply Arg.val_congr
        intro j hj
        subst hj
        simp only [Arg.before, decide_eq_true_eq] at hz
        exact p.vals_append _ _ env j hz
      have hsz : (p.factProg k hk x y).nodes.size = p.nodes.size + 9 := by
        simp only [Prog.factProg, Array.size_append, divFactNodes_size]
      have hval : ∀ t (ht : t < 9) (n : Node),
          (divFactNodes p.nodes.size k p.nodes[k].w (p.widthOf p.nodes[k].w x)
            (p.widthOf p.nodes[k].w y) (p.widthOf p.nodes[k].w p.nodes[k].b) x y p.nodes[k].b
            p.goal)[t]'(by rw [divFactNodes_size]; exact ht) = n →
          getA ((p.factProg k hk x y).vals env) (p.nodes.size + t) =
            ⟨n.sem (p.nodes.size + t) env (getA ((p.factProg k hk x y).vals env))⟩ := by
        intro t ht n hn
        rw [(p.factProg k hk x y).vals_eq hqwf env (p.nodes.size + t) (by omega),
          Prog.factProg_node p k hk x y t _ ht, hn]
      -- the zero extensions are the operands read at the quotient's width
      have hz : ∀ t (ht : t < 3) (z : Arg), z.before p.nodes.size = true →
          (divFactNodes p.nodes.size k p.nodes[k].w (p.widthOf p.nodes[k].w x)
            (p.widthOf p.nodes[k].w y) (p.widthOf p.nodes[k].w p.nodes[k].b) x y p.nodes[k].b
            p.goal)[t]'(by rw [divFactNodes_size]; omega) =
            { op := .zext, w := p.nodes[k].w, aw := p.widthOf p.nodes[k].w z, a := z } →
          ((getA ((p.factProg k hk x y).vals env) (p.nodes.size + t)).bv.setWidth
            p.nodes[k].w).toNat = z.nat (getA (p.vals env)) % 2 ^ p.nodes[k].w := by
        intro t ht z hzb hn
        rw [hval t (by omega) _ hn]
        simp only [Node.sem, BitVec.toNat_setWidth, hold z hzb, Arg.toNat_val, Nat.mod_mod]
        exact p.nat_mod_widthOf hwf env _ z
      have zx := hz 0 (by omega) x hx rfl
      rw [Nat.add_zero] at zx
      have zy := hz 1 (by omega) y hy rfl
      have zm := hz 2 (by omega) p.nodes[k].b hm rfl
      have hbit : ∀ t (ht : t < 9) (n : Node),
          (divFactNodes p.nodes.size k p.nodes[k].w (p.widthOf p.nodes[k].w x)
            (p.widthOf p.nodes[k].w y) (p.widthOf p.nodes[k].w p.nodes[k].b) x y p.nodes[k].b
            p.goal)[t]'(by rw [divFactNodes_size]; exact ht) = n →
          ((getA ((p.factProg k hk x y).vals env) (p.nodes.size + t)).bv.setWidth 1).getLsbD 0 =
          ((n.sem (p.nodes.size + t) env (getA ((p.factProg k hk x y).vals env))).setWidth 1).getLsbD
            0 := by
        intro t ht n hn
        rw [hval t ht n hn]
      have b3 := hbit 3 (by omega)
        { op := .ult, w := 1, aw := p.nodes[k].w, a := .node p.nodes.size,
          b := .node (p.nodes.size + 2) } rfl
      have b4 := hbit 4 (by omega)
        { op := .ule, w := 1, aw := p.nodes[k].w, a := .node (p.nodes.size + 1), b := .node k } rfl
      have b5 := hbit 5 (by omega)
        { op := .ult, w := 1, aw := p.nodes[k].w, a := .imm 0, b := .node (p.nodes.size + 1) } rfl
      have b6 := hbit 6 (by omega)
        { op := .and, w := 1, a := .node (p.nodes.size + 4), b := .node (p.nodes.size + 5) } rfl
      have b7 := hbit 7 (by omega)
        { op := .and, w := 1, a := .node (p.nodes.size + 3), b := .node (p.nodes.size + 6) } rfl
      have b8 := hbit 8 (by omega)
        { op := .or, w := 1, a := .node (p.nodes.size + 7), b := p.goal } rfl
      simp only [Node.sem, Arg.val_node, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBool,
        BitVec.getLsbD_and, BitVec.getLsbD_or, Nat.zero_lt_one, decide_true,
        Bool.true_and] at b3 b4 b5 b6 b7 b8
      have hq' : ((getA ((p.factProg k hk x y).vals env) (p.nodes.size + 8)).bv.setWidth 1).getLsbD
          0 = true := hq
      have hk' : getA ((p.factProg k hk x y).vals env) k = getA (p.vals env) k :=
        p.vals_append _ _ env k hk
      simp only [BitVec.getLsbD_setWidth, Nat.zero_lt_one, decide_true, Bool.true_and] at hq'
      rw [b8, b7, b6, b3, b4, b5, hold p.goal hg, hk'] at hq'
      show (p.goal.val (getA (p.vals env)) 1).getLsbD 0 = true
      cases hG : (p.goal.val (getA (p.vals env)) 1).getLsbD 0
      · exfalso
        rw [hG, Bool.or_false] at hq'
        simp only [Bool.and_eq_true, BitVec.ult, BitVec.ule, decide_eq_true_eq] at hq'
        obtain ⟨hxm, hyq, h0y⟩ := hq'
        rw [zx, zm] at hxm
        rw [zy] at hyq h0y
        have h0 : ((Arg.imm 0).val (getA ((p.factProg k hk x y).vals env)) p.nodes[k].w).toNat =
            0 := by simp [Arg.val]
        rw [h0] at h0y
        have hM : p.nodes[k].b.val (getA (p.vals env)) p.nodes[k].w ≠ 0 := by
          intro h0
          have := Arg.toNat_val (getA (p.vals env)) p.nodes[k].w p.nodes[k].b
          rw [h0] at this
          simp at this
          omega
        rw [BitVec.toNat_setWidth, p.vals_eq hwf env k hk] at hyq
        simp only [Node.sem, hop, BitVec.smtUDiv, hM, ite_false, BitVec.udiv_eq,
          BitVec.toNat_udiv] at hyq
        simp only [Arg.toNat_val] at hdiv hyq
        have h1 := div_lt_of_lt hxm h0y
        have h2 := Nat.div_le_div_right (c := p.nodes[k].b.nat (getA (p.vals env)) % 2 ^ p.nodes[k].w) hdiv
        have h3 := Nat.mod_le (p.nodes[k].a.nat (getA (p.vals env)) % 2 ^ p.nodes[k].w /
          (p.nodes[k].b.nat (getA (p.vals env)) % 2 ^ p.nodes[k].w)) (2 ^ p.nodes[k].w)
        omega
      · rfl
    · exact ⟨hwf, fun _ h => h⟩
  · exact ⟨hwf, fun _ h => h⟩

theorem Prog.addDivFact_sound (p : Prog) (k : Nat) (swap : Bool) (hwf : p.wf = true) :
    (p.addDivFact k swap).wf = true ∧ ∀ env, (p.addDivFact k swap).holds env → p.holds env := by
  unfold Prog.addDivFact
  split
  · rename_i a b hf
    have hd : p.DivOf k a b := fun env => p.factors_ok hwf env hf
    cases swap
    · exact p.addFact_sound k a b hwf hd
    · refine p.addFact_sound k b a hwf fun env => ?_
      obtain ⟨hk, hop, hdiv⟩ := hd env
      exact ⟨hk, hop, by rw [Nat.mul_comm]; exact hdiv⟩
  · exact ⟨hwf, fun _ h => h⟩

theorem Prog.foldl_divFacts_sound (l : List Nat) (p : Prog) (hwf : p.wf = true) :
    (l.foldl (fun q k => (q.addDivFact k false).addDivFact k true) p).wf = true ∧
      ∀ env, (l.foldl (fun q k => (q.addDivFact k false).addDivFact k true) p).holds env →
        p.holds env := by
  induction l generalizing p with
  | nil => exact ⟨hwf, fun _ h => h⟩
  | cons k l ih =>
    obtain ⟨w1, h1⟩ := p.addDivFact_sound k false hwf
    obtain ⟨w2, h2⟩ := (p.addDivFact k false).addDivFact_sound k true w1
    obtain ⟨w3, h3⟩ := ih _ w2
    exact ⟨w3, fun env h => h1 env (h2 env (h3 env h))⟩

/-- `symbcheck`'s `valid` for `p.withDivFacts` is one for `p`: the program with the facts is well
formed, and its goal holding for every environment gives `p`'s. -/
theorem Prog.holds_of_withDivFacts (p : Prog) (hwf : p.wf = true) :
    p.withDivFacts.wf = true ∧ ∀ env, p.withDivFacts.holds env → p.holds env :=
  Prog.foldl_divFacts_sound _ p hwf

/-- `symbcheck`'s `valid`: Lean's LRAT checker accepted a proof for the CNF of the simplified
encoding of `p` with the facts, so the goal of `p` holds for every environment. -/
theorem Prog.holds_of_check_divFacts (p : Prog) (hwf : p.wf = true)
    (proof : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (h : Std.Tactic.BVDecide.LRAT.check proof p.withDivFacts.cnfS = true) : ∀ env, p.holds env := by
  obtain ⟨hw, hh⟩ := p.holds_of_withDivFacts hwf
  exact fun env => hh env (holds_of_check_simp _ hw proof h env)

end AIRLean.Symb
