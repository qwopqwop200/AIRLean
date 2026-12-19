import AIRLean.Symb.Simp

/-!
# Facts about quotients of products, added before bit-blasting

A quotient `x * y / m` with `x < m` is below `y`, or `y` is 0: the source index of
nearest-neighbour resampling, `gid * n / m` with `gid < m`, stays below `n`. A product that
wraps is smaller, so this holds for every product computed at a width no wider than the
quotient. CaDiCaL does not find it through the multiplier and divider circuits of 64-bit values
(tests/symb/test_symb.py's `resample_u64` query is `unknown` after 100,000 conflicts); with the fact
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

/-! ## Ceil-division facts -/

/-- Whether node/arg `e` at width `w` computes `m - 1` (either `sub m 1`, `add m (2^w - 1)`,
or immediate `M - 1` when `m = .imm M` with `0 < M`). -/
def Prog.isSubOneOf (p : Prog) (w : Nat) (m e : Arg) : Bool :=
  match e with
  | .imm v => match m with
    | .imm mv => mv % 2 ^ w > 0 && v % 2 ^ w == mv % 2 ^ w - 1
    | _ => false
  | .node i => match p.nodes[i]? with
    | some n =>
      if n.w == w then
        (n.op == .sub && n.a == m && n.b == .imm 1) ||
        (n.op == .add && n.a == m && n.b == .imm (2 ^ w - 1)) ||
        (n.op == .add && n.b == m && n.a == .imm (2 ^ w - 1))
      else false
    | none => false

/-- Decompose `d.a` of `udiv` node `k` (with divisor `m = d.b`) as `a + (m - 1)`. -/
def Prog.ceilDividend (p : Prog) (k : Nat) : Option Arg :=
  match p.nodes[k]? with
  | some d =>
    if d.op = .udiv then
      match d.a with
      | .node i =>
        match p.nodes[i]? with
        | some n =>
          if n.op == .add && n.w == d.w then
            if p.isSubOneOf d.w d.b n.b then some n.a
            else if p.isSubOneOf d.w d.b n.a then some n.b
            else none
          else none
        | none => none
      | .imm _ => none
    else none
  | none => none

/-- The factors `(x, y)` of the product inside a ceil-div dividend `(x * y + (m - 1)) / m`. -/
def Prog.ceilFactors (p : Prog) (k : Nat) : Option (Arg × Arg) := do
  let d ← p.nodes[k]?
  let a ← p.ceilDividend k
  match a with
  | .node i =>
    let n ← p.nodes[i]?
    if n.op = .zext then
      match n.a with
      | .node j => p.mulOf j d.w
      | .imm _ => none
    else p.mulOf i d.w
  | .imm _ => none

/-- The nodes of `(x ≤ m ∧ y < q ∧ 0 < m) ∨ g` at width `w`, `q` node `k`, numbered from `N`. -/
def ceilFactNodes (N k w ax ay am : Nat) (x y m g : Arg) : Array Node := #[
  { op := .zext, w, aw := ax, a := x },
  { op := .zext, w, aw := ay, a := y },
  { op := .zext, w, aw := am, a := m },
  { op := .ule, w := 1, aw := w, a := .node N, b := .node (N + 2) },
  { op := .ult, w := 1, aw := w, a := .node (N + 1), b := .node k },
  { op := .ult, w := 1, aw := w, a := .imm 0, b := .node (N + 2) },
  { op := .and, w := 1, a := .node (N + 4), b := .node (N + 5) },
  { op := .and, w := 1, a := .node (N + 3), b := .node (N + 6) },
  { op := .or, w := 1, a := .node (N + 7), b := g }]

def Prog.ceilFactProg (p : Prog) (k : Nat) (hk : k < p.nodes.size) (x y : Arg) : Prog :=
  { nodes := p.nodes ++ ceilFactNodes p.nodes.size k p.nodes[k].w (p.widthOf p.nodes[k].w x)
      (p.widthOf p.nodes[k].w y) (p.widthOf p.nodes[k].w p.nodes[k].b) x y p.nodes[k].b p.goal,
    goal := .node (p.nodes.size + 8) }

def Prog.addCeilFact (p : Prog) (k : Nat) (x y : Arg) : Prog :=
  if h : k < p.nodes.size then
    if x.before p.nodes.size && y.before p.nodes.size && p.nodes[k].b.before p.nodes.size &&
        p.goal.before p.nodes.size && p.widthOf p.nodes[k].w x ≤ p.nodes[k].w &&
        p.widthOf p.nodes[k].w y ≤ p.nodes[k].w &&
        p.widthOf p.nodes[k].w p.nodes[k].b ≤ p.nodes[k].w then
      p.ceilFactProg k h x y
    else p
  else p

def Prog.addCeilDivFact (p : Prog) (k : Nat) (swap : Bool) : Prog :=
  match p.ceilFactors k with
  | some (a, b) => if swap then p.addCeilFact k b a else p.addCeilFact k a b
  | none => p

/-- The nodes of `(tg < q ∧ a ≤ prod ∧ 0 < m) ∨ g` at width `w`: when `q = (a + m - 1) / m`
and `prod = tg * m`, `tg < q` and `0 < m` force `prod < a` (even if `a + m - 1` or `tg * m`
wraps). -/
def ceilMulFactNodes (N k j w atg aa am : Nat) (tg a m g : Arg) : Array Node := #[
  { op := .zext, w, aw := atg, a := tg },
  { op := .zext, w, aw := aa, a := a },
  { op := .zext, w, aw := am, a := m },
  { op := .zext, w, aw := w, a := .node j },
  { op := .ult, w := 1, aw := w, a := .node N, b := .node k },
  { op := .ule, w := 1, aw := w, a := .node (N + 1), b := .node (N + 3) },
  { op := .ult, w := 1, aw := w, a := .imm 0, b := .node (N + 2) },
  { op := .and, w := 1, a := .node (N + 5), b := .node (N + 6) },
  { op := .and, w := 1, a := .node (N + 4), b := .node (N + 7) },
  { op := .or, w := 1, a := .node (N + 8), b := g }]

def Prog.ceilMulFactProg (p : Prog) (k j : Nat) (hk : k < p.nodes.size) (tg a : Arg) : Prog :=
  let w := p.nodes[k].w
  let m := p.nodes[k].b
  { nodes := p.nodes ++ ceilMulFactNodes p.nodes.size k j w (p.widthOf w tg)
      (p.widthOf w a) (p.widthOf w m) tg a m p.goal,
    goal := .node (p.nodes.size + 9) }

def Prog.addCeilMulFact (p : Prog) (k j : Nat) (tg a : Arg) : Prog :=
  if h : k < p.nodes.size then
    if j < p.nodes.size && p.nodes[j]!.w == p.nodes[k].w &&
        tg.before p.nodes.size && a.before p.nodes.size && p.nodes[k].b.before p.nodes.size &&
        p.goal.before p.nodes.size && p.widthOf p.nodes[k].w tg ≤ p.nodes[k].w &&
        p.widthOf p.nodes[k].w a ≤ p.nodes[k].w &&
        p.widthOf p.nodes[k].w p.nodes[k].b ≤ p.nodes[k].w then
      p.ceilMulFactProg k j h tg a
    else p
  else p

/-- Does `p.nodes[j]` multiply `tg` by `m` at width `w` (or vice versa)? Returns `some tg`. -/
def Prog.mulByFactor (p : Prog) (j w : Nat) (m : Arg) : Option Arg :=
  match p.nodes[j]? with
  | some n =>
    if n.op == .mul && n.w == w then
      if n.b == m then some n.a
      else if n.a == m then some n.b
      else none
    else none
  | none => none

def Prog.addCeilMulFactsFor (p : Prog) (k : Nat) (lim : Nat) : Prog :=
  match p.ceilDividend k, p.nodes[k]? with
  | some a, some d =>
    (List.range lim).foldl (fun q j =>
      match q.mulByFactor j d.w d.b with
      | some tg => q.addCeilMulFact k j tg a
      | none => q) p
  | _, _ => p

/-- `p` with the facts of every quotient of a product and every ceil-division. -/
def Prog.withDivFacts (p : Prog) : Prog :=
  let n0 := p.nodes.size
  (List.range n0).foldl (fun q k =>
    let q := (q.addDivFact k false).addDivFact k true
    let q := (q.addCeilDivFact k false).addCeilDivFact k true
    q.addCeilMulFactsFor k n0) p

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

/-! ## Ceil-division soundness -/

/-- `x ≤ m` and `0 < m` give `(x * y + (m - 1)) / m ≤ y`. -/
theorem ceilDiv_le_of_le {x y m : Nat} (hx : x ≤ m) (hm : 0 < m) :
    (x * y + (m - 1)) / m ≤ y := by
  have h1 : x * y + (m - 1) < (y + 1) * m := by
    have hxy : x * y ≤ m * y := Nat.mul_le_mul_right y hx
    rw [Nat.succ_mul, Nat.mul_comm y m]
    omega
  have h2 : (x * y + (m - 1)) / m < y + 1 := (Nat.div_lt_iff_lt_mul hm).mpr h1
  omega

/-- `0 < m` and `tg < (a + (m - 1)) / m` give `tg * m < a`. -/
theorem mul_lt_of_lt_ceilDiv {tg a m : Nat} (hm : 0 < m) (h : tg < (a + (m - 1)) / m) :
    tg * m < a := by
  have h1 : (tg + 1) * m ≤ (a + (m - 1)) / m * m := Nat.mul_le_mul_right m (by omega)
  have h2 : (a + (m - 1)) / m * m ≤ a + (m - 1) := Nat.div_mul_le_self _ _
  rw [Nat.succ_mul] at h1
  omega

theorem Prog.isSubOneOf_ok (p : Prog) (hwf : p.wf = true) (env : Nat → Nat) {w : Nat}
    {m e : Arg} (h : p.isSubOneOf w m e = true)
    (hm : 0 < (m.val (getA (p.vals env)) w).toNat) :
    (e.val (getA (p.vals env)) w).toNat = (m.val (getA (p.vals env)) w).toNat - 1 := by
  unfold Prog.isSubOneOf at h
  cases e with
  | imm v =>
    cases m with
    | imm mv =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      simp only [Arg.toNat_val, Arg.nat]
      exact h.2
    | node _ => cases h
  | node i =>
    dsimp only at h
    cases hn : p.nodes[i]? with
    | none => rw [hn] at h; cases h
    | some n =>
      rw [hn] at h
      dsimp only at h
      have hi : i < p.nodes.size := by
        by_cases hi : i < p.nodes.size
        · exact hi
        · rw [Array.getElem?_eq_none (by omega)] at hn; cases hn
      rw [Array.getElem?_eq_getElem hi] at hn
      cases hn
      split at h
      · rename_i hnw
        have hw : p.nodes[i].w = w := beq_iff_eq.mp hnw
        rw [Arg.val_node, p.vals_eq hwf env i hi]
        have hlt : (m.val (getA (p.vals env)) w).toNat < 2 ^ w := BitVec.isLt _
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
        rcases h with (⟨⟨hop, ha⟩, hb⟩ | ⟨⟨hop, ha⟩, hb⟩) | ⟨⟨hop, hb⟩, ha⟩
        · simp only [Node.sem, hop, ha, hb]
          rw [hw]
          simp only [BitVec.setWidth_eq, BitVec.toNat_sub, Arg.val_imm, BitVec.toNat_ofNat]
          have h1mod : 1 % 2 ^ w = 1 := by
            have : 1 < 2 ^ w := by omega
            exact Nat.mod_eq_of_lt this
          rw [h1mod]
          rw [show 2 ^ w - 1 + (m.val (getA (p.vals env)) w).toNat =
              ((m.val (getA (p.vals env)) w).toNat - 1) + 2 ^ w by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · simp only [Node.sem, hop, ha, hb]
          rw [hw]
          simp only [BitVec.setWidth_eq, BitVec.toNat_add, Arg.val_imm, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega : 2 ^ w - 1 < 2 ^ w)]
          rw [show (m.val (getA (p.vals env)) w).toNat + (2 ^ w - 1) =
              ((m.val (getA (p.vals env)) w).toNat - 1) + 2 ^ w by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · simp only [Node.sem, hop, ha, hb]
          rw [hw]
          simp only [BitVec.setWidth_eq, BitVec.toNat_add, Arg.val_imm, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega : 2 ^ w - 1 < 2 ^ w)]
          rw [show (2 ^ w - 1) + (m.val (getA (p.vals env)) w).toNat =
              ((m.val (getA (p.vals env)) w).toNat - 1) + 2 ^ w by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · cases h

theorem Prog.ceilDividend_ok (p : Prog) (hwf : p.wf = true) (env : Nat → Nat) {k : Nat}
    {a : Arg} (h : p.ceilDividend k = some a) :
    ∃ hk : k < p.nodes.size, p.nodes[k].op = .udiv ∧
      (0 < (p.nodes[k].b.val (getA (p.vals env)) p.nodes[k].w).toNat →
        (p.nodes[k].a.val (getA (p.vals env)) p.nodes[k].w).toNat ≤
          (a.val (getA (p.vals env)) p.nodes[k].w).toNat +
            ((p.nodes[k].b.val (getA (p.vals env)) p.nodes[k].w).toNat - 1)) := by
  unfold Prog.ceilDividend at h
  cases hd : p.nodes[k]? with
  | none => rw [hd] at h; cases h
  | some d =>
    rw [hd] at h
    dsimp only at h
    have hk : k < p.nodes.size := by
      by_cases hk : k < p.nodes.size
      · exact hk
      · rw [Array.getElem?_eq_none (by omega)] at hd; cases hd
    rw [Array.getElem?_eq_getElem hk] at hd
    cases hd
    split at h
    · rename_i hop
      cases hda : p.nodes[k].a with
      | imm _ => rw [hda] at h; cases h
      | node i =>
        rw [hda] at h
        dsimp only at h
        cases hn : p.nodes[i]? with
        | none => rw [hn] at h; cases h
        | some n =>
          rw [hn] at h
          dsimp only at h
          have hi : i < p.nodes.size := by
            by_cases hi : i < p.nodes.size
            · exact hi
            · rw [Array.getElem?_eq_none (by omega)] at hn; cases hn
          rw [Array.getElem?_eq_getElem hi] at hn
          cases hn
          split at h
          · rename_i hand
            simp only [Bool.and_eq_true, beq_iff_eq] at hand
            obtain ⟨hnop, hnw⟩ := hand
            refine ⟨hk, hop, fun hm => ?_⟩
            rw [hda, Arg.val_node, p.vals_eq hwf env i hi]
            simp only [Node.sem, hnop]
            rw [hnw]
            simp only [BitVec.setWidth_eq, BitVec.toNat_add]
            split at h
            · rename_i hsub
              cases h
              rw [p.isSubOneOf_ok hwf env hsub hm]
              exact Nat.mod_le _ _
            · split at h
              · rename_i hsub
                cases h
                rw [p.isSubOneOf_ok hwf env hsub hm, Nat.add_comm]
                exact Nat.mod_le _ _
              · cases h
          · cases h
    · cases h

theorem Prog.ceilFactors_ok (p : Prog) (hwf : p.wf = true) (env : Nat → Nat) {k : Nat}
    {x y : Arg} (h : p.ceilFactors k = some (x, y)) :
    ∃ hk : k < p.nodes.size, p.nodes[k].op = .udiv ∧
      (0 < (p.nodes[k].b.val (getA (p.vals env)) p.nodes[k].w).toNat →
        (p.nodes[k].a.val (getA (p.vals env)) p.nodes[k].w).toNat ≤
          (x.val (getA (p.vals env)) p.nodes[k].w).toNat *
            (y.val (getA (p.vals env)) p.nodes[k].w).toNat +
            ((p.nodes[k].b.val (getA (p.vals env)) p.nodes[k].w).toNat - 1)) := by
  unfold Prog.ceilFactors at h
  cases hd : p.nodes[k]? with
  | none => simp [hd, bind, Option.bind] at h
  | some d =>
    cases hcd : p.ceilDividend k with
    | none => simp [hd, hcd, bind, Option.bind] at h
    | some a =>
      simp only [hd, hcd, bind, Option.bind] at h
      obtain ⟨hk, hop, hdiv⟩ := p.ceilDividend_ok hwf env hcd
      rw [Array.getElem?_eq_getElem hk] at hd
      cases hd
      cases a with
      | imm _ => cases h
      | node i =>
        cases hn : p.nodes[i]? with
        | none => simp [hn] at h
        | some n =>
          simp only [hn] at h
          have hi : i < p.nodes.size := by
            by_cases hi : i < p.nodes.size
            · exact hi
            · rw [Array.getElem?_eq_none (by omega)] at hn; cases hn
          rw [Array.getElem?_eq_getElem hi] at hn
          cases hn
          refine ⟨hk, hop, fun hm => ?_⟩
          have hbound : (Arg.node i |>.val (getA (p.vals env)) p.nodes[k].w).toNat ≤
              (x.val (getA (p.vals env)) p.nodes[k].w).toNat *
                (y.val (getA (p.vals env)) p.nodes[k].w).toNat := by
            rw [Arg.toNat_val]
            change (getA (p.vals env) i).bv.toNat % 2 ^ p.nodes[k].w ≤ _
            refine Nat.le_trans (Nat.mod_le _ _) ?_
            split at h
            · rename_i hz
              cases hna : p.nodes[i].a with
              | imm _ => rw [hna] at h; cases h
              | node j =>
                rw [hna] at h
                rw [p.vals_eq hwf env i hi]
                simp only [Node.sem, hz, hna, BitVec.toNat_setWidth, Arg.val]
                exact Nat.le_trans (Nat.mod_le _ _)
                  (Nat.le_trans (Nat.mod_le _ _) (p.mulOf_ok hwf env h))
            · exact p.mulOf_ok hwf env h
          exact Nat.le_trans (hdiv hm) (Nat.add_le_add_right hbound _)

def Prog.CeilDivOf (p : Prog) (k : Nat) (x y : Arg) : Prop :=
  ∀ env, ∃ hk : k < p.nodes.size, p.nodes[k].op = .udiv ∧
    (0 < (p.nodes[k].b.val (getA (p.vals env)) p.nodes[k].w).toNat →
      (p.nodes[k].a.val (getA (p.vals env)) p.nodes[k].w).toNat ≤
        (x.val (getA (p.vals env)) p.nodes[k].w).toNat *
          (y.val (getA (p.vals env)) p.nodes[k].w).toNat +
          ((p.nodes[k].b.val (getA (p.vals env)) p.nodes[k].w).toNat - 1))

theorem ceilFactNodes_size (N k w ax ay am : Nat) (x y m g : Arg) :
    (ceilFactNodes N k w ax ay am x y m g).size = 9 := rfl

theorem Prog.ceilFactProg_node (p : Prog) (k : Nat) (hk : k < p.nodes.size) (x y : Arg) (t : Nat)
    (h1 : p.nodes.size + t < (p.ceilFactProg k hk x y).nodes.size) (ht : t < 9) :
    (p.ceilFactProg k hk x y).nodes[p.nodes.size + t] =
      (ceilFactNodes p.nodes.size k p.nodes[k].w (p.widthOf p.nodes[k].w x)
        (p.widthOf p.nodes[k].w y) (p.widthOf p.nodes[k].w p.nodes[k].b) x y p.nodes[k].b
        p.goal)[t]'(by rw [ceilFactNodes_size]; exact ht) :=
  getElem_append_add _ _ _ h1 _

theorem Prog.addCeilFact_sound (p : Prog) (k : Nat) (x y : Arg) (hwf : p.wf = true)
    (hd : p.CeilDivOf k x y) :
    (p.addCeilFact k x y).wf = true ∧ ∀ env, (p.addCeilFact k x y).holds env → p.holds env := by
  unfold Prog.addCeilFact
  split
  · rename_i hk
    split
    · rename_i hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      obtain ⟨⟨⟨⟨⟨⟨hx, hy⟩, hm⟩, hg⟩, hwx⟩, hwy⟩, hwm⟩ := hb
      have hqwf : (p.ceilFactProg k hk x y).wf = true := by
        apply Prog.wf_append p _ _ hwf
        · intro t ht
          simp only [ceilFactNodes, List.size_toArray, List.length_cons, List.length_nil] at ht
          match t, ht with
          | 0, _ => exact ⟨Arg.before_mono hx (by omega), rfl, rfl, by
              simp [ceilFactNodes, Node.shapeOK, hwx]⟩
          | 1, _ => exact ⟨Arg.before_mono hy (by omega), rfl, rfl, by
              simp [ceilFactNodes, Node.shapeOK, hwy]⟩
          | 2, _ => exact ⟨Arg.before_mono hm (by omega), rfl, rfl, by
              simp [ceilFactNodes, Node.shapeOK, hwm]⟩
          | 3, _ => exact ⟨by simp [ceilFactNodes, Arg.before_node],
              by simp [ceilFactNodes, Arg.before_node], rfl, rfl⟩
          | 4, _ => exact ⟨by simp [ceilFactNodes, Arg.before_node],
              by simp [ceilFactNodes, Arg.before_node]; omega, rfl, rfl⟩
          | 5, _ => exact ⟨rfl, by simp [ceilFactNodes, Arg.before_node], rfl, rfl⟩
          | 6, _ => exact ⟨by simp [ceilFactNodes, Arg.before_node],
              by simp [ceilFactNodes, Arg.before_node], rfl, rfl⟩
          | 7, _ => exact ⟨by simp [ceilFactNodes, Arg.before_node],
              by simp [ceilFactNodes, Arg.before_node], rfl, rfl⟩
          | 8, _ => exact ⟨by simp [ceilFactNodes, Arg.before_node],
              Arg.before_mono hg (by omega), rfl, rfl⟩
        · simp [ceilFactNodes, Arg.before_node]
      refine ⟨hqwf, fun env hq => ?_⟩
      obtain ⟨_, hop, hdiv⟩ := hd env
      have hold : ∀ (z : Arg), z.before p.nodes.size = true → ∀ w,
          z.val (getA ((p.ceilFactProg k hk x y).vals env)) w = z.val (getA (p.vals env)) w := by
        intro z hz w
        apply Arg.val_congr
        intro j hj
        subst hj
        simp only [Arg.before, decide_eq_true_eq] at hz
        exact p.vals_append _ _ env j hz
      have hsz : (p.ceilFactProg k hk x y).nodes.size = p.nodes.size + 9 := by
        simp only [Prog.ceilFactProg, Array.size_append, ceilFactNodes_size]
      have hval : ∀ t (ht : t < 9) (n : Node),
          (ceilFactNodes p.nodes.size k p.nodes[k].w (p.widthOf p.nodes[k].w x)
            (p.widthOf p.nodes[k].w y) (p.widthOf p.nodes[k].w p.nodes[k].b) x y p.nodes[k].b
            p.goal)[t]'(by rw [ceilFactNodes_size]; exact ht) = n →
          getA ((p.ceilFactProg k hk x y).vals env) (p.nodes.size + t) =
            ⟨n.sem (p.nodes.size + t) env (getA ((p.ceilFactProg k hk x y).vals env))⟩ := by
        intro t ht n hn
        rw [(p.ceilFactProg k hk x y).vals_eq hqwf env (p.nodes.size + t) (by omega),
          Prog.ceilFactProg_node p k hk x y t _ ht, hn]
      have hz : ∀ t (ht : t < 3) (z : Arg), z.before p.nodes.size = true →
          (ceilFactNodes p.nodes.size k p.nodes[k].w (p.widthOf p.nodes[k].w x)
            (p.widthOf p.nodes[k].w y) (p.widthOf p.nodes[k].w p.nodes[k].b) x y p.nodes[k].b
            p.goal)[t]'(by rw [ceilFactNodes_size]; omega) =
            { op := .zext, w := p.nodes[k].w, aw := p.widthOf p.nodes[k].w z, a := z } →
          ((getA ((p.ceilFactProg k hk x y).vals env) (p.nodes.size + t)).bv.setWidth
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
          (ceilFactNodes p.nodes.size k p.nodes[k].w (p.widthOf p.nodes[k].w x)
            (p.widthOf p.nodes[k].w y) (p.widthOf p.nodes[k].w p.nodes[k].b) x y p.nodes[k].b
            p.goal)[t]'(by rw [ceilFactNodes_size]; exact ht) = n →
          ((getA ((p.ceilFactProg k hk x y).vals env) (p.nodes.size + t)).bv.setWidth 1).getLsbD 0 =
          ((n.sem (p.nodes.size + t) env (getA ((p.ceilFactProg k hk x y).vals env))).setWidth 1).getLsbD
            0 := by
        intro t ht n hn
        rw [hval t ht n hn]
      have b3 := hbit 3 (by omega)
        { op := .ule, w := 1, aw := p.nodes[k].w, a := .node p.nodes.size,
          b := .node (p.nodes.size + 2) } rfl
      have b4 := hbit 4 (by omega)
        { op := .ult, w := 1, aw := p.nodes[k].w, a := .node (p.nodes.size + 1), b := .node k } rfl
      have b5 := hbit 5 (by omega)
        { op := .ult, w := 1, aw := p.nodes[k].w, a := .imm 0, b := .node (p.nodes.size + 2) } rfl
      have b6 := hbit 6 (by omega)
        { op := .and, w := 1, a := .node (p.nodes.size + 4), b := .node (p.nodes.size + 5) } rfl
      have b7 := hbit 7 (by omega)
        { op := .and, w := 1, a := .node (p.nodes.size + 3), b := .node (p.nodes.size + 6) } rfl
      have b8 := hbit 8 (by omega)
        { op := .or, w := 1, a := .node (p.nodes.size + 7), b := p.goal } rfl
      simp only [Node.sem, Arg.val_node, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBool,
        BitVec.getLsbD_and, BitVec.getLsbD_or, Nat.zero_lt_one, decide_true,
        Bool.true_and] at b3 b4 b5 b6 b7 b8
      have hq' : ((getA ((p.ceilFactProg k hk x y).vals env) (p.nodes.size + 8)).bv.setWidth 1).getLsbD
          0 = true := hq
      have hk' : getA ((p.ceilFactProg k hk x y).vals env) k = getA (p.vals env) k :=
        p.vals_append _ _ env k hk
      simp only [BitVec.getLsbD_setWidth, Nat.zero_lt_one, decide_true, Bool.true_and] at hq'
      rw [b8, b7, b6, b3, b4, b5, hold p.goal hg, hk'] at hq'
      show (p.goal.val (getA (p.vals env)) 1).getLsbD 0 = true
      cases hG : (p.goal.val (getA (p.vals env)) 1).getLsbD 0
      · exfalso
        rw [hG, Bool.or_false] at hq'
        simp only [Bool.and_eq_true, BitVec.ult, BitVec.ule, decide_eq_true_eq] at hq'
        obtain ⟨hxm, hyq, h0m⟩ := hq'
        rw [zx, zm] at hxm
        rw [zy] at hyq
        rw [zm] at h0m
        have h0 : ((Arg.imm 0).val (getA ((p.ceilFactProg k hk x y).vals env)) p.nodes[k].w).toNat =
            0 := by simp [Arg.val]
        rw [h0] at h0m
        have hMpos : 0 < (p.nodes[k].b.val (getA (p.vals env)) p.nodes[k].w).toNat := by
          rw [Arg.toNat_val]; exact h0m
        have hM : p.nodes[k].b.val (getA (p.vals env)) p.nodes[k].w ≠ 0 := by
          intro hz0
          rw [hz0] at hMpos
          simp at hMpos
        have hdiv' := hdiv hMpos
        rw [BitVec.toNat_setWidth, p.vals_eq hwf env k hk] at hyq
        simp only [Node.sem, hop, BitVec.smtUDiv, hM, ite_false, BitVec.udiv_eq,
          BitVec.toNat_udiv] at hyq
        simp only [Arg.toNat_val] at hdiv' hyq
        have h1 := ceilDiv_le_of_le (y := y.nat (getA (p.vals env)) % 2 ^ p.nodes[k].w) hxm h0m
        have h2 := Nat.div_le_div_right (c := p.nodes[k].b.nat (getA (p.vals env)) % 2 ^ p.nodes[k].w) hdiv'
        have h3 := Nat.mod_le (p.nodes[k].a.nat (getA (p.vals env)) % 2 ^ p.nodes[k].w /
          (p.nodes[k].b.nat (getA (p.vals env)) % 2 ^ p.nodes[k].w)) (2 ^ p.nodes[k].w)
        omega
      · rfl
    · exact ⟨hwf, fun _ h => h⟩
  · exact ⟨hwf, fun _ h => h⟩

theorem Prog.addCeilDivFact_sound (p : Prog) (k : Nat) (swap : Bool) (hwf : p.wf = true) :
    (p.addCeilDivFact k swap).wf = true ∧ ∀ env, (p.addCeilDivFact k swap).holds env → p.holds env := by
  unfold Prog.addCeilDivFact
  split
  · rename_i a b hf
    have hd : p.CeilDivOf k a b := fun env => p.ceilFactors_ok hwf env hf
    cases swap
    · exact p.addCeilFact_sound k a b hwf hd
    · refine p.addCeilFact_sound k b a hwf fun env => ?_
      obtain ⟨hk, hop, hdiv⟩ := hd env
      exact ⟨hk, hop, fun hm => by rw [Nat.mul_comm]; exact hdiv hm⟩
  · exact ⟨hwf, fun _ h => h⟩

theorem ceilMulFactNodes_size (N k j w atg aa am : Nat) (tg a m g : Arg) :
    (ceilMulFactNodes N k j w atg aa am tg a m g).size = 10 := rfl

theorem Prog.ceilMulFactProg_node (p : Prog) (k j : Nat) (hk : k < p.nodes.size) (tg a : Arg)
    (t : Nat) (h1 : p.nodes.size + t < (p.ceilMulFactProg k j hk tg a).nodes.size) (ht : t < 10) :
    (p.ceilMulFactProg k j hk tg a).nodes[p.nodes.size + t] =
      (ceilMulFactNodes p.nodes.size k j p.nodes[k].w (p.widthOf p.nodes[k].w tg)
        (p.widthOf p.nodes[k].w a) (p.widthOf p.nodes[k].w p.nodes[k].b) tg a p.nodes[k].b
        p.goal)[t]'(by rw [ceilMulFactNodes_size]; exact ht) :=
  getElem_append_add _ _ _ h1 _

theorem Prog.mulByFactor_ok (p : Prog) (hwf : p.wf = true) (env : Nat → Nat) {j w : Nat}
    {m tg : Arg} (h : p.mulByFactor j w m = some tg) :
    ∃ hj : j < p.nodes.size, p.nodes[j].w = w ∧
      (getA (p.vals env) j).bv.toNat ≤
        (tg.val (getA (p.vals env)) w).toNat * (m.val (getA (p.vals env)) w).toNat := by
  unfold Prog.mulByFactor at h
  cases hn : p.nodes[j]? with
  | none => rw [hn] at h; cases h
  | some n =>
    rw [hn] at h
    dsimp only at h
    have hj : j < p.nodes.size := by
      by_cases hj : j < p.nodes.size
      · exact hj
      · rw [Array.getElem?_eq_none (by omega)] at hn; cases hn
    rw [Array.getElem?_eq_getElem hj] at hn
    cases hn
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨hop, hw⟩ := hc
      refine ⟨hj, hw, ?_⟩
      rw [p.vals_eq hwf env j hj]
      simp only [Node.sem, hop, BitVec.toNat_mul]
      rw [hw]
      split at h
      · rename_i hb
        cases h; rw [beq_iff_eq.mp hb]; exact Nat.mod_le _ _
      · split at h
        · rename_i ha
          cases h; rw [beq_iff_eq.mp ha, Nat.mul_comm]; exact Nat.mod_le _ _
        · cases h
    · cases h

theorem Prog.addCeilMulFact_sound (p : Prog) (k j : Nat) (tg a : Arg) (hwf : p.wf = true)
    (hcd : p.ceilDividend k = some a)
    (hmul : ∀ env, ∃ hj : j < p.nodes.size, p.nodes[j].w = p.nodes[k]?.elim 0 (·.w) ∧
      (getA (p.vals env) j).bv.toNat ≤
        (tg.val (getA (p.vals env)) (p.nodes[k]?.elim 0 (·.w))).toNat *
          (p.nodes[k]?.elim (.imm 0) (·.b) |>.val (getA (p.vals env)) (p.nodes[k]?.elim 0 (·.w))).toNat) :
    (p.addCeilMulFact k j tg a).wf = true ∧
      ∀ env, (p.addCeilMulFact k j tg a).holds env → p.holds env := by
  unfold Prog.addCeilMulFact
  split
  · rename_i hk
    split
    · rename_i hb
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hj, hjw⟩, htg⟩, ha⟩, hm⟩, hg⟩, hwtg⟩, hwa⟩, hwm⟩ := hb
      have hqwf : (p.ceilMulFactProg k j hk tg a).wf = true := by
        apply Prog.wf_append p _ _ hwf
        · intro t ht
          simp only [ceilMulFactNodes, List.size_toArray, List.length_cons, List.length_nil] at ht
          match t, ht with
          | 0, _ => exact ⟨Arg.before_mono htg (by omega), rfl, rfl, by
              simp [ceilMulFactNodes, Node.shapeOK, hwtg]⟩
          | 1, _ => exact ⟨Arg.before_mono ha (by omega), rfl, rfl, by
              simp [ceilMulFactNodes, Node.shapeOK, hwa]⟩
          | 2, _ => exact ⟨Arg.before_mono hm (by omega), rfl, rfl, by
              simp [ceilMulFactNodes, Node.shapeOK, hwm]⟩
          | 3, _ => exact ⟨by simp [ceilMulFactNodes, Arg.before_node]; omega, rfl, rfl, by
              simp [ceilMulFactNodes, Node.shapeOK]⟩
          | 4, _ => exact ⟨by simp [ceilMulFactNodes, Arg.before_node],
              by simp [ceilMulFactNodes, Arg.before_node]; omega, rfl, rfl⟩
          | 5, _ => exact ⟨by simp [ceilMulFactNodes, Arg.before_node],
              by simp [ceilMulFactNodes, Arg.before_node], rfl, rfl⟩
          | 6, _ => exact ⟨rfl, by simp [ceilMulFactNodes, Arg.before_node], rfl, rfl⟩
          | 7, _ => exact ⟨by simp [ceilMulFactNodes, Arg.before_node],
              by simp [ceilMulFactNodes, Arg.before_node], rfl, rfl⟩
          | 8, _ => exact ⟨by simp [ceilMulFactNodes, Arg.before_node],
              by simp [ceilMulFactNodes, Arg.before_node], rfl, rfl⟩
          | 9, _ => exact ⟨by simp [ceilMulFactNodes, Arg.before_node],
              Arg.before_mono hg (by omega), rfl, rfl⟩
        · simp [ceilMulFactNodes, Arg.before_node]
      refine ⟨hqwf, fun env hq => ?_⟩
      obtain ⟨_, hop, hdiv⟩ := p.ceilDividend_ok hwf env hcd
      obtain ⟨_, _, hjmul⟩ := hmul env
      rw [Array.getElem?_eq_getElem hk] at hjmul
      simp only [Option.elim_some] at hjmul
      have hold : ∀ (z : Arg), z.before p.nodes.size = true → ∀ w,
          z.val (getA ((p.ceilMulFactProg k j hk tg a).vals env)) w = z.val (getA (p.vals env)) w := by
        intro z hz w
        apply Arg.val_congr
        intro r hr
        subst hr
        simp only [Arg.before, decide_eq_true_eq] at hz
        exact p.vals_append _ _ env r hz
      have hsz : (p.ceilMulFactProg k j hk tg a).nodes.size = p.nodes.size + 10 := by
        simp only [Prog.ceilMulFactProg, Array.size_append, ceilMulFactNodes_size]
      have hval : ∀ t (ht : t < 10) (n : Node),
          (ceilMulFactNodes p.nodes.size k j p.nodes[k].w (p.widthOf p.nodes[k].w tg)
            (p.widthOf p.nodes[k].w a) (p.widthOf p.nodes[k].w p.nodes[k].b) tg a p.nodes[k].b
            p.goal)[t]'(by rw [ceilMulFactNodes_size]; exact ht) = n →
          getA ((p.ceilMulFactProg k j hk tg a).vals env) (p.nodes.size + t) =
            ⟨n.sem (p.nodes.size + t) env (getA ((p.ceilMulFactProg k j hk tg a).vals env))⟩ := by
        intro t ht n hn
        rw [(p.ceilMulFactProg k j hk tg a).vals_eq hqwf env (p.nodes.size + t) (by omega),
          Prog.ceilMulFactProg_node p k j hk tg a t _ ht, hn]
      have hz : ∀ t (ht : t < 3) (z : Arg), z.before p.nodes.size = true →
          (ceilMulFactNodes p.nodes.size k j p.nodes[k].w (p.widthOf p.nodes[k].w tg)
            (p.widthOf p.nodes[k].w a) (p.widthOf p.nodes[k].w p.nodes[k].b) tg a p.nodes[k].b
            p.goal)[t]'(by rw [ceilMulFactNodes_size]; omega) =
            { op := .zext, w := p.nodes[k].w, aw := p.widthOf p.nodes[k].w z, a := z } →
          ((getA ((p.ceilMulFactProg k j hk tg a).vals env) (p.nodes.size + t)).bv.setWidth
            p.nodes[k].w).toNat = z.nat (getA (p.vals env)) % 2 ^ p.nodes[k].w := by
        intro t ht z hzb hn
        rw [hval t (by omega) _ hn]
        simp only [Node.sem, BitVec.toNat_setWidth, hold z hzb, Arg.toNat_val, Nat.mod_mod]
        exact p.nat_mod_widthOf hwf env _ z
      have ztg := hz 0 (by omega) tg htg rfl
      rw [Nat.add_zero] at ztg
      have za := hz 1 (by omega) a ha rfl
      have zm := hz 2 (by omega) p.nodes[k].b hm rfl
      have zj : ((getA ((p.ceilMulFactProg k j hk tg a).vals env) (p.nodes.size + 3)).bv.setWidth
          p.nodes[k].w).toNat = (getA (p.vals env) j).bv.toNat % 2 ^ p.nodes[k].w := by
        rw [hval 3 (by omega) { op := .zext, w := p.nodes[k].w, aw := p.nodes[k].w, a := .node j } rfl]
        have hj' : getA ((p.ceilMulFactProg k j hk tg a).vals env) j = getA (p.vals env) j :=
          p.vals_append _ _ env j hj
        simp only [Node.sem, Arg.val_node, BitVec.toNat_setWidth, Nat.mod_mod]
        rw [hj']
      have hbit : ∀ t (ht : t < 10) (n : Node),
          (ceilMulFactNodes p.nodes.size k j p.nodes[k].w (p.widthOf p.nodes[k].w tg)
            (p.widthOf p.nodes[k].w a) (p.widthOf p.nodes[k].w p.nodes[k].b) tg a p.nodes[k].b
            p.goal)[t]'(by rw [ceilMulFactNodes_size]; exact ht) = n →
          ((getA ((p.ceilMulFactProg k j hk tg a).vals env) (p.nodes.size + t)).bv.setWidth 1).getLsbD 0 =
          ((n.sem (p.nodes.size + t) env (getA ((p.ceilMulFactProg k j hk tg a).vals env))).setWidth 1).getLsbD
            0 := by
        intro t ht n hn
        rw [hval t ht n hn]
      have b4 := hbit 4 (by omega)
        { op := .ult, w := 1, aw := p.nodes[k].w, a := .node p.nodes.size, b := .node k } rfl
      have b5 := hbit 5 (by omega)
        { op := .ule, w := 1, aw := p.nodes[k].w, a := .node (p.nodes.size + 1),
          b := .node (p.nodes.size + 3) } rfl
      have b6 := hbit 6 (by omega)
        { op := .ult, w := 1, aw := p.nodes[k].w, a := .imm 0, b := .node (p.nodes.size + 2) } rfl
      have b7 := hbit 7 (by omega)
        { op := .and, w := 1, a := .node (p.nodes.size + 5), b := .node (p.nodes.size + 6) } rfl
      have b8 := hbit 8 (by omega)
        { op := .and, w := 1, a := .node (p.nodes.size + 4), b := .node (p.nodes.size + 7) } rfl
      have b9 := hbit 9 (by omega)
        { op := .or, w := 1, a := .node (p.nodes.size + 8), b := p.goal } rfl
      simp only [Node.sem, Arg.val_node, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBool,
        BitVec.getLsbD_and, BitVec.getLsbD_or, Nat.zero_lt_one, decide_true,
        Bool.true_and] at b4 b5 b6 b7 b8 b9
      have hq' : ((getA ((p.ceilMulFactProg k j hk tg a).vals env) (p.nodes.size + 9)).bv.setWidth 1).getLsbD
          0 = true := hq
      have hk' : getA ((p.ceilMulFactProg k j hk tg a).vals env) k = getA (p.vals env) k :=
        p.vals_append _ _ env k hk
      simp only [BitVec.getLsbD_setWidth, Nat.zero_lt_one, decide_true, Bool.true_and] at hq'
      rw [b9, b8, b7, b4, b5, b6, hold p.goal hg, hk'] at hq'
      show (p.goal.val (getA (p.vals env)) 1).getLsbD 0 = true
      cases hG : (p.goal.val (getA (p.vals env)) 1).getLsbD 0
      · exfalso
        rw [hG, Bool.or_false] at hq'
        simp only [Bool.and_eq_true, BitVec.ult, BitVec.ule, decide_eq_true_eq] at hq'
        obtain ⟨htgq, haj, h0m⟩ := hq'
        rw [ztg] at htgq
        rw [za, zj] at haj
        rw [zm] at h0m
        have h0 : ((Arg.imm 0).val (getA ((p.ceilMulFactProg k j hk tg a).vals env)) p.nodes[k].w).toNat =
            0 := by simp [Arg.val]
        rw [h0] at h0m
        have hMpos : 0 < (p.nodes[k].b.val (getA (p.vals env)) p.nodes[k].w).toNat := by
          rw [Arg.toNat_val]; exact h0m
        have hM : p.nodes[k].b.val (getA (p.vals env)) p.nodes[k].w ≠ 0 := by
          intro hz0; rw [hz0] at hMpos; simp at hMpos
        have hdiv' := hdiv hMpos
        rw [BitVec.toNat_setWidth, p.vals_eq hwf env k hk] at htgq
        simp only [Node.sem, hop, BitVec.smtUDiv, hM, ite_false, BitVec.udiv_eq,
          BitVec.toNat_udiv] at htgq
        simp only [Arg.toNat_val] at hdiv' htgq hjmul
        have h1 := Nat.div_le_div_right (c := p.nodes[k].b.nat (getA (p.vals env)) % 2 ^ p.nodes[k].w) hdiv'
        have h2 := Nat.mod_le (p.nodes[k].a.nat (getA (p.vals env)) % 2 ^ p.nodes[k].w /
          (p.nodes[k].b.nat (getA (p.vals env)) % 2 ^ p.nodes[k].w)) (2 ^ p.nodes[k].w)
        have h3 : tg.nat (getA (p.vals env)) % 2 ^ p.nodes[k].w <
            (a.nat (getA (p.vals env)) % 2 ^ p.nodes[k].w +
              (p.nodes[k].b.nat (getA (p.vals env)) % 2 ^ p.nodes[k].w - 1)) /
              (p.nodes[k].b.nat (getA (p.vals env)) % 2 ^ p.nodes[k].w) := by omega
        have h4 := mul_lt_of_lt_ceilDiv h0m h3
        have h5 := Nat.mod_le (getA (p.vals env) j).bv.toNat (2 ^ p.nodes[k].w)
        omega
      · rfl
    · exact ⟨hwf, fun _ h => h⟩
  · exact ⟨hwf, fun _ h => h⟩

theorem Prog.addCeilMulFactsFor_sound (p : Prog) (k lim : Nat) (hwf : p.wf = true) :
    (p.addCeilMulFactsFor k lim).wf = true ∧
      ∀ env, (p.addCeilMulFactsFor k lim).holds env → p.holds env := by
  unfold Prog.addCeilMulFactsFor
  cases hcd : p.ceilDividend k with
  | none => exact ⟨hwf, fun _ h => h⟩
  | some a =>
    cases hd : p.nodes[k]? with
    | none => exact ⟨hwf, fun _ h => h⟩
    | some d =>
      dsimp only
      have hstep : ∀ (l : List Nat) (q : Prog), q.wf = true →
          q.ceilDividend k = some a → q.nodes[k]? = some d →
          (l.foldl (fun q j => match q.mulByFactor j d.w d.b with
            | some tg => q.addCeilMulFact k j tg a
            | none => q) q).wf = true ∧
          ∀ env, (l.foldl (fun q j => match q.mulByFactor j d.w d.b with
            | some tg => q.addCeilMulFact k j tg a
            | none => q) q).holds env → q.holds env := by
        intro l
        induction l with
        | nil => intro q hq _ _; exact ⟨hq, fun _ h => h⟩
        | cons j l ih =>
          intro q hq hcdq hdq
          simp only [List.foldl_cons]
          cases hm : q.mulByFactor j d.w d.b with
          | none => exact ih q hq hcdq hdq
          | some tg =>
            have hmul : ∀ env, ∃ hj : j < q.nodes.size, q.nodes[j].w = q.nodes[k]?.elim 0 (·.w) ∧
                (getA (q.vals env) j).bv.toNat ≤
                  (tg.val (getA (q.vals env)) (q.nodes[k]?.elim 0 (·.w))).toNat *
                    (q.nodes[k]?.elim (.imm 0) (·.b) |>.val (getA (q.vals env))
                      (q.nodes[k]?.elim 0 (·.w))).toNat := fun env => by
              rw [hdq]; simp only [Option.elim_some]
              exact q.mulByFactor_ok hq env hm
            obtain ⟨hw1, hh1⟩ := q.addCeilMulFact_sound k j tg a hq hcdq hmul
            have hpres : ∀ (i : Nat), i < q.nodes.size →
                (q.addCeilMulFact k j tg a).nodes[i]? = q.nodes[i]? := by
              intro i hi
              unfold Prog.addCeilMulFact
              split
              · split
                · simp only [Prog.ceilMulFactProg, Array.getElem?_append_left hi]
                · rfl
              · rfl
            have hk : k < q.nodes.size := by
              by_cases hk : k < q.nodes.size
              · exact hk
              · rw [Array.getElem?_eq_none (by omega)] at hdq; cases hdq
            have hdq' : (q.addCeilMulFact k j tg a).nodes[k]? = some d := by
              rw [hpres k hk, hdq]
            have hcdq' : (q.addCeilMulFact k j tg a).ceilDividend k = some a := by
              unfold Prog.ceilDividend at hcdq ⊢
              rw [hdq']
              rw [hdq] at hcdq
              dsimp only at hcdq ⊢
              split at hcdq <;> try cases hcdq
              · rename_i hop
                simp only [hop, ↓reduceIte]
                cases hda : d.a with
                | imm _ => rw [hda] at hcdq; cases hcdq
                | node i =>
                  rw [hda] at hcdq
                  dsimp only at hcdq ⊢
                  cases hni : q.nodes[i]? with
                  | none => rw [hni] at hcdq; cases hcdq
                  | some n =>
                    have hi : i < q.nodes.size := by
                      by_cases hi : i < q.nodes.size
                      · exact hi
                      · rw [Array.getElem?_eq_none (by omega)] at hni; cases hni
                    rw [hpres i hi, hni]
                    rw [hni] at hcdq
                    dsimp only at hcdq ⊢
                    split at hcdq <;> try cases hcdq
                    · rename_i hand
                      simp only [hand, ↓reduceIte]
                      have hlt := q.wf_node hq i hi
                      rw [Array.getElem?_eq_getElem hi] at hni; cases hni
                      have hsubA : (q.addCeilMulFact k j tg a).isSubOneOf d.w d.b q.nodes[i].a =
                          q.isSubOneOf d.w d.b q.nodes[i].a := by
                        unfold Prog.isSubOneOf
                        cases hna : q.nodes[i].a with
                        | imm _ => rfl
                        | node r =>
                          dsimp only
                          have hr : r < i := by
                            have := hlt.1; rw [hna] at this; simpa [Arg.before] using this
                          rw [hpres r (by omega)]
                      have hsubB : (q.addCeilMulFact k j tg a).isSubOneOf d.w d.b q.nodes[i].b =
                          q.isSubOneOf d.w d.b q.nodes[i].b := by
                        unfold Prog.isSubOneOf
                        cases hnb : q.nodes[i].b with
                        | imm _ => rfl
                        | node r =>
                          dsimp only
                          have hr : r < i := by
                            have := hlt.2.1; rw [hnb] at this; simpa [Arg.before] using this
                          rw [hpres r (by omega)]
                      rw [hsubB, hsubA]; exact hcdq
            obtain ⟨hw2, hh2⟩ := ih _ hw1 hcdq' hdq'
            exact ⟨hw2, fun env h => hh1 env (hh2 env h)⟩
      exact hstep (List.range lim) p hwf hcd hd

theorem Prog.foldl_divFacts_sound (l : List Nat) (lim : Nat) (p : Prog) (hwf : p.wf = true) :
    (l.foldl (fun q k =>
      let q := (q.addDivFact k false).addDivFact k true
      let q := (q.addCeilDivFact k false).addCeilDivFact k true
      q.addCeilMulFactsFor k lim) p).wf = true ∧
      ∀ env, (l.foldl (fun q k =>
        let q := (q.addDivFact k false).addDivFact k true
        let q := (q.addCeilDivFact k false).addCeilDivFact k true
        q.addCeilMulFactsFor k lim) p).holds env →
        p.holds env := by
  induction l generalizing p with
  | nil => exact ⟨hwf, fun _ h => h⟩
  | cons k l ih =>
    obtain ⟨w1, h1⟩ := p.addDivFact_sound k false hwf
    obtain ⟨w2, h2⟩ := (p.addDivFact k false).addDivFact_sound k true w1
    obtain ⟨w3, h3⟩ := ((p.addDivFact k false).addDivFact k true).addCeilDivFact_sound k false w2
    obtain ⟨w4, h4⟩ := (((p.addDivFact k false).addDivFact k true).addCeilDivFact k false).addCeilDivFact_sound k true w3
    obtain ⟨w5, h5⟩ := ((((p.addDivFact k false).addDivFact k true).addCeilDivFact k false).addCeilDivFact k true).addCeilMulFactsFor_sound k lim w4
    obtain ⟨w6, h6⟩ := ih _ w5
    exact ⟨w6, fun env h => h1 env (h2 env (h3 env (h4 env (h5 env (h6 env h)))))⟩

/-- `symbcheck`'s `valid` for `p.withDivFacts` is one for `p`: the program with the facts is well
formed, and its goal holding for every environment gives `p`'s. -/
theorem Prog.holds_of_withDivFacts (p : Prog) (hwf : p.wf = true) :
    p.withDivFacts.wf = true ∧ ∀ env, p.withDivFacts.holds env → p.holds env :=
  Prog.foldl_divFacts_sound _ p.nodes.size p hwf

/-- `symbcheck`'s `valid`: Lean's LRAT checker accepted a proof for the CNF of the simplified
encoding of `p` with the facts, so the goal of `p` holds for every environment. -/
theorem Prog.holds_of_check_divFacts (p : Prog) (hwf : p.wf = true)
    (proof : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (h : Std.Tactic.BVDecide.LRAT.check proof p.withDivFacts.cnfS = true) : ∀ env, p.holds env := by
  obtain ⟨hw, hh⟩ := p.holds_of_withDivFacts hwf
  exact fun env => hh env (holds_of_check_simp _ hw proof h env)

end AIRLean.Symb
