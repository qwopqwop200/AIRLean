import AIRLean.Symb.SimpDefs

/-!
# Runtime quotient-of-product and ceil-division fact definitions (`Symb/DivFactDefs.lean`)

Runtime definitions for `Prog.withDivFacts` and its helper passes (`Prog.addDivFact`,
`Prog.addCeilDivFact`, `Prog.addCeilMulFactsFor`), decoupled from the soundness proofs in
`AIRLean.Symb.DivFact`.
-/

namespace AIRLean.Symb

/-- An operand's value as a natural number, before it is read at a width. -/
def Arg.nat (get : Nat → PBV) : Arg → Nat
  | .node i => (get i).bv.toNat
  | .imm v => v

/-- The operands of `mul` node `i` if it is at most `w` bits wide. -/
def Prog.mulOf (p : Prog) (i w : Nat) : Option (Arg × Arg) :=
  match p.nodes[i]? with
  | some n => if n.op = .mul ∧ n.w ≤ w then some (n.a, n.b) else none
  | none => none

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

end AIRLean.Symb
