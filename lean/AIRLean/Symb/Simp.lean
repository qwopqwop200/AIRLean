import AIRLean.Symb.Encode
import AIRLean.Symb.Poly
import Std.Data.HashMap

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
    (h : ∀ j, a = .node j → get j = get' j) : a.val get w = a.val get' w := by
  cases a with
  | node j => simp only [Arg.val]; rw [h j rfl]
  | imm v => rfl

/-- A node with other operands that have the same values has the same value. -/
theorem Node.sem_args (n : Node) (a b c : Arg) (k : Nat) (env : Nat → Nat) (get get' : Nat → PBV)
    (ha : ∀ w, a.val get' w = n.a.val get w) (hb : ∀ w, b.val get' w = n.b.val get w)
    (hc : ∀ w, c.val get' w = n.c.val get w) :
    ({ n with a, b, c } : Node).sem k env get' = n.sem k env get := by
  obtain ⟨op, w, aw, a0, b0, c0⟩ := n
  simp only [Node.sem, ha, hb, hc]

theorem Node.sem_index (n : Node) (h : n.op ≠ .var) (k k' : Nat) (env : Nat → Nat)
    (get : Nat → PBV) : n.sem k env get = n.sem k' env get := by
  obtain ⟨op, w, aw, a, b, c⟩ := n
  cases op <;> simp_all [Node.sem]

theorem Prog.wf_node (p : Prog) (hwf : p.wf = true) (k : Nat) (hk : k < p.nodes.size) :
    p.nodes[k].a.before k = true ∧ p.nodes[k].b.before k = true ∧
    p.nodes[k].c.before k = true ∧ p.nodes[k].shapeOK = true := by
  simp only [Prog.wf, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hwf
  have := hwf.1 k hk
  simp only [getElem!_pos p.nodes k hk] at this
  exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩

theorem Prog.wf_goal (p : Prog) (hwf : p.wf = true) : p.goal.before p.nodes.size = true := by
  simp only [Prog.wf, Bool.and_eq_true] at hwf
  exact hwf.2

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

/-! ## The simplifier -/

/-- The representative of an operand. -/
def Arg.rep (reps : Array Arg) : Arg → Arg
  | .node i => reps.getD i (.node i)
  | .imm v => .imm v

def Arg.isImm : Arg → Bool
  | .imm _ => true
  | .node _ => false

/-- A fixed order on operands: nodes by number, then immediates. -/
def Arg.lt : Arg → Arg → Bool
  | .node i, .node j => i < j
  | .node _, .imm _ => true
  | .imm _, .node _ => false
  | .imm u, .imm v => u < v

/-- An immediate equal to `v` at width `w`. -/
def Arg.immIs (w v : Nat) : Arg → Bool
  | .imm u => u % 2 ^ w == v % 2 ^ w
  | .node _ => false

def Node.mapArgs (f : Arg → Arg) (n : Node) : Node := { n with a := f n.a, b := f n.b, c := f n.c }

def Node.comm (n : Node) : Bool :=
  match n.op with
  | .add | .mul | .and | .or | .xor | .eq => true
  | _ => false

/-- The operands of a commutative operation in the order of `Arg.lt`. -/
def Node.canon (n : Node) : Node :=
  let s := n.comm && n.b.lt n.a
  { n with a := if s then n.b else n.a, b := if s then n.a else n.b }

/-- An operand or an immediate with the node's value, by a local identity. -/
def Node.rule (m : Node) : Option Arg :=
  let z := m.b.immIs m.w 0
  let ones := m.b.immIs m.w (2 ^ m.w - 1)
  let same := m.a == m.b
  match m.op with
  | .add | .shl | .lshr | .ashr => if z then some m.a else none
  | .sub | .xor => if z then some m.a else if same then some (.imm 0) else none
  | .or => if z then some m.a else if ones then some m.b else if same then some m.a else none
  | .and => if z then some m.b else if ones then some m.a else if same then some m.a else none
  | .mul => if z then some m.b else if m.b.immIs m.w 1 then some m.a else none
  | .ite =>
    match m.c with
    | .imm v => some (if v % 2 = 1 then m.a else m.b)
    | .node _ => if same then some m.a else none
  | .eq | .ule | .sle => if same && m.w == 1 then some (.imm 1) else none
  | .ult | .slt => if same then some (.imm 0) else none
  | .zext => if m.aw == m.w then some m.a else none
  | _ => none

/-- `a` read at width `w` as a representative: an immediate, or a node of width `w`
(`wOf` gives the widths of nodes). -/
def asRep (wOf : Nat → Nat) (w : Nat) : Arg → Option Arg
  | .imm v => some (.imm (v % 2 ^ w))
  | .node j => if wOf j = w then some (.node j) else none

structure SState where
  reps : Array Arg := #[]
  mapped : Array Node := #[]
  cse : Std.HashMap Node Nat := {}
  /-- the polynomial of each node at its width (the node itself as an atom by default) -/
  polys : Array Poly := #[]
  /-- a hint: a node with this width and normalised polynomial -/
  pmap : Std.HashMap (Nat × Poly) Nat := {}

/-- Atom `j` of a polynomial at width `w`: node `j` read at `w`. -/
def atomV (get : Nat → PBV) (w j : Nat) : BitVec w := (Arg.node j).val get w

/-- The polynomial of an operand read at width `w`. -/
def argPoly (polys : Array Poly) (wOf : Nat → Nat) (w : Nat) : Arg → Poly
  | .imm v => Poly.const w v
  | .node j => if wOf j = w then polys.getD j (Poly.atom j) else Poly.atom j

def Node.poly (f : Arg → Poly) (m : Node) : Option Poly :=
  match m.op with
  | .add => some (f m.a ++ f m.b)
  | .sub => some (f m.a ++ Poly.neg m.w (f m.b))
  | .mul => some (Poly.mul (f m.a) (f m.b))
  | .neg => some (Poly.neg m.w (f m.a))
  | _ => none

def Poly.size (P : Poly) : Nat := P.foldl (fun s m => s + m.2.length + 1) 0

/-- The normalised polynomial of `m`, if it is an arithmetic node and the polynomial small. -/
def SState.polyOf (st : SState) (wOf : Nat → Nat) (m : Node) : Option Poly :=
  ((m.poly (argPoly st.polys wOf m.w)).map (Poly.norm m.w)).filter fun P => P.size ≤ 256

def Poly.constOf? : Poly → Option Nat
  | [] => some 0
  | [(c, [])] => some c
  | _ => none

/-- The node that may have polynomial `P`: the single atom, or the hint of `pmap`. -/
def SState.polyCand (st : SState) (k w : Nat) (P : Poly) : Nat :=
  match P with
  | [(1, [j])] => j
  | _ => st.pmap.getD (w, P) k

/-- An immediate or earlier node of width `w` with polynomial `P` (checked, not trusted). -/
def SState.polyRep (st : SState) (wOf : Nat → Nat) (k w : Nat) (P : Poly) : Option Arg :=
  match P.constOf? with
  | some c => some (.imm (c % 2 ^ w))
  | none =>
    if st.polyCand k w P < k ∧ wOf (st.polyCand k w P) = w ∧
        (P = Poly.atom (st.polyCand k w P) ∨
          st.polys.getD (st.polyCand k w P) (Poly.atom (st.polyCand k w P)) = P) then
      some (.node (st.polyCand k w P))
    else none

/-- The representative of node `k` whose operands, replaced by their representatives, give `m`
(`P` its polynomial). -/
def SState.pick (st : SState) (wOf : Nat → Nat) (k : Nat) (m : Node) (P : Option Poly) : Arg :=
  if m.op = .var then .node k
  else if m.a.isImm && m.b.isImm && m.c.isImm then
    .imm (m.sem k (fun _ => 0) (fun _ => ⟨0#0⟩)).toNat
  else match m.rule.bind (asRep wOf m.w) with
    | some r => r
    | none =>
      match P.bind (st.polyRep wOf k m.w) with
      | some r => r
      | none =>
        match st.cse[m]? with
        | some j => if j < k ∧ st.mapped[j]? = some m then .node j else .node k
        | none => .node k

def SState.step (wOf : Nat → Nat) (st : SState) (n : Node) : SState :=
  let k := st.reps.size
  let m := (n.mapArgs (Arg.rep st.reps)).canon
  let P := st.polyOf wOf m
  let r := st.pick wOf k m P
  { reps := st.reps.push r, mapped := st.mapped.push m,
    cse := if r = .node k then st.cse.insert m k else st.cse,
    polys := st.polys.push (P.getD (Poly.atom k)),
    pmap := match P with
      | some P => if r = .node k then st.pmap.insert (m.w, P) k else st.pmap
      | none => st.pmap }

def Prog.simp (p : Prog) : SState :=
  p.nodes.foldl (SState.step fun j => p.nodes[j]!.w) {}

/-- `Prog.encode` over the representatives; the constraints of replaced nodes are left out. -/
def Prog.encodeS (p : Prog) (st : SState) : L :=
  .gate .and (.not (.literal (.getLsbD ((p.goal.rep st.reps).expr 1) 0)))
    (conj (fun k => if st.reps.getD k (.node k) = .node k then (st.mapped.getD k default).constraint k
                    else .const true) 0 p.nodes.size)

def Prog.cnfOf (p : Prog) (st : SState) : CNF Nat := AIG.toCNF (p.encodeS st).bitblast.relabelNat

def Prog.cnfS (p : Prog) : CNF Nat := p.cnfOf p.simp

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
  all_goals subst_vars; simp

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
    a.before k = true := by
  cases a <;> simp_all [Arg.before]; omega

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

/-- What the simplifier records for node `i` (representative `r`, node over representatives `m`),
under the node values of `env`. -/
structure Good (p : Prog) (env : Nat → Nat) (i : Nat) (r : Arg) (m : Node) : Prop where
  rep : ∀ w, r.val (getA (p.vals env)) w = (Arg.node i).val (getA (p.vals env)) w
  rep_before : r.before (i + 1) = true
  op : m.op = p.nodes[i]!.op
  w : m.w = p.nodes[i]!.w
  aw : m.aw = p.nodes[i]!.aw
  a : m.a.before i = true
  b : m.b.before i = true
  c : m.c.before i = true
  sem : (⟨m.sem i env (getA (p.vals env))⟩ : PBV) = getA (p.vals env) i

def Inv (p : Prog) (env : Nat → Nat) (k : Nat) (st : SState) : Prop :=
  st.reps.size = k ∧ st.mapped.size = k ∧
    (∀ i, i < k → Good p env i (st.reps.getD i (.node i)) (st.mapped.getD i default)) ∧
    st.polys.size = k ∧
    ∀ i, i < k → (Arg.node i).val (getA (p.vals env)) (p.nodes[i]!.w) =
      Poly.eval (atomV (getA (p.vals env)) p.nodes[i]!.w) (st.polys.getD i (Poly.atom i))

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

theorem Inv.step {p : Prog} (hwf : p.wf = true) {env : Nat → Nat} {k : Nat} {st : SState}
    (hinv : Inv p env k st) (hk : k < p.nodes.size) :
    Inv p env (k + 1) (st.step (fun j => p.nodes[j]!.w) p.nodes[k]) := by
  have hinv' := hinv
  obtain ⟨hr, hm, hold, hps, hpoly⟩ := hinv
  let n := p.nodes[k]
  let m := (n.mapArgs (Arg.rep st.reps)).canon
  let wOf : Nat → Nat := fun j => p.nodes[j]!.w
  have hn : p.nodes[k]! = n := getElem!_pos p.nodes k hk
  obtain ⟨wa, wb, wc, -⟩ := p.wf_node hwf k hk
  obtain ⟨ra, ra'⟩ := Inv.rep hinv' n.a wa
  obtain ⟨rb, rb'⟩ := Inv.rep hinv' n.b wb
  obtain ⟨rc, rc'⟩ := Inv.rep hinv' n.c wc
  have fab := (n.mapArgs (Arg.rep st.reps)).canon_ab
  have hsem : m.sem k env (getA (p.vals env)) = n.sem k env (getA (p.vals env)) := by
    simp only [m, Node.sem_canon, Node.mapArgs]
    exact Node.sem_args n _ _ _ k env (getA (p.vals env)) (getA (p.vals env)) ra rb rc
  have hval : (⟨m.sem k env (getA (p.vals env))⟩ : PBV) = (getA (p.vals env)) k := by
    rw [hsem]; exact (p.vals_eq hwf env k hk).symm
  have hma : m.a.before k = true ∧ m.b.before k = true := by
    rcases fab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by simp only [m]; rw [h1]; exact ra', by simp only [m]; rw [h2]; exact rb'⟩
    · exact ⟨by simp only [m]; rw [h1]; exact rb', by simp only [m]; rw [h2]; exact ra'⟩
  have hmc : m.c.before k = true := rc'
  have hnode : ∀ j, j < k → ((getA (p.vals env)) j).w = p.nodes[j]!.w := by
    intro j hj
    rw [getElem!_pos p.nodes j (by omega)]
    exact p.width_eq hwf env j (by omega)
  have hP : ∀ P, st.polyOf wOf m = some P →
      Poly.eval (atomV (getA (p.vals env)) m.w) P = m.sem k env (getA (p.vals env)) :=
    fun P h => SState.polyOf_ok h hpoly hma.1 hma.2 k env
  have good : Good p env k (st.pick wOf k m (st.polyOf wOf m)) m := by
    refine ⟨?_, ?_, by rw [hn]; rfl, by rw [hn]; rfl, by rw [hn]; rfl, hma.1, hma.2, hmc, hval⟩
    · -- the representative has the node's value
      intro w'
      unfold SState.pick
      split
      · rfl
      split
      · next hop himm =>
        simp only [Bool.and_eq_true] at himm
        simp only [Arg.val]
        rw [← hval, Node.sem_imm m hop himm.1.1 himm.1.2 himm.2 k (fun _ => 0) env _
          (getA (p.vals env)), BitVec.ofNat_toNat]
      split
      · next hop _ r hr =>
        obtain ⟨r0, h0, h1⟩ := Option.bind_eq_some_iff.mp hr
        have hw : ∀ j, r0 = .node j → ((getA (p.vals env)) j).w = p.nodes[j]!.w := by
          intro j hj
          apply hnode
          rcases Node.rule_mem h0 with h | h | h <;> subst hj
          · have := hma.1; rw [← h] at this; simpa [Arg.before] using this
          · have := hma.2; rw [← h] at this; simpa [Arg.before] using this
          · simp [Arg.isImm] at h
        rw [asRep_ok h1 (getA (p.vals env)) hw w', ← Node.rule_ok h0 k env (getA (p.vals env))]
        simp only [Arg.val]
        rw [← hval]
      split
      · next r hr =>
        obtain ⟨P, hP0, h1⟩ := Option.bind_eq_some_iff.mp hr
        rw [(SState.polyRep_ok h1 hpoly hnode (hP P hP0)).1 w']
        simp only [Arg.val]
        rw [← hval]
      split
      · split
        · next j _ hj =>
          obtain ⟨hjk, hmj⟩ := hj
          have g := hold j hjk
          have hmj' : st.mapped.getD j default = m := by
            simp [Array.getD_eq_getD_getElem?, hmj]
          rw [hmj'] at g
          simp only [Arg.val]
          rw [← g.sem, ← hval, Node.sem_index m (by assumption) j k env (getA (p.vals env))]
        · rfl
      · rfl
    · -- it is this node or an earlier one
      unfold SState.pick
      split
      · simp [Arg.before]
      split
      · rfl
      split
      · next hop _ r hr =>
        obtain ⟨r0, h0, h1⟩ := Option.bind_eq_some_iff.mp hr
        have : r0.before k = true := by
          rcases Node.rule_mem h0 with h | h | h
          · rw [h]; exact hma.1
          · rw [h]; exact hma.2
          · cases r0 <;> simp_all [Arg.isImm, Arg.before]
        exact Arg.before_mono (asRep_before h1 this) (by omega)
      split
      · next r hr =>
        obtain ⟨P, hP0, h1⟩ := Option.bind_eq_some_iff.mp hr
        exact Arg.before_mono (SState.polyRep_ok h1 hpoly hnode (hP P hP0)).2 (by omega)
      split
      · split
        · next j _ hj => simp [Arg.before]; omega
        · simp [Arg.before]
      · simp [Arg.before]
  refine ⟨by simp [SState.step, hr], by simp [SState.step, hm, hr], ?_,
    by simp [SState.step, hps, hr], ?_⟩
  · intro i hi
    simp only [SState.step]
    by_cases hik : i < k
    · rw [getD_push_lt (by omega), getD_push_lt (by omega)]
      exact hold i hik
    · have : i = k := by omega
      subst this
      rw [getD_push_eq hr, getD_push_eq hm, hr]
      exact good
  · intro i hi
    simp only [SState.step]
    by_cases hik : i < k
    · rw [getD_push_lt (by omega)]
      exact hpoly i hik
    · have : i = k := by omega
      subst this
      rw [getD_push_eq hps, hr]
      have hw : p.nodes[i]!.w = m.w := by rw [hn]; rfl
      change _ = Poly.eval _ ((st.polyOf wOf m).getD _)
      cases hPk : st.polyOf wOf m with
      | none => simp only [Option.getD_none, Poly.eval_atom]; rfl
      | some P =>
        simp only [Option.getD_some]
        rw [hw, hP P hPk]
        simp only [Arg.val]
        rw [← hval]
        simp

theorem Prog.simp_inv (p : Prog) (hwf : p.wf = true) (env : Nat → Nat) :
    Inv p env p.nodes.size p.simp := by
  apply Array.foldl_induction (motive := fun k st => Inv p env k st)
  · exact ⟨rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i), rfl,
      fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  · intro i st h
    exact Inv.step hwf h i.2

/-- If the simplified encoding is unsatisfiable, the goal holds for every environment. -/
theorem holds_of_unsat_simp (p : Prog) (hwf : p.wf = true) (h : (p.encodeS p.simp).Unsat) :
    ∀ env, p.holds env := by
  intro env
  have hinv := p.simp_inv hwf env
  obtain ⟨hr, hm, hgood, -⟩ := hinv
  let V := p.vals env
  let ρ : BVExpr.Assignment := lin (getA V) 0 p.nodes.size
  have hρ : ∀ i, i ≤ p.nodes.size → ρ.get i = getA V i := fun i hi =>
    lin_get (getA V) _ 0 i (Nat.zero_le _) (by omega)
  have hcons : ∀ k, 0 ≤ k → k < 0 + p.nodes.size →
      (if p.simp.reps.getD k (.node k) = .node k then (p.simp.mapped.getD k default).constraint k
        else .const true).eval ρ = true := by
    intro k _ hk
    simp only [Nat.zero_add] at hk
    split
    · have g := hgood k hk
      have harg : ∀ (x : Arg), x.before k = true → ∀ j, x = .node j → ρ.get j = getA V j := by
        intro x hx j hj
        subst hj
        simp only [Arg.before, decide_eq_true_eq] at hx
        exact hρ j (by omega)
      apply Node.constraint_ok _ k env (getA V) ρ _ (harg _ g.a) (harg _ g.b) (harg _ g.c)
      · rw [Node.shapeOK_eq g.op g.w g.aw, getElem!_pos p.nodes k hk]
        exact (p.wf_node hwf k hk).2.2.2
      · rw [hρ k (by omega)]; exact g.sem.symm
    · rfl
  have hgoal := p.wf_goal hwf
  obtain ⟨hgv, hgb⟩ := Inv.rep (p.simp_inv hwf env) p.goal hgoal
  have hgoalv : ((p.goal.rep p.simp.reps).expr 1).eval ρ = p.goal.val (getA V) 1 := by
    rw [Arg.eval_expr _ _ (getA V) ρ (fun j hj => by
      rw [hj] at hgb; simp only [Arg.before, decide_eq_true_eq] at hgb; exact hρ j (by omega))]
    exact hgv 1
  have := h ρ
  simp only [Prog.encodeS, BVLogicalExpr.eval_gate, BVLogicalExpr.eval_not,
    BVLogicalExpr.eval_literal, BVPred.eval_getLsbD, hgoalv, eval_conj ρ _ 0 _ hcons, Gate.eval,
    Bool.and_true, Bool.not_eq_false'] at this
  exact this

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

/-- `symbcheck`'s `valid`: Lean's LRAT checker accepted a proof for the CNF of the simplified
encoding, so the goal holds for every environment. -/
theorem holds_of_check_simp (p : Prog) (hwf : p.wf = true) (proof : Array LRAT.IntAction)
    (h : LRAT.check proof p.cnfS = true) : ∀ env, p.holds env := by
  apply holds_of_unsat_simp p hwf
  apply BVLogicalExpr.unsat_of_bitblast
  rw [← AIG.Entrypoint.relabelNat_unsat_iff, ← AIG.toCNF_equisat]
  exact LRAT.check_sound _ _ h

end AIRLean.Symb
