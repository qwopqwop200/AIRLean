import AIRLean.Symb.Encode
import AIRLean.Symb.Poly
import AIRLean.Overflow.KnownBits
import AIRLean.Prove.FastDivmodDefs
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
  | .extract lo => if lo == 0 && m.aw == m.w then some m.a else none
  | _ => none

/-- If `v % 2 ^ w = 2 ^ j` with `j < w`, return `some j`. -/
def exactPow2? (w v : Nat) : Option Nat :=
  let c := v % 2 ^ w
  if c == 0 then none
  else
    let j := Nat.log2 c
    if j < w && 2 ^ j == c then some j else none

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
  /-- sound known-bits summary of each node at its width -/
  kbs : Array (Σ w, AIRLean.KnownBits w) := #[]

/-- Lookup a node's `KnownBits` summary from `SState.kbs`. -/
def getSimpKB (kbs : Array (Σ w, AIRLean.KnownBits w)) (i : Nat) : Σ w, AIRLean.KnownBits w :=
  kbs.getD i ⟨0, AIRLean.KnownBits.top 0⟩

/-- `KnownBits` of an `Arg` read at width `w` using `SState.kbs`. -/
def simpArgKB (kbs : Array (Σ w, AIRLean.KnownBits w)) (w : Nat) : Arg → AIRLean.KnownBits w
  | .node i =>
    let p := getSimpKB kbs i
    if p.1 ≤ w then AIRLean.KnownBits.zext p.2 w else AIRLean.KnownBits.trunc p.2 w
  | .imm v => AIRLean.KnownBits.const (BitVec.ofNat w v)

/-- Sound upper-bound `KnownBits` for a non-overflowing unsigned product `x * y`. -/
def kbMulRange {w : Nat} (x y : AIRLean.KnownBits w) : AIRLean.KnownBits w :=
  let prodMax := x.uMax * y.uMax
  if prodMax < 2 ^ w then AIRLean.KnownBits.ofRange w 0 prodMax
  else AIRLean.KnownBits.top w

/-- `KnownBits` transfer function for a `Symb.Node` using `SState.kbs`. -/
def simpNodeKB (kbs : Array (Σ w, AIRLean.KnownBits w)) (m : Node) : AIRLean.KnownBits m.w :=
  let x := simpArgKB kbs m.w m.a
  let y := simpArgKB kbs m.w m.b
  let xa := simpArgKB kbs m.aw m.a
  match m.op with
  | .const v => AIRLean.KnownBits.const (BitVec.ofNat m.w v)
  | .add => AIRLean.KnownBits.add x y
  | .sub => AIRLean.KnownBits.sub x y
  | .mul =>
    if x.isConst && y.isConst then AIRLean.KnownBits.const (x.oneMask * y.oneMask)
    else if y.isConst then
      if y.oneMask == 0#m.w then AIRLean.KnownBits.const 0#m.w
      else match exactPow2? m.w y.oneMask.toNat with
        | some k => AIRLean.KnownBits.mulPow2 x k
        | none => kbMulRange x y
    else if x.isConst then
      if x.oneMask == 0#m.w then AIRLean.KnownBits.const 0#m.w
      else match exactPow2? m.w x.oneMask.toNat with
        | some k => AIRLean.KnownBits.mulPow2 y k
        | none => kbMulRange x y
    else kbMulRange x y
  | .neg => AIRLean.KnownBits.sub (AIRLean.KnownBits.const 0#m.w) x
  | .and => AIRLean.KnownBits.and x y
  | .or => AIRLean.KnownBits.or x y
  | .xor => AIRLean.KnownBits.xor x y
  | .not => AIRLean.KnownBits.not x
  | .shl => if y.isConst then AIRLean.KnownBits.shl x y.oneMask.toNat else AIRLean.KnownBits.top m.w
  | .lshr => if y.isConst then AIRLean.KnownBits.lshr x y.oneMask.toNat else AIRLean.KnownBits.top m.w
  | .zext => if m.aw ≤ m.w then AIRLean.KnownBits.zext xa m.w else AIRLean.KnownBits.trunc xa m.w
  | .sext => AIRLean.KnownBits.sext xa m.w
  | .extract lo => AIRLean.KnownBits.extract xa lo m.w
  | .concat => AIRLean.KnownBits.concatW m.aw m.w xa (simpArgKB kbs (m.w - m.aw) m.b)
  | .ite => AIRLean.KnownBits.join x y
  | _ => AIRLean.KnownBits.top m.w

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

/-- Candidate 32-bit divisor `ceil(2^(32 + s) / m)` for inverse reciprocal canonicalization. -/
def candDiv32 (m s : Nat) : Option Nat :=
  if m == 0 || decide (32 ≤ s) then none
  else
    let d := (2 ^ (32 + s) + m - 1) / m
    if decide (0 < d) && decide (d < 2 ^ 32) then some d else none

/-- Canonical 32-bit unsigned division node by verified constant `d`: power-of-2 divisors
canonicalize directly to `lshr`, all others to `udiv` (matching `Dag.bin` field layout for CSE). -/
def mkUDiv32Node (x : Arg) (d : Nat) : Node :=
  match exactPow2? 32 d with
  | some j => { op := .lshr, w := 32, a := x, b := .imm j }
  | none => { op := .udiv, w := 32, a := x, b := .imm d }

/-- Match one operand orientation `(zArg, mArg)` of `(zext 32->64 x) * (imm m)` with `m < 2^32`. -/
def SState.matchWideMulPairU32 (st : SState) (zArg mArg : Arg) : Option (Arg × Nat) :=
  match zArg, mArg with
  | .node zIdx, .imm mv =>
    let m := mv % 2 ^ 64
    if m < 2 ^ 32 then
      match st.mapped[zIdx]? with
      | some zN =>
        if zN.op == Op.zext && zN.w == 64 && zN.aw == 32 then some (zN.a, m)
        else none
      | none => none
    else none
  | _, _ => none

/-- Match a 64-bit widening multiply `(zext 32->64 x) * (imm m)` with `m < 2^32`. -/
def SState.matchWideMulU32 (st : SState) (a : Arg) : Option (Arg × Nat) :=
  match a with
  | .node mulIdx =>
    match st.mapped[mulIdx]? with
    | some mulN =>
      if mulN.op == Op.mul && mulN.w == 64 then
        match st.matchWideMulPairU32 mulN.a mulN.b with
        | some xm => some xm
        | none => st.matchWideMulPairU32 mulN.b mulN.a
      else none
    | none => none
  | .imm _ => none

/-- Match a 64-bit direct shift `((zext 32->64 x) * m) >>> (32 + s)` with `32 ≤ sh < 64`. -/
def SState.matchWideShiftDirectU32 (st : SState) (sha : Arg) (sh : Nat) : Option (Arg × Nat × Nat) :=
  if 32 ≤ sh && sh < 64 then
    match st.matchWideMulU32 sha with
    | some (x, m) => some (x, m, sh - 32)
    | none => none
  else none

/-- Match a 64-bit shifted widening multiply `((zext 32->64 x) * m) >>> (32 + s)` (including
chained `lshr (lshr (mul (zext x) m) sh1) sh2`), returning `(x, m, s)` with `m < 2^32, s < 32`. -/
def SState.matchWideShiftMulU32 (st : SState) (a : Arg) : Option (Arg × Nat × Nat) :=
  match a with
  | .node shIdx =>
    match st.mapped[shIdx]? with
    | some shN =>
      if shN.op == Op.lshr && shN.w == 64 then
        match shN.b with
        | .imm shv =>
          let sh := shv % 2 ^ 64
          match st.matchWideShiftDirectU32 shN.a sh with
          | some res => some res
          | none =>
            if sh < 64 then
              match shN.a with
              | .node sh1Idx =>
                match st.mapped[sh1Idx]? with
                | some sh1N =>
                  if sh1N.op == Op.lshr && sh1N.w == 64 then
                    match sh1N.b with
                    | .imm sh1v =>
                      let sh1 := sh1v % 2 ^ 64
                      if sh1 < 64 && 32 ≤ sh1 + sh && sh1 + sh < 64 then
                        match st.matchWideMulU32 sh1N.a with
                        | some (x, m) => some (x, m, sh1 + sh - 32)
                        | none => none
                      else none
                    | .node _ => none
                  else none
                | none => none
              | .imm _ => none
            else none
        | .node _ => none
      else none
    | none => none
  | .imm _ => none

/-- Match a 32-bit high-multiply result `(((zext 32->64 x) * m) >>> (32 + s0)).trunc32` from
either `extract 32` (`air.mul_hi.u.i32`) or `extract 0` of a shifted widening multiply. -/
def SState.matchMulHiU32 (st : SState) (a : Arg) : Option (Arg × Nat × Nat) :=
  match a with
  | .node hIdx =>
    match st.mapped[hIdx]? with
    | some hN =>
      if hN.w == 32 && hN.aw == 64 then
        match hN.op with
        | .extract 32 =>
          match st.matchWideMulU32 hN.a with
          | some (x, m) => some (x, m, 0)
          | none => none
        | .extract 0 => st.matchWideShiftMulU32 hN.a
        | _ => none
      else none
    | none => none
  | .imm _ => none

/-- Match one operand orientation `(q0Arg, halfArg)` of the 33-bit Granlund-Montgomery add-shift
pattern `(q0 + ((x - q0) >>> 1)) >>> sShift` (`s = sShift + 1`, `m = 2^32 + mLow`). -/
def SState.matchFastDivAddPairU32 (st : SState) (q0Arg halfArg : Arg) (sShift : Nat) :
    Option (Arg × Nat) :=
  match st.matchMulHiU32 q0Arg with
  | some (x, mLow, s0) =>
    if s0 == 0 then
      match halfArg with
      | .node halfIdx =>
        match st.mapped[halfIdx]? with
        | some halfN =>
          if halfN.op == Op.lshr && halfN.w == 32 && halfN.b.immIs 32 1 then
            match halfN.a with
            | .node subIdx =>
              match st.mapped[subIdx]? with
              | some subN =>
                if subN.op == Op.sub && subN.w == 32 && subN.a == x && subN.b == q0Arg then
                  let s := sShift + 1
                  match candDiv32 (2 ^ 32 + mLow) s with
                  | some d =>
                    if AIRLean.Prove.FastDivmod.fastDivBV32AddCheckB d mLow s then some (x, d)
                    else none
                  | none => none
                else none
              | none => none
            | .imm _ => none
          else none
        | none => none
      | .imm _ => none
    else none
  | none => none

/-- Match the 33-bit Granlund-Montgomery add-shift pattern `((q0 + ((x - q0) >>> 1)) >>> sShift)`
validated by `FastDivmod.fastDivBV32AddCheckB`. -/
def SState.matchFastDivAddU32 (st : SState) (a : Arg) (sShift : Nat) : Option (Arg × Nat) :=
  if sShift < 31 then
    match a with
    | .node addIdx =>
      match st.mapped[addIdx]? with
      | some addN =>
        if addN.op == Op.add && addN.w == 32 then
          match st.matchFastDivAddPairU32 addN.a addN.b sShift with
          | some xd => some xd
          | none => st.matchFastDivAddPairU32 addN.b addN.a sShift
        else none
      | none => none
    | .imm _ => none
  else none

/-- Match the standard shifted `mulhi` pattern `mulhi(x, m) >>> s2` validated by
`FastDivmod.fastDivBV32CheckB`. -/
def SState.matchRecipLshrStdU32 (st : SState) (a : Arg) (s2 : Nat) : Option (Arg × Nat) :=
  match st.matchMulHiU32 a with
  | some (x, mv, s0) =>
    let s := s0 + s2
    if s < 32 then
      match candDiv32 mv s with
      | some d =>
        if AIRLean.Prove.FastDivmod.fastDivBV32CheckB d mv s then some (x, d) else none
      | none => none
    else none
  | none => none

/-- Match any 32-bit unsigned Granlund-Montgomery reciprocal division node (`extract 0`,
`extract 32`, or `lshr` over `mulhi` / widened multiply-shift / 33-bit add-shift) and
validate the recovered divisor `d` via `FastDivmod.fastDivBV32CheckB` /
`FastDivmod.fastDivBV32AddCheckB`. -/
def SState.matchRecipDivU32 (st : SState) (m : Node) : Option (Arg × Nat) :=
  if m.w != 32 then none
  else
    match m.op with
    | .extract lo =>
      if m.aw != 64 then none
      else if lo == 0 then
        match st.matchWideShiftMulU32 m.a with
        | some (x, mv, s) =>
          match candDiv32 mv s with
          | some d =>
            if AIRLean.Prove.FastDivmod.fastDivBV32CheckB d mv s then some (x, d) else none
          | none => none
        | none => none
      else if lo == 32 then
        match st.matchWideMulU32 m.a with
        | some (x, mv) =>
          match candDiv32 mv 0 with
          | some d =>
            if AIRLean.Prove.FastDivmod.fastDivBV32CheckB d mv 0 then some (x, d) else none
          | none => none
        | none => none
      else none
    | .lshr =>
      match m.b with
      | .imm sv =>
        let s2 := sv % 2 ^ 32
        match st.matchRecipLshrStdU32 m.a s2 with
        | some xd => some xd
        | none => st.matchFastDivAddU32 m.a s2
      | .node _ => none
    | _ => none

/-- Canonical 64-bit unsigned division node for a 32-bit zero-extended dividend `zArg`. -/
def mkUDiv64Node (zArg : Arg) (d : Nat) : Node :=
  match exactPow2? 32 d with
  | some j => { op := .lshr, w := 64, a := zArg, b := .imm j }
  | none => { op := .udiv, w := 64, a := zArg, b := .imm d }

/-- Match the operand and shift of a 64-bit `lshr` node computing
`((zext 32->64 x) * mv) >>> (32 + s)` (single or chained 64-bit `lshr`). -/
def SState.matchWideShiftArgsU32 (st : SState) (sha : Arg) (sh : Nat) : Option (Arg × Nat × Nat) :=
  match st.matchWideShiftDirectU32 sha sh with
  | some res => some res
  | none =>
    if sh < 64 then
      match sha with
      | .node sh1Idx =>
        match st.mapped[sh1Idx]? with
        | some sh1N =>
          if sh1N.op == Op.lshr && sh1N.w == 64 then
            match sh1N.b with
            | .imm sh1v =>
              let sh1 := sh1v % 2 ^ 64
              if sh1 < 64 && 32 ≤ sh1 + sh && sh1 + sh < 64 then
                match st.matchWideMulU32 sh1N.a with
                | some (x, mv) => some (x, mv, sh1 + sh - 32)
                | none => none
              else none
            | .node _ => none
          else none
        | none => none
      | .imm _ => none
    else none

/-- Match a 64-bit `lshr` node `m` computing `((zext 32->64 x) * mv) >>> (32 + s)` (including
chained 64-bit `lshr`), validated by `FastDivmod.fastDivBV32CheckB d mv s`. Rewrites to
`zext 32->64 (.node uIdx)` when `mkUDiv32Node x d` already exists in `st.cse` (so downstream
byte-split `extract lo 8` folds directly via `extract_zext`), or to `mkUDiv64Node (.node zIdx) d`
otherwise. -/
def SState.matchRecipDiv64 (st : SState) (m : Node) : Option Node :=
  if m.op != Op.lshr || m.w != 64 then none
  else
    match m.b with
    | .imm shv =>
      let sh := shv % 2 ^ 64
      match st.matchWideShiftArgsU32 m.a sh with
      | some (x, mv, s) =>
        match candDiv32 mv s with
        | some d =>
          if AIRLean.Prove.FastDivmod.fastDivBV32CheckB d mv s then
            let uNode := (mkUDiv32Node x d).canon
            match st.cse[uNode]? with
            | some uIdx =>
              if st.mapped[uIdx]? == some uNode then
                some { op := .zext, w := 64, aw := 32, a := .node uIdx }
              else
                let zNode : Node := { op := .zext, w := 64, aw := 32, a := x }
                match st.cse[zNode]? with
                | some zIdx =>
                  if st.mapped[zIdx]? == some zNode then some (mkUDiv64Node (.node zIdx) d)
                  else none
                | none => none
            | none =>
              let zNode : Node := { op := .zext, w := 64, aw := 32, a := x }
              match st.cse[zNode]? with
              | some zIdx =>
                if st.mapped[zIdx]? == some zNode then some (mkUDiv64Node (.node zIdx) d)
                else none
              | none => none
          else none
        | none => none
      | none => none
    | .node _ => none

/-- Match a 32-bit `udiv` node `x / d` when `udiv 64 (zext 32->64 x) d` is already present in
`st.cse` (reverse-order symmetry with `matchRecipDiv64`). -/
def SState.matchUDiv32From64 (st : SState) (m : Node) : Option Node :=
  if m.op != Op.udiv || m.w != 32 then none
  else
    match m.b with
    | .imm v =>
      let d := v % 2 ^ 32
      if 0 < d then
        let zNode : Node := { op := .zext, w := 64, aw := 32, a := m.a }
        match st.cse[zNode]? with
        | some zIdx =>
          if st.mapped[zIdx]? == some zNode then
            let u64Node : Node := { op := .udiv, w := 64, a := .node zIdx, b := .imm d }
            match st.cse[u64Node]? with
            | some u64Idx =>
              if st.mapped[u64Idx]? == some u64Node then
                some { op := .extract 0, w := 32, aw := 64, a := .node u64Idx }
              else none
            | none => none
          else none
        | none => none
      else none
    | .node _ => none

/-- Rewrite a canonized node using inverse reciprocal-division canonicalization (`FastDivmod`),
power-of-2 division/remainder, and bit-slice identities over already-mapped earlier nodes in
`st.mapped`. -/
def SState.rewriteNode (st : SState) (m : Node) : Node :=
  match st.matchRecipDivU32 m with
  | some (x, d) =>
    let uNode := mkUDiv32Node x d
    match st.matchUDiv32From64 uNode with
    | some eNode => eNode
    | none => uNode
  | none =>
  match st.matchRecipDiv64 m with
  | some n64 => n64
  | none =>
  match m.op with
  | .udiv =>
    match m.b with
    | .imm v =>
      match exactPow2? m.w v with
      | some j => { m with op := .lshr, b := .imm j }
      | none =>
        match st.matchUDiv32From64 m with
        | some eNode => eNode
        | none => m
    | .node _ => m
  | .urem =>
    match m.b with
    | .imm v =>
      match exactPow2? m.w v with
      | some j => { m with op := .and, b := .imm (2 ^ j - 1) }
      | none => m
    | .node _ => m
  | .or =>
    let kbA := simpArgKB st.kbs m.w m.a
    let kbB := simpArgKB st.kbs m.w m.b
    if (kbA.zeroMask ||| kbB.zeroMask) == BitVec.allOnes m.w then
      { m with op := .add }
    else m
  | .extract lo =>
    match m.a with
    | .node j =>
      match st.mapped[j]? with
      | some d =>
        if d.w == m.aw then
          match d.op with
          | .extract lo0 =>
            if lo + m.w ≤ d.w && lo0 + lo + m.w ≤ d.aw then
              { m with op := .extract (lo0 + lo), aw := d.aw, a := d.a }
            else m
          | .zext =>
            if d.aw ≤ d.w && lo + m.w ≤ d.aw then
              { m with op := .extract lo, aw := d.aw, a := d.a }
            else m
          | .concat =>
            if d.aw ≤ d.w then
              let loW := d.w - d.aw
              if lo + m.w ≤ loW then
                { m with op := .extract lo, aw := loW, a := d.b }
              else if loW ≤ lo && (lo - loW) + m.w ≤ d.aw then
                { m with op := .extract (lo - loW), aw := d.aw, a := d.a }
              else m
            else m
          | _ => m
        else m
      | none => m
    | .imm _ => m
  | .concat =>
    if m.aw ≤ m.w then
      match m.a, m.b with
      | .node j1, .node j2 =>
        match st.mapped[j1]?, st.mapped[j2]? with
        | some d1, some d2 =>
          match d1.op, d2.op with
          | .extract lo1, .extract lo2 =>
            if d1.a == d2.a && d1.aw == d2.aw && d1.w == m.aw && d2.w == m.w - m.aw &&
                lo1 == lo2 + d2.w && lo2 + m.w ≤ d2.aw then
              { m with op := .extract lo2, aw := d2.aw, a := d2.a, b := .imm 0 }
            else m
          | _, _ => m
        | _, _ => m
      | _, _ => m
    else m
  | _ => m

/-- Tiling recombination: `((x >>> k) <<< k) +/||| (x &&& (2^k - 1)) = x`. -/
def SState.checkTileShl (st : SState) (w : Nat) (hiNode loNode : Node) : Option Arg :=
  if loNode.op == .and && loNode.w == w && hiNode.op == .shl && hiNode.w == w then
    match loNode.b, hiNode.a, hiNode.b with
    | .imm maskV, .node qIdx, .imm k1 =>
      match st.mapped[qIdx]? with
      | some qNode =>
        match qNode.b with
        | .imm k2 =>
          let k := k1 % 2 ^ w
          if qNode.op == .lshr && qNode.w == w && qNode.a == loNode.a &&
              k2 % 2 ^ w == k && k < w && maskV % 2 ^ w == 2 ^ k - 1 then
            some loNode.a
          else none
        | .node _ => none
      | none => none
    | _, _, _ => none
  else none

/-- Tiling recombination: `((x >>> k) * 2^k) +/||| (x &&& (2^k - 1)) = x`. -/
def SState.checkTileMul (st : SState) (w : Nat) (hiNode loNode : Node) : Option Arg :=
  if loNode.op == .and && loNode.w == w && hiNode.op == .mul && hiNode.w == w then
    match loNode.b, hiNode.a, hiNode.b with
    | .imm maskV, .node qIdx, .imm mulV =>
      match st.mapped[qIdx]? with
      | some qNode =>
        match qNode.b with
        | .imm k1 =>
          let k := k1 % 2 ^ w
          if qNode.op == .lshr && qNode.w == w && qNode.a == loNode.a &&
              k < w && mulV % 2 ^ w == 2 ^ k && maskV % 2 ^ w == 2 ^ k - 1 then
            some loNode.a
          else none
        | .node _ => none
      | none => none
    | _, _, _ => none
  else none

/-- Tiling recombination: `(x / d) * d + (x % d) = x` for any divisor `d`. -/
def SState.checkTileDiv (st : SState) (w : Nat) (hiNode loNode : Node) : Option Arg :=
  if loNode.op == .urem && loNode.w == w && hiNode.op == .mul && hiNode.w == w then
    let x := loNode.a
    let d := loNode.b
    let checkQ (qArg otherArg : Arg) : Option Arg :=
      if otherArg == d then
        match qArg with
        | .node qIdx =>
          match st.mapped[qIdx]? with
          | some qNode =>
            if qNode.op == .udiv && qNode.w == w && qNode.a == x && qNode.b == d then some x
            else none
          | none => none
        | .imm _ => none
      else none
    (checkQ hiNode.a hiNode.b).orElse fun _ => checkQ hiNode.b hiNode.a
  else none

/-- Tiling recombination helper over `hiNode` and `loNode`. -/
def SState.checkTilePair (st : SState) (w : Nat) (isAdd : Bool) (hiNode loNode : Node) :
    Option Arg :=
  ((st.checkTileShl w hiNode loNode).orElse fun _ =>
    st.checkTileMul w hiNode loNode).orElse fun _ =>
    if isAdd then st.checkTileDiv w hiNode loNode else none

/-- Tiling recombination rule for `.add` and `.or` over already-mapped earlier nodes. -/
def SState.tileRule (st : SState) (m : Node) : Option Arg :=
  match m.op, m.a, m.b with
  | .add, .node i, .node j =>
    match st.mapped[i]?, st.mapped[j]? with
    | some ni, some nj =>
      (st.checkTilePair m.w true ni nj).orElse fun _ => st.checkTilePair m.w true nj ni
    | _, _ => none
  | .or, .node i, .node j =>
    match st.mapped[i]?, st.mapped[j]? with
    | some ni, some nj =>
      (st.checkTilePair m.w false ni nj).orElse fun _ => st.checkTilePair m.w false nj ni
    | _, _ => none
  | _, _, _ => none

/-- Check whether `wideArg` (at width `v`) is the zero-extension of `narrowArg` (at width `w`). -/
def SState.argIsZext (st : SState) (w v : Nat) (wideArg narrowArg : Arg) : Bool :=
  match wideArg with
  | .node i =>
    match st.mapped[i]? with
    | some n => n.op == Op.zext && n.w == v && n.aw == w && n.a == narrowArg
    | none => false
  | .imm mv =>
    match narrowArg with
    | .imm nv => mv % 2 ^ v == nv % 2 ^ w
    | .node _ => false

/-- Check whether `wideArg` (at width `v`) is the sign-extension of a non-negative `narrowArg`
(at width `w`). -/
def SState.argIsSextNonNeg (st : SState) (w v : Nat) (wideArg narrowArg : Arg) : Bool :=
  match wideArg with
  | .node i =>
    match st.mapped[i]? with
    | some n => n.op == Op.sext && n.w == v && n.aw == w && n.a == narrowArg
    | none => false
  | .imm mv =>
    match narrowArg with
    | .imm nv => decide (0 < w) && decide (nv % 2 ^ w < 2 ^ (w - 1)) && (mv % 2 ^ v == nv % 2 ^ w)
    | .node _ => false

/-- Check one orientation `(weArg, reArg)` of a `noOvf` equality obligation:
`ext (w -> v) (op w a b) == op v (ext (w -> v) a) (ext (w -> v) b)` where `op ∈ {mul, add}`
and `st.kbs` proves the narrow operation cannot overflow. -/
def SState.checkNoOvfEqPair (st : SState) (v : Nat) (weArg reArg : Arg) : Bool :=
  match weArg, reArg with
  | .node weIdx, .node reIdx =>
    match st.mapped[weIdx]?, st.mapped[reIdx]? with
    | some weN, some reN =>
      if weN.w == v && reN.w == v && decide (reN.aw ≤ v) &&
          (weN.op == Op.mul || weN.op == Op.add) then
        let w := reN.aw
        match reN.a with
        | .node rIdx =>
          match st.mapped[rIdx]? with
          | some rN =>
            if rN.op == weN.op && rN.w == w then
              let kbA := simpArgKB st.kbs w rN.a
              let kbB := simpArgKB st.kbs w rN.b
              match reN.op with
              | .zext =>
                let argsOk :=
                  (st.argIsZext w v weN.a rN.a && st.argIsZext w v weN.b rN.b) ||
                  (st.argIsZext w v weN.a rN.b && st.argIsZext w v weN.b rN.a)
                let noOvf :=
                  if weN.op == Op.mul then decide (kbA.uMax * kbB.uMax < 2 ^ w)
                  else decide (kbA.uMax + kbB.uMax < 2 ^ w)
                argsOk && noOvf
              | .sext =>
                if decide (0 < w) then
                  let argsOk :=
                    (st.argIsSextNonNeg w v weN.a rN.a && st.argIsSextNonNeg w v weN.b rN.b) ||
                    (st.argIsSextNonNeg w v weN.a rN.b && st.argIsSextNonNeg w v weN.b rN.a)
                  let noOvf :=
                    if weN.op == Op.mul then
                      decide (kbA.uMax < 2 ^ (w - 1)) &&
                      decide (kbB.uMax < 2 ^ (w - 1)) &&
                      decide (kbA.uMax * kbB.uMax < 2 ^ (w - 1))
                    else
                      decide (kbA.uMax + kbB.uMax < 2 ^ (w - 1))
                  argsOk && noOvf
                else false
              | _ => false
            else false
          | none => false
        | .imm _ => false
      else false
    | _, _ => false
  | _, _ => false

/-- Known-bits simplification rules over `st.kbs` (redundant AND mask elimination and `noOvf`
`nuw`/`nsw` widening-equality discharge for `mul`/`add`). -/
def SState.kbRule (st : SState) (m : Node) : Option Arg :=
  match m.op with
  | .and =>
    let kbA := simpArgKB st.kbs m.w m.a
    let kbB := simpArgKB st.kbs m.w m.b
    if (kbA.zeroMask ||| kbB.oneMask) == BitVec.allOnes m.w then some m.a
    else if (kbB.zeroMask ||| kbA.oneMask) == BitVec.allOnes m.w then some m.b
    else none
  | .eq =>
    if m.w == 1 && (st.checkNoOvfEqPair m.aw m.a m.b || st.checkNoOvfEqPair m.aw m.b m.a) then
      some (.imm 1)
    else none
  | _ => none

/-- The representative of node `k` whose operands, replaced by their representatives, give `m`
(`P` its polynomial, `kb` its known bits). -/
def SState.pick (st : SState) (wOf : Nat → Nat) (k : Nat) (m : Node) (P : Option Poly)
    (kb : AIRLean.KnownBits m.w) : Arg :=
  if m.op = .var then .node k
  else if m.a.isImm && m.b.isImm && m.c.isImm then
    .imm (m.sem k (fun _ => 0) (fun _ => ⟨0#0⟩)).toNat
  else if kb.isConst then
    .imm kb.oneMask.toNat
  else match m.rule.bind (asRep wOf m.w) with
    | some r => r
    | none =>
      match (st.kbRule m).bind (asRep wOf m.w) with
      | some r => r
      | none =>
        match (st.tileRule m).bind (asRep wOf m.w) with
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
  let m0 := (n.mapArgs (Arg.rep st.reps)).canon
  let m := (st.rewriteNode m0).canon
  let kb := simpNodeKB st.kbs m
  let P := st.polyOf wOf m
  let r := st.pick wOf k m P kb
  { reps := st.reps.push r, mapped := st.mapped.push m,
    cse := if r = .node k then st.cse.insert m k else st.cse,
    polys := st.polys.push (P.getD (Poly.atom k)),
    pmap := match P with
      | some P => if r = .node k then st.pmap.insert (m.w, P) k else st.pmap
      | none => st.pmap,
    kbs := st.kbs.push ⟨m.w, kb⟩ }

def Prog.simp (p : Prog) : SState :=
  p.nodes.foldl (SState.step fun j => p.nodes[j]!.w) {}

/-- Materialize the simplified DAG as a `Prog` (for downstream pruning and `withDivFacts`). -/
def Prog.simpProg (p : Prog) : Prog :=
  let st := p.simp
  { nodes := st.mapped, goal := p.goal.rep st.reps }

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

theorem bitvec_extract_self {w : Nat} (x : BitVec w) : x.extractLsb' 0 w = x := by
  ext i hi; simp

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
  all_goals
    first
    | (subst_vars; simp)
    | (cases ‹_ ∧ _›; subst_vars; exact bitvec_extract_self _)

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

/-! ### Bit-slice, power-of-2, and tiling rewrites -/

theorem exactPow2?_ok {w v j : Nat} (h : exactPow2? w v = some j) :
    j < w ∧ v % 2 ^ w = 2 ^ j := by
  simp only [exactPow2?] at h
  split at h
  · contradiction
  · split at h
    · next hc =>
      simp only [Option.some.injEq] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      exact ⟨h ▸ hc.1, (h ▸ hc.2).symm⟩
    · contradiction

theorem bitvec_smtUDiv_pow2 {w j : Nat} (x : BitVec w) (hj : j < w) :
    x.smtUDiv (BitVec.ofNat w (2 ^ j)) = x >>> (BitVec.ofNat w j) := by
  have hp : 2 ^ j < 2 ^ w := Nat.pow_lt_pow_right (by decide) hj
  have hnz : BitVec.ofNat w (2 ^ j) ≠ 0 := by
    intro h
    have h0 := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp] at h0
    exact Nat.ne_of_gt (Nat.two_pow_pos j) h0
  have hjw : j < 2 ^ w := Nat.lt_trans hj Nat.lt_two_pow_self
  simp only [BitVec.smtUDiv, hnz, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_udiv, BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hjw,
    Nat.shiftRight_eq_div_pow]

theorem bitvec_umod_pow2 {w j : Nat} (x : BitVec w) (hj : j < w) :
    x.umod (BitVec.ofNat w (2 ^ j)) = x &&& BitVec.ofNat w (2 ^ j - 1) := by
  have hp : 2 ^ j < 2 ^ w := Nat.pow_lt_pow_right (by decide) hj
  have hpm : 2 ^ j - 1 < 2 ^ w := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hp
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_umod, BitVec.toNat_and, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hpm,
    Nat.and_two_pow_sub_one_eq_mod]

theorem bitvec_extract_extract {n : Nat} (x : BitVec n) (lo0 w0 lo w : Nat) (h : lo + w ≤ w0) :
    (x.extractLsb' lo0 w0).extractLsb' lo w = x.extractLsb' (lo0 + lo) w := by
  ext i hi
  have : lo + i < w0 := by omega
  simp [BitVec.getElem_extractLsb', this, Nat.add_assoc]

theorem bitvec_extract_zext {n : Nat} (x : BitVec n) (v lo w : Nat) (hv : n ≤ v) (h : lo + w ≤ n) :
    (x.setWidth v).extractLsb' lo w = x.extractLsb' lo w := by
  ext i hi
  have : lo + i < v := by omega
  simp [BitVec.getElem_extractLsb', this]

theorem bitvec_extract_concat_lo {w aw lo rw : Nat} (hi : BitVec aw) (loB : BitVec (w - aw))
    (haw : aw ≤ w) (h : lo + rw ≤ w - aw) :
    ((hi ++ loB).setWidth w).extractLsb' lo rw = loB.extractLsb' lo rw := by
  ext i hi'
  have : lo + i < w := by omega
  simp [BitVec.getElem_extractLsb', this, BitVec.getLsbD_append]
  omega

theorem bitvec_extract_concat_hi {w aw lo rw : Nat} (hi : BitVec aw) (loB : BitVec (w - aw))
    (haw : aw ≤ w) (h1 : w - aw ≤ lo) (h2 : lo - (w - aw) + rw ≤ aw) :
    ((hi ++ loB).setWidth w).extractLsb' lo rw = hi.extractLsb' (lo - (w - aw)) rw := by
  ext i hi'
  have hlt : lo + i < w := by omega
  simp [BitVec.getElem_extractLsb', hlt, BitVec.getLsbD_append,
    show ¬ lo + i < w - aw by omega]
  congr 1; omega

theorem bitvec_concat_extract {n w aw lo : Nat} (x : BitVec n) (haw : aw ≤ w) :
    ((x.extractLsb' (lo + (w - aw)) aw) ++ (x.extractLsb' lo (w - aw))).setWidth w =
      x.extractLsb' lo w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb']
  by_cases h : i < w - aw
  · simp [h]
  · simp only [h, ↓reduceIte, show i - (w - aw) < aw by omega, decide_true, Bool.true_and]
    congr 1; omega

theorem bitvec_shl_eq_mul_pow2 {w k : Nat} (x : BitVec w) (hk : k < w) :
    (x >>> BitVec.ofNat w k) <<< BitVec.ofNat w k =
      (x >>> BitVec.ofNat w k) * BitVec.ofNat w (2 ^ k) := by
  have hkw : k < 2 ^ w := Nat.lt_trans hk Nat.lt_two_pow_self
  have hp : 2 ^ k < 2 ^ w := Nat.pow_lt_pow_right (by decide) hk
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ushiftRight,
    Nat.mod_eq_of_lt hkw, Nat.mod_eq_of_lt hp, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]

theorem bitvec_tile_shl_add {w k : Nat} (x : BitVec w) (hk : k < w) :
    ((x >>> BitVec.ofNat w k) <<< BitVec.ofNat w k) + (x &&& BitVec.ofNat w (2 ^ k - 1)) = x := by
  have hkw : k < 2 ^ w := Nat.lt_trans hk Nat.lt_two_pow_self
  have hp : 2 ^ k < 2 ^ w := Nat.pow_lt_pow_right (by decide) hk
  have hpm : 2 ^ k - 1 < 2 ^ w := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hp
  have hdm : x.toNat / 2 ^ k * 2 ^ k + x.toNat % 2 ^ k = x.toNat := by
    have := Nat.div_add_mod x.toNat (2 ^ k)
    rw [Nat.mul_comm] at this
    exact this
  have hle : x.toNat / 2 ^ k * 2 ^ k < 2 ^ w := by have := x.isLt; omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.toNat_add,
    BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_and,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkw, Nat.mod_eq_of_lt hpm,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt hle, hdm, Nat.mod_eq_of_lt x.isLt]

theorem bitvec_tile_shl_or {w k : Nat} (x : BitVec w) (hk : k < w) :
    ((x >>> BitVec.ofNat w k) <<< BitVec.ofNat w k) ||| (x &&& BitVec.ofNat w (2 ^ k - 1)) = x := by
  have hkw : k < 2 ^ w := Nat.lt_trans hk Nat.lt_two_pow_self
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hkw, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ofNat,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, Nat.testBit_two_pow_sub_one, hi,
    decide_true, Bool.true_and]
  by_cases hik : i < k
  · simp [hik]
  · have hsub : k + (i - k) = i := by omega
    simp [hik, hsub]

theorem bitvec_tile_udiv_add {w : Nat} (x d : BitVec w) :
    (x.smtUDiv d) * d + (x.umod d) = x := by
  by_cases hd : d = 0
  · subst hd
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.umod_eq]
  · simp only [BitVec.smtUDiv, hd, ↓reduceIte]
    have hdm : x.toNat / d.toNat * d.toNat + x.toNat % d.toNat = x.toNat := by
      have := Nat.div_add_mod x.toNat d.toNat
      rw [Nat.mul_comm] at this
      exact this
    have hle : x.toNat / d.toNat * d.toNat < 2 ^ w := by have := x.isLt; omega
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.udiv_eq, BitVec.umod_eq, BitVec.toNat_add, BitVec.toNat_mul,
      BitVec.toNat_udiv, BitVec.toNat_umod, Nat.mod_eq_of_lt hle, hdm, Nat.mod_eq_of_lt x.isLt]

/-- What the simplifier records for node `i` (representative `r`, node over representatives `m`),
under the node values of `env`. -/
structure Good (p : Prog) (env : Nat → Nat) (i : Nat) (r : Arg) (m : Node) : Prop where
  rep : ∀ w, r.val (getA (p.vals env)) w = (Arg.node i).val (getA (p.vals env)) w
  rep_before : r.before (i + 1) = true
  var_eq : p.nodes[i]!.op = .var → m.op = .var
  shape : m.shapeOK = true
  w : m.w = p.nodes[i]!.w
  a : m.a.before i = true
  b : m.b.before i = true
  c : m.c.before i = true
  sem : (⟨m.sem i env (getA (p.vals env))⟩ : PBV) = getA (p.vals env) i

/-- Soundness of a packed `KnownBits` entry against a `PBV`. -/
def SimpKBSound (p : Σ w, AIRLean.KnownBits w) (v : PBV) : Prop :=
  ∃ h : p.1 = v.w, (h ▸ p.2).Sound v.bv

theorem simpArgKB_sound {kbs : Array (Σ w, AIRLean.KnownBits w)} {getV : Nat → PBV}
    (a : Arg) (w : Nat)
    (h : ∀ i, a = .node i → SimpKBSound (getSimpKB kbs i) (getV i)) :
    (simpArgKB kbs w a).Sound (a.val getV w) := by
  cases a with
  | imm v => exact AIRLean.KnownBits.sound_const (BitVec.ofNat w v)
  | node i =>
    have hi := h i rfl
    simp only [simpArgKB, Arg.val]
    generalize getSimpKB kbs i = p at hi ⊢
    generalize getV i = v at hi ⊢
    cases p with
    | mk pw pkb =>
      cases v with
      | mk vbv =>
        obtain ⟨hw, hs⟩ := hi
        dsimp only at hw hs ⊢
        subst hw
        split
        · next hle => exact AIRLean.KnownBits.sound_zext hle hs
        · next hgt => exact AIRLean.KnownBits.sound_trunc (by omega) hs

theorem kbMulRange_sound {w : Nat} {kx ky : AIRLean.KnownBits w} {x y : BitVec w}
    (hx : kx.Sound x) (hy : ky.Sound y) : (kbMulRange kx ky).Sound (x * y) := by
  unfold kbMulRange
  dsimp only
  split
  · next hlt =>
    have hle : x.toNat * y.toNat ≤ kx.uMax * ky.uMax :=
      Nat.mul_le_mul (AIRLean.KnownBits.sound_uMax hx) (AIRLean.KnownBits.sound_uMax hy)
    have hmod : (x * y).toNat = x.toNat * y.toNat := by
      rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hle hlt)]
    exact AIRLean.KnownBits.sound_ofRange hlt (Nat.zero_le _) (hmod ▸ hle)
  · exact AIRLean.KnownBits.sound_top _

theorem simpNodeKB_sound {kbs : Array (Σ w, AIRLean.KnownBits w)} {getV : Nat → PBV}
    (m : Node) (k : Nat) (env : Nat → Nat)
    (ha : ∀ i, m.a = .node i → SimpKBSound (getSimpKB kbs i) (getV i))
    (hb : ∀ i, m.b = .node i → SimpKBSound (getSimpKB kbs i) (getV i)) :
    (simpNodeKB kbs m).Sound (m.sem k env getV) := by
  have hx := simpArgKB_sound m.a m.w ha
  have hy := simpArgKB_sound m.b m.w hb
  have hxa := simpArgKB_sound m.a m.aw ha
  cases hop : m.op <;> simp only [simpNodeKB, Node.sem, hop]
  · exact AIRLean.KnownBits.sound_top _
  · exact AIRLean.KnownBits.sound_const _
  · exact AIRLean.KnownBits.sound_add hx hy
  · exact AIRLean.KnownBits.sound_sub hx hy
  · split
    · next hxy =>
      simp only [Bool.and_eq_true] at hxy
      rw [AIRLean.KnownBits.sound_isConst hx hxy.1, AIRLean.KnownBits.sound_isConst hy hxy.2]
      exact AIRLean.KnownBits.sound_const _
    · split
      · next hyc =>
        have hyEq := AIRLean.KnownBits.sound_isConst hy hyc
        split
        · next hy0 =>
          simp only [beq_iff_eq] at hy0
          rw [hyEq, hy0, BitVec.mul_zero]
          exact AIRLean.KnownBits.sound_const _
        · split
          · next k2 hk2 =>
            obtain ⟨hkw, hpow⟩ := exactPow2?_ok hk2
            have hyPow : (simpArgKB kbs m.w m.b).oneMask = BitVec.ofNat m.w (2 ^ k2) := by
              apply BitVec.eq_of_toNat_eq
              simp [← hpow, Nat.mod_eq_of_lt (simpArgKB kbs m.w m.b).oneMask.isLt]
            rw [hyEq, hyPow]
            exact AIRLean.KnownBits.sound_mulPow2 k2 hx
          · exact kbMulRange_sound hx hy
      · split
        · next hxc =>
          have hxEq := AIRLean.KnownBits.sound_isConst hx hxc
          split
          · next hx0 =>
            simp only [beq_iff_eq] at hx0
            rw [hxEq, hx0, BitVec.zero_mul]
            exact AIRLean.KnownBits.sound_const _
          · split
            · next k2 hk2 =>
              obtain ⟨hkw, hpow⟩ := exactPow2?_ok hk2
              have hxPow : (simpArgKB kbs m.w m.a).oneMask = BitVec.ofNat m.w (2 ^ k2) := by
                apply BitVec.eq_of_toNat_eq
                simp [← hpow, Nat.mod_eq_of_lt (simpArgKB kbs m.w m.a).oneMask.isLt]
              rw [BitVec.mul_comm, hxEq, hxPow]
              exact AIRLean.KnownBits.sound_mulPow2 k2 hy
            · exact kbMulRange_sound hx hy
        · exact kbMulRange_sound hx hy
  · exact AIRLean.KnownBits.sound_top _
  · exact AIRLean.KnownBits.sound_top _
  · exact AIRLean.KnownBits.sound_top _
  · exact AIRLean.KnownBits.sound_top _
  · exact AIRLean.KnownBits.sound_top _
  · rw [← BitVec.zero_sub]
    exact AIRLean.KnownBits.sound_sub (AIRLean.KnownBits.sound_const 0#m.w) hx
  · exact AIRLean.KnownBits.sound_and hx hy
  · exact AIRLean.KnownBits.sound_or hx hy
  · exact AIRLean.KnownBits.sound_xor hx hy
  · exact AIRLean.KnownBits.sound_not hx
  · split
    · next hc =>
      rw [AIRLean.KnownBits.sound_isConst hy hc]
      exact AIRLean.KnownBits.sound_shl _ hx
    · exact AIRLean.KnownBits.sound_top _
  · split
    · next hc =>
      rw [AIRLean.KnownBits.sound_isConst hy hc]
      exact AIRLean.KnownBits.sound_lshr _ hx
    · exact AIRLean.KnownBits.sound_top _
  · exact AIRLean.KnownBits.sound_top _
  · split
    · next hle => exact AIRLean.KnownBits.sound_zext hle hxa
    · next hgt => exact AIRLean.KnownBits.sound_trunc (by omega) hxa
  · exact AIRLean.KnownBits.sound_sext hxa
  · exact AIRLean.KnownBits.sound_extract _ _ hxa
  · exact AIRLean.KnownBits.sound_concatW hxa (simpArgKB_sound m.b (m.w - m.aw) hb)
  · cases ((m.c.val getV 1).getLsbD 0)
    · simpa using AIRLean.KnownBits.sound_join_right hy
    · simpa using AIRLean.KnownBits.sound_join_left hx
  · exact AIRLean.KnownBits.sound_top _
  · exact AIRLean.KnownBits.sound_top _
  · exact AIRLean.KnownBits.sound_top _
  · exact AIRLean.KnownBits.sound_top _
  · exact AIRLean.KnownBits.sound_top _

def Inv (p : Prog) (env : Nat → Nat) (k : Nat) (st : SState) : Prop :=
  st.reps.size = k ∧ st.mapped.size = k ∧
    (∀ i, i < k → Good p env i (st.reps.getD i (.node i)) (st.mapped.getD i default)) ∧
    st.polys.size = k ∧
    (∀ i, i < k → (Arg.node i).val (getA (p.vals env)) (p.nodes[i]!.w) =
      Poly.eval (atomV (getA (p.vals env)) p.nodes[i]!.w) (st.polys.getD i (Poly.atom i))) ∧
    st.kbs.size = k ∧
    ∀ i, i < k → SimpKBSound (getSimpKB st.kbs i) (getA (p.vals env) i)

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

theorem mapped_get_ok {p : Prog} {env : Nat → Nat} {k : Nat} {st : SState}
    (hinv : Inv p env k st) {j : Nat} {d : Node} (hj : st.mapped[j]? = some d) :
    j < k ∧ Good p env j (st.reps.getD j (.node j)) d := by
  obtain ⟨_, hm, hold, _⟩ := hinv
  have hjk : j < k := by
    by_cases h : j < st.mapped.size
    · omega
    · rw [Array.getElem?_eq_none (by omega)] at hj; cases hj
  have hd : st.mapped.getD j default = d := by simp [Array.getD_eq_getD_getElem?, hj]
  exact ⟨hjk, hd ▸ hold j hjk⟩

theorem node_val_eq_sem {p : Prog} {env : Nat → Nat} {j : Nat} {r : Arg} {d : Node}
    (g : Good p env j r d) :
    (Arg.node j).val (getA (p.vals env)) d.w = d.sem j env (getA (p.vals env)) := by
  simp only [Arg.val]
  rw [← g.sem]
  simp

theorem bitvec_extract0_64_32 (v : BitVec 64) : v.extractLsb' 0 32 = v.setWidth 32 := by
  ext i hi; simp

theorem bitvec_extract32_64_32 (v : BitVec 64) : v.extractLsb' 32 32 = (v >>> 32).setWidth 32 := by
  ext i hi
  simp [Nat.add_comm]

theorem bitvec_ushiftRight_ofNat64 (v : BitVec 64) (sh : Nat) (hsh : sh < 64) :
    v >>> BitVec.ofNat 64 sh = v >>> sh := by
  simp [BitVec.ushiftRight_eq', Nat.mod_eq_of_lt (by omega : sh < 2 ^ 64)]

theorem bitvec_ushiftRight_add64 (v : BitVec 64) (a b : Nat) : (v >>> a) >>> b = v >>> (a + b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight]
  congr 1; omega

theorem bitvec_ushiftRight_setWidth32 (v : BitVec 64) (s0 s2 : Nat) (hs2 : s2 < 32) :
    ((v >>> (32 + s0)).setWidth 32) >>> BitVec.ofNat 32 s2 = (v >>> (32 + (s0 + s2))).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.ushiftRight_eq', BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : s2 < 2 ^ 32), BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases h : s2 + i < 32
  · simp only [h, decide_true, Bool.true_and]
    congr 1; omega
  · simp only [h, decide_false, Bool.false_and]
    symm
    rw [BitVec.getLsbD]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) (by omega)))

theorem bitvec_smtUDiv_eq_udiv32 {d : Nat} (hd0 : 0 < d) (hd32 : d < 2 ^ 32) (x : BitVec 32) :
    x.smtUDiv (BitVec.ofNat 32 d) = x / BitVec.ofNat 32 d := by
  have hnz : BitVec.ofNat 32 d ≠ 0#32 := by
    intro h
    have h0 := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd32] at h0
    omega
  simp [BitVec.smtUDiv, hnz]

theorem candDiv32_bounds {m s d : Nat} (h : candDiv32 m s = some d) :
    0 < d ∧ d < 2 ^ 32 := by
  unfold candDiv32 at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · next hc =>
      simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact hc
    · cases h

theorem mkUDiv32Node_sem (x : Arg) (d k : Nat) (env : Nat → Nat) (get : Nat → PBV) :
    (mkUDiv32Node x d).w = 32 ∧ (mkUDiv32Node x d).shapeOK = true ∧
    (mkUDiv32Node x d).a = x ∧ (mkUDiv32Node x d).b.before k = true ∧
    (mkUDiv32Node x d).c.before k = true ∧
    (⟨(mkUDiv32Node x d).sem k env get⟩ : PBV) =
      ⟨(x.val get 32).smtUDiv (BitVec.ofNat 32 d)⟩ := by
  unfold mkUDiv32Node
  cases hp : exactPow2? 32 d with
  | some j =>
    obtain ⟨hj, hd⟩ := exactPow2?_ok hp
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
    congr 1
    simp only [Node.sem, Arg.val_imm]
    have hbv : BitVec.ofNat 32 d = BitVec.ofNat 32 (2 ^ j) := by
      apply BitVec.eq_of_toNat_eq
      have hpow : 2 ^ j < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) hj
      simp [hd, Nat.mod_eq_of_lt hpow]
    rw [hbv, bitvec_smtUDiv_pow2 _ hj]
  | none =>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SState.matchWideMulPairU32_ok {p : Prog} {env : Nat → Nat} {k : Nat} {st : SState}
    (hinv : Inv p env k st) {zArg mArg x : Arg} {m : Nat}
    (hp : st.matchWideMulPairU32 zArg mArg = some (x, m)) :
    let get := getA (p.vals env)
    x.before k = true ∧ m < 2 ^ 32 ∧
    zArg.val get 64 * mArg.val get 64 = (x.val get 32).setWidth 64 * BitVec.ofNat 64 m := by
  unfold SState.matchWideMulPairU32 at hp
  cases zArg with
  | imm _ => cases hp
  | node zIdx =>
    cases mArg with
    | node _ => cases hp
    | imm mv =>
      dsimp only at hp
      split at hp
      · next hm32 =>
        cases hmz : st.mapped[zIdx]? with
        | none => simp [hmz] at hp
        | some zN =>
          obtain ⟨zop, zw, zaw, za, zb, zc⟩ := zN
          simp only [hmz] at hp
          split at hp
          · next hz =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hp
            obtain ⟨rfl, rfl⟩ := hp
            simp only [Bool.and_eq_true, beq_iff_eq] at hz
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hz
            obtain ⟨hzk, gz⟩ := mapped_get_ok hinv hmz
            have hvz := node_val_eq_sem gz
            simp only at hvz
            refine ⟨Arg.before_mono gz.a (by omega), hm32, ?_⟩
            have hmv : BitVec.ofNat 64 mv = BitVec.ofNat 64 (mv % 2 ^ 64) := by
              apply BitVec.eq_of_toNat_eq; simp
            simp only [hvz, Node.sem, Arg.val_imm, hmv]
          · cases hp
      · cases hp

theorem SState.matchWideMulU32_ok {p : Prog} {env : Nat → Nat} {k : Nat} {st : SState}
    (hinv : Inv p env k st) {a x : Arg} {m : Nat} (h : st.matchWideMulU32 a = some (x, m)) :
    let get := getA (p.vals env)
    x.before k = true ∧ m < 2 ^ 32 ∧
    a.val get 64 = (x.val get 32).setWidth 64 * BitVec.ofNat 64 m := by
  unfold SState.matchWideMulU32 at h
  cases a with
  | imm _ => cases h
  | node mulIdx =>
    cases hmm : st.mapped[mulIdx]? with
    | none => simp [hmm] at h
    | some mulN =>
      obtain ⟨mop, mw, maw, ma, mb, mc⟩ := mulN
      simp only [hmm] at h
      split at h
      · next hmul =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hmul
        obtain ⟨rfl, rfl⟩ := hmul
        obtain ⟨hmk, gm⟩ := mapped_get_ok hinv hmm
        have hvm := node_val_eq_sem gm
        simp only at hvm
        cases h1 : st.matchWideMulPairU32 ma mb with
        | some xm =>
          simp only [h1, Option.some.injEq] at h
          subst h
          obtain ⟨hxb, hm32, hval⟩ := st.matchWideMulPairU32_ok hinv h1
          exact ⟨hxb, hm32, by simpa [hvm, Node.sem] using hval⟩
        | none =>
          simp only [h1] at h
          obtain ⟨hxb, hm32, hval⟩ := st.matchWideMulPairU32_ok hinv h
          refine ⟨hxb, hm32, ?_⟩
          rw [hvm]; simp only [Node.sem]; rw [BitVec.mul_comm]; exact hval
      · cases h

theorem SState.matchWideShiftDirectU32_ok {p : Prog} {env : Nat → Nat} {k : Nat} {st : SState}
    (hinv : Inv p env k st) {sha x : Arg} {sh m s : Nat}
    (h : st.matchWideShiftDirectU32 sha sh = some (x, m, s)) :
    let get := getA (p.vals env)
    sh < 64 ∧ 32 + s = sh ∧ x.before k = true ∧ m < 2 ^ 32 ∧ s < 32 ∧
    sha.val get 64 = (x.val get 32).setWidth 64 * BitVec.ofNat 64 m := by
  unfold SState.matchWideShiftDirectU32 at h
  split at h
  · next hrange =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrange
    cases hm : st.matchWideMulU32 sha with
    | none => simp [hm] at h
    | some xm =>
      obtain ⟨x0, m0⟩ := xm
      simp only [hm, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨hxb, hm32, hvm⟩ := st.matchWideMulU32_ok hinv hm
      exact ⟨hrange.2, by omega, hxb, hm32, by omega, hvm⟩
  · cases h

theorem SState.matchWideShiftMulU32_ok {p : Prog} {env : Nat → Nat} {k : Nat} {st : SState}
    (hinv : Inv p env k st) {a x : Arg} {m s : Nat}
    (h : st.matchWideShiftMulU32 a = some (x, m, s)) :
    let get := getA (p.vals env)
    x.before k = true ∧ m < 2 ^ 32 ∧ s < 32 ∧
    a.val get 64 = ((x.val get 32).setWidth 64 * BitVec.ofNat 64 m) >>> (32 + s) := by
  unfold SState.matchWideShiftMulU32 at h
  cases a with
  | imm _ => cases h
  | node shIdx =>
    cases hmsh : st.mapped[shIdx]? with
    | none => simp [hmsh] at h
    | some shN =>
      obtain ⟨shop, shw, shaw, sha, shb, shc⟩ := shN
      simp only [hmsh] at h
      split at h
      · next hshN =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hshN
        obtain ⟨rfl, rfl⟩ := hshN
        cases shb with
        | node _ => cases h
        | imm shv =>
          dsimp only at h
          obtain ⟨hshk, gsh⟩ := mapped_get_ok hinv hmsh
          have hvsh := node_val_eq_sem gsh
          simp only at hvsh
          have hsh_bv : BitVec.ofNat 64 shv = BitVec.ofNat 64 (shv % 2 ^ 64) := by
            apply BitVec.eq_of_toNat_eq; simp
          cases hdir : st.matchWideShiftDirectU32 sha (shv % 2 ^ 64) with
          | some res =>
            simp only [hdir, Option.some.injEq] at h
            subst h
            obtain ⟨hshlt, h32s, hxb, hm32, hslt, hvm⟩ := st.matchWideShiftDirectU32_ok hinv hdir
            refine ⟨hxb, hm32, hslt, ?_⟩
            rw [hvsh]
            simp only [Node.sem, Arg.val_imm, hvm, hsh_bv,
              bitvec_ushiftRight_ofNat64 _ _ hshlt, h32s]
          | none =>
            simp only [hdir] at h
            split at h
            · next hshlt =>
              cases sha with
              | imm _ => cases h
              | node sh1Idx =>
                cases hmsh1 : st.mapped[sh1Idx]? with
                | none => simp [hmsh1] at h
                | some sh1N =>
                  obtain ⟨sh1op, sh1w, sh1aw, sh1a, sh1b, sh1c⟩ := sh1N
                  simp only [hmsh1] at h
                  split at h
                  · next hsh1N =>
                    simp only [Bool.and_eq_true, beq_iff_eq] at hsh1N
                    obtain ⟨rfl, rfl⟩ := hsh1N
                    cases sh1b with
                    | node _ => cases h
                    | imm sh1v =>
                      dsimp only at h
                      split at h
                      · next hcomb =>
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcomb
                        obtain ⟨⟨hsh1lt, hge32⟩, hlt64⟩ := hcomb
                        cases hmul : st.matchWideMulU32 sh1a with
                        | none => simp [hmul] at h
                        | some xm =>
                          obtain ⟨x0, m0⟩ := xm
                          simp only [hmul, Option.some.injEq, Prod.mk.injEq] at h
                          obtain ⟨rfl, rfl, rfl⟩ := h
                          obtain ⟨hsh1k, gsh1⟩ := mapped_get_ok hinv hmsh1
                          have hvsh1 := node_val_eq_sem gsh1
                          simp only at hvsh1
                          obtain ⟨hxb, hm32, hvm⟩ := st.matchWideMulU32_ok hinv hmul
                          have hsh1_bv : BitVec.ofNat 64 sh1v = BitVec.ofNat 64 (sh1v % 2 ^ 64) := by
                            apply BitVec.eq_of_toNat_eq; simp
                          refine ⟨hxb, hm32, by omega, ?_⟩
                          rw [hvsh]
                          simp only [Node.sem, hvsh1, hvm, Arg.val_imm, hsh_bv, hsh1_bv,
                            bitvec_ushiftRight_ofNat64 _ _ hshlt,
                            bitvec_ushiftRight_ofNat64 _ _ hsh1lt,
                            bitvec_ushiftRight_add64,
                            show 32 + (sh1v % 2 ^ 64 + shv % 2 ^ 64 - 32) = sh1v % 2 ^ 64 + shv % 2 ^ 64 by omega]
                      · cases h
                  · cases h
            · cases h
      · cases h

theorem SState.matchMulHiU32_ok {p : Prog} {env : Nat → Nat} {k : Nat} {st : SState}
    (hinv : Inv p env k st) {a x : Arg} {m s0 : Nat}
    (h : st.matchMulHiU32 a = some (x, m, s0)) :
    let get := getA (p.vals env)
    x.before k = true ∧ m < 2 ^ 32 ∧ s0 < 32 ∧
    a.val get 32 = (((x.val get 32).setWidth 64 * BitVec.ofNat 64 m) >>> (32 + s0)).setWidth 32 := by
  unfold SState.matchMulHiU32 at h
  cases a with
  | imm _ => cases h
  | node hIdx =>
    cases hmh : st.mapped[hIdx]? with
    | none => simp [hmh] at h
    | some hN =>
      obtain ⟨hop, hw, haw, ha, hb, hc⟩ := hN
      simp only [hmh] at h
      split at h
      · next hdims =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hdims
        obtain ⟨rfl, rfl⟩ := hdims
        obtain ⟨hhk, gh⟩ := mapped_get_ok hinv hmh
        have hvh := node_val_eq_sem gh
        simp only at hvh
        cases hop with
        | extract lo =>
          cases lo with
          | zero =>
            simp only at h
            obtain ⟨hxb, hm32, hs0, hvs⟩ := st.matchWideShiftMulU32_ok hinv h
            refine ⟨hxb, hm32, hs0, ?_⟩
            rw [hvh]; simp only [Node.sem, hvs, bitvec_extract0_64_32]
          | succ lo' =>
            cases h32 : decide (lo' + 1 = 32) with
            | false =>
              have hne : lo' + 1 ≠ 32 := of_decide_eq_false h32
              simp [hne] at h
            | true =>
              have heq32 : lo' + 1 = 32 := of_decide_eq_true h32
              rw [heq32] at h hvh
              simp only at h
              cases hmul : st.matchWideMulU32 ha with
              | none => simp [hmul] at h
              | some xm =>
                obtain ⟨x0, m0⟩ := xm
                simp only [hmul, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, rfl⟩ := h
                obtain ⟨hxb, hm32, hvm⟩ := st.matchWideMulU32_ok hinv hmul
                refine ⟨hxb, hm32, by decide, ?_⟩
                rw [hvh]; simp only [Node.sem, hvm, Nat.add_zero, bitvec_extract32_64_32]
        | _ => cases h
      · cases h

theorem SState.matchFastDivAddPairU32_ok {p : Prog} {env : Nat → Nat} {k : Nat} {st : SState}
    (hinv : Inv p env k st) {q0Arg halfArg x : Arg} {sShift d : Nat} (hs : sShift < 31)
    (h : st.matchFastDivAddPairU32 q0Arg halfArg sShift = some (x, d)) :
    let get := getA (p.vals env)
    x.before k = true ∧ 0 < d ∧ d < 2 ^ 32 ∧
    (q0Arg.val get 32 + halfArg.val get 32) >>> BitVec.ofNat 32 sShift =
      (x.val get 32).smtUDiv (BitVec.ofNat 32 d) := by
  unfold SState.matchFastDivAddPairU32 at h
  cases hmh : st.matchMulHiU32 q0Arg with
  | none => simp [hmh] at h
  | some qinfo =>
    obtain ⟨x0, mLow, s0⟩ := qinfo
    simp only [hmh] at h
    split at h
    · next hs0 =>
      simp only [beq_iff_eq] at hs0
      subst hs0
      cases halfArg with
      | imm _ => cases h
      | node halfIdx =>
        cases hmhalf : st.mapped[halfIdx]? with
        | none => simp [hmhalf] at h
        | some halfN =>
          obtain ⟨hop, hw, haw, ha, hb, hc⟩ := halfN
          simp only [hmhalf] at h
          split at h
          · next hhalf =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hhalf
            obtain ⟨⟨rfl, rfl⟩, hb1⟩ := hhalf
            cases ha with
            | imm _ => cases h
            | node subIdx =>
              cases hmsub : st.mapped[subIdx]? with
              | none => simp [hmsub] at h
              | some subN =>
                obtain ⟨sop, sw, saw, sa, sb, sc⟩ := subN
                simp only [hmsub] at h
                split at h
                · next hsub =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at hsub
                  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hsub
                  cases hcd : candDiv32 (2 ^ 32 + mLow) (sShift + 1) with
                  | none => simp [hcd] at h
                  | some d0 =>
                    simp only [hcd] at h
                    split at h
                    · next hchk =>
                      simp only [Option.some.injEq, Prod.mk.injEq] at h
                      obtain ⟨rfl, rfl⟩ := h
                      obtain ⟨hd0, hd32⟩ := candDiv32_bounds hcd
                      obtain ⟨hxb, -, -, hvq0⟩ := st.matchMulHiU32_ok hinv hmh
                      obtain ⟨-, ghalf⟩ := mapped_get_ok hinv hmhalf
                      obtain ⟨-, gsub⟩ := mapped_get_ok hinv hmsub
                      have hvhalf := node_val_eq_sem ghalf
                      have hvsub := node_val_eq_sem gsub
                      simp only at hvhalf hvsub
                      have hb1v : hb.val (getA (p.vals env)) 32 = 1#32 := Arg.val_of_immIs hb1 _
                      refine ⟨hxb, hd0, hd32, ?_⟩
                      have hsound := AIRLean.Prove.FastDivmod.fastDivBV32Add_sound hchk (sa.val (getA (p.vals env)) 32)
                      rw [bitvec_smtUDiv_eq_udiv32 hd0 hd32, ← hsound]
                      unfold AIRLean.Prove.FastDivmod.fastDivBV32Add
                      simp only [Nat.add_sub_cancel, hvhalf, hvsub, Node.sem, hb1v, hvq0,
                        Nat.add_zero, BitVec.ushiftRight_eq', BitVec.toNat_ofNat,
                        Nat.mod_eq_of_lt (by omega : sShift < 2 ^ 32)]
                    · cases h
                · cases h
          · cases h
    · cases h

theorem SState.matchFastDivAddU32_ok {p : Prog} {env : Nat → Nat} {k : Nat} {st : SState}
    (hinv : Inv p env k st) {a x : Arg} {sShift d : Nat}
    (h : st.matchFastDivAddU32 a sShift = some (x, d)) :
    let get := getA (p.vals env)
    x.before k = true ∧ 0 < d ∧ d < 2 ^ 32 ∧
    a.val get 32 >>> BitVec.ofNat 32 sShift = (x.val get 32).smtUDiv (BitVec.ofNat 32 d) := by
  unfold SState.matchFastDivAddU32 at h
  split at h
  · next hs =>
    cases a with
    | imm _ => cases h
    | node addIdx =>
      cases hmadd : st.mapped[addIdx]? with
      | none => simp [hmadd] at h
      | some addN =>
        obtain ⟨aop, aw, aaw, aa, ab, ac⟩ := addN
        simp only [hmadd] at h
        split at h
        · next hadd =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hadd
          obtain ⟨rfl, rfl⟩ := hadd
          obtain ⟨-, gadd⟩ := mapped_get_ok hinv hmadd
          have hvadd := node_val_eq_sem gadd
          simp only at hvadd
          cases h1 : st.matchFastDivAddPairU32 aa ab sShift with
          | some xd =>
            simp only [h1, Option.some.injEq] at h
            subst h
            obtain ⟨hxb, hd0, hd32, hval⟩ := st.matchFastDivAddPairU32_ok hinv hs h1
            exact ⟨hxb, hd0, hd32, by simpa [hvadd, Node.sem] using hval⟩
          | none =>
            simp only [h1] at h
            obtain ⟨hxb, hd0, hd32, hval⟩ := st.matchFastDivAddPairU32_ok hinv hs h
            refine ⟨hxb, hd0, hd32, ?_⟩
            rw [hvadd]; simp only [Node.sem]; rw [BitVec.add_comm]; exact hval
        · cases h
  · cases h

theorem SState.matchRecipLshrStdU32_ok {p : Prog} {env : Nat → Nat} {k : Nat} {st : SState}
    (hinv : Inv p env k st) {a x : Arg} {s2 d : Nat}
    (h : st.matchRecipLshrStdU32 a s2 = some (x, d)) :
    let get := getA (p.vals env)
    x.before k = true ∧ 0 < d ∧ d < 2 ^ 32 ∧
    a.val get 32 >>> BitVec.ofNat 32 s2 = (x.val get 32).smtUDiv (BitVec.ofNat 32 d) := by
  unfold SState.matchRecipLshrStdU32 at h
  cases hmh : st.matchMulHiU32 a with
  | none => simp [hmh] at h
  | some res =>
    obtain ⟨x0, mv, s0⟩ := res
    simp only [hmh] at h
    split at h
    · next hslt =>
      cases hcd : candDiv32 mv (s0 + s2) with
      | none => simp [hcd] at h
      | some d0 =>
        simp only [hcd] at h
        split at h
        · next hchk =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hd0, hd32⟩ := candDiv32_bounds hcd
          obtain ⟨hxb, -, -, hvmh⟩ := st.matchMulHiU32_ok hinv hmh
          refine ⟨hxb, hd0, hd32, ?_⟩
          have hsound := AIRLean.Prove.FastDivmod.fastDivBV32_sound hchk (x0.val (getA (p.vals env)) 32)
          rw [bitvec_smtUDiv_eq_udiv32 hd0 hd32, ← hsound]
          simp only [hvmh, bitvec_ushiftRight_setWidth32 _ s0 s2 (by omega),
            AIRLean.Prove.FastDivmod.fastDivBV32]
        · cases h
    · cases h

theorem SState.matchRecipDivU32_ok {p : Prog} {env : Nat → Nat} {k : Nat} {st : SState}
    (hinv : Inv p env k st) {m : Node} {x : Arg} {d : Nat}
    (h : st.matchRecipDivU32 m = some (x, d)) :
    let get := getA (p.vals env)
    m.w = 32 ∧ m.op ≠ .var ∧ x.before k = true ∧ 0 < d ∧ d < 2 ^ 32 ∧
    (⟨m.sem k env get⟩ : PBV) = ⟨(x.val get 32).smtUDiv (BitVec.ofNat 32 d)⟩ := by
  obtain ⟨mop, mw, maw, ma, mb, mc⟩ := m
  unfold SState.matchRecipDivU32 at h
  simp only at h
  split at h
  · cases h
  · next hne =>
    have hmw : mw = 32 := by
      by_cases h' : mw = 32
      · exact h'
      · simp [h'] at hne
    subst hmw
    cases mop with
    | extract lo =>
      simp only at h
      split at h
      · cases h
      · next hawn =>
        have hmaw : maw = 64 := by
          by_cases h' : maw = 64
          · exact h'
          · simp [h'] at hawn
        subst hmaw
        split at h
        · next hlo0 =>
          simp only [beq_iff_eq] at hlo0; subst hlo0
          cases hws : st.matchWideShiftMulU32 ma with
          | none => simp [hws] at h
          | some res =>
            obtain ⟨x0, mv, s⟩ := res
            simp only [hws] at h
            cases hcd : candDiv32 mv s with
            | none => simp [hcd] at h
            | some d0 =>
              simp only [hcd] at h
              split at h
              · next hchk =>
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                obtain ⟨hd0, hd32⟩ := candDiv32_bounds hcd
                obtain ⟨hxb, -, -, hvs⟩ := st.matchWideShiftMulU32_ok hinv hws
                refine ⟨rfl, (fun h => by cases h), hxb, hd0, hd32, ?_⟩
                congr 1
                have hsound := AIRLean.Prove.FastDivmod.fastDivBV32_sound hchk (x0.val (getA (p.vals env)) 32)
                rw [bitvec_smtUDiv_eq_udiv32 hd0 hd32, ← hsound]
                simp only [Node.sem, hvs, bitvec_extract0_64_32,
                  AIRLean.Prove.FastDivmod.fastDivBV32]
              · cases h
        · split at h
          · next hlo32 =>
            simp only [beq_iff_eq] at hlo32; subst hlo32
            cases hwm : st.matchWideMulU32 ma with
            | none => simp [hwm] at h
            | some res =>
              obtain ⟨x0, mv⟩ := res
              simp only [hwm] at h
              cases hcd : candDiv32 mv 0 with
              | none => simp [hcd] at h
              | some d0 =>
                simp only [hcd] at h
                split at h
                · next hchk =>
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  obtain ⟨hd0, hd32⟩ := candDiv32_bounds hcd
                  obtain ⟨hxb, -, hvm⟩ := st.matchWideMulU32_ok hinv hwm
                  refine ⟨rfl, (fun h => by cases h), hxb, hd0, hd32, ?_⟩
                  congr 1
                  have hsound := AIRLean.Prove.FastDivmod.fastDivBV32_sound hchk (x0.val (getA (p.vals env)) 32)
                  rw [bitvec_smtUDiv_eq_udiv32 hd0 hd32, ← hsound]
                  simp only [Node.sem, hvm, bitvec_extract32_64_32, Nat.add_zero,
                    AIRLean.Prove.FastDivmod.fastDivBV32]
                · cases h
          · cases h
    | lshr =>
      simp only at h
      cases mb with
      | node _ => cases h
      | imm sv =>
        dsimp only at h
        have hs2_bv : BitVec.ofNat 32 sv = BitVec.ofNat 32 (sv % 2 ^ 32) := by
          apply BitVec.eq_of_toNat_eq; simp
        cases hstd : st.matchRecipLshrStdU32 ma (sv % 2 ^ 32) with
        | some xd =>
          simp only [hstd, Option.some.injEq] at h
          subst h
          obtain ⟨hxb, hd0, hd32, hval⟩ := st.matchRecipLshrStdU32_ok hinv hstd
          refine ⟨rfl, (fun h => by cases h), hxb, hd0, hd32, ?_⟩
          congr 1
          simp only [Node.sem, Arg.val_imm, hs2_bv, hval]
        | none =>
          simp only [hstd] at h
          obtain ⟨hxb, hd0, hd32, hval⟩ := st.matchFastDivAddU32_ok hinv h
          refine ⟨rfl, (fun h => by cases h), hxb, hd0, hd32, ?_⟩
          congr 1
          simp only [Node.sem, Arg.val_imm, hs2_bv, hval]
    | _ => cases h

theorem bitvec_fastDiv64_eq_zext {d m s : Nat}
    (hchk : AIRLean.Prove.FastDivmod.fastDivBV32CheckB d m s = true) (x : BitVec 32) :
    (x.setWidth 64 * BitVec.ofNat 64 m) >>> (32 + s) =
      (x.smtUDiv (BitVec.ofNat 32 d)).setWidth 64 := by
  have hchk0 := hchk
  simp only [AIRLean.Prove.FastDivmod.fastDivBV32CheckB, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hdiv, hd32⟩, hm32⟩, _⟩ := hchk
  have hd0 : 0 < d := by
    simp only [AIRLean.Prove.FastDivmod.fastDivCheckB, Bool.and_eq_true, decide_eq_true_eq] at hdiv
    exact hdiv.1.1
  have hx : x.toNat < 2 ^ 32 := x.isLt
  have hxm64 : x.toNat * m < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hx hm32) (by decide)
  have hm64 : m < 2 ^ 64 := Nat.lt_trans hm32 (by decide)
  have hnat := AIRLean.Prove.FastDivmod.fastDiv_sound hdiv hx
  have hq32 : x.toNat / d < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
  rw [bitvec_smtUDiv_eq_udiv32 hd0 hd32]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, BitVec.toNat_udiv, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (Nat.lt_trans hx (by decide)), Nat.mod_eq_of_lt hm64,
    Nat.mod_eq_of_lt hxm64, hnat, Nat.mod_eq_of_lt hd32,
    Nat.mod_eq_of_lt (Nat.lt_trans hq32 (by decide))]

theorem bitvec_zext_smtUDiv64 {d : Nat} (hd0 : 0 < d) (hd32 : d < 2 ^ 32) (x : BitVec 32) :
    (x.setWidth 64).smtUDiv (BitVec.ofNat 64 d) = (x.smtUDiv (BitVec.ofNat 32 d)).setWidth 64 := by
  have hd64 : d < 2 ^ 64 := Nat.lt_trans hd32 (by decide)
  have hnz64 : BitVec.ofNat 64 d ≠ 0 := by
    intro h
    have h0 := congrArg BitVec.toNat h
    have hz : (0 : BitVec 64).toNat = 0 := rfl
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd64, hz] at h0
    omega
  rw [bitvec_smtUDiv_eq_udiv32 hd0 hd32]
  simp only [BitVec.smtUDiv, hnz64, ↓reduceIte, BitVec.udiv_eq]
  have hx : x.toNat < 2 ^ 32 := x.isLt
  have hq32 : x.toNat / d < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_udiv, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (Nat.lt_trans hx (by decide)), Nat.mod_eq_of_lt hd64,
    Nat.mod_eq_of_lt hd32, Nat.mod_eq_of_lt (Nat.lt_trans hq32 (by decide))]

theorem mkUDiv64Node_sem {zArg x : Arg} {d k : Nat} {env : Nat → Nat} {get : Nat → PBV}
    (hz : zArg.val get 64 = (x.val get 32).setWidth 64) (hzb : zArg.before k = true)
    (hd0 : 0 < d) (hd32 : d < 2 ^ 32) :
    (mkUDiv64Node zArg d).w = 64 ∧ (mkUDiv64Node zArg d).shapeOK = true ∧
    (mkUDiv64Node zArg d).a.before k = true ∧ (mkUDiv64Node zArg d).b.before k = true ∧
    (mkUDiv64Node zArg d).c.before k = true ∧
    (⟨(mkUDiv64Node zArg d).sem k env get⟩ : PBV) =
      ⟨((x.val get 32).smtUDiv (BitVec.ofNat 32 d)).setWidth 64⟩ := by
  unfold mkUDiv64Node
  cases hp : exactPow2? 32 d with
  | some j =>
    obtain ⟨hj32, hd⟩ := exactPow2?_ok hp
    have hj64 : j < 64 := by omega
    refine ⟨rfl, rfl, hzb, rfl, rfl, ?_⟩
    congr 1
    simp only [Node.sem, Arg.val_imm, hz]
    have hbv64 : BitVec.ofNat 64 d = BitVec.ofNat 64 (2 ^ j) := by
      apply BitVec.eq_of_toNat_eq
      have hpow32 : 2 ^ j < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) hj32
      have hpow64 : 2 ^ j < 2 ^ 64 := Nat.lt_trans hpow32 (by decide)
      have hd_eq : d = 2 ^ j := by rw [← Nat.mod_eq_of_lt hd32]; exact hd
      simp [hd_eq, Nat.mod_eq_of_lt hpow64]
    rw [← bitvec_smtUDiv_pow2 _ hj64, ← hbv64, bitvec_zext_smtUDiv64 hd0 hd32]
  | none =>
    refine ⟨rfl, rfl, hzb, rfl, rfl, ?_⟩
    congr 1
    simp only [Node.sem, Arg.val_imm, hz, bitvec_zext_smtUDiv64 hd0 hd32]

theorem SState.matchWideShiftArgsU32_ok {p : Prog} {env : Nat → Nat} {k : Nat} {st : SState}
    (hinv : Inv p env k st) {sha x : Arg} {shv mv s : Nat}
    (hm : st.matchWideShiftArgsU32 sha (shv % 2 ^ 64) = some (x, mv, s)) :
    sha.val (getA (p.vals env)) 64 >>> BitVec.ofNat 64 shv =
      ((x.val (getA (p.vals env)) 32).setWidth 64 * BitVec.ofNat 64 mv) >>> (32 + s) := by
  have hsh_bv : BitVec.ofNat 64 shv = BitVec.ofNat 64 (shv % 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq; simp
  unfold SState.matchWideShiftArgsU32 at hm
  cases hdir : st.matchWideShiftDirectU32 sha (shv % 2 ^ 64) with
  | some res =>
    simp only [hdir, Option.some.injEq] at hm
    subst hm
    obtain ⟨hshlt, h32s, -, -, -, hvm⟩ := st.matchWideShiftDirectU32_ok hinv hdir
    rw [hvm, hsh_bv, bitvec_ushiftRight_ofNat64 _ _ hshlt, h32s]
  | none =>
    simp only [hdir] at hm
    split at hm
    · next hshlt =>
      cases sha with
      | imm _ => cases hm
      | node sh1Idx =>
        cases hmsh1 : st.mapped[sh1Idx]? with
        | none => simp [hmsh1] at hm
        | some sh1N =>
          obtain ⟨sh1op, sh1w, sh1aw, sh1a, sh1b, sh1c⟩ := sh1N
          simp only [hmsh1] at hm
          split at hm
          · next hsh1N =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hsh1N
            obtain ⟨rfl, rfl⟩ := hsh1N
            cases sh1b with
            | node _ => cases hm
            | imm sh1v =>
              dsimp only at hm
              split at hm
              · next hcomb =>
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hcomb
                obtain ⟨⟨hsh1lt, hge32⟩, hlt64⟩ := hcomb
                cases hmul : st.matchWideMulU32 sh1a with
                | none => simp [hmul] at hm
                | some xm =>
                  obtain ⟨x0, m0⟩ := xm
                  simp only [hmul, Option.some.injEq, Prod.mk.injEq] at hm
                  obtain ⟨rfl, rfl, rfl⟩ := hm
                  obtain ⟨-, gsh1⟩ := mapped_get_ok hinv hmsh1
                  have hvsh1 := node_val_eq_sem gsh1
                  simp only at hvsh1
                  obtain ⟨-, -, hvm⟩ := st.matchWideMulU32_ok hinv hmul
                  have hsh1_bv : BitVec.ofNat 64 sh1v = BitVec.ofNat 64 (sh1v % 2 ^ 64) := by
                    apply BitVec.eq_of_toNat_eq; simp
                  rw [hvsh1]
                  simp only [Node.sem, hvm, Arg.val_imm, hsh_bv, hsh1_bv,
                    bitvec_ushiftRight_ofNat64 _ _ hshlt,
                    bitvec_ushiftRight_ofNat64 _ _ hsh1lt,
                    bitvec_ushiftRight_add64,
                    show 32 + (sh1v % 2 ^ 64 + shv % 2 ^ 64 - 32) = sh1v % 2 ^ 64 + shv % 2 ^ 64 by omega]
              · cases hm
          · cases hm
    · cases hm

theorem SState.matchRecipDiv64_ok {p : Prog} {env : Nat → Nat} {k : Nat} {st : SState}
    (hinv : Inv p env k st) {m n64 : Node} (h : st.matchRecipDiv64 m = some n64) :
    n64.w = m.w ∧ (m.op = .var → n64.op = .var) ∧
    n64.shapeOK = true ∧ n64.a.before k = true ∧
    n64.b.before k = true ∧ n64.c.before k = true ∧
    (⟨n64.sem k env (getA (p.vals env))⟩ : PBV) =
      ⟨m.sem k env (getA (p.vals env))⟩ := by
  obtain ⟨mop, mw, maw, ma, mb, mc⟩ := m
  unfold SState.matchRecipDiv64 at h
  simp only at h
  split at h
  · cases h
  · next hcond =>
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or] at hcond
    have hmop : mop = Op.lshr := Decidable.of_not_not hcond.1
    have hmw : mw = 64 := Decidable.of_not_not hcond.2
    subst hmop; subst hmw
    cases mb with
    | node _ => cases h
    | imm shv =>
      dsimp only at h
      cases hmeq : st.matchWideShiftArgsU32 ma (shv % 2 ^ 64) with
      | none => simp [hmeq] at h
      | some res =>
        obtain ⟨x, mv, s⟩ := res
        simp only [hmeq] at h
        have hval := st.matchWideShiftArgsU32_ok hinv hmeq
        cases hcd : candDiv32 mv s with
        | none => simp [hcd] at h
        | some d =>
          simp only [hcd] at h
          split at h
          · next hchk =>
            obtain ⟨hd0, hd32⟩ := candDiv32_bounds hcd
            have hfast64 := bitvec_fastDiv64_eq_zext hchk (x.val (getA (p.vals env)) 32)
            have hfallback : ∀ (res : Option Node),
                (let zNode : Node := { op := .zext, w := 64, aw := 32, a := x }
                 match st.cse[zNode]? with
                 | some zIdx =>
                   if st.mapped[zIdx]? == some zNode then some (mkUDiv64Node (.node zIdx) d)
                   else none
                 | none => none) = some n64 →
                n64.w = 64 ∧ (Op.lshr = .var → n64.op = .var) ∧
                n64.shapeOK = true ∧ n64.a.before k = true ∧
                n64.b.before k = true ∧ n64.c.before k = true ∧
                (⟨n64.sem k env (getA (p.vals env))⟩ : PBV) =
                  ⟨(⟨Op.lshr, 64, maw, ma, .imm shv, mc⟩ : Node).sem k env (getA (p.vals env))⟩ := by
              intro _ hfb
              dsimp only at hfb
              cases hcsez : st.cse[({ op := .zext, w := 64, aw := 32, a := x } : Node)]? with
              | none => simp [hcsez] at hfb
              | some zIdx =>
                simp only [hcsez] at hfb
                split at hfb
                · next hmz =>
                  simp only [Option.some.injEq] at hfb
                  subst hfb
                  simp only [beq_iff_eq] at hmz
                  obtain ⟨hzk, gz⟩ := mapped_get_ok hinv hmz
                  have hvz := node_val_eq_sem gz
                  simp only [Node.sem] at hvz
                  have hzb : (Arg.node zIdx).before k = true := by simp [Arg.before, hzk]
                  obtain ⟨hw, hsh', ha', hb', hc', hsem64⟩ :=
                    mkUDiv64Node_sem (env := env) (k := k) hvz hzb hd0 hd32
                  refine ⟨hw, (fun h => by cases h), hsh', ha', hb', hc', ?_⟩
                  rw [hsem64]
                  congr 1
                  simp only [Node.sem, Arg.val_imm, hval, hfast64]
                · cases hfb
            cases hcseu : st.cse[(mkUDiv32Node x d).canon]? with
            | none =>
              simp only [hcseu] at h
              exact hfallback none h
            | some uIdx =>
              simp only [hcseu] at h
              split at h
              · next hmu =>
                simp only [Option.some.injEq] at h
                subst h
                simp only [beq_iff_eq] at hmu
                obtain ⟨huk, gu⟩ := mapped_get_ok hinv hmu
                have hvu := node_val_eq_sem gu
                have hucw : (mkUDiv32Node x d).canon.w = 32 := by
                  simp [Node.canon, (mkUDiv32Node_sem x d uIdx env (getA (p.vals env))).1]
                have hucsem : (⟨(mkUDiv32Node x d).canon.sem uIdx env (getA (p.vals env))⟩ : PBV) =
                    ⟨(x.val (getA (p.vals env)) 32).smtUDiv (BitVec.ofNat 32 d)⟩ := by
                  rw [Node.sem_canon]
                  exact (mkUDiv32Node_sem x d uIdx env (getA (p.vals env))).2.2.2.2.2
                have hu32 : (Arg.node uIdx).val (getA (p.vals env)) 32 =
                    (x.val (getA (p.vals env)) 32).smtUDiv (BitVec.ofNat 32 d) := by
                  have h1 : (⟨(Arg.node uIdx).val (getA (p.vals env)) (mkUDiv32Node x d).canon.w⟩ : PBV) =
                      ⟨(x.val (getA (p.vals env)) 32).smtUDiv (BitVec.ofNat 32 d)⟩ := by
                    rw [hvu]; exact hucsem
                  have h2 := congrArg (fun pb : PBV => pb.bv.setWidth 32) h1
                  rw [hucw] at h2
                  simpa using h2
                refine ⟨rfl, (fun h => by cases h), (by simp [Node.shapeOK]),
                  (by simp [Arg.before, huk]), rfl, rfl, ?_⟩
                congr 1
                simp only [Node.sem, Arg.val_imm, hu32, hval, hfast64]
              · exact hfallback none h
          · cases h

theorem SState.matchUDiv32From64_ok {p : Prog} {env : Nat → Nat} {k : Nat} {st : SState}
    (hinv : Inv p env k st) {m eNode : Node} (h : st.matchUDiv32From64 m = some eNode) :
    eNode.w = m.w ∧ (m.op = .var → eNode.op = .var) ∧
    eNode.shapeOK = true ∧ eNode.a.before k = true ∧
    eNode.b.before k = true ∧ eNode.c.before k = true ∧
    (⟨eNode.sem k env (getA (p.vals env))⟩ : PBV) =
      ⟨m.sem k env (getA (p.vals env))⟩ := by
  obtain ⟨mop, mw, maw, ma, mb, mc⟩ := m
  unfold SState.matchUDiv32From64 at h
  simp only at h
  split at h
  · cases h
  · next hcond =>
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or] at hcond
    have hmop : mop = Op.udiv := Decidable.of_not_not hcond.1
    have hmw : mw = 32 := Decidable.of_not_not hcond.2
    subst hmop; subst hmw
    cases mb with
    | node _ => cases h
    | imm v =>
      dsimp only at h
      split at h
      · next hd0 =>
        cases hcsez : st.cse[({ op := .zext, w := 64, aw := 32, a := ma } : Node)]? with
        | none => simp [hcsez] at h
        | some zIdx =>
          simp only [hcsez] at h
          split at h
          · next hmz =>
            simp only [beq_iff_eq] at hmz
            cases hcseu : st.cse[({ op := .udiv, w := 64, a := .node zIdx, b := .imm (v % 2 ^ 32) } : Node)]? with
            | none => simp [hcseu] at h
            | some u64Idx =>
              simp only [hcseu] at h
              split at h
              · next hmu64 =>
                simp only [Option.some.injEq] at h
                subst h
                simp only [beq_iff_eq] at hmu64
                obtain ⟨-, gz⟩ := mapped_get_ok hinv hmz
                obtain ⟨hu64k, gu64⟩ := mapped_get_ok hinv hmu64
                have hvz := node_val_eq_sem gz
                have hvu64 := node_val_eq_sem gu64
                simp only [Node.sem, Arg.val_imm] at hvz hvu64
                have hd32 : v % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt v (by decide)
                have hv_eq : BitVec.ofNat 32 v = BitVec.ofNat 32 (v % 2 ^ 32) := by
                  apply BitVec.eq_of_toNat_eq; simp
                refine ⟨rfl, (fun h => by cases h), (by simp [Node.shapeOK]),
                  (by simp [Arg.before, hu64k]), rfl, rfl, ?_⟩
                congr 1
                simp only [Node.sem, Arg.val_imm, hv_eq, hvu64, hvz,
                  bitvec_zext_smtUDiv64 hd0 hd32, bitvec_extract0_64_32,
                  BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
              · cases h
          · cases h
      · cases h

theorem SState.rewriteNode_ok {p : Prog} {env : Nat → Nat} {k : Nat} {st : SState}
    (hinv : Inv p env k st) (m : Node)
    (hsh : m.shapeOK = true) (ha : m.a.before k = true) (hb : m.b.before k = true)
    (hc : m.c.before k = true) :
    (st.rewriteNode m).w = m.w ∧ (m.op = .var → (st.rewriteNode m).op = .var) ∧
    (st.rewriteNode m).shapeOK = true ∧ (st.rewriteNode m).a.before k = true ∧
    (st.rewriteNode m).b.before k = true ∧ (st.rewriteNode m).c.before k = true ∧
    (⟨(st.rewriteNode m).sem k env (getA (p.vals env))⟩ : PBV) =
      ⟨m.sem k env (getA (p.vals env))⟩ := by
  obtain ⟨mop, mw, maw, ma, mb, mc⟩ := m
  suffices ∀ m', st.rewriteNode ⟨mop, mw, maw, ma, mb, mc⟩ = m' →
      m'.w = mw ∧ (mop = .var → m'.op = .var) ∧
      m'.shapeOK = true ∧ m'.a.before k = true ∧
      m'.b.before k = true ∧ m'.c.before k = true ∧
      (⟨m'.sem k env (getA (p.vals env))⟩ : PBV) =
        ⟨(⟨mop, mw, maw, ma, mb, mc⟩ : Node).sem k env (getA (p.vals env))⟩ by
    exact this _ rfl
  intro m' hrew
  have hbase : mw = mw ∧ (mop = .var → mop = .var) ∧ (⟨mop, mw, maw, ma, mb, mc⟩ : Node).shapeOK = true ∧
      ma.before k = true ∧ mb.before k = true ∧ mc.before k = true ∧
      (⟨(⟨mop, mw, maw, ma, mb, mc⟩ : Node).sem k env (getA (p.vals env))⟩ : PBV) =
        ⟨(⟨mop, mw, maw, ma, mb, mc⟩ : Node).sem k env (getA (p.vals env))⟩ :=
    ⟨rfl, id, hsh, ha, hb, hc, rfl⟩
  unfold SState.rewriteNode at hrew
  simp only at hrew
  cases hrec : st.matchRecipDivU32 ⟨mop, mw, maw, ma, mb, mc⟩ with
  | some xd =>
    obtain ⟨x, d⟩ := xd
    simp only [hrec] at hrew
    obtain ⟨hmw, hnevar, hxb, _, _, hsem⟩ := st.matchRecipDivU32_ok hinv hrec
    obtain ⟨hw, hsh', ha', hb', hc', hmk⟩ := mkUDiv32Node_sem x d k env (getA (p.vals env))
    cases h64 : st.matchUDiv32From64 (mkUDiv32Node x d) with
    | some eNode =>
      simp only [h64] at hrew
      subst hrew
      obtain ⟨ew, -, esh, ea, eb, ec, esem⟩ := st.matchUDiv32From64_ok hinv h64
      exact ⟨ew.trans (hw.trans hmw.symm), fun hv => absurd hv hnevar, esh, ea, eb, ec,
        esem.trans (hmk.trans hsem.symm)⟩
    | none =>
      simp only [h64] at hrew
      subst hrew
      exact ⟨hw.trans hmw.symm, fun hv => absurd hv hnevar, hsh', by rw [ha']; exact hxb, hb', hc',
        hmk.trans hsem.symm⟩
  | none =>
  simp only [hrec] at hrew
  cases hrec64 : st.matchRecipDiv64 ⟨mop, mw, maw, ma, mb, mc⟩ with
  | some n64 =>
    simp only [hrec64] at hrew
    subst hrew
    exact st.matchRecipDiv64_ok hinv hrec64
  | none =>
  simp only [hrec64] at hrew
  split at hrew
  · split at hrew
    · next v =>
      split at hrew
      · next j hp2 =>
        subst hrew
        obtain ⟨hjw, hv⟩ := exactPow2?_ok hp2
        refine ⟨rfl, (fun h => by cases h), rfl, ha, rfl, hc, ?_⟩
        congr 1
        simp only [Node.sem, Arg.val]
        have hbv : BitVec.ofNat mw v = BitVec.ofNat mw (2 ^ j) := by
          apply BitVec.eq_of_toNat_eq
          have hpow : 2 ^ j < 2 ^ mw := Nat.pow_lt_pow_right (by decide) hjw
          simp [hv, Nat.mod_eq_of_lt hpow]
        rw [hbv, bitvec_smtUDiv_pow2 _ hjw]
      · cases h64 : st.matchUDiv32From64 ⟨Op.udiv, mw, maw, ma, .imm v, mc⟩ with
        | some eNode =>
          simp only [h64] at hrew
          subst hrew
          exact st.matchUDiv32From64_ok hinv h64
        | none =>
          simp only [h64] at hrew
          subst hrew
          exact hbase
    · subst hrew; exact hbase
  · split at hrew
    · next v =>
      split at hrew
      · next j hp2 =>
        subst hrew
        obtain ⟨hjw, hv⟩ := exactPow2?_ok hp2
        refine ⟨rfl, (fun h => by cases h), rfl, ha, rfl, hc, ?_⟩
        congr 1
        simp only [Node.sem, Arg.val]
        have hbv : BitVec.ofNat mw v = BitVec.ofNat mw (2 ^ j) := by
          apply BitVec.eq_of_toNat_eq
          have hpow : 2 ^ j < 2 ^ mw := Nat.pow_lt_pow_right (by decide) hjw
          simp [hv, Nat.mod_eq_of_lt hpow]
        rw [hbv, bitvec_umod_pow2 _ hjw]
      · subst hrew; exact hbase
    · subst hrew; exact hbase
  · split at hrew
    · next hdisj =>
      subst hrew
      simp only [beq_iff_eq] at hdisj
      have hkbInv := hinv.2.2.2.2.2.2
      have haKB : (simpArgKB st.kbs mw ma).Sound (ma.val (getA (p.vals env)) mw) :=
        simpArgKB_sound ma mw (fun i hi => by
          rw [hi] at ha; simp only [Arg.before, decide_eq_true_eq] at ha; exact hkbInv i ha)
      have hbKB : (simpArgKB st.kbs mw mb).Sound (mb.val (getA (p.vals env)) mw) :=
        simpArgKB_sound mb mw (fun i hi => by
          rw [hi] at hb; simp only [Arg.before, decide_eq_true_eq] at hb; exact hkbInv i hb)
      refine ⟨rfl, (fun h => by cases h), rfl, ha, hb, hc, ?_⟩
      congr 1
      simp only [Node.sem]
      exact (AIRLean.KnownBits.disjoint_or_eq_add hdisj haKB hbKB).symm
    · subst hrew; exact hbase
  · next lo =>
    split at hrew
    · next j =>
      split at hrew
      · next d hmj =>
        obtain ⟨dop, dw, daw, da, db, dc⟩ := d
        obtain ⟨hjk, gd⟩ := mapped_get_ok hinv hmj
        have hjval := node_val_eq_sem gd
        simp only at hjval hrew
        split at hrew
        · next hdw =>
          simp only [beq_iff_eq] at hdw
          subst hdw
          split at hrew
          · next lo0 =>
            split at hrew
            · next hcond =>
              subst hrew
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              refine ⟨rfl, (fun h => by cases h),
                (by simp [Node.shapeOK]), Arg.before_mono gd.a (by omega), hb, hc, ?_⟩
              congr 1
              simp only [Node.sem, hjval]
              exact (bitvec_extract_extract _ lo0 dw lo mw hcond.1).symm
            · subst hrew; exact hbase
          · split at hrew
            · next hcond =>
              subst hrew
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              refine ⟨rfl, (fun h => by cases h),
                (by simp [Node.shapeOK]), Arg.before_mono gd.a (by omega), hb, hc, ?_⟩
              congr 1
              simp only [Node.sem, hjval]
              exact (bitvec_extract_zext _ dw lo mw hcond.1 hcond.2).symm
            · subst hrew; exact hbase
          · split at hrew
            · next hda =>
              split at hrew
              · next hlo =>
                subst hrew
                refine ⟨rfl, (fun h => by cases h),
                  (by simp [Node.shapeOK]), Arg.before_mono gd.b (by omega), hb, hc, ?_⟩
                congr 1
                simp only [Node.sem, hjval]
                exact (bitvec_extract_concat_lo _ _ hda hlo).symm
              · split at hrew
                · next hhi =>
                  subst hrew
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hhi
                  refine ⟨rfl, (fun h => by cases h),
                    (by simp [Node.shapeOK]), Arg.before_mono gd.a (by omega), hb, hc, ?_⟩
                  congr 1
                  simp only [Node.sem, hjval]
                  exact (bitvec_extract_concat_hi _ _ hda hhi.1 hhi.2).symm
                · subst hrew; exact hbase
            · subst hrew; exact hbase
          · subst hrew; exact hbase
        · subst hrew; exact hbase
      · subst hrew; exact hbase
    · subst hrew; exact hbase
  · split at hrew
    · next haw =>
      split at hrew
      · next j1 j2 =>
        split at hrew
        · next d1 d2 hm1 hm2 =>
          obtain ⟨d1op, d1w, d1aw, d1a, d1b, d1c⟩ := d1
          obtain ⟨d2op, d2w, d2aw, d2a, d2b, d2c⟩ := d2
          simp only at hrew
          split at hrew
          · next lo1 lo2 =>
            split at hrew
            · next hcnd =>
              subst hrew
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcnd
              obtain ⟨⟨⟨⟨⟨haeq, haweq⟩, hw1⟩, hw2⟩, hloeq⟩, hfit⟩ := hcnd
              subst haeq; subst haweq; subst hw1; subst hw2; subst hloeq
              obtain ⟨hj1k, gd1⟩ := mapped_get_ok hinv hm1
              obtain ⟨hj2k, gd2⟩ := mapped_get_ok hinv hm2
              have hv1 := node_val_eq_sem gd1
              have hv2 := node_val_eq_sem gd2
              simp only at hv1 hv2
              refine ⟨rfl, (fun h => by cases h),
                (by simp [Node.shapeOK]), Arg.before_mono gd2.a (by omega), rfl, hc, ?_⟩
              congr 1
              simp only [Node.sem, hv1, hv2]
              exact (bitvec_concat_extract _ haw).symm
            · subst hrew; exact hbase
          · subst hrew; exact hbase
        · subst hrew; exact hbase
      · subst hrew; exact hbase
    · subst hrew; exact hbase
  · subst hrew; exact hbase

theorem SState.checkTileShl_ok {p : Prog} {env : Nat → Nat} {k w : Nat} {st : SState}
    (hinv : Inv p env k st) {isAdd : Bool} {hiNode loNode : Node} {r : Arg}
    (h : st.checkTileShl w hiNode loNode = some r)
    {i j : Nat} (hi : st.mapped[i]? = some hiNode) (hj : st.mapped[j]? = some loNode) :
    let get := getA (p.vals env)
    r.before k = true ∧
    (if isAdd then (Arg.node i).val get w + (Arg.node j).val get w
     else (Arg.node i).val get w ||| (Arg.node j).val get w) = r.val get w := by
  obtain ⟨hi_op, hi_w, hi_aw, hi_a, hi_b, hi_c⟩ := hiNode
  obtain ⟨lo_op, lo_w, lo_aw, lo_a, lo_b, lo_c⟩ := loNode
  obtain ⟨hik, gi⟩ := mapped_get_ok hinv hi
  obtain ⟨hjk, gj⟩ := mapped_get_ok hinv hj
  have hvi := node_val_eq_sem gi
  have hvj := node_val_eq_sem gj
  simp only at hvi hvj
  unfold SState.checkTileShl at h; simp only at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hhi_w⟩ := hc
    cases hhi_w
    cases lo_b <;> cases hi_a <;> cases hi_b <;> simp only at h <;> try cases h
    next maskV qIdx k1 =>
    cases hmq : st.mapped[qIdx]? with
    | none => simp [hmq] at h
    | some qNode =>
      obtain ⟨q_op, q_w, q_aw, q_a, q_b, q_c⟩ := qNode
      simp only [hmq] at h
      cases q_b with
      | node _ => cases h
      | imm k2 =>
        simp only at h
        split at h
        · next hcnd =>
          simp only [Option.some.injEq] at h; subst h
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcnd
          obtain ⟨⟨⟨⟨⟨rfl, hq_w⟩, rfl⟩, hk2⟩, hkw⟩, hmask⟩ := hcnd
          cases hq_w
          obtain ⟨hqk, gq⟩ := mapped_get_ok hinv hmq
          have hvq := node_val_eq_sem gq
          simp only at hvq
          refine ⟨Arg.before_mono gj.a (by omega), ?_⟩
          have hk1_eq : BitVec.ofNat hi_w k1 = BitVec.ofNat hi_w (k1 % 2 ^ hi_w) := by
            apply BitVec.eq_of_toNat_eq; simp
          have hk2_eq : BitVec.ofNat hi_w k2 = BitVec.ofNat hi_w (k1 % 2 ^ hi_w) := by
            apply BitVec.eq_of_toNat_eq; simp [hk2]
          have hm_eq : BitVec.ofNat hi_w maskV = BitVec.ofNat hi_w (2 ^ (k1 % 2 ^ hi_w) - 1) := by
            apply BitVec.eq_of_toNat_eq
            have hp : 2 ^ (k1 % 2 ^ hi_w) < 2 ^ hi_w := Nat.pow_lt_pow_right (by decide) hkw
            simp [hmask, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hp)]
          simp only [hvi, hvj, Node.sem, hvq, Arg.val_imm, hk1_eq, hk2_eq, hm_eq]
          cases isAdd
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact bitvec_tile_shl_or _ hkw
          · simp only [↓reduceIte]; exact bitvec_tile_shl_add _ hkw
        · cases h
  · cases h

theorem SState.checkTileMul_ok {p : Prog} {env : Nat → Nat} {k w : Nat} {st : SState}
    (hinv : Inv p env k st) {isAdd : Bool} {hiNode loNode : Node} {r : Arg}
    (h : st.checkTileMul w hiNode loNode = some r)
    {i j : Nat} (hi : st.mapped[i]? = some hiNode) (hj : st.mapped[j]? = some loNode) :
    let get := getA (p.vals env)
    r.before k = true ∧
    (if isAdd then (Arg.node i).val get w + (Arg.node j).val get w
     else (Arg.node i).val get w ||| (Arg.node j).val get w) = r.val get w := by
  obtain ⟨hi_op, hi_w, hi_aw, hi_a, hi_b, hi_c⟩ := hiNode
  obtain ⟨lo_op, lo_w, lo_aw, lo_a, lo_b, lo_c⟩ := loNode
  obtain ⟨hik, gi⟩ := mapped_get_ok hinv hi
  obtain ⟨hjk, gj⟩ := mapped_get_ok hinv hj
  have hvi := node_val_eq_sem gi
  have hvj := node_val_eq_sem gj
  simp only at hvi hvj
  unfold SState.checkTileMul at h; simp only at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hhi_w⟩ := hc
    cases hhi_w
    cases lo_b <;> cases hi_a <;> cases hi_b <;> simp only at h <;> try cases h
    next maskV qIdx mulV =>
    cases hmq : st.mapped[qIdx]? with
    | none => simp [hmq] at h
    | some qNode =>
      obtain ⟨q_op, q_w, q_aw, q_a, q_b, q_c⟩ := qNode
      simp only [hmq] at h
      cases q_b with
      | node _ => cases h
      | imm k1 =>
        simp only at h
        split at h
        · next hcnd =>
          simp only [Option.some.injEq] at h; subst h
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcnd
          obtain ⟨⟨⟨⟨⟨rfl, hq_w⟩, rfl⟩, hkw⟩, hmul⟩, hmask⟩ := hcnd
          cases hq_w
          obtain ⟨hqk, gq⟩ := mapped_get_ok hinv hmq
          have hvq := node_val_eq_sem gq
          simp only at hvq
          refine ⟨Arg.before_mono gj.a (by omega), ?_⟩
          have hk1_eq : BitVec.ofNat hi_w k1 = BitVec.ofNat hi_w (k1 % 2 ^ hi_w) := by
            apply BitVec.eq_of_toNat_eq; simp
          have hmul_eq : BitVec.ofNat hi_w mulV = BitVec.ofNat hi_w (2 ^ (k1 % 2 ^ hi_w)) := by
            apply BitVec.eq_of_toNat_eq
            have hp : 2 ^ (k1 % 2 ^ hi_w) < 2 ^ hi_w := Nat.pow_lt_pow_right (by decide) hkw
            simp [hmul, Nat.mod_eq_of_lt hp]
          have hm_eq : BitVec.ofNat hi_w maskV = BitVec.ofNat hi_w (2 ^ (k1 % 2 ^ hi_w) - 1) := by
            apply BitVec.eq_of_toNat_eq
            have hp : 2 ^ (k1 % 2 ^ hi_w) < 2 ^ hi_w := Nat.pow_lt_pow_right (by decide) hkw
            simp [hmask, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hp)]
          simp only [hvi, hvj, Node.sem, hvq, Arg.val_imm, hk1_eq, hmul_eq, hm_eq,
            ← bitvec_shl_eq_mul_pow2 _ hkw]
          cases isAdd
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact bitvec_tile_shl_or _ hkw
          · simp only [↓reduceIte]; exact bitvec_tile_shl_add _ hkw
        · cases h
  · cases h

theorem SState.checkTileDiv_ok {p : Prog} {env : Nat → Nat} {k w : Nat} {st : SState}
    (hinv : Inv p env k st) {hiNode loNode : Node} {r : Arg}
    (h : st.checkTileDiv w hiNode loNode = some r)
    {i j : Nat} (hi : st.mapped[i]? = some hiNode) (hj : st.mapped[j]? = some loNode) :
    let get := getA (p.vals env)
    r.before k = true ∧
    (Arg.node i).val get w + (Arg.node j).val get w = r.val get w := by
  obtain ⟨hi_op, hi_w, hi_aw, hi_a, hi_b, hi_c⟩ := hiNode
  obtain ⟨lo_op, lo_w, lo_aw, lo_a, lo_b, lo_c⟩ := loNode
  obtain ⟨hik, gi⟩ := mapped_get_ok hinv hi
  obtain ⟨hjk, gj⟩ := mapped_get_ok hinv hj
  have hvi := node_val_eq_sem gi
  have hvj := node_val_eq_sem gj
  simp only at hvi hvj
  unfold SState.checkTileDiv at h; simp only at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hhi_w⟩ := hc
    cases hhi_w
    have hcheck : ∀ (qArg otherArg : Arg),
        (if otherArg == lo_b then
          match qArg with
          | Arg.node qIdx =>
            match st.mapped[qIdx]? with
            | some qNode =>
              if qNode.op == .udiv && qNode.w == hi_w && qNode.a == lo_a && qNode.b == lo_b
              then some lo_a else none
            | none => none
          | Arg.imm _ => none
        else none) = some r →
        r = lo_a ∧
        qArg.val (getA (p.vals env)) hi_w * otherArg.val (getA (p.vals env)) hi_w +
          (lo_a.val (getA (p.vals env)) hi_w).umod (lo_b.val (getA (p.vals env)) hi_w) =
          lo_a.val (getA (p.vals env)) hi_w := by
      intro qArg otherArg hc2
      split at hc2
      · next heq =>
        simp only [beq_iff_eq] at heq; subst heq
        cases qArg with
        | imm _ => cases hc2
        | node qIdx =>
          cases hmq : st.mapped[qIdx]? with
          | none => simp [hmq] at hc2
          | some qNode =>
            obtain ⟨q_op, q_w, q_aw, q_a, q_b, q_c⟩ := qNode
            simp only [hmq] at hc2
            split at hc2
            · next hq =>
              simp only [Option.some.injEq] at hc2
              simp only [Bool.and_eq_true, beq_iff_eq] at hq
              obtain ⟨⟨⟨rfl, hq_w⟩, rfl⟩, rfl⟩ := hq
              cases hq_w
              obtain ⟨hqk, gq⟩ := mapped_get_ok hinv hmq
              have hvq := node_val_eq_sem gq
              simp only at hvq
              refine ⟨hc2.symm, ?_⟩
              simp only [hvq, Node.sem]
              exact bitvec_tile_udiv_add _ _
            · cases hc2
      · cases hc2
    cases h1 : (if hi_b == lo_b then
        match hi_a with
        | Arg.node qIdx =>
          match st.mapped[qIdx]? with
          | some qNode =>
            if qNode.op == .udiv && qNode.w == hi_w && qNode.a == lo_a && qNode.b == lo_b
            then some lo_a else none
          | none => none
        | Arg.imm _ => none
      else none) with
    | some r1 =>
      simp only [h1, Option.orElse_some, Option.some.injEq] at h; subst h
      obtain ⟨hr, hval⟩ := hcheck hi_a hi_b h1
      subst hr
      refine ⟨Arg.before_mono gj.a (by omega), ?_⟩
      simp only [hvi, hvj, Node.sem]
      exact hval
    | none =>
      simp only [h1, Option.orElse_none] at h
      obtain ⟨hr, hval⟩ := hcheck hi_b hi_a h
      subst hr
      refine ⟨Arg.before_mono gj.a (by omega), ?_⟩
      simp only [hvi, hvj, Node.sem]
      rw [BitVec.mul_comm]
      exact hval
  · cases h

theorem SState.checkTilePair_ok {p : Prog} {env : Nat → Nat} {k w : Nat} {st : SState}
    (hinv : Inv p env k st) {isAdd : Bool} {hiNode loNode : Node} {r : Arg}
    (h : st.checkTilePair w isAdd hiNode loNode = some r)
    {i j : Nat} (hi : st.mapped[i]? = some hiNode) (hj : st.mapped[j]? = some loNode) :
    let get := getA (p.vals env)
    r.before k = true ∧
    (if isAdd then (Arg.node i).val get w + (Arg.node j).val get w
     else (Arg.node i).val get w ||| (Arg.node j).val get w) = r.val get w := by
  unfold SState.checkTilePair at h
  cases h1 : st.checkTileShl w hiNode loNode with
  | some r1 =>
    simp only [h1, Option.orElse_some, Option.some.injEq] at h; subst h
    exact st.checkTileShl_ok hinv h1 hi hj
  | none =>
    simp only [h1, Option.orElse_none] at h
    cases h2 : st.checkTileMul w hiNode loNode with
    | some r2 =>
      simp only [h2, Option.orElse_some, Option.some.injEq] at h; subst h
      exact st.checkTileMul_ok hinv h2 hi hj
    | none =>
      simp only [h2, Option.orElse_none] at h
      cases isAdd with
      | false => cases h
      | true =>
        simp only [↓reduceIte] at h ⊢
        exact st.checkTileDiv_ok hinv h hi hj

theorem SState.tileRule_ok {p : Prog} {env : Nat → Nat} {k : Nat} {st : SState}
    (hinv : Inv p env k st) {m : Node} {r : Arg} (h : st.tileRule m = some r) :
    r.before k = true ∧ m.sem k env (getA (p.vals env)) = r.val (getA (p.vals env)) m.w := by
  unfold SState.tileRule at h
  cases hop : m.op <;> simp only [hop] at h <;> try cases h
  · cases hma : m.a <;> cases hmb : m.b <;> simp only [hma, hmb] at h <;> try cases h
    next i j =>
    cases hmi : st.mapped[i]? <;> cases hmj : st.mapped[j]? <;> simp only [hmi, hmj] at h <;> try cases h
    next ni nj =>
    cases h1 : st.checkTilePair m.w true ni nj with
    | some r1 =>
      simp only [h1, Option.orElse_some, Option.some.injEq] at h
      subst h
      obtain ⟨hb, hv⟩ := st.checkTilePair_ok hinv h1 hmi hmj
      exact ⟨hb, by simp only [Node.sem, hop, hma, hmb]; simpa using hv⟩
    | none =>
      simp only [h1, Option.orElse_none] at h
      obtain ⟨hb, hv⟩ := st.checkTilePair_ok hinv h hmj hmi
      exact ⟨hb, by simp only [Node.sem, hop, hma, hmb]; rw [BitVec.add_comm]; simpa using hv⟩
  · cases hma : m.a <;> cases hmb : m.b <;> simp only [hma, hmb] at h <;> try cases h
    next i j =>
    cases hmi : st.mapped[i]? <;> cases hmj : st.mapped[j]? <;> simp only [hmi, hmj] at h <;> try cases h
    next ni nj =>
    cases h1 : st.checkTilePair m.w false ni nj with
    | some r1 =>
      simp only [h1, Option.orElse_some, Option.some.injEq] at h
      subst h
      obtain ⟨hb, hv⟩ := st.checkTilePair_ok hinv h1 hmi hmj
      exact ⟨hb, by simp only [Node.sem, hop, hma, hmb]; simpa using hv⟩
    | none =>
      simp only [h1, Option.orElse_none] at h
      obtain ⟨hb, hv⟩ := st.checkTilePair_ok hinv h hmj hmi
      exact ⟨hb, by simp only [Node.sem, hop, hma, hmb]; rw [BitVec.or_comm]; simpa using hv⟩

theorem bitvec_signExtend_of_lt_half {w v : Nat} (hw : 0 < w) (x : BitVec w)
    (hlt : x.toNat < 2 ^ (w - 1)) : x.signExtend v = x.setWidth v := by
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    cases w with
    | zero => omega
    | succ w' => simp [Nat.pow_succ, Nat.mul_comm]
  have hmsb : x.msb = false := by
    rw [BitVec.msb_eq_decide, decide_eq_false_iff_not]; omega
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth]
  simp only [hi, decide_true, Bool.true_and, hmsb]
  split
  · rfl
  · next hge =>
    symm
    rw [BitVec.getLsbD]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega)))

theorem bitvec_mul_setWidth_noOvf {w v : Nat} (hwv : w ≤ v) (x y : BitVec w)
    (hno : x.toNat * y.toNat < 2 ^ w) :
    x.setWidth v * y.setWidth v = (x * y).setWidth v := by
  have hpow : 2 ^ w ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) hwv
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt hpow),
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le y.isLt hpow),
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hno hpow),
    Nat.mod_eq_of_lt hno, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hno hpow)]

theorem bitvec_add_setWidth_noOvf {w v : Nat} (hwv : w ≤ v) (x y : BitVec w)
    (hno : x.toNat + y.toNat < 2 ^ w) :
    x.setWidth v + y.setWidth v = (x + y).setWidth v := by
  have hpow : 2 ^ w ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) hwv
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt hpow),
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le y.isLt hpow),
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hno hpow),
    Nat.mod_eq_of_lt hno, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hno hpow)]

theorem SState.argIsZext_ok {p : Prog} {env : Nat → Nat} {k w v : Nat} {st : SState}
    (hinv : Inv p env k st) (hwv : w ≤ v) {wideArg narrowArg : Arg}
    (h : st.argIsZext w v wideArg narrowArg = true) :
    wideArg.val (getA (p.vals env)) v = (narrowArg.val (getA (p.vals env)) w).setWidth v := by
  unfold SState.argIsZext at h
  cases wideArg with
  | node i =>
    cases hmi : st.mapped[i]? with
    | none => simp [hmi] at h
    | some n =>
      obtain ⟨nop, nw, naw, na, nb, nc⟩ := n
      simp only [hmi, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
      obtain ⟨-, gi⟩ := mapped_get_ok hinv hmi
      have hvi := node_val_eq_sem gi
      simpa [Node.sem] using hvi
  | imm mv =>
    cases narrowArg with
    | node _ => simp at h
    | imm nv =>
      simp only [beq_iff_eq] at h
      apply BitVec.eq_of_toNat_eq
      simp only [Arg.val_imm, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
      have hpow : 2 ^ w ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) hwv
      rw [h, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt nv (Nat.two_pow_pos w)) hpow)]

theorem SState.argIsSextNonNeg_ok {p : Prog} {env : Nat → Nat} {k w v : Nat} {st : SState}
    (hinv : Inv p env k st) (hwv : w ≤ v) {wideArg narrowArg : Arg}
    (h : st.argIsSextNonNeg w v wideArg narrowArg = true) :
    wideArg.val (getA (p.vals env)) v = (narrowArg.val (getA (p.vals env)) w).signExtend v := by
  unfold SState.argIsSextNonNeg at h
  cases wideArg with
  | node i =>
    cases hmi : st.mapped[i]? with
    | none => simp [hmi] at h
    | some n =>
      obtain ⟨nop, nw, naw, na, nb, nc⟩ := n
      simp only [hmi, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
      obtain ⟨-, gi⟩ := mapped_get_ok hinv hmi
      have hvi := node_val_eq_sem gi
      simpa [Node.sem] using hvi
  | imm mv =>
    cases narrowArg with
    | node _ => simp at h
    | imm nv =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨⟨hw0, hlt⟩, hmod⟩ := h
      rw [bitvec_signExtend_of_lt_half hw0 _ (by simpa [Arg.val_imm, BitVec.toNat_ofNat] using hlt)]
      apply BitVec.eq_of_toNat_eq
      simp only [Arg.val_imm, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
      have hpow : 2 ^ w ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) hwv
      rw [hmod, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt nv (Nat.two_pow_pos w)) hpow)]

theorem SState.checkNoOvfEqPair_ok {p : Prog} {env : Nat → Nat} {k v : Nat} {st : SState}
    (hinv : Inv p env k st) {weArg reArg : Arg}
    (h : st.checkNoOvfEqPair v weArg reArg = true) :
    weArg.val (getA (p.vals env)) v = reArg.val (getA (p.vals env)) v := by
  have hkbInv := hinv.2.2.2.2.2.2
  unfold SState.checkNoOvfEqPair at h
  cases weArg with
  | imm _ => simp at h
  | node weIdx =>
    cases reArg with
    | imm _ => simp at h
    | node reIdx =>
      cases hmwe : st.mapped[weIdx]? with
      | none => simp [hmwe] at h
      | some weN =>
        cases hmre : st.mapped[reIdx]? with
        | none => simp [hmwe, hmre] at h
        | some reN =>
          obtain ⟨weop, wew, weaw, wea, web, wec⟩ := weN
          obtain ⟨reop, rew, reaw, rea, reb, rec_⟩ := reN
          simp only [hmwe, hmre] at h
          split at h
          · next hdims =>
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hdims
            obtain ⟨⟨⟨rfl, rfl⟩, hwv⟩, hop⟩ := hdims
            cases rea with
            | imm _ => simp at h
            | node rIdx =>
              cases hmr : st.mapped[rIdx]? with
              | none => simp [hmr] at h
              | some rN =>
                obtain ⟨rop, rw_, raw, ra, rb, rc⟩ := rN
                simp only [hmr] at h
                split at h
                · next hrdims =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at hrdims
                  obtain ⟨rfl, rfl⟩ := hrdims
                  obtain ⟨hwek, gwe⟩ := mapped_get_ok hinv hmwe
                  obtain ⟨hrek, gre⟩ := mapped_get_ok hinv hmre
                  obtain ⟨hrk, gr⟩ := mapped_get_ok hinv hmr
                  have hvwe := node_val_eq_sem gwe
                  have hvre := node_val_eq_sem gre
                  have hvr := node_val_eq_sem gr
                  simp only at hvwe hvre hvr
                  have haKB : (simpArgKB st.kbs rw_ ra).Sound (ra.val (getA (p.vals env)) rw_) :=
                    simpArgKB_sound ra rw_ (fun i hi => by
                      have hba := gr.a; rw [hi] at hba
                      simp only [Arg.before, decide_eq_true_eq] at hba
                      exact hkbInv i (by omega))
                  have hbKB : (simpArgKB st.kbs rw_ rb).Sound (rb.val (getA (p.vals env)) rw_) :=
                    simpArgKB_sound rb rw_ (fun i hi => by
                      have hbb := gr.b; rw [hi] at hbb
                      simp only [Arg.before, decide_eq_true_eq] at hbb
                      exact hkbInv i (by omega))
                  have haMax : (ra.val (getA (p.vals env)) rw_).toNat ≤ (simpArgKB st.kbs rw_ ra).uMax :=
                    AIRLean.KnownBits.sound_uMax haKB
                  have hbMax : (rb.val (getA (p.vals env)) rw_).toNat ≤ (simpArgKB st.kbs rw_ rb).uMax :=
                    AIRLean.KnownBits.sound_uMax hbKB
                  cases reop with
                  | zext =>
                    simp only [Bool.and_eq_true, Bool.or_eq_true] at h
                    obtain ⟨hargs, hno⟩ := h
                    have hwe_args :
                        (wea.val (getA (p.vals env)) rew = (ra.val (getA (p.vals env)) rw_).setWidth rew ∧
                         web.val (getA (p.vals env)) rew = (rb.val (getA (p.vals env)) rw_).setWidth rew) ∨
                        (wea.val (getA (p.vals env)) rew = (rb.val (getA (p.vals env)) rw_).setWidth rew ∧
                         web.val (getA (p.vals env)) rew = (ra.val (getA (p.vals env)) rw_).setWidth rew) := by
                      rcases hargs with ⟨h1, h2⟩ | ⟨h1, h2⟩
                      · exact Or.inl ⟨st.argIsZext_ok hinv hwv h1, st.argIsZext_ok hinv hwv h2⟩
                      · exact Or.inr ⟨st.argIsZext_ok hinv hwv h1, st.argIsZext_ok hinv hwv h2⟩
                    rcases hop with rfl | rfl
                    · simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hno
                      have hprod : (ra.val (getA (p.vals env)) rw_).toNat *
                          (rb.val (getA (p.vals env)) rw_).toNat < 2 ^ rw_ :=
                        Nat.lt_of_le_of_lt (Nat.mul_le_mul haMax hbMax) hno
                      rw [hvwe, hvre]; simp only [Node.sem, hvr]
                      rcases hwe_args with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
                      · rw [ha1, hb1]; exact bitvec_mul_setWidth_noOvf hwv _ _ hprod
                      · rw [ha1, hb1, BitVec.mul_comm]; exact bitvec_mul_setWidth_noOvf hwv _ _ hprod
                    · simp only [show (Op.add == Op.mul) = false by decide, Bool.false_eq_true,
                        ↓reduceIte, decide_eq_true_eq] at hno
                      have hsum : (ra.val (getA (p.vals env)) rw_).toNat +
                          (rb.val (getA (p.vals env)) rw_).toNat < 2 ^ rw_ :=
                        Nat.lt_of_le_of_lt (Nat.add_le_add haMax hbMax) hno
                      rw [hvwe, hvre]; simp only [Node.sem, hvr]
                      rcases hwe_args with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
                      · rw [ha1, hb1]; exact bitvec_add_setWidth_noOvf hwv _ _ hsum
                      · rw [ha1, hb1, BitVec.add_comm]; exact bitvec_add_setWidth_noOvf hwv _ _ hsum
                  | sext =>
                    simp only at h
                    split at h
                    · next hw0 =>
                      simp only [decide_eq_true_eq] at hw0
                      simp only [Bool.and_eq_true, Bool.or_eq_true] at h
                      obtain ⟨hargs, hno⟩ := h
                      have hpow : 2 ^ (rw_ - 1) < 2 ^ rw_ := Nat.pow_lt_pow_right (by decide) (by omega)
                      have hwe_args :
                          (wea.val (getA (p.vals env)) rew = (ra.val (getA (p.vals env)) rw_).signExtend rew ∧
                           web.val (getA (p.vals env)) rew = (rb.val (getA (p.vals env)) rw_).signExtend rew) ∨
                          (wea.val (getA (p.vals env)) rew = (rb.val (getA (p.vals env)) rw_).signExtend rew ∧
                           web.val (getA (p.vals env)) rew = (ra.val (getA (p.vals env)) rw_).signExtend rew) := by
                        rcases hargs with ⟨h1, h2⟩ | ⟨h1, h2⟩
                        · exact Or.inl ⟨st.argIsSextNonNeg_ok hinv hwv h1, st.argIsSextNonNeg_ok hinv hwv h2⟩
                        · exact Or.inr ⟨st.argIsSextNonNeg_ok hinv hwv h1, st.argIsSextNonNeg_ok hinv hwv h2⟩
                      rcases hop with rfl | rfl
                      · simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hno
                        obtain ⟨⟨haH, hbH⟩, hprodH⟩ := hno
                        have haLt : (ra.val (getA (p.vals env)) rw_).toNat < 2 ^ (rw_ - 1) :=
                          Nat.lt_of_le_of_lt haMax haH
                        have hbLt : (rb.val (getA (p.vals env)) rw_).toNat < 2 ^ (rw_ - 1) :=
                          Nat.lt_of_le_of_lt hbMax hbH
                        have hprodHalf : (ra.val (getA (p.vals env)) rw_).toNat *
                            (rb.val (getA (p.vals env)) rw_).toNat < 2 ^ (rw_ - 1) :=
                          Nat.lt_of_le_of_lt (Nat.mul_le_mul haMax hbMax) hprodH
                        have hprodW : (ra.val (getA (p.vals env)) rw_).toNat *
                            (rb.val (getA (p.vals env)) rw_).toNat < 2 ^ rw_ :=
                          Nat.lt_trans hprodHalf hpow
                        have hmulLt : (ra.val (getA (p.vals env)) rw_ *
                            rb.val (getA (p.vals env)) rw_).toNat < 2 ^ (rw_ - 1) := by
                          rw [BitVec.toNat_mul, Nat.mod_eq_of_lt hprodW]; exact hprodHalf
                        rw [hvwe, hvre]; simp only [Node.sem, hvr]
                        rw [bitvec_signExtend_of_lt_half hw0 _ hmulLt]
                        rcases hwe_args with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
                        · rw [ha1, hb1, bitvec_signExtend_of_lt_half hw0 _ haLt,
                            bitvec_signExtend_of_lt_half hw0 _ hbLt]
                          exact bitvec_mul_setWidth_noOvf hwv _ _ hprodW
                        · rw [ha1, hb1, BitVec.mul_comm, bitvec_signExtend_of_lt_half hw0 _ haLt,
                            bitvec_signExtend_of_lt_half hw0 _ hbLt]
                          exact bitvec_mul_setWidth_noOvf hwv _ _ hprodW
                      · simp only [show (Op.add == Op.mul) = false by decide, Bool.false_eq_true,
                          ↓reduceIte, decide_eq_true_eq] at hno
                        have hsumHalf : (ra.val (getA (p.vals env)) rw_).toNat +
                            (rb.val (getA (p.vals env)) rw_).toNat < 2 ^ (rw_ - 1) :=
                          Nat.lt_of_le_of_lt (Nat.add_le_add haMax hbMax) hno
                        have haLt : (ra.val (getA (p.vals env)) rw_).toNat < 2 ^ (rw_ - 1) := by omega
                        have hbLt : (rb.val (getA (p.vals env)) rw_).toNat < 2 ^ (rw_ - 1) := by omega
                        have hsumW : (ra.val (getA (p.vals env)) rw_).toNat +
                            (rb.val (getA (p.vals env)) rw_).toNat < 2 ^ rw_ :=
                          Nat.lt_trans hsumHalf hpow
                        have haddLt : (ra.val (getA (p.vals env)) rw_ +
                            rb.val (getA (p.vals env)) rw_).toNat < 2 ^ (rw_ - 1) := by
                          rw [BitVec.toNat_add, Nat.mod_eq_of_lt hsumW]; exact hsumHalf
                        rw [hvwe, hvre]; simp only [Node.sem, hvr]
                        rw [bitvec_signExtend_of_lt_half hw0 _ haddLt]
                        rcases hwe_args with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
                        · rw [ha1, hb1, bitvec_signExtend_of_lt_half hw0 _ haLt,
                            bitvec_signExtend_of_lt_half hw0 _ hbLt]
                          exact bitvec_add_setWidth_noOvf hwv _ _ hsumW
                        · rw [ha1, hb1, BitVec.add_comm, bitvec_signExtend_of_lt_half hw0 _ haLt,
                            bitvec_signExtend_of_lt_half hw0 _ hbLt]
                          exact bitvec_add_setWidth_noOvf hwv _ _ hsumW
                    · simp at h
                  | _ => simp at h
                · simp at h
          · simp at h

theorem SState.kbRule_ok {p : Prog} {env : Nat → Nat} {k : Nat} {st : SState}
    (hinv : Inv p env k st) {m : Node} {r : Arg} (h : st.kbRule m = some r)
    (ha : m.a.before k = true) (hb : m.b.before k = true) :
    r.before k = true ∧ m.sem k env (getA (p.vals env)) = r.val (getA (p.vals env)) m.w := by
  have hkbInv := hinv.2.2.2.2.2.2
  have haKB : (simpArgKB st.kbs m.w m.a).Sound (m.a.val (getA (p.vals env)) m.w) :=
    simpArgKB_sound m.a m.w (fun i hi => by
      rw [hi] at ha; simp only [Arg.before, decide_eq_true_eq] at ha; exact hkbInv i ha)
  have hbKB : (simpArgKB st.kbs m.w m.b).Sound (m.b.val (getA (p.vals env)) m.w) :=
    simpArgKB_sound m.b m.w (fun i hi => by
      rw [hi] at hb; simp only [Arg.before, decide_eq_true_eq] at hb; exact hkbInv i hb)
  unfold SState.kbRule at h
  cases hop : m.op <;> simp only [hop] at h <;> try cases h
  · split at h
    · next hcov =>
      simp only [Option.some.injEq] at h; subst h
      simp only [beq_iff_eq] at hcov
      exact ⟨ha, by
        simp only [Node.sem, hop]
        exact AIRLean.KnownBits.and_redundant_right hcov haKB hbKB⟩
    · split at h
      · next hcov =>
        simp only [Option.some.injEq] at h; subst h
        simp only [beq_iff_eq] at hcov
        exact ⟨hb, by
          simp only [Node.sem, hop]
          rw [BitVec.and_comm]
          exact AIRLean.KnownBits.and_redundant_right hcov hbKB haKB⟩
      · cases h
  · split at h
    · next hc =>
      simp only [Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
      obtain ⟨hmw, heq⟩ := hc
      have hval : m.a.val (getA (p.vals env)) m.aw = m.b.val (getA (p.vals env)) m.aw := by
        rcases heq with h1 | h1
        · exact st.checkNoOvfEqPair_ok hinv h1
        · exact (st.checkNoOvfEqPair_ok hinv h1).symm
      refine ⟨rfl, ?_⟩
      simp only [Node.sem, hop, hval, beq_self_eq_true, BitVec.ofBool_true, Arg.val_imm]
      rw [hmw]
      rfl
    · cases h

theorem Inv.step {p : Prog} (hwf : p.wf = true) {env : Nat → Nat} {k : Nat} {st : SState}
    (hinv : Inv p env k st) (hk : k < p.nodes.size) :
    Inv p env (k + 1) (st.step (fun j => p.nodes[j]!.w) p.nodes[k]) := by
  have hinv' := hinv
  obtain ⟨hr, hm, hold, hps, hpoly, hkbs, hkb⟩ := hinv
  let n := p.nodes[k]
  let m0 := (n.mapArgs (Arg.rep st.reps)).canon
  let m1 := st.rewriteNode m0
  let m := m1.canon
  let wOf : Nat → Nat := fun j => p.nodes[j]!.w
  have hn : p.nodes[k]! = n := getElem!_pos p.nodes k hk
  obtain ⟨wa, wb, wc, wsh⟩ := p.wf_node hwf k hk
  obtain ⟨ra, ra'⟩ := Inv.rep hinv' n.a wa
  obtain ⟨rb, rb'⟩ := Inv.rep hinv' n.b wb
  obtain ⟨rc, rc'⟩ := Inv.rep hinv' n.c wc
  have fab0 := (n.mapArgs (Arg.rep st.reps)).canon_ab
  have hsem0 : m0.sem k env (getA (p.vals env)) = n.sem k env (getA (p.vals env)) := by
    simp only [m0, Node.sem_canon, Node.mapArgs]
    exact Node.sem_args n _ _ _ k env (getA (p.vals env)) (getA (p.vals env)) ra rb rc
  have hm0a : m0.a.before k = true ∧ m0.b.before k = true := by
    rcases fab0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by simp only [m0]; rw [h1]; exact ra', by simp only [m0]; rw [h2]; exact rb'⟩
    · exact ⟨by simp only [m0]; rw [h1]; exact rb', by simp only [m0]; rw [h2]; exact ra'⟩
  have hm0c : m0.c.before k = true := rc'
  have hm0sh : m0.shapeOK = true := by
    rw [Node.shapeOK_eq (m := m0) (n := n) rfl rfl rfl]; exact wsh
  obtain ⟨hm1w, hm1var, hm1sh, hm1a, hm1b, hm1c, hm1sem⟩ :=
    st.rewriteNode_ok hinv' m0 hm0sh hm0a.1 hm0a.2 hm0c
  have fab := m1.canon_ab
  have hma : m.a.before k = true ∧ m.b.before k = true := by
    rcases fab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by simp only [m]; rw [h1]; exact hm1a, by simp only [m]; rw [h2]; exact hm1b⟩
    · exact ⟨by simp only [m]; rw [h1]; exact hm1b, by simp only [m]; rw [h2]; exact hm1a⟩
  have hmc : m.c.before k = true := hm1c
  have hmsh : m.shapeOK = true := by
    rw [Node.shapeOK_eq (m := m) (n := m1) rfl rfl rfl]; exact hm1sh
  have hmw : m.w = p.nodes[k]!.w := by rw [hn]; exact hm1w
  have hmvar : p.nodes[k]!.op = .var → m.op = .var := by
    intro hv; rw [hn] at hv; exact hm1var hv
  have hval : (⟨m.sem k env (getA (p.vals env))⟩ : PBV) = (getA (p.vals env)) k := by
    have h1 : (⟨m.sem k env (getA (p.vals env))⟩ : PBV) = ⟨m1.sem k env (getA (p.vals env))⟩ :=
      congrArg (fun x => (⟨x⟩ : PBV)) (Node.sem_canon m1 k env (getA (p.vals env)))
    rw [h1, hm1sem, hsem0]
    exact (p.vals_eq hwf env k hk).symm
  have hnode : ∀ j, j < k → ((getA (p.vals env)) j).w = p.nodes[j]!.w := by
    intro j hj
    rw [getElem!_pos p.nodes j (by omega)]
    exact p.width_eq hwf env j (by omega)
  have hP : ∀ P, st.polyOf wOf m = some P →
      Poly.eval (atomV (getA (p.vals env)) m.w) P = m.sem k env (getA (p.vals env)) :=
    fun P h => SState.polyOf_ok h hpoly hma.1 hma.2 k env
  have hkb_m : (simpNodeKB st.kbs m).Sound (m.sem k env (getA (p.vals env))) :=
    simpNodeKB_sound m k env
      (fun i hi => by
        have := hma.1; rw [hi] at this; simp only [Arg.before, decide_eq_true_eq] at this
        exact hkb i this)
      (fun i hi => by
        have := hma.2; rw [hi] at this; simp only [Arg.before, decide_eq_true_eq] at this
        exact hkb i this)
  have good : Good p env k (st.pick wOf k m (st.polyOf wOf m) (simpNodeKB st.kbs m)) m := by
    refine ⟨?_, ?_, hmvar, hmsh, hmw, hma.1, hma.2, hmc, hval⟩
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
      · next hc =>
        have hconst := AIRLean.KnownBits.sound_isConst hkb_m hc
        simp only [Arg.val]
        rw [← hval, hconst, BitVec.ofNat_toNat]
      split
      · next hop _ _ r hr =>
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
      · next hop _ _ _ r hr =>
        obtain ⟨r0, h0, h1⟩ := Option.bind_eq_some_iff.mp hr
        obtain ⟨hrb, hrv⟩ := st.kbRule_ok hinv' h0 hma.1 hma.2
        have hw : ∀ j, r0 = .node j → ((getA (p.vals env)) j).w = p.nodes[j]!.w := by
          intro j hj
          apply hnode
          rw [hj] at hrb; simpa [Arg.before] using hrb
        rw [asRep_ok h1 (getA (p.vals env)) hw w', ← hrv]
        simp only [Arg.val]
        rw [← hval]
      split
      · next hop _ _ _ _ r hr =>
        obtain ⟨r0, h0, h1⟩ := Option.bind_eq_some_iff.mp hr
        obtain ⟨hrb, hrv⟩ := st.tileRule_ok hinv' h0
        have hw : ∀ j, r0 = .node j → ((getA (p.vals env)) j).w = p.nodes[j]!.w := by
          intro j hj
          apply hnode
          rw [hj] at hrb; simpa [Arg.before] using hrb
        rw [asRep_ok h1 (getA (p.vals env)) hw w', ← hrv]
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
      · rfl
      split
      · next hop _ _ r hr =>
        obtain ⟨r0, h0, h1⟩ := Option.bind_eq_some_iff.mp hr
        have : r0.before k = true := by
          rcases Node.rule_mem h0 with h | h | h
          · rw [h]; exact hma.1
          · rw [h]; exact hma.2
          · cases r0 <;> simp_all [Arg.isImm, Arg.before]
        exact Arg.before_mono (asRep_before h1 this) (by omega)
      split
      · next hop _ _ _ r hr =>
        obtain ⟨r0, h0, h1⟩ := Option.bind_eq_some_iff.mp hr
        exact Arg.before_mono (asRep_before h1 (st.kbRule_ok hinv' h0 hma.1 hma.2).1) (by omega)
      split
      · next hop _ _ _ _ r hr =>
        obtain ⟨r0, h0, h1⟩ := Option.bind_eq_some_iff.mp hr
        exact Arg.before_mono (asRep_before h1 (st.tileRule_ok hinv' h0).1) (by omega)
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
    by simp [SState.step, hps, hr], ?_, by simp [SState.step, hkbs, hr], ?_⟩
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
      have hw : p.nodes[i]!.w = m.w := hmw.symm
      change _ = Poly.eval _ ((st.polyOf wOf m).getD _)
      cases hPk : st.polyOf wOf m with
      | none => simp only [Option.getD_none, Poly.eval_atom]; rfl
      | some P =>
        simp only [Option.getD_some]
        rw [hw, hP P hPk]
        simp only [Arg.val]
        rw [← hval]
        simp
  · intro i hi
    simp only [SState.step, getSimpKB]
    by_cases hik : i < k
    · rw [getD_push_lt (by omega)]
      exact hkb i hik
    · have : i = k := by omega
      subst this
      rw [getD_push_eq hkbs]
      rw [← hval]
      exact ⟨rfl, hkb_m⟩

theorem Prog.simp_inv (p : Prog) (hwf : p.wf = true) (env : Nat → Nat) :
    Inv p env p.nodes.size p.simp := by
  apply Array.foldl_induction (motive := fun k st => Inv p env k st)
  · exact ⟨rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i), rfl,
      fun i hi => absurd hi (Nat.not_lt_zero i), rfl,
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
      · exact g.shape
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

/-- The materialized simplified program `p.simpProg` is well formed. -/
theorem Prog.simpProg_wf (p : Prog) (hwf : p.wf = true) : p.simpProg.wf = true := by
  have hinv := p.simp_inv hwf (fun _ => 0)
  have hgoal := p.wf_goal hwf
  obtain ⟨_, hgb⟩ := Inv.rep hinv p.goal hgoal
  obtain ⟨_, hm, hgood, -⟩ := hinv
  simp only [Prog.simpProg, Prog.wf, Bool.and_eq_true, List.all_eq_true, List.mem_range, hm]
  refine ⟨fun k hk => ?_, hgb⟩
  have g := hgood k hk
  have hget : p.simp.mapped[k]! = p.simp.mapped.getD k default := by
    rw [getElem!_pos p.simp.mapped k (by omega), Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem (by omega)]
    rfl
  rw [hget]
  exact ⟨⟨⟨g.a, g.b⟩, g.c⟩, g.shape⟩

/-- Every node of `p.simpProg` evaluates to the same value as in `p`. -/
theorem Prog.vals_simpProg (p : Prog) (hwf : p.wf = true) (env : Nat → Nat) :
    ∀ k, k < p.nodes.size → getA (p.simpProg.vals env) k = getA (p.vals env) k := by
  have hinv := p.simp_inv hwf env
  obtain ⟨_, hm, hgood, -⟩ := hinv
  have hwf' := p.simpProg_wf hwf
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    have hk' : k < p.simpProg.nodes.size := by simp [Prog.simpProg, hm, hk]
    rw [p.simpProg.vals_eq hwf' env k hk']
    have g := hgood k hk
    have hnd : p.simpProg.nodes[k] = p.simp.mapped.getD k default := by
      simp [Prog.simpProg, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega : k < p.simp.mapped.size)]
    rw [hnd]
    have harg : ∀ (x : Arg), x.before k = true → ∀ w,
        x.val (getA (p.simpProg.vals env)) w = x.val (getA (p.vals env)) w := by
      intro x hx w
      apply Arg.val_congr
      intro j hj
      subst hj
      simp only [Arg.before, decide_eq_true_eq] at hx
      exact ih j hx (by omega)
    have hsem := Node.sem_args (p.simp.mapped.getD k default)
      (p.simp.mapped.getD k default).a (p.simp.mapped.getD k default).b
      (p.simp.mapped.getD k default).c k env (getA (p.vals env)) (getA (p.simpProg.vals env))
      (harg _ g.a) (harg _ g.b) (harg _ g.c)
    rw [hsem]
    exact g.sem

/-- Validity of `p.simpProg` implies validity of `p`. -/
theorem Prog.holds_of_simpProg (p : Prog) (hwf : p.wf = true) (env : Nat → Nat)
    (h : p.simpProg.holds env) : p.holds env := by
  have hinv := p.simp_inv hwf env
  have hgoal := p.wf_goal hwf
  obtain ⟨hgv, hgb⟩ := Inv.rep hinv p.goal hgoal
  unfold Prog.holds Prog.goalBit at h ⊢
  have harg : (p.goal.rep p.simp.reps).val (getA (p.simpProg.vals env)) 1 =
      (p.goal.rep p.simp.reps).val (getA (p.vals env)) 1 := by
    apply Arg.val_congr
    intro j hj
    rw [hj] at hgb
    simp only [Arg.before, decide_eq_true_eq] at hgb
    exact p.vals_simpProg hwf env j hgb
  change ((p.goal.rep p.simp.reps).val (getA (p.simpProg.vals env)) 1).getLsbD 0 = true at h
  rw [harg, hgv 1] at h
  exact h

/-- `symbcheck`'s `valid`: Lean's LRAT checker accepted a proof for the CNF of the simplified
encoding, so the goal holds for every environment. -/
theorem holds_of_check_simp (p : Prog) (hwf : p.wf = true) (proof : Array LRAT.IntAction)
    (h : LRAT.check proof p.cnfS = true) : ∀ env, p.holds env := by
  apply holds_of_unsat_simp p hwf
  apply BVLogicalExpr.unsat_of_bitblast
  rw [← AIG.Entrypoint.relabelNat_unsat_iff, ← AIG.toCNF_equisat]
  exact LRAT.check_sound _ _ h

end AIRLean.Symb
