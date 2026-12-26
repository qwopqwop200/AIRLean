import AIRLean.Symb.EncodeDefs
import AIRLean.Symb.PolyDefs
import AIRLean.Overflow.KnownBitsDefs
import AIRLean.Prove.FastDivmodDefs
import Std.Data.HashMap

/-!
# Runtime word-level simplifier definitions (`Symb/SimpDefs.lean`)

Runtime definitions for `SState`, local identities (`Node.rule`), known-bits transfer
(`simpNodeKB`, `SState.kbRule`), polynomial merging (`SState.polyOf`, `SState.polyRep`),
inverse Granlund-Montgomery reciprocal division canonicalization (`SState.matchRecipDivU32`,
`SState.matchRecipDiv64`), bit-slice and tiling rewrites (`SState.rewriteNode`, `SState.tileRule`),
`Prog.simp`, `Prog.simpProg`, `Prog.encodeS`, `Prog.cnfOf`, and `Prog.cnfS`, decoupled from the
soundness proofs in `AIRLean.Symb.Simp`.
-/

namespace AIRLean.Symb

open Std.Tactic.BVDecide Std.Sat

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

end AIRLean.Symb
