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
`Prog.simp`, `Prog.simpProg`, `Prog.encodeS`, `Prog.cnfOf`, and `Prog.cnfS`.
-/

namespace AIRLean.Symb

open Std.Tactic.BVDecide Std.Sat

def Arg.rep (reps : Array Arg) : Arg → Arg
  | .node i => reps.getD i (.node i) | .imm v => .imm v

def Arg.isImm : Arg → Bool | .imm _ => true | .node _ => false

def Arg.lt : Arg → Arg → Bool
  | .node i, .node j => i < j | .node _, .imm _ => true
  | .imm _, .node _ => false | .imm u, .imm v => u < v

def Arg.immIs (w v : Nat) : Arg → Bool
  | .imm u => u % 2 ^ w == v % 2 ^ w | .node _ => false

def Node.mapArgs (f : Arg → Arg) (n : Node) : Node := { n with a := f n.a, b := f n.b, c := f n.c }

def Node.comm (n : Node) : Bool :=
  match n.op with | .add | .mul | .and | .or | .xor | .eq => true | _ => false

def Node.canon (n : Node) : Node :=
  let s := n.comm && n.b.lt n.a
  { n with a := if s then n.b else n.a, b := if s then n.a else n.b }

def Node.rule (m : Node) : Option Arg :=
  let z := m.b.immIs m.w 0; let ones := m.b.immIs m.w (2 ^ m.w - 1); let same := m.a == m.b
  match m.op with
  | .add | .shl | .lshr | .ashr => if z then some m.a else none
  | .sub | .xor => if z then some m.a else if same then some (.imm 0) else none
  | .or => if z then some m.a else if ones then some m.b else if same then some m.a else none
  | .and => if z then some m.b else if ones then some m.a else if same then some m.a else none
  | .mul => if z then some m.b else if m.b.immIs m.w 1 then some m.a else none
  | .ite => match m.c with | .imm v => some (if v % 2 = 1 then m.a else m.b) | .node _ => if same then some m.a else none
  | .eq | .ule | .sle => if same && m.w == 1 then some (.imm 1) else none
  | .ult | .slt => if same then some (.imm 0) else none
  | .zext => if m.aw == m.w then some m.a else none
  | .extract lo => if lo == 0 && m.aw == m.w then some m.a else none
  | _ => none

def exactPow2? (w v : Nat) : Option Nat :=
  let c := v % 2 ^ w
  if c == 0 then none
  else let j := Nat.log2 c; if j < w && 2 ^ j == c then some j else none

def asRep (wOf : Nat → Nat) (w : Nat) : Arg → Option Arg
  | .imm v => some (.imm (v % 2 ^ w))
  | .node j => if wOf j = w then some (.node j) else none

structure SState where
  reps : Array Arg := #[]
  mapped : Array Node := #[]
  cse : Std.HashMap Node Nat := {}
  polys : Array Poly := #[]
  pmap : Std.HashMap (Nat × Poly) Nat := {}
  kbs : Array (Σ w, AIRLean.KnownBits w) := #[]

def getSimpKB (kbs : Array (Σ w, AIRLean.KnownBits w)) (i : Nat) : Σ w, AIRLean.KnownBits w :=
  kbs.getD i ⟨0, AIRLean.KnownBits.top 0⟩

def simpArgKB (kbs : Array (Σ w, AIRLean.KnownBits w)) (w : Nat) : Arg → AIRLean.KnownBits w
  | .node i => let p := getSimpKB kbs i; if p.1 ≤ w then AIRLean.KnownBits.zext p.2 w else AIRLean.KnownBits.trunc p.2 w
  | .imm v => AIRLean.KnownBits.const (BitVec.ofNat w v)

def kbMulRange {w : Nat} (x y : AIRLean.KnownBits w) : AIRLean.KnownBits w :=
  let prodMax := x.uMax * y.uMax
  if prodMax < 2 ^ w then AIRLean.KnownBits.ofRange w 0 prodMax else AIRLean.KnownBits.top w

def kbMulConst {w : Nat} (x y fallback : AIRLean.KnownBits w) : AIRLean.KnownBits w :=
  if y.oneMask == 0#w then AIRLean.KnownBits.const 0#w
  else match exactPow2? w y.oneMask.toNat with | some k => AIRLean.KnownBits.mulPow2 x k | none => fallback

def simpNodeKB (kbs : Array (Σ w, AIRLean.KnownBits w)) (m : Node) : AIRLean.KnownBits m.w :=
  let x := simpArgKB kbs m.w m.a; let y := simpArgKB kbs m.w m.b; let xa := simpArgKB kbs m.aw m.a
  match m.op with
  | .const v => AIRLean.KnownBits.const (BitVec.ofNat m.w v)
  | .add => AIRLean.KnownBits.add x y | .sub => AIRLean.KnownBits.sub x y
  | .mul =>
    if x.isConst && y.isConst then AIRLean.KnownBits.const (x.oneMask * y.oneMask)
    else if y.isConst then kbMulConst x y (kbMulRange x y)
    else if x.isConst then kbMulConst y x (kbMulRange x y)
    else kbMulRange x y
  | .neg => AIRLean.KnownBits.sub (AIRLean.KnownBits.const 0#m.w) x
  | .and => AIRLean.KnownBits.and x y | .or => AIRLean.KnownBits.or x y
  | .xor => AIRLean.KnownBits.xor x y | .not => AIRLean.KnownBits.not x
  | .shl => if y.isConst then AIRLean.KnownBits.shl x y.oneMask.toNat else AIRLean.KnownBits.top m.w
  | .lshr => if y.isConst then AIRLean.KnownBits.lshr x y.oneMask.toNat else AIRLean.KnownBits.top m.w
  | .zext => if m.aw ≤ m.w then AIRLean.KnownBits.zext xa m.w else AIRLean.KnownBits.trunc xa m.w
  | .sext => AIRLean.KnownBits.sext xa m.w
  | .extract lo => AIRLean.KnownBits.extract xa lo m.w
  | .concat => AIRLean.KnownBits.concatW m.aw m.w xa (simpArgKB kbs (m.w - m.aw) m.b)
  | .ite => AIRLean.KnownBits.join x y
  | _ => AIRLean.KnownBits.top m.w

def atomV (get : Nat → PBV) (w j : Nat) : BitVec w := (Arg.node j).val get w

def argPoly (polys : Array Poly) (wOf : Nat → Nat) (w : Nat) : Arg → Poly
  | .imm v => Poly.const w v
  | .node j => if wOf j = w then polys.getD j (Poly.atom j) else Poly.atom j

def Node.poly (f : Arg → Poly) (m : Node) : Option Poly :=
  match m.op with
  | .add => some (f m.a ++ f m.b) | .sub => some (f m.a ++ Poly.neg m.w (f m.b))
  | .mul => some (Poly.mul (f m.a) (f m.b)) | .neg => some (Poly.neg m.w (f m.a)) | _ => none

def Poly.size (P : Poly) : Nat := P.foldl (fun s m => s + m.2.length + 1) 0

def SState.polyOf (st : SState) (wOf : Nat → Nat) (m : Node) : Option Poly :=
  ((m.poly (argPoly st.polys wOf m.w)).map (Poly.norm m.w)).filter fun P => P.size ≤ 256

def Poly.constOf? : Poly → Option Nat | [] => some 0 | [(c, [])] => some c | _ => none

def SState.polyCand (st : SState) (k w : Nat) (P : Poly) : Nat :=
  match P with | [(1, [j])] => j | _ => st.pmap.getD (w, P) k

def SState.polyRep (st : SState) (wOf : Nat → Nat) (k w : Nat) (P : Poly) : Option Arg :=
  match P.constOf? with
  | some c => some (.imm (c % 2 ^ w))
  | none =>
    if st.polyCand k w P < k ∧ wOf (st.polyCand k w P) = w ∧
        (P = Poly.atom (st.polyCand k w P) ∨
          st.polys.getD (st.polyCand k w P) (Poly.atom (st.polyCand k w P)) = P) then
      some (.node (st.polyCand k w P))
    else none

def SState.mappedNode (st : SState) : Arg → Option Node
  | .node i => st.mapped[i]? | .imm _ => none

def SState.cseIdx (st : SState) (target : Node) : Option Nat :=
  match st.cse[target]? with
  | some idx => if st.mapped[idx]? == some target then some idx else none | none => none

def candDiv32 (m s : Nat) : Option Nat :=
  if m == 0 || decide (32 ≤ s) then none
  else let d := (2 ^ (32 + s) + m - 1) / m; if decide (0 < d) && decide (d < 2 ^ 32) then some d else none

def verifyDiv32 (mv s : Nat) : Option Nat :=
  (candDiv32 mv s).bind fun d => if AIRLean.Prove.FastDivmod.fastDivBV32CheckB d mv s then some d else none

def mkUDivNode (w : Nat) (x : Arg) (d : Nat) : Node :=
  match exactPow2? 32 d with
  | some j => { op := .lshr, w, a := x, b := .imm j } | none => { op := .udiv, w, a := x, b := .imm d }

def mkUDiv32Node (x : Arg) (d : Nat) : Node := mkUDivNode 32 x d
def mkUDiv64Node (zArg : Arg) (d : Nat) : Node := mkUDivNode 64 zArg d

def SState.matchWideMulPairU32 (st : SState) (zArg mArg : Arg) : Option (Arg × Nat) :=
  match mArg with
  | .imm mv =>
    let m := mv % 2 ^ 64
    if m < 2 ^ 32 then (st.mappedNode zArg).bind fun zN =>
      if zN.op == Op.zext && zN.w == 64 && zN.aw == 32 then some (zN.a, m) else none
    else none
  | .node _ => none

def SState.matchWideMulU32 (st : SState) (a : Arg) : Option (Arg × Nat) :=
  (st.mappedNode a).bind fun mulN =>
    if mulN.op == Op.mul && mulN.w == 64 then
      (st.matchWideMulPairU32 mulN.a mulN.b).orElse fun _ => st.matchWideMulPairU32 mulN.b mulN.a
    else none

def SState.matchWideShiftDirectU32 (st : SState) (sha : Arg) (sh : Nat) : Option (Arg × Nat × Nat) :=
  if 32 ≤ sh && sh < 64 then (st.matchWideMulU32 sha).map fun (x, m) => (x, m, sh - 32) else none

def SState.matchWideShiftArgsU32 (st : SState) (sha : Arg) (sh : Nat) : Option (Arg × Nat × Nat) :=
  (st.matchWideShiftDirectU32 sha sh).orElse fun _ =>
    if sh < 64 then (st.mappedNode sha).bind fun sh1N =>
      if sh1N.op == Op.lshr && sh1N.w == 64 then
        match sh1N.b with
        | .imm sh1v =>
          let sh1 := sh1v % 2 ^ 64
          if sh1 < 64 && 32 ≤ sh1 + sh && sh1 + sh < 64 then
            (st.matchWideMulU32 sh1N.a).map fun (x, mv) => (x, mv, sh1 + sh - 32)
          else none
        | .node _ => none
      else none
    else none

def SState.matchWideShiftMulU32 (st : SState) (a : Arg) : Option (Arg × Nat × Nat) :=
  (st.mappedNode a).bind fun shN =>
    if shN.op == Op.lshr && shN.w == 64 then
      match shN.b with | .imm shv => st.matchWideShiftArgsU32 shN.a (shv % 2 ^ 64) | .node _ => none
    else none

def SState.matchMulHiNodeU32 (st : SState) (hN : Node) : Option (Arg × Nat × Nat) :=
  if hN.w == 32 && hN.aw == 64 then
    match hN.op with
    | .extract 32 => (st.matchWideMulU32 hN.a).map fun (x, m) => (x, m, 0)
    | .extract 0 => st.matchWideShiftMulU32 hN.a | _ => none
  else none

def SState.matchMulHiU32 (st : SState) (a : Arg) : Option (Arg × Nat × Nat) :=
  (st.mappedNode a).bind st.matchMulHiNodeU32

def SState.matchFastDivAddPairU32 (st : SState) (q0Arg halfArg : Arg) (sShift : Nat) : Option (Arg × Nat) :=
  (st.matchMulHiU32 q0Arg).bind fun (x, mLow, s0) =>
    if s0 == 0 then (st.mappedNode halfArg).bind fun halfN =>
      if halfN.op == Op.lshr && halfN.w == 32 && halfN.b.immIs 32 1 then
        (st.mappedNode halfN.a).bind fun subN =>
          if subN.op == Op.sub && subN.w == 32 && subN.a == x && subN.b == q0Arg then
            let s := sShift + 1
            (candDiv32 (2 ^ 32 + mLow) s).bind fun d =>
              if AIRLean.Prove.FastDivmod.fastDivBV32AddCheckB d mLow s then some (x, d) else none
          else none
      else none
    else none

def SState.matchFastDivAddU32 (st : SState) (a : Arg) (sShift : Nat) : Option (Arg × Nat) :=
  if sShift < 31 then (st.mappedNode a).bind fun addN =>
    if addN.op == Op.add && addN.w == 32 then
      (st.matchFastDivAddPairU32 addN.a addN.b sShift).orElse fun _ => st.matchFastDivAddPairU32 addN.b addN.a sShift
    else none
  else none

def SState.matchRecipLshrStdU32 (st : SState) (a : Arg) (s2 : Nat) : Option (Arg × Nat) :=
  (st.matchMulHiU32 a).bind fun (x, mv, s0) =>
    let s := s0 + s2; if s < 32 then (verifyDiv32 mv s).map (x, ·) else none

def SState.matchRecipDivU32 (st : SState) (m : Node) : Option (Arg × Nat) :=
  if m.w != 32 then none
  else match m.op with
  | .extract _ => (st.matchMulHiNodeU32 m).bind fun (x, mv, s) => (verifyDiv32 mv s).map (x, ·)
  | .lshr => match m.b with
    | .imm sv => let s2 := sv % 2 ^ 32; (st.matchRecipLshrStdU32 m.a s2).orElse fun _ => st.matchFastDivAddU32 m.a s2
    | .node _ => none
  | _ => none

def SState.matchRecipDiv64 (st : SState) (m : Node) : Option Node :=
  if m.op != Op.lshr || m.w != 64 then none
  else match m.b with
  | .imm shv =>
    (st.matchWideShiftArgsU32 m.a (shv % 2 ^ 64)).bind fun (x, mv, s) =>
      (verifyDiv32 mv s).bind fun d =>
        ((st.cseIdx (mkUDiv32Node x d).canon).map fun uIdx => { op := .zext, w := 64, aw := 32, a := .node uIdx }).orElse
          fun _ => (st.cseIdx { op := .zext, w := 64, aw := 32, a := x }).map fun zIdx => mkUDiv64Node (.node zIdx) d
  | .node _ => none

def SState.matchUDiv32From64 (st : SState) (m : Node) : Option Node :=
  if m.op != Op.udiv || m.w != 32 then none
  else match m.b with
  | .imm v =>
    let d := v % 2 ^ 32
    if 0 < d then (st.cseIdx { op := .zext, w := 64, aw := 32, a := m.a }).bind fun zIdx =>
      (st.cseIdx { op := .udiv, w := 64, a := .node zIdx, b := .imm d }).map fun u64Idx =>
        { op := .extract 0, w := 32, aw := 64, a := .node u64Idx }
    else none
  | .node _ => none

def SState.rewriteNode (st : SState) (m : Node) : Node :=
  match st.matchRecipDivU32 m with
  | some (x, d) => let uNode := mkUDiv32Node x d; (st.matchUDiv32From64 uNode).getD uNode
  | none =>
  match st.matchRecipDiv64 m with
  | some n64 => n64
  | none =>
  match m.op with
  | .udiv => match m.b with
    | .imm v => match exactPow2? m.w v with
      | some j => { m with op := .lshr, b := .imm j }
      | none => (st.matchUDiv32From64 m).getD m
    | .node _ => m
  | .urem => match m.b with
    | .imm v => match exactPow2? m.w v with | some j => { m with op := .and, b := .imm (2 ^ j - 1) } | none => m
    | .node _ => m
  | .or =>
    if ((simpArgKB st.kbs m.w m.a).zeroMask ||| (simpArgKB st.kbs m.w m.b).zeroMask) == BitVec.allOnes m.w then
      { m with op := .add }
    else m
  | .extract lo => match st.mappedNode m.a with
    | some d =>
      if d.w == m.aw then match d.op with
        | .extract lo0 => if lo + m.w ≤ d.w && lo0 + lo + m.w ≤ d.aw then { m with op := .extract (lo0 + lo), aw := d.aw, a := d.a } else m
        | .zext => if d.aw ≤ d.w && lo + m.w ≤ d.aw then { m with op := .extract lo, aw := d.aw, a := d.a } else m
        | .concat =>
          if d.aw ≤ d.w then
            let loW := d.w - d.aw
            if lo + m.w ≤ loW then { m with op := .extract lo, aw := loW, a := d.b }
            else if loW ≤ lo && (lo - loW) + m.w ≤ d.aw then { m with op := .extract (lo - loW), aw := d.aw, a := d.a }
            else m
          else m
        | _ => m
      else m
    | none => m
  | .concat =>
    if m.aw ≤ m.w then match st.mappedNode m.a, st.mappedNode m.b with
      | some d1, some d2 => match d1.op, d2.op with
        | .extract lo1, .extract lo2 =>
          if d1.a == d2.a && d1.aw == d2.aw && d1.w == m.aw && d2.w == m.w - m.aw &&
              lo1 == lo2 + d2.w && lo2 + m.w ≤ d2.aw then
            { m with op := .extract lo2, aw := d2.aw, a := d2.a, b := .imm 0 }
          else m
        | _, _ => m
      | _, _ => m
    else m
  | _ => m

def SState.checkTileShift (st : SState) (isMul : Bool) (w : Nat) (hiNode loNode : Node) : Option Arg :=
  let hiOp := if isMul then Op.mul else Op.shl
  if loNode.op == .and && loNode.w == w && hiNode.op == hiOp && hiNode.w == w then
    match loNode.b, hiNode.b with
    | .imm maskV, .imm hiV =>
      (st.mappedNode hiNode.a).bind fun qNode => match qNode.b with
        | .imm k1 =>
          let k := k1 % 2 ^ w
          let hiOk := if isMul then hiV % 2 ^ w == 2 ^ k else k == hiV % 2 ^ w
          if qNode.op == .lshr && qNode.w == w && qNode.a == loNode.a && hiOk && k < w && maskV % 2 ^ w == 2 ^ k - 1 then
            some loNode.a
          else none
        | .node _ => none
    | _, _ => none
  else none

def SState.checkTileDiv (st : SState) (w : Nat) (hiNode loNode : Node) : Option Arg :=
  if loNode.op == .urem && loNode.w == w && hiNode.op == .mul && hiNode.w == w then
    let x := loNode.a; let d := loNode.b
    let checkQ (qArg otherArg : Arg) : Option Arg :=
      if otherArg == d then (st.mappedNode qArg).bind fun qNode =>
        if qNode.op == .udiv && qNode.w == w && qNode.a == x && qNode.b == d then some x else none
      else none
    (checkQ hiNode.a hiNode.b).orElse fun _ => checkQ hiNode.b hiNode.a
  else none

def SState.checkTilePair (st : SState) (w : Nat) (isAdd : Bool) (hiNode loNode : Node) : Option Arg :=
  ((st.checkTileShift false w hiNode loNode).orElse fun _ => st.checkTileShift true w hiNode loNode).orElse fun _ =>
    if isAdd then st.checkTileDiv w hiNode loNode else none

def SState.tileRule (st : SState) (m : Node) : Option Arg :=
  if m.op == .add || m.op == .or then
    match st.mappedNode m.a, st.mappedNode m.b with
    | some ni, some nj =>
      let isAdd := m.op == .add
      (st.checkTilePair m.w isAdd ni nj).orElse fun _ => st.checkTilePair m.w isAdd nj ni
    | _, _ => none
  else none

def SState.argIsExt (st : SState) (isSext : Bool) (w v : Nat) (wideArg narrowArg : Arg) : Bool :=
  match wideArg with
  | .node i => match st.mapped[i]? with
    | some n => n.op == (if isSext then Op.sext else Op.zext) && n.w == v && n.aw == w && n.a == narrowArg
    | none => false
  | .imm mv => match narrowArg with
    | .imm nv => (!isSext || (decide (0 < w) && decide (nv % 2 ^ w < 2 ^ (w - 1)))) && (mv % 2 ^ v == nv % 2 ^ w)
    | .node _ => false

def SState.checkNoOvfEqPair (st : SState) (v : Nat) (weArg reArg : Arg) : Bool :=
  match st.mappedNode weArg, st.mappedNode reArg with
  | some weN, some reN =>
    if weN.w == v && reN.w == v && decide (reN.aw ≤ v) && (weN.op == Op.mul || weN.op == Op.add) &&
        (reN.op == Op.zext || (reN.op == Op.sext && decide (0 < reN.aw))) then
      let w := reN.aw; let isSext := reN.op == Op.sext
      match st.mappedNode reN.a with
      | some rN =>
        if rN.op == weN.op && rN.w == w then
          let kbA := simpArgKB st.kbs w rN.a; let kbB := simpArgKB st.kbs w rN.b
          let argsOk := (st.argIsExt isSext w v weN.a rN.a && st.argIsExt isSext w v weN.b rN.b) ||
                        (st.argIsExt isSext w v weN.a rN.b && st.argIsExt isSext w v weN.b rN.a)
          let lim := if isSext then 2 ^ (w - 1) else 2 ^ w
          let noOvf := if weN.op == Op.mul then
            (!isSext || (decide (kbA.uMax < lim) && decide (kbB.uMax < lim))) && decide (kbA.uMax * kbB.uMax < lim)
            else decide (kbA.uMax + kbB.uMax < lim)
          argsOk && noOvf
        else false
      | none => false
    else false
  | _, _ => false

def SState.kbRule (st : SState) (m : Node) : Option Arg :=
  match m.op with
  | .and =>
    let kbA := simpArgKB st.kbs m.w m.a; let kbB := simpArgKB st.kbs m.w m.b
    if (kbA.zeroMask ||| kbB.oneMask) == BitVec.allOnes m.w then some m.a
    else if (kbB.zeroMask ||| kbA.oneMask) == BitVec.allOnes m.w then some m.b
    else none
  | .eq =>
    if m.w == 1 && (st.checkNoOvfEqPair m.aw m.a m.b || st.checkNoOvfEqPair m.aw m.b m.a) then some (.imm 1)
    else none
  | _ => none

def SState.pick (st : SState) (wOf : Nat → Nat) (k : Nat) (m : Node) (P : Option Poly)
    (kb : AIRLean.KnownBits m.w) : Arg :=
  if m.op = .var then .node k
  else if m.a.isImm && m.b.isImm && m.c.isImm then .imm (m.sem k (fun _ => 0) (fun _ => ⟨0#0⟩)).toNat
  else if kb.isConst then .imm kb.oneMask.toNat
  else match m.rule.bind (asRep wOf m.w) with
    | some r => r | none => match (st.kbRule m).bind (asRep wOf m.w) with
      | some r => r | none => match (st.tileRule m).bind (asRep wOf m.w) with
        | some r => r | none => match P.bind (st.polyRep wOf k m.w) with
          | some r => r | none => match st.cse[m]? with
            | some j => if j < k ∧ st.mapped[j]? = some m then .node j else .node k | none => .node k

def SState.step (wOf : Nat → Nat) (st : SState) (n : Node) : SState :=
  let k := st.reps.size
  let m := (st.rewriteNode (n.mapArgs (Arg.rep st.reps)).canon).canon
  let kb := simpNodeKB st.kbs m; let P := st.polyOf wOf m; let r := st.pick wOf k m P kb
  { reps := st.reps.push r, mapped := st.mapped.push m,
    cse := if r = .node k then st.cse.insert m k else st.cse,
    polys := st.polys.push (P.getD (Poly.atom k)),
    pmap := match P with | some P => if r = .node k then st.pmap.insert (m.w, P) k else st.pmap | none => st.pmap,
    kbs := st.kbs.push ⟨m.w, kb⟩ }

def Prog.simp (p : Prog) : SState := p.nodes.foldl (SState.step fun j => p.nodes[j]!.w) {}

def Prog.simpProg (p : Prog) : Prog := let st := p.simp; { nodes := st.mapped, goal := p.goal.rep st.reps }

def Prog.encodeS (p : Prog) (st : SState) : L :=
  .gate .and (.not (.literal (.getLsbD ((p.goal.rep st.reps).expr 1) 0)))
    (conj (fun k => if st.reps.getD k (.node k) = .node k then (st.mapped.getD k default).constraint k else .const true)
      0 p.nodes.size)

def Prog.cnfOf (p : Prog) (st : SState) : CNF Nat := AIG.toCNF (p.encodeS st).bitblast.relabelNat
def Prog.cnfS (p : Prog) : CNF Nat := p.cnfOf p.simp

end AIRLean.Symb
