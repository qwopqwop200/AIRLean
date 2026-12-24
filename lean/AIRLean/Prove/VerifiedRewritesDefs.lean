import Lean.Data.Json
import AIRLean.IR.Syntax
import AIRLean.Prove.FastDivmodDefs
import AIRLean.Prove.RedundantBarrierDefs
import AIRLean.Prove.RoundoffDefs

namespace AIRLean.Prove.VerifiedRewrites
open Lean (Json)
open AIRLean.IR (FKind)
open AIRLean.Prove (Dy DyEst)
open AIRLean.Prove.FastDivmod
open AIRLean.Prove.RedundantBarrier
open AIRLean.Sem.Group (Loc)

/-- The 9 verified Metal GPU optimization rewrite rules. -/
inductive RewriteRuleId where
  | mulPow2ToShl
  | udivPow2ToLshr
  | uremPow2ToAnd
  | fastDivmod32
  | fmaContraction
  | treeReductionReassoc
  | redundantBarrierElim
  | deadStoreElim
  | loopUnrollK
  deriving DecidableEq, Repr, Inhabited


/-- Per-step side-condition witness attached to a `RewriteStep`. -/
inductive RewriteWitness where
  | none
  | shiftPow2 (k : Nat)
  | fastDiv32 (d m s : Nat)
  | fmaEps (eps : Dy)
  | unrollFactor (k : Nat)
  deriving DecidableEq, Repr, Inhabited


/-- Bitvector expressions for integer address arithmetic and strength-reduced GPU ops. -/
inductive OptBvExpr where
  | var (name : String) (w : Nat)
  | const (w : Nat) (val : Nat)
  | add (w : Nat) (a b : OptBvExpr)
  | sub (w : Nat) (a b : OptBvExpr)
  | mul (w : Nat) (a b : OptBvExpr)
  | udiv (w : Nat) (a b : OptBvExpr)
  | urem (w : Nat) (a b : OptBvExpr)
  | shl (w : Nat) (a : OptBvExpr) (shift : Nat)
  | lshr (w : Nat) (a : OptBvExpr) (shift : Nat)
  | band (w : Nat) (a b : OptBvExpr)
  | zext (srcW dstW : Nat) (a : OptBvExpr)
  | trunc (srcW dstW : Nat) (a : OptBvExpr)
  deriving DecidableEq, Repr, Inhabited


/-- Result bitwidth of an `OptBvExpr`. -/
def OptBvExpr.width : OptBvExpr → Nat
  | .var _ w => w
  | .const w _ => w
  | .add w _ _ => w
  | .sub w _ _ => w
  | .mul w _ _ => w
  | .udiv w _ _ => w
  | .urem w _ _ => w
  | .shl w _ _ => w
  | .lshr w _ _ => w
  | .band w _ _ => w
  | .zext _ dstW _ => dstW
  | .trunc _ dstW _ => dstW


/-- Floating-point expressions with explicit IEEE-754/Apple format `fk` and `ftz` flag. -/
inductive OptFpExpr where
  | fvar (name : String)
  | fconst (val : Dy)
  | fadd (fk : FKind) (ftz : Bool) (a b : OptFpExpr)
  | fmul (fk : FKind) (ftz : Bool) (a b : OptFpExpr)
  | ffma (fk : FKind) (ftz : Bool) (a b c : OptFpExpr)
  deriving DecidableEq, Repr, Inhabited


/-- Reduction operator (`bvAdd` is associative & commutative; `bvSub` is non-associative). -/
inductive ReduceOp where
  | bvAdd
  | bvSub
  deriving DecidableEq, Repr, Inhabited


/-- Reduction execution strategy (sequential fold, balanced binary tree, or simdgroup shuffle). -/
inductive ReduceMode where
  | seq
  | tree
  | simdShuffle
  deriving DecidableEq, Repr, Inhabited


/-- Memory address expression (constant buffer+offset or dynamic index variable in a buffer). -/
inductive AddrExpr where
  | base (buf : Nat) (offset : Nat)
  | dynamic (buf : Nat) (idxVar : String)
  deriving DecidableEq, Repr, Inhabited


/-- Optimization-level GPU kernel statement AST. -/
inductive OptStmt where
  | nop
  | bvAssign (dst : String) (w : Nat) (expr : OptBvExpr)
  | fpAssign (dst : String) (expr : OptFpExpr)
  | store (ptr : AddrExpr) (val : OptBvExpr)
  | load (dst : String) (ptr : AddrExpr)
  | reduceAssign (dst : String) (op : ReduceOp) (init : OptBvExpr)
      (elems : List OptBvExpr) (mode : ReduceMode)
  | barrierRegion (e1 : IntervalFp) (hasBarrier : Bool) (e2 : IntervalFp)
  | affineLoop (dst : String) (init : OptBvExpr)
      (steps : List (OptBvExpr × OptBvExpr)) (unrollK : Nat)
  | block (stmts : List OptStmt)
  deriving Repr, Inhabited


mutual
private def OptStmt.decEq : (a b : OptStmt) → Decidable (a = b)
  | .nop, .nop => isTrue rfl
  | .bvAssign d1 w1 e1, .bvAssign d2 w2 e2 =>
    if h : d1 = d2 ∧ w1 = w2 ∧ e1 = e2 then
      isTrue (by rcases h with ⟨rfl, rfl, rfl⟩; rfl)
    else
      isFalse (by intro he; cases he; exact h ⟨rfl, rfl, rfl⟩)
  | .fpAssign d1 e1, .fpAssign d2 e2 =>
    if h : d1 = d2 ∧ e1 = e2 then
      isTrue (by rcases h with ⟨rfl, rfl⟩; rfl)
    else
      isFalse (by intro he; cases he; exact h ⟨rfl, rfl⟩)
  | .store p1 v1, .store p2 v2 =>
    if h : p1 = p2 ∧ v1 = v2 then
      isTrue (by rcases h with ⟨rfl, rfl⟩; rfl)
    else
      isFalse (by intro he; cases he; exact h ⟨rfl, rfl⟩)
  | .load d1 p1, .load d2 p2 =>
    if h : d1 = d2 ∧ p1 = p2 then
      isTrue (by rcases h with ⟨rfl, rfl⟩; rfl)
    else
      isFalse (by intro he; cases he; exact h ⟨rfl, rfl⟩)
  | .reduceAssign d1 o1 i1 xs1 m1, .reduceAssign d2 o2 i2 xs2 m2 =>
    if h : d1 = d2 ∧ o1 = o2 ∧ i1 = i2 ∧ xs1 = xs2 ∧ m1 = m2 then
      isTrue (by rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl)
    else
      isFalse (by intro he; cases he; exact h ⟨rfl, rfl, rfl, rfl, rfl⟩)
  | .barrierRegion e1 b1 f1, .barrierRegion e2 b2 f2 =>
    if h : e1 = e2 ∧ b1 = b2 ∧ f1 = f2 then
      isTrue (by rcases h with ⟨rfl, rfl, rfl⟩; rfl)
    else
      isFalse (by intro he; cases he; exact h ⟨rfl, rfl, rfl⟩)
  | .affineLoop d1 i1 s1 k1, .affineLoop d2 i2 s2 k2 =>
    if h : d1 = d2 ∧ i1 = i2 ∧ s1 = s2 ∧ k1 = k2 then
      isTrue (by rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl)
    else
      isFalse (by intro he; cases he; exact h ⟨rfl, rfl, rfl, rfl⟩)
  | .block ss1, .block ss2 =>
    match optStmtListDecEq ss1 ss2 with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (by intro he; cases he; exact h rfl)
  | .nop, .bvAssign _ _ _ | .nop, .fpAssign _ _ | .nop, .store _ _ | .nop, .load _ _
  | .nop, .reduceAssign _ _ _ _ _ | .nop, .barrierRegion _ _ _ | .nop, .affineLoop _ _ _ _
  | .nop, .block _
  | .bvAssign _ _ _, .nop | .bvAssign _ _ _, .fpAssign _ _ | .bvAssign _ _ _, .store _ _
  | .bvAssign _ _ _, .load _ _ | .bvAssign _ _ _, .reduceAssign _ _ _ _ _
  | .bvAssign _ _ _, .barrierRegion _ _ _ | .bvAssign _ _ _, .affineLoop _ _ _ _
  | .bvAssign _ _ _, .block _
  | .fpAssign _ _, .nop | .fpAssign _ _, .bvAssign _ _ _ | .fpAssign _ _, .store _ _
  | .fpAssign _ _, .load _ _ | .fpAssign _ _, .reduceAssign _ _ _ _ _
  | .fpAssign _ _, .barrierRegion _ _ _ | .fpAssign _ _, .affineLoop _ _ _ _
  | .fpAssign _ _, .block _
  | .store _ _, .nop | .store _ _, .bvAssign _ _ _ | .store _ _, .fpAssign _ _
  | .store _ _, .load _ _ | .store _ _, .reduceAssign _ _ _ _ _
  | .store _ _, .barrierRegion _ _ _ | .store _ _, .affineLoop _ _ _ _ | .store _ _, .block _
  | .load _ _, .nop | .load _ _, .bvAssign _ _ _ | .load _ _, .fpAssign _ _
  | .load _ _, .store _ _ | .load _ _, .reduceAssign _ _ _ _ _
  | .load _ _, .barrierRegion _ _ _ | .load _ _, .affineLoop _ _ _ _ | .load _ _, .block _
  | .reduceAssign _ _ _ _ _, .nop | .reduceAssign _ _ _ _ _, .bvAssign _ _ _
  | .reduceAssign _ _ _ _ _, .fpAssign _ _ | .reduceAssign _ _ _ _ _, .store _ _
  | .reduceAssign _ _ _ _ _, .load _ _ | .reduceAssign _ _ _ _ _, .barrierRegion _ _ _
  | .reduceAssign _ _ _ _ _, .affineLoop _ _ _ _ | .reduceAssign _ _ _ _ _, .block _
  | .barrierRegion _ _ _, .nop | .barrierRegion _ _ _, .bvAssign _ _ _
  | .barrierRegion _ _ _, .fpAssign _ _ | .barrierRegion _ _ _, .store _ _
  | .barrierRegion _ _ _, .load _ _ | .barrierRegion _ _ _, .reduceAssign _ _ _ _ _
  | .barrierRegion _ _ _, .affineLoop _ _ _ _ | .barrierRegion _ _ _, .block _
  | .affineLoop _ _ _ _, .nop | .affineLoop _ _ _ _, .bvAssign _ _ _
  | .affineLoop _ _ _ _, .fpAssign _ _ | .affineLoop _ _ _ _, .store _ _
  | .affineLoop _ _ _ _, .load _ _ | .affineLoop _ _ _ _, .reduceAssign _ _ _ _ _
  | .affineLoop _ _ _ _, .barrierRegion _ _ _ | .affineLoop _ _ _ _, .block _
  | .block _, .nop | .block _, .bvAssign _ _ _ | .block _, .fpAssign _ _
  | .block _, .store _ _ | .block _, .load _ _ | .block _, .reduceAssign _ _ _ _ _
  | .block _, .barrierRegion _ _ _ | .block _, .affineLoop _ _ _ _ =>
    isFalse (by intro h; cases h)

private def optStmtListDecEq : (a b : List OptStmt) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (by intro h; cases h)
  | _ :: _, [] => isFalse (by intro h; cases h)
  | s1 :: r1, s2 :: r2 =>
    match OptStmt.decEq s1 s2 with
    | isFalse h => isFalse (by intro he; cases he; exact h rfl)
    | isTrue hs =>
      match optStmtListDecEq r1 r2 with
      | isTrue hr => isTrue (by rw [hs, hr])
      | isFalse h => isFalse (by intro he; cases he; exact h rfl)
end


instance : DecidableEq OptStmt := OptStmt.decEq


/-- Input interval bounds `[lo, hi]` for floating-point variables used in `fmaContraction`. -/
abbrev FpVarBounds := List (String × Dy × Dy)


/-- A single verified rewrite step from `src` to `dst` justified by `rule` and `witness`. -/
structure RewriteStep where
  rule : RewriteRuleId
  witness : RewriteWitness := .none
  src : OptStmt
  dst : OptStmt
  deriving DecidableEq, Repr, Inhabited


/-- A multi-step optimization certificate transforming `src` into `dst`. -/
structure RewriteCert where
  fpBounds : FpVarBounds := []
  src : OptStmt
  dst : OptStmt
  steps : List RewriteStep
  deriving DecidableEq, Repr, Inhabited


/-- Look up an input interval bound `[lo, hi]` for floating-point variable `name`, failing closed
if absent or `lo > hi`. -/
def lookupFpBound (bounds : FpVarBounds) (name : String) : Option (Dy × Dy) :=
  match bounds.find? (fun p => p.1 == name) with
  | some (_, lo, hi) => if lo.leB hi then some (lo, hi) else none
  | none => none


/-- Compute a sound `DyEst` round-off envelope for `OptFpExpr` using `Roundoff`'s combinators. -/
def evalFpEst (bounds : FpVarBounds) : OptFpExpr → Option DyEst
  | .fvar name =>
    match lookupFpBound bounds name with
    | some (lo, hi) => some (DyEst.var lo hi)
    | none => none
  | .fconst c => some (DyEst.const c)
  | .fadd fk ftz a b =>
    match evalFpEst bounds a, evalFpEst bounds b with
    | some ea, some eb => some ((ea.add eb).appleRoundFmt fk ftz)
    | _, _ => none
  | .fmul fk ftz a b =>
    match evalFpEst bounds a, evalFpEst bounds b with
    | some ea, some eb => some ((ea.mul eb).appleRoundFmt fk ftz)
    | _, _ => none
  | .ffma fk ftz a b c =>
    match evalFpEst bounds a, evalFpEst bounds b, evalFpEst bounds c with
    | some ea, some eb, some ec => some ((DyEst.fma ea eb ec).fmaRoundFmt fk ftz)
    | _, _, _ => none


/-- Compute the tight dyadic upper bound on `|fma(a, b, c) - round(round(a * b) + c)|` over
input intervals `[loA, hiA]`, `[loB, hiB]`, `[loC, hiC]`. -/
def fmaContractionBound (fk : FKind) (ftz : Bool)
    (loA hiA loB hiB loC hiC : Dy) : Dy :=
  let eA := DyEst.var loA hiA
  let eB := DyEst.var loB hiB
  let eC := DyEst.var loC hiC
  let eSrc := (((eA.mul eB).appleRoundFmt fk ftz).add eC).appleRoundFmt fk ftz
  let eDst := (DyEst.fma eA eB eC).fmaRoundFmt fk ftz
  eDst.totalErr.add eSrc.totalErr


/-- Decidable side-condition checker for standalone FMA contraction error bound `eps`. -/
def fmaContractionCheckB (fk : FKind) (ftz : Bool)
    (loA hiA loB hiB loC hiC eps : Dy) : Bool :=
  loA.leB hiA && loB.leB hiB && loC.leB hiC &&
  (fmaContractionBound fk ftz loA hiA loB hiB loC hiC).leB eps


/-- Decidable side-condition checker for `fmaContraction` on `OptFpExpr`: checks
`round(round(a * b) + c) → fma(a, b, c)` (same format & FTZ) and that the `DyEst` triangle
bound `eDst.totalErr + eSrc.totalErr ≤ eps`. -/
def checkFmaContractionExprB (bounds : FpVarBounds) (eps : Dy) (src dst : OptFpExpr) : Bool :=
  match src, dst with
  | .fadd fk1 ftz1 (.fmul fk2 ftz2 a b) c, .ffma fk3 ftz3 a' b' c' =>
    decide (fk1 = fk2) && decide (fk1 = fk3) && ftz1 == ftz2 && ftz1 == ftz3 &&
    a == a' && b == b' && c == c' &&
    match evalFpEst bounds src, evalFpEst bounds dst with
    | some eSrc, some eDst => (eDst.totalErr.add eSrc.totalErr).leB eps
    | _, _ => false
  | _, _ => false


/-- Decidable check for a root-level bitvector optimization rule (bidirectional `↔` for exact
BV strength reductions). -/
def checkBvRewriteRootB (rule : RewriteRuleId) (wit : RewriteWitness)
    (src dst : OptBvExpr) : Bool :=
  match rule, wit with
  | .mulPow2ToShl, .shiftPow2 k =>
    match src, dst with
    | .mul w1 x (.const w2 c), .shl w3 x' k' =>
      w1 == w2 && w1 == w3 && x == x' && k == k' && decide (k < w1) && c == 2 ^ k
    | .shl w3 x' k', .mul w1 x (.const w2 c) =>
      w1 == w2 && w1 == w3 && x == x' && k == k' && decide (k < w1) && c == 2 ^ k
    | _, _ => false
  | .udivPow2ToLshr, .shiftPow2 k =>
    match src, dst with
    | .udiv w1 x (.const w2 c), .lshr w3 x' k' =>
      w1 == w2 && w1 == w3 && x == x' && k == k' && decide (k < w1) && c == 2 ^ k
    | .lshr w3 x' k', .udiv w1 x (.const w2 c) =>
      w1 == w2 && w1 == w3 && x == x' && k == k' && decide (k < w1) && c == 2 ^ k
    | _, _ => false
  | .uremPow2ToAnd, .shiftPow2 k =>
    match src, dst with
    | .urem w1 x (.const w2 c), .band w3 x' (.const w4 mask) =>
      w1 == w2 && w1 == w3 && w1 == w4 && x == x' &&
      decide (k < w1) && c == 2 ^ k && mask == 2 ^ k - 1
    | .band w3 x' (.const w4 mask), .urem w1 x (.const w2 c) =>
      w1 == w2 && w1 == w3 && w1 == w4 && x == x' &&
      decide (k < w1) && c == 2 ^ k && mask == 2 ^ k - 1
    | _, _ => false
  | .fastDivmod32, .fastDiv32 d m s =>
    match src, dst with
    | .udiv w1 x (.const w2 d'),
      .trunc sw dw (.lshr lw (.mul mw (.zext zsw zdw x') (.const mcw m')) sh) =>
      w1 == 32 && w2 == 32 && sw == 64 && dw == 32 && lw == 64 && mw == 64 &&
      zsw == 32 && zdw == 64 && mcw == 64 &&
      x == x' && d == d' && m == m' && sh == 32 + s && fastDivBV32CheckB d m s
    | .trunc sw dw (.lshr lw (.mul mw (.zext zsw zdw x') (.const mcw m')) sh),
      .udiv w1 x (.const w2 d') =>
      w1 == 32 && w2 == 32 && sw == 64 && dw == 32 && lw == 64 && mw == 64 &&
      zsw == 32 && zdw == 64 && mcw == 64 &&
      x == x' && d == d' && m == m' && sh == 32 + s && fastDivBV32CheckB d m s
    | _, _ => false
  | _, _ => false


/-- Check a bitvector rewrite at the root OR congruently inside a single subexpression. -/
def checkBvRewriteB (rule : RewriteRuleId) (wit : RewriteWitness)
    (src dst : OptBvExpr) : Bool :=
  checkBvRewriteRootB rule wit src dst ||
  match src, dst with
  | .add w1 a1 b1, .add w2 a2 b2 =>
    w1 == w2 &&
    ((checkBvRewriteB rule wit a1 a2 && b1 == b2) ||
     (a1 == a2 && checkBvRewriteB rule wit b1 b2))
  | .sub w1 a1 b1, .sub w2 a2 b2 =>
    w1 == w2 &&
    ((checkBvRewriteB rule wit a1 a2 && b1 == b2) ||
     (a1 == a2 && checkBvRewriteB rule wit b1 b2))
  | .mul w1 a1 b1, .mul w2 a2 b2 =>
    w1 == w2 &&
    ((checkBvRewriteB rule wit a1 a2 && b1 == b2) ||
     (a1 == a2 && checkBvRewriteB rule wit b1 b2))
  | .udiv w1 a1 b1, .udiv w2 a2 b2 =>
    w1 == w2 &&
    ((checkBvRewriteB rule wit a1 a2 && b1 == b2) ||
     (a1 == a2 && checkBvRewriteB rule wit b1 b2))
  | .urem w1 a1 b1, .urem w2 a2 b2 =>
    w1 == w2 &&
    ((checkBvRewriteB rule wit a1 a2 && b1 == b2) ||
     (a1 == a2 && checkBvRewriteB rule wit b1 b2))
  | .shl w1 a1 k1, .shl w2 a2 k2 =>
    w1 == w2 && k1 == k2 && checkBvRewriteB rule wit a1 a2
  | .lshr w1 a1 k1, .lshr w2 a2 k2 =>
    w1 == w2 && k1 == k2 && checkBvRewriteB rule wit a1 a2
  | .band w1 a1 b1, .band w2 a2 b2 =>
    w1 == w2 &&
    ((checkBvRewriteB rule wit a1 a2 && b1 == b2) ||
     (a1 == a2 && checkBvRewriteB rule wit b1 b2))
  | .zext sw1 dw1 a1, .zext sw2 dw2 a2 =>
    sw1 == sw2 && dw1 == dw2 && checkBvRewriteB rule wit a1 a2
  | .trunc sw1 dw1 a1, .trunc sw2 dw2 a2 =>
    sw1 == sw2 && dw1 == dw2 && checkBvRewriteB rule wit a1 a2
  | _, _ => false


/-- Check whether two lists of `OptBvExpr` differ in exactly one element satisfying
`checkBvRewriteB`. -/
def checkBvListRewriteB (rule : RewriteRuleId) (wit : RewriteWitness) :
    List OptBvExpr → List OptBvExpr → Bool
  | [], [] => false
  | x1 :: r1, x2 :: r2 =>
    (checkBvRewriteB rule wit x1 x2 && r1 == r2) ||
    (x1 == x2 && checkBvListRewriteB rule wit r1 r2)
  | _, _ => false


/-- Check whether two lists of affine step pairs `(a, b)` differ in exactly one expression
satisfying `checkBvRewriteB`. -/
def checkBvPairListRewriteB (rule : RewriteRuleId) (wit : RewriteWitness) :
    List (OptBvExpr × OptBvExpr) → List (OptBvExpr × OptBvExpr) → Bool
  | [], [] => false
  | (a1, b1) :: r1, (a2, b2) :: r2 =>
    (((checkBvRewriteB rule wit a1 a2 && b1 == b2) ||
      (a1 == a2 && checkBvRewriteB rule wit b1 b2)) && r1 == r2) ||
    (a1 == a2 && b1 == b2 && checkBvPairListRewriteB rule wit r1 r2)
  | _, _ => false


/-- Must-disjointness check between two memory addresses:
different buffer slots never alias; same buffer with distinct constant offsets never alias;
a dynamic index in the same buffer conservatively may alias any offset in that buffer. -/
def addrDisjointB (a1 a2 : AddrExpr) : Bool :=
  match a1, a2 with
  | .base b1 o1, .base b2 o2 => b1 != b2 || o1 != o2
  | .base b1 _, .dynamic b2 _ => b1 != b2
  | .dynamic b1 _, .base b2 _ => b1 != b2
  | .dynamic b1 _, .dynamic b2 _ => b1 != b2


/-- True when `ptr` depends on register `regName` (only possible for `.dynamic _ idxVar`). -/
def addrUsesRegB (ptr : AddrExpr) (regName : String) : Bool :=
  match ptr with
  | .base _ _ => false
  | .dynamic _ idxVar => idxVar == regName


mutual
/-- Conservative interference predicate for dead-store elimination: returns `true` if `s` may
read `ptr`, alias-store to `ptr`, execute a threadgroup barrier, or overwrite `ptr`'s dynamic
index register. -/
def stmtInterferesWithAddrB (ptr : AddrExpr) : OptStmt → Bool
  | .nop => false
  | .bvAssign dst _ _ => addrUsesRegB ptr dst
  | .fpAssign _ _ => false
  | .store p _ => !addrDisjointB ptr p
  | .load dst p => !addrDisjointB ptr p || addrUsesRegB ptr dst
  | .reduceAssign dst _ _ _ _ => addrUsesRegB ptr dst
  | .barrierRegion _ _ _ => true
  | .affineLoop dst _ _ _ => addrUsesRegB ptr dst
  | .block ss => stmtListInterferesWithAddrB ptr ss

def stmtListInterferesWithAddrB (ptr : AddrExpr) : List OptStmt → Bool
  | [] => false
  | s :: ss => stmtInterferesWithAddrB ptr s || stmtListInterferesWithAddrB ptr ss
end


/-- True when `ss` begins with zero or more statements that do not interfere with `ptr`,
followed by an overwriting store to the exact same `ptr`. -/
def hasOverwritingStoreB (ptr : AddrExpr) : List OptStmt → Bool
  | [] => false
  | s :: ss =>
    match s with
    | .store ptr2 _ =>
      if ptr == ptr2 then true
      else !stmtInterferesWithAddrB ptr s && hasOverwritingStoreB ptr ss
    | _ =>
      !stmtInterferesWithAddrB ptr s && hasOverwritingStoreB ptr ss


/-- Check whether `dstStmts` is obtained from `srcStmts` by dropping a single dead store
`store ptr v1` whose value is overwritten before any intervening read, barrier, aliasing store,
or address-register mutation. -/
def checkDeadStoreListB : List OptStmt → List OptStmt → Bool
  | [], _ => false
  | s :: ss, ds =>
    (match s with
     | .store ptr _ => ss == ds && hasOverwritingStoreB ptr ss
     | _ => false) ||
    (match ds with
     | d :: ds' => s == d && checkDeadStoreListB ss ds'
     | [] => false)


/-- Check a bitvector optimization rule applied inside a statement's BV expression(s). -/
def checkStmtBvRootB (rule : RewriteRuleId) (wit : RewriteWitness) (src dst : OptStmt) : Bool :=
  match src, dst with
  | .bvAssign d1 w1 e1, .bvAssign d2 w2 e2 =>
    d1 == d2 && w1 == w2 && checkBvRewriteB rule wit e1 e2
  | .store p1 e1, .store p2 e2 =>
    p1 == p2 && checkBvRewriteB rule wit e1 e2
  | .reduceAssign d1 op1 i1 xs1 m1, .reduceAssign d2 op2 i2 xs2 m2 =>
    d1 == d2 && op1 == op2 && m1 == m2 &&
    ((checkBvRewriteB rule wit i1 i2 && xs1 == xs2) ||
     (i1 == i2 && checkBvListRewriteB rule wit xs1 xs2))
  | .affineLoop d1 i1 st1 k1, .affineLoop d2 i2 st2 k2 =>
    d1 == d2 && k1 == k2 &&
    ((checkBvRewriteB rule wit i1 i2 && st1 == st2) ||
     (i1 == i2 && checkBvPairListRewriteB rule wit st1 st2))
  | _, _ => false


/-- Check a single root-level statement rewrite rule. -/
def checkStmtRewriteRootB (bounds : FpVarBounds) (rule : RewriteRuleId)
    (wit : RewriteWitness) (src dst : OptStmt) : Bool :=
  match rule with
  | .mulPow2ToShl | .udivPow2ToLshr | .uremPow2ToAnd | .fastDivmod32 =>
    checkStmtBvRootB rule wit src dst
  | .fmaContraction =>
    match wit, src, dst with
    | .fmaEps eps, .fpAssign d1 e1, .fpAssign d2 e2 =>
      d1 == d2 && checkFmaContractionExprB bounds eps e1 e2
    | _, _, _ => false
  | .treeReductionReassoc =>
    match wit, src, dst with
    | .none, .reduceAssign d1 .bvAdd i1 xs1 _, .reduceAssign d2 .bvAdd i2 xs2 _ =>
      d1 == d2 && i1 == i2 && xs1 == xs2
    | _, _, _ => false
  | .redundantBarrierElim =>
    match wit, src, dst with
    | .none, .barrierRegion e1 true e2, .barrierRegion e1' false e2' =>
      decide (e1 = e1') && decide (e2 = e2') && barrierRedundantB e1 e2
    | _, _, _ => false
  | .deadStoreElim =>
    match wit, src, dst with
    | .none, .block ss1, .block ss2 =>
      checkDeadStoreListB ss1 ss2
    | _, _, _ => false
  | .loopUnrollK =>
    match wit, src, dst with
    | .unrollFactor k, .affineLoop d1 i1 st1 k1, .affineLoop d2 i2 st2 k2 =>
      d1 == d2 && i1 == i2 && st1 == st2 && k == k2 && decide (1 ≤ k1) && decide (1 ≤ k2)
    | _, _, _ => false


mutual
/-- Check a statement rewrite at the root OR congruently inside a `.block`. -/
def checkStmtRewriteB (bounds : FpVarBounds) (rule : RewriteRuleId)
    (wit : RewriteWitness) (src dst : OptStmt) : Bool :=
  checkStmtRewriteRootB bounds rule wit src dst ||
  match src, dst with
  | .block ss1, .block ss2 => checkBlockCongruenceB bounds rule wit ss1 ss2
  | _, _ => false

/-- Check that two statement lists differ in exactly one position satisfying `checkStmtRewriteB`. -/
def checkBlockCongruenceB (bounds : FpVarBounds) (rule : RewriteRuleId)
    (wit : RewriteWitness) : List OptStmt → List OptStmt → Bool
  | [], [] => false
  | s1 :: r1, s2 :: r2 =>
    (checkStmtRewriteB bounds rule wit s1 s2 && r1 == r2) ||
    (s1 == s2 && checkBlockCongruenceB bounds rule wit r1 r2)
  | _, _ => false
end


/-- Pure-Lean decidable checker for a single `RewriteStep`. -/
def checkRewriteStepB (bounds : FpVarBounds) (step : RewriteStep) : Bool :=
  checkStmtRewriteB bounds step.rule step.witness step.src step.dst


/-- Explicit per-step dyadic error bound (`eps` for `fmaContraction`, `0` for all exact rules). -/
def stepErrorBound (step : RewriteStep) : Dy :=
  match step.rule, step.witness with
  | .fmaContraction, .fmaEps eps => eps
  | _, _ => Dy.zero


/-- Accumulated dyadic error bound over all steps in a `RewriteCert`. -/
def totalErrorBound (cert : RewriteCert) : Dy :=
  cert.steps.foldl (fun acc s => acc.add (stepErrorBound s)) Dy.zero


/-- Check a chained sequence of rewrite steps starting at `cur` and ending at `target`. -/
def checkStepChainB (bounds : FpVarBounds) : OptStmt → List RewriteStep → OptStmt → Bool
  | cur, [], target => cur == target
  | cur, step :: rest, target =>
    cur == step.src && checkRewriteStepB bounds step && checkStepChainB bounds step.dst rest target


/-- Pure-Lean decidable verifier for a complete multi-step `RewriteCert`. -/
def checkRewriteCertB (cert : RewriteCert) : Bool :=
  checkStepChainB cert.fpBounds cert.src cert.steps cert.dst


private def fkindToJson : FKind → Json
  | .half => Json.str "half"
  | .bfloat => Json.str "bfloat"
  | .float => Json.str "float"
  | .double => Json.str "double"


private def fkindOfJson? (j : Json) : Except String FKind := do
  match ← j.getStr? with
  | "half" => pure .half
  | "bfloat" => pure .bfloat
  | "float" => pure .float
  | "double" => pure .double
  | s => throw s!"unknown FKind: {s}"


private def dyToJson (d : Dy) : Json :=
  Json.mkObj [("m", Json.num d.m), ("e", Json.num d.e)]


private def dyOfJson? (j : Json) : Except String Dy := do
  let m ← (← j.getObjVal? "m").getInt?
  let e ← (← j.getObjVal? "e").getInt?
  pure ⟨m, e⟩


/-- Serialize a `RewriteRuleId` to JSON. -/
def RewriteRuleId.toJson : RewriteRuleId → Json
  | .mulPow2ToShl => Json.str "mulPow2ToShl"
  | .udivPow2ToLshr => Json.str "udivPow2ToLshr"
  | .uremPow2ToAnd => Json.str "uremPow2ToAnd"
  | .fastDivmod32 => Json.str "fastDivmod32"
  | .fmaContraction => Json.str "fmaContraction"
  | .treeReductionReassoc => Json.str "treeReductionReassoc"
  | .redundantBarrierElim => Json.str "redundantBarrierElim"
  | .deadStoreElim => Json.str "deadStoreElim"
  | .loopUnrollK => Json.str "loopUnrollK"


/-- Parse a `RewriteRuleId` from JSON. -/
def RewriteRuleId.ofJson? (j : Json) : Except String RewriteRuleId := do
  match ← j.getStr? with
  | "mulPow2ToShl" => pure .mulPow2ToShl
  | "udivPow2ToLshr" => pure .udivPow2ToLshr
  | "uremPow2ToAnd" => pure .uremPow2ToAnd
  | "fastDivmod32" => pure .fastDivmod32
  | "fmaContraction" => pure .fmaContraction
  | "treeReductionReassoc" => pure .treeReductionReassoc
  | "redundantBarrierElim" => pure .redundantBarrierElim
  | "deadStoreElim" => pure .deadStoreElim
  | "loopUnrollK" => pure .loopUnrollK
  | s => throw s!"unknown RewriteRuleId: {s}"


/-- Serialize a `RewriteWitness` to JSON. -/
def RewriteWitness.toJson : RewriteWitness → Json
  | .none => Json.mkObj [("kind", Json.str "none")]
  | .shiftPow2 k => Json.mkObj [("kind", Json.str "shiftPow2"), ("k", Json.num k)]
  | .fastDiv32 d m s =>
    Json.mkObj [("kind", Json.str "fastDiv32"), ("d", Json.num d), ("m", Json.num m), ("s", Json.num s)]
  | .fmaEps eps => Json.mkObj [("kind", Json.str "fmaEps"), ("eps", dyToJson eps)]
  | .unrollFactor k => Json.mkObj [("kind", Json.str "unrollFactor"), ("k", Json.num k)]


/-- Parse a `RewriteWitness` from JSON. -/
def RewriteWitness.ofJson? (j : Json) : Except String RewriteWitness := do
  match ← (← j.getObjVal? "kind").getStr? with
  | "none" => pure .none
  | "shiftPow2" => pure (.shiftPow2 (← (← j.getObjVal? "k").getNat?))
  | "fastDiv32" =>
    let d ← (← j.getObjVal? "d").getNat?
    let m ← (← j.getObjVal? "m").getNat?
    let s ← (← j.getObjVal? "s").getNat?
    pure (.fastDiv32 d m s)
  | "fmaEps" => pure (.fmaEps (← dyOfJson? (← j.getObjVal? "eps")))
  | "unrollFactor" => pure (.unrollFactor (← (← j.getObjVal? "k").getNat?))
  | s => throw s!"unknown RewriteWitness kind: {s}"


/-- Serialize an `OptBvExpr` to JSON. -/
def OptBvExpr.toJson : OptBvExpr → Json
  | .var name w => Json.mkObj [("op", Json.str "var"), ("name", Json.str name), ("w", Json.num w)]
  | .const w v => Json.mkObj [("op", Json.str "const"), ("w", Json.num w), ("val", Json.num v)]
  | .add w a b => Json.mkObj [("op", Json.str "add"), ("w", Json.num w), ("a", a.toJson), ("b", b.toJson)]
  | .sub w a b => Json.mkObj [("op", Json.str "sub"), ("w", Json.num w), ("a", a.toJson), ("b", b.toJson)]
  | .mul w a b => Json.mkObj [("op", Json.str "mul"), ("w", Json.num w), ("a", a.toJson), ("b", b.toJson)]
  | .udiv w a b => Json.mkObj [("op", Json.str "udiv"), ("w", Json.num w), ("a", a.toJson), ("b", b.toJson)]
  | .urem w a b => Json.mkObj [("op", Json.str "urem"), ("w", Json.num w), ("a", a.toJson), ("b", b.toJson)]
  | .shl w a k => Json.mkObj [("op", Json.str "shl"), ("w", Json.num w), ("a", a.toJson), ("shift", Json.num k)]
  | .lshr w a k => Json.mkObj [("op", Json.str "lshr"), ("w", Json.num w), ("a", a.toJson), ("shift", Json.num k)]
  | .band w a b => Json.mkObj [("op", Json.str "band"), ("w", Json.num w), ("a", a.toJson), ("b", b.toJson)]
  | .zext sw dw a => Json.mkObj [("op", Json.str "zext"), ("srcW", Json.num sw), ("dstW", Json.num dw), ("a", a.toJson)]
  | .trunc sw dw a => Json.mkObj [("op", Json.str "trunc"), ("srcW", Json.num sw), ("dstW", Json.num dw), ("a", a.toJson)]


private def optBvExprOfJsonFuel : Nat → Json → Except String OptBvExpr
  | 0, _ => throw "OptBvExpr JSON nesting depth exceeded"
  | fuel + 1, j => do
    match ← (← j.getObjVal? "op").getStr? with
    | "var" => pure (.var (← (← j.getObjVal? "name").getStr?) (← (← j.getObjVal? "w").getNat?))
    | "const" => pure (.const (← (← j.getObjVal? "w").getNat?) (← (← j.getObjVal? "val").getNat?))
    | "add" => pure (.add (← (← j.getObjVal? "w").getNat?) (← optBvExprOfJsonFuel fuel (← j.getObjVal? "a")) (← optBvExprOfJsonFuel fuel (← j.getObjVal? "b")))
    | "sub" => pure (.sub (← (← j.getObjVal? "w").getNat?) (← optBvExprOfJsonFuel fuel (← j.getObjVal? "a")) (← optBvExprOfJsonFuel fuel (← j.getObjVal? "b")))
    | "mul" => pure (.mul (← (← j.getObjVal? "w").getNat?) (← optBvExprOfJsonFuel fuel (← j.getObjVal? "a")) (← optBvExprOfJsonFuel fuel (← j.getObjVal? "b")))
    | "udiv" => pure (.udiv (← (← j.getObjVal? "w").getNat?) (← optBvExprOfJsonFuel fuel (← j.getObjVal? "a")) (← optBvExprOfJsonFuel fuel (← j.getObjVal? "b")))
    | "urem" => pure (.urem (← (← j.getObjVal? "w").getNat?) (← optBvExprOfJsonFuel fuel (← j.getObjVal? "a")) (← optBvExprOfJsonFuel fuel (← j.getObjVal? "b")))
    | "shl" => pure (.shl (← (← j.getObjVal? "w").getNat?) (← optBvExprOfJsonFuel fuel (← j.getObjVal? "a")) (← (← j.getObjVal? "shift").getNat?))
    | "lshr" => pure (.lshr (← (← j.getObjVal? "w").getNat?) (← optBvExprOfJsonFuel fuel (← j.getObjVal? "a")) (← (← j.getObjVal? "shift").getNat?))
    | "band" => pure (.band (← (← j.getObjVal? "w").getNat?) (← optBvExprOfJsonFuel fuel (← j.getObjVal? "a")) (← optBvExprOfJsonFuel fuel (← j.getObjVal? "b")))
    | "zext" => pure (.zext (← (← j.getObjVal? "srcW").getNat?) (← (← j.getObjVal? "dstW").getNat?) (← optBvExprOfJsonFuel fuel (← j.getObjVal? "a")))
    | "trunc" => pure (.trunc (← (← j.getObjVal? "srcW").getNat?) (← (← j.getObjVal? "dstW").getNat?) (← optBvExprOfJsonFuel fuel (← j.getObjVal? "a")))
    | s => throw s!"unknown OptBvExpr op: {s}"


/-- Parse an `OptBvExpr` from JSON. -/
def OptBvExpr.ofJson? (j : Json) : Except String OptBvExpr :=
  optBvExprOfJsonFuel 256 j


/-- Serialize an `OptFpExpr` to JSON. -/
def OptFpExpr.toJson : OptFpExpr → Json
  | .fvar name => Json.mkObj [("op", Json.str "fvar"), ("name", Json.str name)]
  | .fconst val => Json.mkObj [("op", Json.str "fconst"), ("val", dyToJson val)]
  | .fadd fk ftz a b =>
    Json.mkObj [("op", Json.str "fadd"), ("fk", fkindToJson fk), ("ftz", Json.bool ftz),
      ("a", a.toJson), ("b", b.toJson)]
  | .fmul fk ftz a b =>
    Json.mkObj [("op", Json.str "fmul"), ("fk", fkindToJson fk), ("ftz", Json.bool ftz),
      ("a", a.toJson), ("b", b.toJson)]
  | .ffma fk ftz a b c =>
    Json.mkObj [("op", Json.str "ffma"), ("fk", fkindToJson fk), ("ftz", Json.bool ftz),
      ("a", a.toJson), ("b", b.toJson), ("c", c.toJson)]


private def optFpExprOfJsonFuel : Nat → Json → Except String OptFpExpr
  | 0, _ => throw "OptFpExpr JSON nesting depth exceeded"
  | fuel + 1, j => do
    match ← (← j.getObjVal? "op").getStr? with
    | "fvar" => pure (.fvar (← (← j.getObjVal? "name").getStr?))
    | "fconst" => pure (.fconst (← dyOfJson? (← j.getObjVal? "val")))
    | "fadd" =>
      pure (.fadd (← fkindOfJson? (← j.getObjVal? "fk")) (← (← j.getObjVal? "ftz").getBool?)
        (← optFpExprOfJsonFuel fuel (← j.getObjVal? "a"))
        (← optFpExprOfJsonFuel fuel (← j.getObjVal? "b")))
    | "fmul" =>
      pure (.fmul (← fkindOfJson? (← j.getObjVal? "fk")) (← (← j.getObjVal? "ftz").getBool?)
        (← optFpExprOfJsonFuel fuel (← j.getObjVal? "a"))
        (← optFpExprOfJsonFuel fuel (← j.getObjVal? "b")))
    | "ffma" =>
      pure (.ffma (← fkindOfJson? (← j.getObjVal? "fk")) (← (← j.getObjVal? "ftz").getBool?)
        (← optFpExprOfJsonFuel fuel (← j.getObjVal? "a"))
        (← optFpExprOfJsonFuel fuel (← j.getObjVal? "b"))
        (← optFpExprOfJsonFuel fuel (← j.getObjVal? "c")))
    | s => throw s!"unknown OptFpExpr op: {s}"


/-- Parse an `OptFpExpr` from JSON. -/
def OptFpExpr.ofJson? (j : Json) : Except String OptFpExpr :=
  optFpExprOfJsonFuel 256 j


private def reduceOpToJson : ReduceOp → Json
  | .bvAdd => Json.str "bvAdd"
  | .bvSub => Json.str "bvSub"


private def reduceOpOfJson? (j : Json) : Except String ReduceOp := do
  match ← j.getStr? with
  | "bvAdd" => pure .bvAdd
  | "bvSub" => pure .bvSub
  | s => throw s!"unknown ReduceOp: {s}"


private def reduceModeToJson : ReduceMode → Json
  | .seq => Json.str "seq"
  | .tree => Json.str "tree"
  | .simdShuffle => Json.str "simdShuffle"


private def reduceModeOfJson? (j : Json) : Except String ReduceMode := do
  match ← j.getStr? with
  | "seq" => pure .seq
  | "tree" => pure .tree
  | "simdShuffle" => pure .simdShuffle
  | s => throw s!"unknown ReduceMode: {s}"


private def addrExprToJson : AddrExpr → Json
  | .base buf off => Json.mkObj [("kind", Json.str "base"), ("buf", Json.num buf), ("offset", Json.num off)]
  | .dynamic buf idx => Json.mkObj [("kind", Json.str "dynamic"), ("buf", Json.num buf), ("idxVar", Json.str idx)]


private def addrExprOfJson? (j : Json) : Except String AddrExpr := do
  match ← (← j.getObjVal? "kind").getStr? with
  | "base" => pure (.base (← (← j.getObjVal? "buf").getNat?) (← (← j.getObjVal? "offset").getNat?))
  | "dynamic" => pure (.dynamic (← (← j.getObjVal? "buf").getNat?) (← (← j.getObjVal? "idxVar").getStr?))
  | s => throw s!"unknown AddrExpr kind: {s}"


private def locToJson (l : Loc) : Json :=
  Json.mkObj [("space", Json.num l.space), ("alloc", Json.num l.alloc), ("off", Json.num l.off)]


private def locOfJson? (j : Json) : Except String Loc := do
  pure { space := ← (← j.getObjVal? "space").getNat?
         alloc := ← (← j.getObjVal? "alloc").getNat?
         off := ← (← j.getObjVal? "off").getNat? }


private def pairNatToJson (p : Nat × Nat) : Json :=
  Json.arr #[Json.num p.1, Json.num p.2]


private def pairNatOfJson? (j : Json) : Except String (Nat × Nat) := do
  let arr ← j.getArr?
  if h : arr.size = 2 then
    pure (← arr[0].getNat?, ← arr[1].getNat?)
  else
    throw "expected 2-element array for (space, alloc)"


private def threadFpToJson (fp : ThreadFp) : Json :=
  Json.mkObj
    [ ("reads", Json.arr (fp.reads.map locToJson).toArray)
    , ("writes", Json.arr (fp.writes.map locToJson).toArray)
    , ("regions", Json.arr (fp.regions.map pairNatToJson).toArray)
    , ("writeRegions", Json.arr (fp.writeRegions.map pairNatToJson).toArray) ]


private def threadFpOfJson? (j : Json) : Except String ThreadFp := do
  let rs ← (← (← j.getObjVal? "reads").getArr?).toList.mapM locOfJson?
  let ws ← (← (← j.getObjVal? "writes").getArr?).toList.mapM locOfJson?
  let regs ← (← (← j.getObjVal? "regions").getArr?).toList.mapM pairNatOfJson?
  let wregs ← (← (← j.getObjVal? "writeRegions").getArr?).toList.mapM pairNatOfJson?
  pure { reads := rs, writes := ws, regions := regs, writeRegions := wregs }


private def intervalFpToJson (e : IntervalFp) : Json :=
  Json.arr (e.map threadFpToJson)


private def intervalFpOfJson? (j : Json) : Except String IntervalFp := do
  let arr ← j.getArr?
  let xs ← arr.toList.mapM threadFpOfJson?
  pure xs.toArray


mutual
/-- Serialize an `OptStmt` to JSON. -/
def OptStmt.toJson : OptStmt → Json
  | .nop => Json.mkObj [("op", Json.str "nop")]
  | .bvAssign dst w expr =>
    Json.mkObj [("op", Json.str "bvAssign"), ("dst", Json.str dst), ("w", Json.num w), ("expr", expr.toJson)]
  | .fpAssign dst expr =>
    Json.mkObj [("op", Json.str "fpAssign"), ("dst", Json.str dst), ("expr", expr.toJson)]
  | .store ptr val =>
    Json.mkObj [("op", Json.str "store"), ("ptr", addrExprToJson ptr), ("val", val.toJson)]
  | .load dst ptr =>
    Json.mkObj [("op", Json.str "load"), ("dst", Json.str dst), ("ptr", addrExprToJson ptr)]
  | .reduceAssign dst op init elems mode =>
    Json.mkObj
      [ ("op", Json.str "reduceAssign")
      , ("dst", Json.str dst)
      , ("reduceOp", reduceOpToJson op)
      , ("init", init.toJson)
      , ("elems", Json.arr (elems.map OptBvExpr.toJson).toArray)
      , ("mode", reduceModeToJson mode) ]
  | .barrierRegion e1 hasBarrier e2 =>
    Json.mkObj
      [ ("op", Json.str "barrierRegion")
      , ("e1", intervalFpToJson e1)
      , ("hasBarrier", Json.bool hasBarrier)
      , ("e2", intervalFpToJson e2) ]
  | .affineLoop dst init steps unrollK =>
    Json.mkObj
      [ ("op", Json.str "affineLoop")
      , ("dst", Json.str dst)
      , ("init", init.toJson)
      , ("steps", Json.arr (steps.map fun (a, b) => Json.arr #[a.toJson, b.toJson]).toArray)
      , ("unrollK", Json.num unrollK) ]
  | .block stmts =>
    Json.mkObj [("op", Json.str "block"), ("stmts", Json.arr (optStmtListToJson stmts).toArray)]

private def optStmtListToJson : List OptStmt → List Json
  | [] => []
  | s :: ss => s.toJson :: optStmtListToJson ss
end


private def optStmtOfJsonFuel : Nat → Json → Except String OptStmt
  | 0, _ => throw "OptStmt JSON nesting depth exceeded"
  | fuel + 1, j => do
    match ← (← j.getObjVal? "op").getStr? with
    | "nop" => pure .nop
    | "bvAssign" =>
      pure (.bvAssign (← (← j.getObjVal? "dst").getStr?) (← (← j.getObjVal? "w").getNat?)
        (← OptBvExpr.ofJson? (← j.getObjVal? "expr")))
    | "fpAssign" =>
      pure (.fpAssign (← (← j.getObjVal? "dst").getStr?)
        (← OptFpExpr.ofJson? (← j.getObjVal? "expr")))
    | "store" =>
      pure (.store (← addrExprOfJson? (← j.getObjVal? "ptr"))
        (← OptBvExpr.ofJson? (← j.getObjVal? "val")))
    | "load" =>
      pure (.load (← (← j.getObjVal? "dst").getStr?)
        (← addrExprOfJson? (← j.getObjVal? "ptr")))
    | "reduceAssign" =>
      let dst ← (← j.getObjVal? "dst").getStr?
      let op ← reduceOpOfJson? (← j.getObjVal? "reduceOp")
      let init ← OptBvExpr.ofJson? (← j.getObjVal? "init")
      let elems ← (← (← j.getObjVal? "elems").getArr?).toList.mapM OptBvExpr.ofJson?
      let mode ← reduceModeOfJson? (← j.getObjVal? "mode")
      pure (.reduceAssign dst op init elems mode)
    | "barrierRegion" =>
      let e1 ← intervalFpOfJson? (← j.getObjVal? "e1")
      let hasBarrier ← (← j.getObjVal? "hasBarrier").getBool?
      let e2 ← intervalFpOfJson? (← j.getObjVal? "e2")
      pure (.barrierRegion e1 hasBarrier e2)
    | "affineLoop" =>
      let dst ← (← j.getObjVal? "dst").getStr?
      let init ← OptBvExpr.ofJson? (← j.getObjVal? "init")
      let rawSteps ← (← j.getObjVal? "steps").getArr?
      let steps ← rawSteps.toList.mapM fun item => do
        let arr ← item.getArr?
        if h : arr.size = 2 then
          pure (← OptBvExpr.ofJson? arr[0], ← OptBvExpr.ofJson? arr[1])
        else
          throw "expected 2-element [a, b] array in affineLoop steps"
      let unrollK ← (← j.getObjVal? "unrollK").getNat?
      pure (.affineLoop dst init steps unrollK)
    | "block" =>
      let arr ← (← j.getObjVal? "stmts").getArr?
      let ss ← arr.toList.mapM (optStmtOfJsonFuel fuel)
      pure (.block ss)
    | s => throw s!"unknown OptStmt op: {s}"


/-- Parse an `OptStmt` from JSON. -/
def OptStmt.ofJson? (j : Json) : Except String OptStmt :=
  optStmtOfJsonFuel 256 j


/-- Serialize a `RewriteStep` to JSON. -/
def RewriteStep.toJson (s : RewriteStep) : Json :=
  Json.mkObj
    [ ("rule", s.rule.toJson)
    , ("witness", s.witness.toJson)
    , ("src", s.src.toJson)
    , ("dst", s.dst.toJson) ]


/-- Parse a `RewriteStep` from JSON. -/
def RewriteStep.ofJson? (j : Json) : Except String RewriteStep := do
  pure
    { rule := ← RewriteRuleId.ofJson? (← j.getObjVal? "rule")
      witness := ← RewriteWitness.ofJson? (← j.getObjVal? "witness")
      src := ← OptStmt.ofJson? (← j.getObjVal? "src")
      dst := ← OptStmt.ofJson? (← j.getObjVal? "dst") }


private def fpBoundToJson (b : String × Dy × Dy) : Json :=
  Json.mkObj [("name", Json.str b.1), ("lo", dyToJson b.2.1), ("hi", dyToJson b.2.2)]


private def fpBoundOfJson? (j : Json) : Except String (String × Dy × Dy) := do
  let name ← (← j.getObjVal? "name").getStr?
  let lo ← dyOfJson? (← j.getObjVal? "lo")
  let hi ← dyOfJson? (← j.getObjVal? "hi")
  pure (name, lo, hi)


/-- Serialize a `RewriteCert` to JSON. -/
def RewriteCert.toJson (c : RewriteCert) : Json :=
  Json.mkObj
    [ ("fpBounds", Json.arr (c.fpBounds.map fpBoundToJson).toArray)
    , ("src", c.src.toJson)
    , ("dst", c.dst.toJson)
    , ("steps", Json.arr (c.steps.map RewriteStep.toJson).toArray) ]


/-- Parse a `RewriteCert` from JSON. -/
def RewriteCert.ofJson? (j : Json) : Except String RewriteCert := do
  let fpBounds ← (← (← j.getObjVal? "fpBounds").getArr?).toList.mapM fpBoundOfJson?
  let src ← OptStmt.ofJson? (← j.getObjVal? "src")
  let dst ← OptStmt.ofJson? (← j.getObjVal? "dst")
  let steps ← (← (← j.getObjVal? "steps").getArr?).toList.mapM RewriteStep.ofJson?
  pure { fpBounds, src, dst, steps }

end AIRLean.Prove.VerifiedRewrites
