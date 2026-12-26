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
private def OptStmt.beq : OptStmt → OptStmt → Bool
  | .nop, .nop => true
  | .bvAssign d1 w1 e1, .bvAssign d2 w2 e2 => d1 == d2 && w1 == w2 && e1 == e2
  | .fpAssign d1 e1, .fpAssign d2 e2 => d1 == d2 && e1 == e2
  | .store p1 v1, .store p2 v2 => p1 == p2 && v1 == v2
  | .load d1 p1, .load d2 p2 => d1 == d2 && p1 == p2
  | .reduceAssign d1 o1 i1 xs1 m1, .reduceAssign d2 o2 i2 xs2 m2 =>
    d1 == d2 && o1 == o2 && i1 == i2 && xs1 == xs2 && m1 == m2
  | .barrierRegion e1 b1 f1, .barrierRegion e2 b2 f2 =>
    decide (e1 = e2) && b1 == b2 && decide (f1 = f2)
  | .affineLoop d1 i1 s1 k1, .affineLoop d2 i2 s2 k2 => d1 == d2 && i1 == i2 && s1 == s2 && k1 == k2
  | .block ss1, .block ss2 => optStmtListBeq ss1 ss2
  | _, _ => false

private def optStmtListBeq : List OptStmt → List OptStmt → Bool
  | [], [] => true
  | s1 :: r1, s2 :: r2 => s1.beq s2 && optStmtListBeq r1 r2
  | _, _ => false
end

mutual
private theorem OptStmt.beq_iff : ∀ a b : OptStmt, a.beq b = true ↔ a = b
  | .block ss1, .block ss2 => by
    simp only [OptStmt.beq, optStmtListBeq_iff, OptStmt.block.injEq]
  | a, b => by
    cases a <;> cases b <;> simp [OptStmt.beq, optStmtListBeq_iff, and_assoc]

private theorem optStmtListBeq_iff : ∀ a b : List OptStmt, optStmtListBeq a b = true ↔ a = b
  | [], [] => by simp [optStmtListBeq]
  | s1 :: r1, s2 :: r2 => by
    simp only [optStmtListBeq, Bool.and_eq_true, OptStmt.beq_iff, optStmtListBeq_iff, List.cons.injEq]
  | [], _ :: _ | _ :: _, [] => by simp [optStmtListBeq]
end

instance : DecidableEq OptStmt := fun a b => decidable_of_iff (a.beq b = true) (OptStmt.beq_iff a b)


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


/-- Symmetric boolean relation combinator: `p x y || p y x`. -/
def checkSymB {α : Type} (p : α → α → Bool) (x y : α) : Bool := p x y || p y x

/-- Rewrite-one-of-two combinator: `(p a1 a2 && b1 == b2) || (a1 == a2 && p b1 b2)`. -/
abbrev checkPairB {α : Type} [BEq α] (p : α → α → Bool) (a1 b1 a2 b2 : α) : Bool :=
  (p a1 a2 && b1 == b2) || (a1 == a2 && p b1 b2)

/-- Check whether two lists differ in exactly one element satisfying `p`. -/
def checkOneListB {α : Type} [BEq α] (p : α → α → Bool) : List α → List α → Bool
  | [], [] => false
  | x1 :: r1, x2 :: r2 => (p x1 x2 && r1 == r2) || (x1 == x2 && checkOneListB p r1 r2)
  | _, _ => false

/-- Forward-direction check for a root-level bitvector optimization rule. -/
def checkBvRewriteRootFwdB (rule : RewriteRuleId) (wit : RewriteWitness)
    (src dst : OptBvExpr) : Bool :=
  match rule, wit, src, dst with
  | .mulPow2ToShl, .shiftPow2 k, .mul w1 x (.const w2 c), .shl w3 x' k' =>
    w1 == w2 && w1 == w3 && x == x' && k == k' && decide (k < w1) && c == 2 ^ k
  | .udivPow2ToLshr, .shiftPow2 k, .udiv w1 x (.const w2 c), .lshr w3 x' k' =>
    w1 == w2 && w1 == w3 && x == x' && k == k' && decide (k < w1) && c == 2 ^ k
  | .uremPow2ToAnd, .shiftPow2 k, .urem w1 x (.const w2 c), .band w3 x' (.const w4 mask) =>
    w1 == w2 && w1 == w3 && w1 == w4 && x == x' &&
    decide (k < w1) && c == 2 ^ k && mask == 2 ^ k - 1
  | .fastDivmod32, .fastDiv32 d m s, .udiv w1 x (.const w2 d'),
    .trunc sw dw (.lshr lw (.mul mw (.zext zsw zdw x') (.const mcw m')) sh) =>
    w1 == 32 && w2 == 32 && sw == 64 && dw == 32 && lw == 64 && mw == 64 &&
    zsw == 32 && zdw == 64 && mcw == 64 &&
    x == x' && d == d' && m == m' && sh == 32 + s && fastDivBV32CheckB d m s
  | _, _, _, _ => false

/-- Decidable check for a root-level bitvector optimization rule (bidirectional `↔` for exact
BV strength reductions). -/
def checkBvRewriteRootB (rule : RewriteRuleId) (wit : RewriteWitness)
    (src dst : OptBvExpr) : Bool :=
  checkSymB (checkBvRewriteRootFwdB rule wit) src dst

/-- Check a bitvector rewrite at the root OR congruently inside a single subexpression. -/
def checkBvRewriteB (rule : RewriteRuleId) (wit : RewriteWitness)
    (src dst : OptBvExpr) : Bool :=
  checkBvRewriteRootB rule wit src dst ||
  match src, dst with
  | .add w1 a1 b1, .add w2 a2 b2 | .sub w1 a1 b1, .sub w2 a2 b2
  | .mul w1 a1 b1, .mul w2 a2 b2 | .udiv w1 a1 b1, .udiv w2 a2 b2
  | .urem w1 a1 b1, .urem w2 a2 b2 | .band w1 a1 b1, .band w2 a2 b2 =>
    w1 == w2 &&
    ((checkBvRewriteB rule wit a1 a2 && b1 == b2) || (a1 == a2 && checkBvRewriteB rule wit b1 b2))
  | .shl w1 a1 k1, .shl w2 a2 k2 | .lshr w1 a1 k1, .lshr w2 a2 k2 =>
    w1 == w2 && k1 == k2 && checkBvRewriteB rule wit a1 a2
  | .zext sw1 dw1 a1, .zext sw2 dw2 a2 | .trunc sw1 dw1 a1, .trunc sw2 dw2 a2 =>
    sw1 == sw2 && dw1 == dw2 && checkBvRewriteB rule wit a1 a2
  | _, _ => false

/-- Check whether two lists of `OptBvExpr` differ in exactly one element satisfying
`checkBvRewriteB`. -/
def checkBvListRewriteB (rule : RewriteRuleId) (wit : RewriteWitness) :
    List OptBvExpr → List OptBvExpr → Bool :=
  checkOneListB (checkBvRewriteB rule wit)

/-- Check whether two lists of affine step pairs `(a, b)` differ in exactly one expression
satisfying `checkBvRewriteB`. -/
def checkBvPairListRewriteB (rule : RewriteRuleId) (wit : RewriteWitness) :
    List (OptBvExpr × OptBvExpr) → List (OptBvExpr × OptBvExpr) → Bool :=
  checkOneListB fun (a1, b1) (a2, b2) => checkPairB (checkBvRewriteB rule wit) a1 b1 a2 b2

/-- Must-disjointness check between two memory addresses:
different buffer slots never alias; same buffer with distinct constant offsets never alias;
a dynamic index in the same buffer conservatively may alias any offset in that buffer. -/
def addrDisjointB : AddrExpr → AddrExpr → Bool
  | .base b1 o1, .base b2 o2 => b1 != b2 || o1 != o2
  | .base b1 _, .dynamic b2 _ | .dynamic b1 _, .base b2 _ | .dynamic b1 _, .dynamic b2 _ =>
    b1 != b2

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
  | .nop | .fpAssign _ _ => false
  | .bvAssign dst _ _ | .reduceAssign dst _ _ _ _ | .affineLoop dst _ _ _ => addrUsesRegB ptr dst
  | .store p _ => !addrDisjointB ptr p
  | .load dst p => !addrDisjointB ptr p || addrUsesRegB ptr dst
  | .barrierRegion _ _ _ => true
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
    (match s with | .store ptr2 _ => ptr == ptr2 | _ => false) ||
    (!stmtInterferesWithAddrB ptr s && hasOverwritingStoreB ptr ss)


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


private def jStr (j : Json) (k : String) : Except String String := j.getObjVal? k >>= Json.getStr?
private def jNat (j : Json) (k : String) : Except String Nat := j.getObjVal? k >>= Json.getNat?
private def jInt (j : Json) (k : String) : Except String Int := j.getObjVal? k >>= Json.getInt?
private def jBool (j : Json) (k : String) : Except String Bool := j.getObjVal? k >>= Json.getBool?
private def jListM {α : Type} (j : Json) (k : String) (f : Json → Except String α) : Except String (List α) := do
  (← (← j.getObjVal? k).getArr?).toList.mapM f
private def jPairM {α : Type} (j : Json) (f : Json → Except String α) (msg : String) : Except String (α × α) := do
  let arr ← j.getArr?
  if h : arr.size = 2 then pure (← f arr[0], ← f arr[1]) else throw msg
private def jEnumOf {α : Type} (tbl : List (String × α)) (ty : String) (j : Json) : Except String α := do
  let s ← j.getStr?
  match tbl.find? (·.1 == s) with
  | some (_, v) => pure v
  | none => throw s!"unknown {ty}: {s}"

private def fkindTbl : List (String × FKind) :=
  [("half", .half), ("bfloat", .bfloat), ("float", .float), ("double", .double)]
private def fkindToJson : FKind → Json
  | .half => .str "half" | .bfloat => .str "bfloat" | .float => .str "float" | .double => .str "double"
private def fkindOfJson? := jEnumOf fkindTbl "FKind"

private def dyToJson (d : Dy) : Json := Json.mkObj [("m", Json.num d.m), ("e", Json.num d.e)]
private def dyOfJson? (j : Json) : Except String Dy := do pure ⟨← jInt j "m", ← jInt j "e"⟩

private def ruleTbl : List (String × RewriteRuleId) :=
  [ ("mulPow2ToShl", .mulPow2ToShl), ("udivPow2ToLshr", .udivPow2ToLshr)
  , ("uremPow2ToAnd", .uremPow2ToAnd), ("fastDivmod32", .fastDivmod32)
  , ("fmaContraction", .fmaContraction), ("treeReductionReassoc", .treeReductionReassoc)
  , ("redundantBarrierElim", .redundantBarrierElim), ("deadStoreElim", .deadStoreElim)
  , ("loopUnrollK", .loopUnrollK) ]

/-- Serialize a `RewriteRuleId` to JSON. -/
def RewriteRuleId.toJson : RewriteRuleId → Json
  | .mulPow2ToShl => .str "mulPow2ToShl" | .udivPow2ToLshr => .str "udivPow2ToLshr"
  | .uremPow2ToAnd => .str "uremPow2ToAnd" | .fastDivmod32 => .str "fastDivmod32"
  | .fmaContraction => .str "fmaContraction" | .treeReductionReassoc => .str "treeReductionReassoc"
  | .redundantBarrierElim => .str "redundantBarrierElim" | .deadStoreElim => .str "deadStoreElim"
  | .loopUnrollK => .str "loopUnrollK"

/-- Parse a `RewriteRuleId` from JSON. -/
def RewriteRuleId.ofJson? (j : Json) : Except String RewriteRuleId :=
  jEnumOf ruleTbl "RewriteRuleId" j

/-- Serialize a `RewriteWitness` to JSON. -/
def RewriteWitness.toJson : RewriteWitness → Json
  | .none => Json.mkObj [("kind", .str "none")]
  | .shiftPow2 k => Json.mkObj [("kind", .str "shiftPow2"), ("k", .num k)]
  | .fastDiv32 d m s =>
    Json.mkObj [("kind", .str "fastDiv32"), ("d", .num d), ("m", .num m), ("s", .num s)]
  | .fmaEps eps => Json.mkObj [("kind", .str "fmaEps"), ("eps", dyToJson eps)]
  | .unrollFactor k => Json.mkObj [("kind", .str "unrollFactor"), ("k", .num k)]

/-- Parse a `RewriteWitness` from JSON. -/
def RewriteWitness.ofJson? (j : Json) : Except String RewriteWitness := do
  match ← jStr j "kind" with
  | "none" => pure .none
  | "shiftPow2" => pure (.shiftPow2 (← jNat j "k"))
  | "fastDiv32" => pure (.fastDiv32 (← jNat j "d") (← jNat j "m") (← jNat j "s"))
  | "fmaEps" => pure (.fmaEps (← dyOfJson? (← j.getObjVal? "eps")))
  | "unrollFactor" => pure (.unrollFactor (← jNat j "k"))
  | s => throw s!"unknown RewriteWitness kind: {s}"

private def jBvBin (op : String) (w : Nat) (a b : Json) : Json :=
  Json.mkObj [("op", .str op), ("w", .num w), ("a", a), ("b", b)]
private def jBvShift (op : String) (w k : Nat) (a : Json) : Json :=
  Json.mkObj [("op", .str op), ("w", .num w), ("a", a), ("shift", .num k)]
private def jBvCast (op : String) (sw dw : Nat) (a : Json) : Json :=
  Json.mkObj [("op", .str op), ("srcW", .num sw), ("dstW", .num dw), ("a", a)]

/-- Serialize an `OptBvExpr` to JSON. -/
def OptBvExpr.toJson : OptBvExpr → Json
  | .var name w => Json.mkObj [("op", .str "var"), ("name", .str name), ("w", .num w)]
  | .const w v => Json.mkObj [("op", .str "const"), ("w", .num w), ("val", .num v)]
  | .add w a b => jBvBin "add" w a.toJson b.toJson | .sub w a b => jBvBin "sub" w a.toJson b.toJson
  | .mul w a b => jBvBin "mul" w a.toJson b.toJson | .udiv w a b => jBvBin "udiv" w a.toJson b.toJson
  | .urem w a b => jBvBin "urem" w a.toJson b.toJson | .band w a b => jBvBin "band" w a.toJson b.toJson
  | .shl w a k => jBvShift "shl" w k a.toJson | .lshr w a k => jBvShift "lshr" w k a.toJson
  | .zext sw dw a => jBvCast "zext" sw dw a.toJson | .trunc sw dw a => jBvCast "trunc" sw dw a.toJson

private def optBvExprOfJsonFuel : Nat → Json → Except String OptBvExpr
  | 0, _ => throw "OptBvExpr JSON nesting depth exceeded"
  | fuel + 1, j => do
    let sub k := j.getObjVal? k >>= optBvExprOfJsonFuel fuel
    let mkBin (f : Nat → OptBvExpr → OptBvExpr → OptBvExpr) := do pure (f (← jNat j "w") (← sub "a") (← sub "b"))
    let mkShift (f : Nat → OptBvExpr → Nat → OptBvExpr) := do pure (f (← jNat j "w") (← sub "a") (← jNat j "shift"))
    let mkCast (f : Nat → Nat → OptBvExpr → OptBvExpr) := do pure (f (← jNat j "srcW") (← jNat j "dstW") (← sub "a"))
    match ← jStr j "op" with
    | "var" => pure (.var (← jStr j "name") (← jNat j "w"))
    | "const" => pure (.const (← jNat j "w") (← jNat j "val"))
    | "add" => mkBin .add | "sub" => mkBin .sub | "mul" => mkBin .mul
    | "udiv" => mkBin .udiv | "urem" => mkBin .urem | "band" => mkBin .band
    | "shl" => mkShift .shl | "lshr" => mkShift .lshr
    | "zext" => mkCast .zext | "trunc" => mkCast .trunc
    | s => throw s!"unknown OptBvExpr op: {s}"

/-- Parse an `OptBvExpr` from JSON. -/
def OptBvExpr.ofJson? (j : Json) : Except String OptBvExpr := optBvExprOfJsonFuel 256 j

/-- Serialize an `OptFpExpr` to JSON. -/
def OptFpExpr.toJson : OptFpExpr → Json
  | .fvar name => Json.mkObj [("op", .str "fvar"), ("name", .str name)]
  | .fconst val => Json.mkObj [("op", .str "fconst"), ("val", dyToJson val)]
  | .fadd fk ftz a b =>
    Json.mkObj [("op", .str "fadd"), ("fk", fkindToJson fk), ("ftz", .bool ftz), ("a", a.toJson), ("b", b.toJson)]
  | .fmul fk ftz a b =>
    Json.mkObj [("op", .str "fmul"), ("fk", fkindToJson fk), ("ftz", .bool ftz), ("a", a.toJson), ("b", b.toJson)]
  | .ffma fk ftz a b c =>
    Json.mkObj [("op", .str "ffma"), ("fk", fkindToJson fk), ("ftz", .bool ftz),
      ("a", a.toJson), ("b", b.toJson), ("c", c.toJson)]

private def optFpExprOfJsonFuel : Nat → Json → Except String OptFpExpr
  | 0, _ => throw "OptFpExpr JSON nesting depth exceeded"
  | fuel + 1, j => do
    let sub k := j.getObjVal? k >>= optFpExprOfJsonFuel fuel
    match ← jStr j "op" with
    | "fvar" => pure (.fvar (← jStr j "name"))
    | "fconst" => pure (.fconst (← dyOfJson? (← j.getObjVal? "val")))
    | "fadd" => pure (.fadd (← j.getObjVal? "fk" >>= fkindOfJson?) (← jBool j "ftz") (← sub "a") (← sub "b"))
    | "fmul" => pure (.fmul (← j.getObjVal? "fk" >>= fkindOfJson?) (← jBool j "ftz") (← sub "a") (← sub "b"))
    | "ffma" => pure (.ffma (← j.getObjVal? "fk" >>= fkindOfJson?) (← jBool j "ftz") (← sub "a") (← sub "b") (← sub "c"))
    | s => throw s!"unknown OptFpExpr op: {s}"

/-- Parse an `OptFpExpr` from JSON. -/
def OptFpExpr.ofJson? (j : Json) : Except String OptFpExpr := optFpExprOfJsonFuel 256 j

private def reduceOpToJson : ReduceOp → Json | .bvAdd => .str "bvAdd" | .bvSub => .str "bvSub"
private def reduceOpOfJson? := jEnumOf [("bvAdd", ReduceOp.bvAdd), ("bvSub", .bvSub)] "ReduceOp"
private def reduceModeToJson : ReduceMode → Json
  | .seq => .str "seq" | .tree => .str "tree" | .simdShuffle => .str "simdShuffle"
private def reduceModeOfJson? :=
  jEnumOf [("seq", ReduceMode.seq), ("tree", .tree), ("simdShuffle", .simdShuffle)] "ReduceMode"

private def addrExprToJson : AddrExpr → Json
  | .base buf off => Json.mkObj [("kind", .str "base"), ("buf", .num buf), ("offset", .num off)]
  | .dynamic buf idx => Json.mkObj [("kind", .str "dynamic"), ("buf", .num buf), ("idxVar", .str idx)]
private def addrExprOfJson? (j : Json) : Except String AddrExpr := do
  match ← jStr j "kind" with
  | "base" => pure (.base (← jNat j "buf") (← jNat j "offset"))
  | "dynamic" => pure (.dynamic (← jNat j "buf") (← jStr j "idxVar"))
  | s => throw s!"unknown AddrExpr kind: {s}"

private def locToJson (l : Loc) : Json :=
  Json.mkObj [("space", .num l.space), ("alloc", .num l.alloc), ("off", .num l.off)]
private def locOfJson? (j : Json) : Except String Loc := do
  pure { space := ← jNat j "space", alloc := ← jNat j "alloc", off := ← jNat j "off" }

private def pairNatToJson (p : Nat × Nat) : Json := Json.arr #[.num p.1, .num p.2]
private def pairNatOfJson? (j : Json) : Except String (Nat × Nat) :=
  jPairM j Json.getNat? "expected 2-element array for (space, alloc)"

private def threadFpToJson (fp : ThreadFp) : Json :=
  Json.mkObj
    [ ("reads", .arr (fp.reads.map locToJson).toArray)
    , ("writes", .arr (fp.writes.map locToJson).toArray)
    , ("regions", .arr (fp.regions.map pairNatToJson).toArray)
    , ("writeRegions", .arr (fp.writeRegions.map pairNatToJson).toArray) ]
private def threadFpOfJson? (j : Json) : Except String ThreadFp := do
  pure { reads := ← jListM j "reads" locOfJson?, writes := ← jListM j "writes" locOfJson?
       , regions := ← jListM j "regions" pairNatOfJson?
       , writeRegions := ← jListM j "writeRegions" pairNatOfJson? }

private def intervalFpToJson (e : IntervalFp) : Json := .arr (e.map threadFpToJson)
private def intervalFpOfJson? (j : Json) : Except String IntervalFp := do
  pure ((← (← j.getArr?).toList.mapM threadFpOfJson?).toArray)

mutual
/-- Serialize an `OptStmt` to JSON. -/
def OptStmt.toJson : OptStmt → Json
  | .nop => Json.mkObj [("op", .str "nop")]
  | .bvAssign dst w expr =>
    Json.mkObj [("op", .str "bvAssign"), ("dst", .str dst), ("w", .num w), ("expr", expr.toJson)]
  | .fpAssign dst expr => Json.mkObj [("op", .str "fpAssign"), ("dst", .str dst), ("expr", expr.toJson)]
  | .store ptr val => Json.mkObj [("op", .str "store"), ("ptr", addrExprToJson ptr), ("val", val.toJson)]
  | .load dst ptr => Json.mkObj [("op", .str "load"), ("dst", .str dst), ("ptr", addrExprToJson ptr)]
  | .reduceAssign dst op init elems mode =>
    Json.mkObj [("op", .str "reduceAssign"), ("dst", .str dst), ("reduceOp", reduceOpToJson op),
      ("init", init.toJson), ("elems", .arr (elems.map OptBvExpr.toJson).toArray),
      ("mode", reduceModeToJson mode)]
  | .barrierRegion e1 hasBarrier e2 =>
    Json.mkObj [("op", .str "barrierRegion"), ("e1", intervalFpToJson e1),
      ("hasBarrier", .bool hasBarrier), ("e2", intervalFpToJson e2)]
  | .affineLoop dst init steps unrollK =>
    Json.mkObj [("op", .str "affineLoop"), ("dst", .str dst), ("init", init.toJson),
      ("steps", .arr (steps.map fun (a, b) => .arr #[a.toJson, b.toJson]).toArray),
      ("unrollK", .num unrollK)]
  | .block stmts => Json.mkObj [("op", .str "block"), ("stmts", .arr (optStmtListToJson stmts).toArray)]

private def optStmtListToJson : List OptStmt → List Json
  | [] => []
  | s :: ss => s.toJson :: optStmtListToJson ss
end

private def optStmtOfJsonFuel : Nat → Json → Except String OptStmt
  | 0, _ => throw "OptStmt JSON nesting depth exceeded"
  | fuel + 1, j => do
    match ← jStr j "op" with
    | "nop" => pure .nop
    | "bvAssign" =>
      pure (.bvAssign (← jStr j "dst") (← jNat j "w") (← OptBvExpr.ofJson? (← j.getObjVal? "expr")))
    | "fpAssign" =>
      pure (.fpAssign (← jStr j "dst") (← OptFpExpr.ofJson? (← j.getObjVal? "expr")))
    | "store" =>
      pure (.store (← addrExprOfJson? (← j.getObjVal? "ptr")) (← OptBvExpr.ofJson? (← j.getObjVal? "val")))
    | "load" => pure (.load (← jStr j "dst") (← addrExprOfJson? (← j.getObjVal? "ptr")))
    | "reduceAssign" =>
      pure (.reduceAssign (← jStr j "dst") (← reduceOpOfJson? (← j.getObjVal? "reduceOp"))
        (← OptBvExpr.ofJson? (← j.getObjVal? "init")) (← jListM j "elems" OptBvExpr.ofJson?)
        (← reduceModeOfJson? (← j.getObjVal? "mode")))
    | "barrierRegion" =>
      pure (.barrierRegion (← intervalFpOfJson? (← j.getObjVal? "e1")) (← jBool j "hasBarrier")
        (← intervalFpOfJson? (← j.getObjVal? "e2")))
    | "affineLoop" =>
      let steps ← jListM j "steps" (jPairM · OptBvExpr.ofJson? "expected 2-element [a, b] array in affineLoop steps")
      pure (.affineLoop (← jStr j "dst") (← OptBvExpr.ofJson? (← j.getObjVal? "init"))
        steps (← jNat j "unrollK"))
    | "block" => pure (.block (← jListM j "stmts" (optStmtOfJsonFuel fuel)))
    | s => throw s!"unknown OptStmt op: {s}"

/-- Parse an `OptStmt` from JSON. -/
def OptStmt.ofJson? (j : Json) : Except String OptStmt := optStmtOfJsonFuel 256 j

/-- Serialize a `RewriteStep` to JSON. -/
def RewriteStep.toJson (s : RewriteStep) : Json :=
  Json.mkObj [("rule", s.rule.toJson), ("witness", s.witness.toJson), ("src", s.src.toJson), ("dst", s.dst.toJson)]

/-- Parse a `RewriteStep` from JSON. -/
def RewriteStep.ofJson? (j : Json) : Except String RewriteStep := do
  pure { rule := ← RewriteRuleId.ofJson? (← j.getObjVal? "rule")
       , witness := ← RewriteWitness.ofJson? (← j.getObjVal? "witness")
       , src := ← OptStmt.ofJson? (← j.getObjVal? "src")
       , dst := ← OptStmt.ofJson? (← j.getObjVal? "dst") }

private def fpBoundToJson (b : String × Dy × Dy) : Json :=
  Json.mkObj [("name", .str b.1), ("lo", dyToJson b.2.1), ("hi", dyToJson b.2.2)]
private def fpBoundOfJson? (j : Json) : Except String (String × Dy × Dy) := do
  pure (← jStr j "name", ← dyOfJson? (← j.getObjVal? "lo"), ← dyOfJson? (← j.getObjVal? "hi"))

/-- Serialize a `RewriteCert` to JSON. -/
def RewriteCert.toJson (c : RewriteCert) : Json :=
  Json.mkObj [("fpBounds", .arr (c.fpBounds.map fpBoundToJson).toArray), ("src", c.src.toJson),
    ("dst", c.dst.toJson), ("steps", .arr (c.steps.map RewriteStep.toJson).toArray)]

/-- Parse a `RewriteCert` from JSON. -/
def RewriteCert.ofJson? (j : Json) : Except String RewriteCert := do
  pure { fpBounds := ← jListM j "fpBounds" fpBoundOfJson?
       , src := ← OptStmt.ofJson? (← j.getObjVal? "src")
       , dst := ← OptStmt.ofJson? (← j.getObjVal? "dst")
       , steps := ← jListM j "steps" RewriteStep.ofJson? }

end AIRLean.Prove.VerifiedRewrites
