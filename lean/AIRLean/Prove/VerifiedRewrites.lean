import Lean.Data.Json
import AIRLean.IR.Syntax
import AIRLean.Prove.FastDivmod
import AIRLean.Prove.LoopSummary
import AIRLean.Prove.RedundantBarrier
import AIRLean.Prove.Roundoff

/-!
# Verified GPU Kernel Optimization Rewrite Rules & Pass Verifier (`VerifiedRewrites`)

Pure-Lean 4 verified rewrite-rule library and sound rewrite-certificate checker
(CompCert / Exo / Alive2 style for Apple Metal AIR). Instead of re-verifying every
optimized kernel from scratch, an untrusted optimizer (compiler pass or LLM) emits a
`RewriteCert` — a chain of `RewriteStep`s transforming `src : OptStmt` into
`dst : OptStmt`, each tagged with a `RewriteRuleId` and per-step side-condition witness.
`checkRewriteCertB` checks every step in pure Lean 4, and `checkRewriteCertB_sound`
certifies end-to-end semantic preservation (bit-exact when all steps are exact, or
within the accumulated dyadic error bound `totalErrorBound cert` when `fmaContraction`
steps are included).

## Covered Metal GPU Optimization Rules (`RewriteRuleId`)
1. `mulPow2ToShl`: `x * 2^k ↔ x <<< k` (exact BV equivalence, all bitwidths `w`).
2. `udivPow2ToLshr`: `udiv x (2^k) ↔ x >>> k` (exact BV equivalence, `k < w`).
3. `uremPow2ToAnd`: `urem x (2^k) ↔ x &&& (2^k - 1)` (exact BV equivalence, `k < w`).
4. `fastDivmod32`: `udiv x d ↔ ((zext x * m) >>> (32 + s)).trunc32` (exact BV32
   equivalence backed directly by `FastDivmod.fastDivBV32CheckB` / `fastDivBV32_sound`).
5. `fmaContraction`: `round(round(a * b) + c) → fma(a, b, c)` (bounded-error equivalence
   backed directly by `Roundoff`'s `DyEst` Apple Silicon rounding & FMA models with
   explicit dyadic error bound `eps`).
6. `treeReductionReassoc`: sequential reduction `foldl op init xs` → balanced binary tree
   or simdgroup-shuffle reduction (exact equivalence for any lawful commutative semiring
   extending `LoopSummary.SemiringLaw`).
7. `redundantBarrierElim`: eliminating a threadgroup barrier whose merged epoch has zero
   cross-thread RAW/WAR/WAW hazards (backed directly by `RedundantBarrier.barrierRedundantB`
   and `barrierRedundant_preserves_epoch_final_unique`).
8. `deadStoreElim`: eliminating an overwritten store `store ptr v1; mid; store ptr v2`
   with no intervening read, barrier, aliasing store, or address-index mutation (exact
   memory and register equivalence).
9. `loopUnrollK`: `k`-way loop unrolling + scalar tail for affine recurrences (backed
   directly by `LoopSummary.summarizeSteps_chunks` and `runAffineLoop_eq_summary`).

## Headline Soundness Theorems
* `mulPow2ToShl_sound`
* `udivPow2ToLshr_sound`
* `uremPow2ToAnd_sound`
* `fastDivmod32_sound`
* `fmaContraction_sound`
* `treeReductionReassoc_sound`
* `simdShuffleReduction_sound`
* `redundantBarrierElim_sound`
* `deadStoreElim_sound`
* `loopUnrollK_sound`
* `checkRewriteStepB_sound`
* `checkRewriteCertB_sound`
* `checkRewriteCertB_exact_sound`
-/

namespace AIRLean.Prove.VerifiedRewrites

open Lean (Json)
open AIRLean.IR (FKind)
open AIRLean.Prove (Dy DyEst)
open AIRLean.Prove.FastDivmod
open AIRLean.Prove.LoopSummary
open AIRLean.Prove.RedundantBarrier
open AIRLean.Sem.Group (Loc)

/-! ## Section 1: Optimization IR (`OptBvExpr`, `OptFpExpr`, `OptStmt`) & Rewrite Rules -/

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

/-! ## Section 2: Commutative Semiring Tree / Simdgroup Reductions & k-Way Unrolling -/

/-- A lawful semiring (extending `LoopSummary.SemiringLaw`) whose addition is also commutative,
justifying arbitrary balanced-tree and simdgroup-shuffle reduction schedules. -/
structure CommSemiringLaw {α : Type} (ops : SemiringOps α) extends SemiringLaw ops where
  add_comm : ∀ a b, ops.add a b = ops.add b a

/-- Verified `CommSemiringLaw` for `BitVec w` at arbitrary bitwidth `w`. -/
theorem bvCommSemiringLaw (w : Nat) : CommSemiringLaw (bvSemiringOps w) :=
  { bvSemiringLaw w with
    add_comm := fun a b => BitVec.add_comm a b }

/-- Verified `CommSemiringLaw` for `Int`. -/
theorem intCommSemiringLaw : CommSemiringLaw intSemiringOps :=
  { intSemiringLaw with
    add_comm := Int.add_comm }

/-- Verified `CommSemiringLaw` for `Rat`. -/
theorem ratCommSemiringLaw : CommSemiringLaw ratSemiringOps :=
  { ratSemiringLaw with
    add_comm := Rat.add_comm }

/-- Verified `CommSemiringLaw` for the max-plus tropical semiring `tropMaxSemiringOps`. -/
theorem tropMaxCommSemiringLaw : CommSemiringLaw tropMaxSemiringOps :=
  { tropMaxSemiringLaw with
    add_comm := fun a b => by
      cases a <;> cases b <;> simp [tropMaxSemiringOps] <;> omega }

/-- Sequential left-fold reduction `foldl ops.add init xs`. -/
def seqReduce {α : Type} (ops : SemiringOps α) (init : α) (xs : List α) : α :=
  xs.foldl ops.add init

/-- One round of pairwise adjacent tree reduction (`(x₀ + x₁), (x₂ + x₃), ...`). -/
def treeReduceStep {α : Type} (ops : SemiringOps α) : List α → List α
  | [] => []
  | [x] => [x]
  | x :: y :: rest => ops.add x y :: treeReduceStep ops rest

/-- Balanced binary tree reduction over `xs` (structurally terminating on `xs.length`). -/
def treeReduce {α : Type} (ops : SemiringOps α) (xs : List α) : α :=
  go xs.length xs
where
  go : Nat → List α → α
    | _, [] => ops.zero
    | _, [x] => x
    | 0, x :: rest => rest.foldl ops.add x
    | fuel + 1, ys => go fuel (treeReduceStep ops ys)

/-- Split a list into even-indexed and odd-indexed lanes (modeling stride-2 simdgroup butterfly
shuffle partitions). -/
def evenOddSplit {α : Type} : List α → List α × List α
  | [] => ([], [])
  | [x] => ([x], [])
  | x :: y :: rest =>
    let (ev, od) := evenOddSplit rest
    (x :: ev, y :: od)

/-- Simdgroup butterfly shuffle reduction: reduces even and odd lanes in parallel trees and
combines the two lane sums. -/
def simdShuffleReduce {α : Type} (ops : SemiringOps α) (xs : List α) : α :=
  let (ev, od) := evenOddSplit xs
  ops.add (treeReduce ops ev) (treeReduce ops od)

/-- Non-associative tree reduction helper for `ReduceOp.bvSub` (models why reassociating
subtraction is unsound). -/
private def treeReduceSubStep : List (BitVec 32) → List (BitVec 32)
  | [] => []
  | [x] => [x]
  | x :: y :: rest => (x - y) :: treeReduceSubStep rest

private def treeReduceSub (xs : List (BitVec 32)) : BitVec 32 :=
  go xs.length xs
where
  go : Nat → List (BitVec 32) → BitVec 32
    | _, [] => 0#32
    | _, [x] => x
    | 0, x :: rest => rest.foldl (· - ·) x
    | fuel + 1, ys => go fuel (treeReduceSubStep ys)

private def simdShuffleReduceSub (xs : List (BitVec 32)) : BitVec 32 :=
  let (ev, od) := evenOddSplit xs
  treeReduceSub ev - treeReduceSub od

/-- Partition `xs` into `k`-element chunks plus a scalar tail of length `< k` (structurally
terminating on `xs.length`). -/
def chunkList {α : Type} (k : Nat) (xs : List α) : List (List α) :=
  if k == 0 then [xs]
  else go k xs.length xs
where
  go (k : Nat) : Nat → List α → List (List α)
    | _, [] => []
    | 0, rem => [rem]
    | fuel + 1, rem =>
      let ch := rem.take k
      let rest := rem.drop k
      if rest.isEmpty then [ch]
      else ch :: go k fuel rest

/-- Execute an affine recurrence via `k`-way unrolled chunks (each summarized via
`LoopSummary.summarizeSteps`) plus the scalar tail chunk. -/
def runAffineLoopUnrolledK {α : Type} (ops : SemiringOps α) (k : Nat)
    (steps : List (α × α)) (init : α) : α :=
  let chunks := chunkList k steps
  let summary := chunks.foldl
    (fun acc ch => composeStep ops (summarizeSteps ops ch) acc)
    (ops.one, ops.zero)
  applySummary ops summary init

/-! ## Section 3: Operational Semantics (`FpOracle`, `OptState`, `evalBv`, `evalFp`, `evalStmt`) -/

/-- Abstract floating-point rounding and FMA oracle parameterized by format `FKind` and `ftz`. -/
structure FpOracle where
  round : FKind → Bool → Rat → Rat
  fma : FKind → Bool → Rat → Rat → Rat → Rat

/-- Soundness predicate for an `FpOracle`: `round` satisfies Apple Silicon rounding error bounds
and `fma` satisfies `DyEst.AppleFmaRoundStep` (including `.bfloat` `viaF32` double-rounding). -/
def FpOracle.Sound (o : FpOracle) : Prop :=
  (∀ fk ftz x,
    (o.round fk ftz x - x).abs ≤
      (Dy.unitRoundoff fk).toRat * x.abs + (Dy.appleRoundEta fk ftz).toRat) ∧
  (∀ fk ftz a b c,
    DyEst.AppleFmaRoundStep fk ftz (a * b + c) (o.fma fk ftz a b c))

/-- Ideal unrounded rational semantics of an `OptFpExpr`. -/
def evalFpExact (fpIn : String → Rat) : OptFpExpr → Rat
  | .fvar name => fpIn name
  | .fconst c => c.toRat
  | .fadd _ _ a b => evalFpExact fpIn a + evalFpExact fpIn b
  | .fmul _ _ a b => evalFpExact fpIn a * evalFpExact fpIn b
  | .ffma _ _ a b c => evalFpExact fpIn a * evalFpExact fpIn b + evalFpExact fpIn c

/-- Hardware-rounded rational semantics of an `OptFpExpr` under oracle `o`. -/
def evalFp (o : FpOracle) (fpIn : String → Rat) : OptFpExpr → Rat
  | .fvar name => fpIn name
  | .fconst c => c.toRat
  | .fadd fk ftz a b => o.round fk ftz (evalFp o fpIn a + evalFp o fpIn b)
  | .fmul fk ftz a b => o.round fk ftz (evalFp o fpIn a * evalFp o fpIn b)
  | .ffma fk ftz a b c => o.fma fk ftz (evalFp o fpIn a) (evalFp o fpIn b) (evalFp o fpIn c)

/-- Concrete execution state of an `OptStmt` kernel fragment. -/
structure OptState where
  bvReg : String → (w : Nat) → BitVec w
  fpOut : String → Rat
  mem : (Nat × Nat) → BitVec 32
  drfSafe : Bool
  epochs : List IntervalFp

/-- Update a bitvector register at name `name` and width `w0`. -/
def setBvReg (r : String → (w : Nat) → BitVec w) (name : String) (w0 : Nat) (v : BitVec w0) :
    String → (w : Nat) → BitVec w :=
  fun n w => if h : n = name ∧ w = w0 then v.cast h.2.symm else r n w

/-- Update a floating-point output channel. -/
def setFpOut (f : String → Rat) (name : String) (v : Rat) : String → Rat :=
  fun n => if n == name then v else f n

/-- Update flat 32-bit word memory at `(buf, off)`. -/
def setMem (m : (Nat × Nat) → BitVec 32) (addr : Nat × Nat) (v : BitVec 32) :
    (Nat × Nat) → BitVec 32 :=
  fun a => if a == addr then v else m a

/-- Evaluate a memory address expression in state `st`. -/
def evalAddr (st : OptState) : AddrExpr → Nat × Nat
  | .base buf off => (buf, off)
  | .dynamic buf idxVar => (buf, (st.bvReg idxVar 32).toNat)

/-- Evaluate an `OptBvExpr` to a `BitVec e.width`. -/
def evalBv (st : OptState) : (e : OptBvExpr) → BitVec e.width
  | .var name w => st.bvReg name w
  | .const w v => BitVec.ofNat w v
  | .add w a b => (evalBv st a).setWidth w + (evalBv st b).setWidth w
  | .sub w a b => (evalBv st a).setWidth w - (evalBv st b).setWidth w
  | .mul w a b => (evalBv st a).setWidth w * (evalBv st b).setWidth w
  | .udiv w a b => (evalBv st a).setWidth w / (evalBv st b).setWidth w
  | .urem w a b => (evalBv st a).setWidth w % (evalBv st b).setWidth w
  | .shl w a k => (evalBv st a).setWidth w <<< k
  | .lshr w a k => (evalBv st a).setWidth w >>> k
  | .band w a b => (evalBv st a).setWidth w &&& (evalBv st b).setWidth w
  | .zext srcW dstW a => ((evalBv st a).setWidth srcW).setWidth dstW
  | .trunc srcW dstW a => ((evalBv st a).setWidth srcW).setWidth dstW

/-- Evaluate a 32-bit reduction according to `op` and `mode`. -/
def evalReduce32 (op : ReduceOp) (mode : ReduceMode) (init : BitVec 32)
    (xs : List (BitVec 32)) : BitVec 32 :=
  match op, mode with
  | .bvAdd, .seq => seqReduce (bvSemiringOps 32) init xs
  | .bvAdd, .tree => (bvSemiringOps 32).add init (treeReduce (bvSemiringOps 32) xs)
  | .bvAdd, .simdShuffle => (bvSemiringOps 32).add init (simdShuffleReduce (bvSemiringOps 32) xs)
  | .bvSub, .seq => xs.foldl (· - ·) init
  | .bvSub, .tree => init - treeReduceSub xs
  | .bvSub, .simdShuffle => init - simdShuffleReduceSub xs

/-- Evaluate a `barrierRegion`: returns whether the region is data-race-free. -/
def barrierRegionOkB (e1 : IntervalFp) (hasBarrier : Bool) (e2 : IntervalFp) : Bool :=
  if hasBarrier then
    e1.size == e2.size && intervalRaceFreeB e1 && intervalRaceFreeB e2
  else
    barrierRedundantB e1 e2

mutual
/-- Operational semantics of an `OptStmt` (structurally terminating, zero `partial def`). -/
def evalStmt (o : FpOracle) (fpIn : String → Rat) (st : OptState) : OptStmt → OptState
  | .nop => st
  | .bvAssign dst w expr =>
    { st with bvReg := setBvReg st.bvReg dst w ((evalBv st expr).setWidth w) }
  | .fpAssign dst expr =>
    { st with fpOut := setFpOut st.fpOut dst (evalFp o fpIn expr) }
  | .store ptr val =>
    { st with mem := setMem st.mem (evalAddr st ptr) ((evalBv st val).setWidth 32) }
  | .load dst ptr =>
    { st with bvReg := setBvReg st.bvReg dst 32 (st.mem (evalAddr st ptr)) }
  | .reduceAssign dst op init elems mode =>
    let vInit := (evalBv st init).setWidth 32
    let vs := elems.map (fun e => (evalBv st e).setWidth 32)
    { st with bvReg := setBvReg st.bvReg dst 32 (evalReduce32 op mode vInit vs) }
  | .barrierRegion e1 hasBarrier e2 =>
    { st with
      drfSafe := st.drfSafe && barrierRegionOkB e1 hasBarrier e2
      epochs := st.epochs ++ [mergeIntervalFp e1 e2] }
  | .affineLoop dst init steps unrollK =>
    let vInit := (evalBv st init).setWidth 32
    let vs := steps.map (fun (a, b) => ((evalBv st a).setWidth 32, (evalBv st b).setWidth 32))
    let res :=
      if unrollK ≤ 1 then runAffineLoop (bvSemiringOps 32) vs vInit
      else runAffineLoopUnrolledK (bvSemiringOps 32) unrollK vs vInit
    { st with bvReg := setBvReg st.bvReg dst 32 res }
  | .block stmts => evalStmtList o fpIn st stmts

/-- Evaluate a list of statements sequentially. -/
def evalStmtList (o : FpOracle) (fpIn : String → Rat) (st : OptState) : List OptStmt → OptState
  | [] => st
  | s :: ss => evalStmtList o fpIn (evalStmt o fpIn st s) ss
end

/-! ## Section 4: Pure-Lean Decidable Side-Condition Checkers -/

/-- Look up an input interval bound `[lo, hi]` for floating-point variable `name`, failing closed
if absent or `lo > hi`. -/
def lookupFpBound (bounds : FpVarBounds) (name : String) : Option (Dy × Dy) :=
  match bounds.find? (fun p => p.1 == name) with
  | some (_, lo, hi) => if lo.leB hi then some (lo, hi) else none
  | none => none

/-- Semantic predicate stating that every floating-point variable in `bounds` lies within its
declared interval `[lo, hi]`. -/
def FpBoundsHold (bounds : FpVarBounds) (fpIn : String → Rat) : Prop :=
  ∀ name lo hi, (name, lo, hi) ∈ bounds → lo.toRat ≤ fpIn name ∧ fpIn name ≤ hi.toRat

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

/-! ## Section 5: Individual Rule Soundness Theorems -/

/-- **Rule 1 (`mulPow2ToShl_sound`)**: multiplying by `2^k` equals shifting left by `k`
bit-for-bit at EVERY bitwidth `w : Nat` and shift `k : Nat`. -/
theorem mulPow2ToShl_sound (w : Nat) (x : BitVec w) (k : Nat) :
    x * BitVec.ofNat w (2 ^ k) = x <<< k := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [Nat.mul_mod_mod]

/-- **Rule 2 (`udivPow2ToLshr_sound`)**: unsigned division by `2^k` equals logical right shift
by `k` bit-for-bit for every bitwidth `w` and `k < w`. -/
theorem udivPow2ToLshr_sound {w k : Nat} (hk : k < w) (x : BitVec w) :
    x / BitVec.ofNat w (2 ^ k) = x >>> k := by
  have hpow : 2 ^ k < 2 ^ w := Nat.pow_lt_pow_right (by omega) hk
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hpow]

/-- **Rule 3 (`uremPow2ToAnd_sound`)**: unsigned remainder modulo `2^k` equals bitwise AND with
`2^k - 1` bit-for-bit for every bitwidth `w` and `k < w`. -/
theorem uremPow2ToAnd_sound {w k : Nat} (hk : k < w) (x : BitVec w) :
    x % BitVec.ofNat w (2 ^ k) = x &&& BitVec.ofNat w (2 ^ k - 1) := by
  have hpow : 2 ^ k < 2 ^ w := Nat.pow_lt_pow_right (by omega) hk
  have hmask : 2 ^ k - 1 < 2 ^ w := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hpow
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_umod, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hpow, Nat.mod_eq_of_lt hmask]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Bool.and_comm]

/-- **Rule 4 (`fastDivmod32_sound`)**: Granlund-Montgomery 32-bit unsigned division strength
reduction is bit-exact for every `x : BitVec 32` whenever `FastDivmod.fastDivBV32CheckB d m s = true`.
Directly backed by `FastDivmod.fastDivBV32_sound` (zero duplication). -/
theorem fastDivmod32_sound {d m s : Nat} (hchk : fastDivBV32CheckB d m s = true) (x : BitVec 32) :
    x / BitVec.ofNat 32 d = fastDivBV32 m s x :=
  (fastDivBV32_sound hchk x).symm

private theorem rat_abs_add_le' (x y : Rat) : (x + y).abs ≤ x.abs + y.abs := by
  unfold Rat.abs
  split <;> split <;> split <;> grind

private theorem rat_abs_sub_le' (x y z : Rat) : (x - z).abs ≤ (x - y).abs + (y - z).abs := by
  have h : x - z = (x - y) + (y - z) := by grind
  rw [h]
  exact rat_abs_add_le' (x - y) (y - z)

private theorem rat_abs_symm' (x y : Rat) : (x - y).abs = (y - x).abs := by
  unfold Rat.abs
  split <;> split <;> grind

/-- **Rule 5 (`fmaContraction_sound`)**: contracting `round(round(a * b) + c)` into hardware
`fma(a, b, c)` changes the result by at most `eps.toRat` whenever `fmaContractionCheckB` holds,
directly backed by `Roundoff`'s `DyEst.mul_sound`, `DyEst.add_sound`, `DyEst.fma_sound`,
`DyEst.round_sound`, `DyEst.fmaRoundFmt_sound`, and `DyEst.err_le_totalErr`. -/
theorem fmaContraction_sound {fk : FKind} {ftz : Bool}
    {loA hiA loB hiB loC hiC eps : Dy}
    {a b c mulR srcVal dstVal : Rat}
    (hchk : fmaContractionCheckB fk ftz loA hiA loB hiB loC hiC eps = true)
    (haLo : loA.toRat ≤ a) (haHi : a ≤ hiA.toRat)
    (hbLo : loB.toRat ≤ b) (hbHi : b ≤ hiB.toRat)
    (hcLo : loC.toRat ≤ c) (hcHi : c ≤ hiC.toRat)
    (hmulR : (mulR - a * b).abs ≤
      (Dy.unitRoundoff fk).toRat * (a * b).abs + (Dy.appleRoundEta fk ftz).toRat)
    (hsrc : (srcVal - (mulR + c)).abs ≤
      (Dy.unitRoundoff fk).toRat * (mulR + c).abs + (Dy.appleRoundEta fk ftz).toRat)
    (hdst : DyEst.AppleFmaRoundStep fk ftz (a * b + c) dstVal) :
    (dstVal - srcVal).abs ≤ eps.toRat := by
  simp only [fmaContractionCheckB, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨_, _⟩, _⟩, hle⟩ := hchk
  have hA : (DyEst.var loA hiA).Holds a a := DyEst.var_sound haLo haHi
  have hB : (DyEst.var loB hiB).Holds b b := DyEst.var_sound hbLo hbHi
  have hC : (DyEst.var loC hiC).Holds c c := DyEst.var_sound hcLo hcHi
  have hMul : ((DyEst.var loA hiA).mul (DyEst.var loB hiB)).Holds (a * b) (a * b) :=
    DyEst.mul_sound hA hB
  have hMulR : (((DyEst.var loA hiA).mul (DyEst.var loB hiB)).appleRoundFmt fk ftz).Holds mulR (a * b) :=
    DyEst.round_sound hMul (Dy.unitRoundoff_nonneg fk) (Dy.appleRoundEta_nonneg fk ftz) hmulR
  have hAdd : ((((DyEst.var loA hiA).mul (DyEst.var loB hiB)).appleRoundFmt fk ftz).add
      (DyEst.var loC hiC)).Holds (mulR + c) (a * b + c) :=
    DyEst.add_sound hMulR hC
  have hSrc : (((((DyEst.var loA hiA).mul (DyEst.var loB hiB)).appleRoundFmt fk ftz).add
      (DyEst.var loC hiC)).appleRoundFmt fk ftz).Holds srcVal (a * b + c) :=
    DyEst.round_sound hAdd (Dy.unitRoundoff_nonneg fk) (Dy.appleRoundEta_nonneg fk ftz) hsrc
  have hFma : (DyEst.fma (DyEst.var loA hiA) (DyEst.var loB hiB) (DyEst.var loC hiC)).Holds
      (a * b + c) (a * b + c) :=
    DyEst.fma_sound hA hB hC
  have hDst : ((DyEst.fma (DyEst.var loA hiA) (DyEst.var loB hiB) (DyEst.var loC hiC)).fmaRoundFmt
      fk ftz).Holds dstVal (a * b + c) :=
    DyEst.fmaRoundFmt_sound hFma hdst
  have hErrSrc := DyEst.err_le_totalErr hSrc
  have hErrDst := DyEst.err_le_totalErr hDst
  have hBound := Dy.leB_sound hle
  simp only [fmaContractionBound, Dy.add_toRat] at hBound
  have htri : (dstVal - srcVal).abs ≤ (dstVal - (a * b + c)).abs + ((a * b + c) - srcVal).abs :=
    rat_abs_sub_le' dstVal (a * b + c) srcVal
  rw [rat_abs_symm' (a * b + c) srcVal] at htri
  grind

/-! ### Rule 6: Tree & Simdgroup-Shuffle Reduction Reassociation -/

private theorem foldl_add_shift {α : Type} {ops : SemiringOps α} (law : SemiringLaw ops)
    (xs : List α) :
    ∀ (a b : α), xs.foldl ops.add (ops.add a b) = ops.add a (xs.foldl ops.add b) := by
  induction xs with
  | nil => intro a b; rfl
  | cons x rest ih =>
    intro a b
    simp only [List.foldl_cons, law.add_assoc]
    exact ih a (ops.add b x)

private theorem treeReduceStep_foldl {α : Type} {ops : SemiringOps α} (law : SemiringLaw ops)
    (xs : List α) :
    ∀ (init : α), (treeReduceStep ops xs).foldl ops.add init = xs.foldl ops.add init := by
  match xs with
  | [] => intro init; rfl
  | [x] => intro init; rfl
  | x :: y :: rest =>
    intro init
    simp only [treeReduceStep, List.foldl_cons]
    rw [treeReduceStep_foldl law rest, ← law.add_assoc]

private theorem treeReduce_go_eq {α : Type} {ops : SemiringOps α} (law : SemiringLaw ops) :
    ∀ (fuel : Nat) (xs : List α) (init : α),
      ops.add init (treeReduce.go ops fuel xs) = xs.foldl ops.add init
  | _, [], init => by
    simp only [treeReduce.go, List.foldl_nil, law.add_zero]
  | _, [x], init => by
    simp only [treeReduce.go, List.foldl_cons, List.foldl_nil]
  | 0, x :: y :: rest, init => by
    have hgo : treeReduce.go ops 0 (x :: y :: rest) = (y :: rest).foldl ops.add x := rfl
    rw [hgo]
    simp only [List.foldl_cons]
    exact (foldl_add_shift law (y :: rest) init x).symm
  | fuel + 1, x :: y :: rest, init => by
    have hgo : treeReduce.go ops (fuel + 1) (x :: y :: rest) =
        treeReduce.go ops fuel (treeReduceStep ops (x :: y :: rest)) := rfl
    rw [hgo, treeReduce_go_eq law fuel, treeReduceStep_foldl law]

/-- **Rule 6 (`treeReductionReassoc_sound`)**: replacing sequential left-fold reduction
`seqReduce ops init xs` with balanced binary tree reduction `ops.add init (treeReduce ops xs)`
is exact for EVERY lawful semiring (`LoopSummary.SemiringLaw ops`). -/
theorem treeReductionReassoc_sound {α : Type} {ops : SemiringOps α} (law : SemiringLaw ops)
    (init : α) (xs : List α) :
    ops.add init (treeReduce ops xs) = seqReduce ops init xs :=
  treeReduce_go_eq law xs.length xs init

private theorem evenOddSplit_foldl {α : Type} {ops : SemiringOps α} (law : CommSemiringLaw ops) :
    ∀ (xs : List α) (init : α),
      let (ev, od) := evenOddSplit xs
      ops.add (ev.foldl ops.add init) (od.foldl ops.add ops.zero) = xs.foldl ops.add init
  | [], init => by
    simp only [evenOddSplit, List.foldl_nil, law.add_zero]
  | [x], init => by
    simp only [evenOddSplit, List.foldl_cons, List.foldl_nil, law.add_zero]
  | x :: y :: rest, init => by
    simp only [evenOddSplit, List.foldl_cons]
    have ih := evenOddSplit_foldl law rest (ops.add (ops.add init x) y)
    dsimp only at ih ⊢
    have hL : (evenOddSplit rest).1.foldl ops.add (ops.add init x) =
        ops.add (ops.add init x) ((evenOddSplit rest).1.foldl ops.add ops.zero) := by
      have h := foldl_add_shift law.toSemiringLaw (evenOddSplit rest).1 (ops.add init x) ops.zero
      rwa [law.add_zero] at h
    have hR : (evenOddSplit rest).2.foldl ops.add (ops.add ops.zero y) =
        ops.add y ((evenOddSplit rest).2.foldl ops.add ops.zero) := by
      rw [law.zero_add]
      have h := foldl_add_shift law.toSemiringLaw (evenOddSplit rest).2 y ops.zero
      rwa [law.add_zero] at h
    have hIH : (evenOddSplit rest).1.foldl ops.add (ops.add (ops.add init x) y) =
        ops.add (ops.add (ops.add init x) y) ((evenOddSplit rest).1.foldl ops.add ops.zero) := by
      have h := foldl_add_shift law.toSemiringLaw (evenOddSplit rest).1
        (ops.add (ops.add init x) y) ops.zero
      rwa [law.add_zero] at h
    rw [hL, hR]
    rw [hIH] at ih
    rw [← ih]
    let A := ops.add init x
    let E := (evenOddSplit rest).1.foldl ops.add ops.zero
    let O := (evenOddSplit rest).2.foldl ops.add ops.zero
    calc ops.add (ops.add A E) (ops.add y O)
        = ops.add A (ops.add E (ops.add y O)) := law.add_assoc A E (ops.add y O)
      _ = ops.add A (ops.add (ops.add E y) O) := by rw [← law.add_assoc E y O]
      _ = ops.add A (ops.add (ops.add y E) O) := by rw [law.add_comm E y]
      _ = ops.add A (ops.add y (ops.add E O)) := by rw [law.add_assoc y E O]
      _ = ops.add (ops.add A y) (ops.add E O) := (law.add_assoc A y (ops.add E O)).symm
      _ = ops.add (ops.add (ops.add A y) E) O := (law.add_assoc (ops.add A y) E O).symm

/-- **Rule 6B (`simdShuffleReduction_sound`)**: replacing sequential reduction with even/odd
simdgroup butterfly shuffle tree reduction is exact for EVERY commutative semiring
(`CommSemiringLaw ops`). -/
theorem simdShuffleReduction_sound {α : Type} {ops : SemiringOps α} (law : CommSemiringLaw ops)
    (init : α) (xs : List α) :
    ops.add init (simdShuffleReduce ops xs) = seqReduce ops init xs := by
  unfold simdShuffleReduce seqReduce
  dsimp only
  rw [← law.add_assoc]
  rw [treeReductionReassoc_sound law.toSemiringLaw init (evenOddSplit xs).1]
  have h2 := treeReductionReassoc_sound law.toSemiringLaw ops.zero (evenOddSplit xs).2
  rw [law.zero_add] at h2
  rw [h2]
  exact evenOddSplit_foldl law xs init

/-! ### Rule 7: Redundant Barrier Elimination -/

private theorem writesDisjointFromB_merge {a1 a2 b1 b2 : ThreadFp}
    (h : writesDisjointFromB (mergeThreadFp a1 a2) (mergeThreadFp b1 b2) = true) :
    writesDisjointFromB a1 b1 = true ∧ writesDisjointFromB a2 b2 = true := by
  unfold writesDisjointFromB at h ⊢
  unfold mergeThreadFp at h
  simp only [Bool.and_eq_true, List.all_append, List.all_eq_true, List.any_append,
    Bool.not_or] at h ⊢
  obtain ⟨⟨hw1, hw2⟩, ⟨hwr1, hwr2⟩⟩ := h
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro w hw
    have h1 := hw1 w hw
    exact ⟨⟨⟨h1.1.1.1.1, h1.1.1.2.1⟩, h1.1.2.1⟩, h1.2.1⟩
  · intro p hp
    have h1 := hwr1 p hp
    exact ⟨⟨⟨h1.1.1.1.1, h1.1.1.2.1⟩, h1.1.2.1⟩, h1.2.1⟩
  · intro w hw
    have h1 := hw2 w hw
    exact ⟨⟨⟨h1.1.1.1.2, h1.1.1.2.2⟩, h1.1.2.2⟩, h1.2.2⟩
  · intro p hp
    have h1 := hwr2 p hp
    exact ⟨⟨⟨h1.1.1.1.2, h1.1.1.2.2⟩, h1.1.2.2⟩, h1.2.2⟩

private theorem pairDisjointB_merge {a1 a2 b1 b2 : ThreadFp}
    (h : pairDisjointB (mergeThreadFp a1 a2) (mergeThreadFp b1 b2) = true) :
    pairDisjointB a1 b1 = true ∧ pairDisjointB a2 b2 = true := by
  unfold pairDisjointB at h ⊢
  rw [Bool.and_eq_true] at h
  have h1 := writesDisjointFromB_merge h.1
  have h2 := writesDisjointFromB_merge h.2
  exact ⟨by simp [h1.1, h2.1], by simp [h1.2, h2.2]⟩

private theorem barrierRedundantB_implies_intervals_raceFree {e1 e2 : IntervalFp}
    (hred : barrierRedundantB e1 e2 = true) :
    e1.size = e2.size ∧ intervalRaceFreeB e1 = true ∧ intervalRaceFreeB e2 = true := by
  have hsz : e1.size = e2.size := barrierRedundantB_size hred
  unfold barrierRedundantB at hred
  rw [Bool.and_eq_true] at hred
  have hrf : intervalRaceFreeB (mergeIntervalFp e1 e2) = true := hred.2
  refine ⟨hsz, ?_, ?_⟩
  · unfold intervalRaceFreeB
    rw [List.all_eq_true]
    intro i hi
    rw [List.mem_range] at hi
    rw [List.all_eq_true]
    intro d hd
    rw [List.mem_range] at hd
    have hj : i + 1 + d < e1.size := by omega
    simp only [hi, hj, and_self, dite_true]
    have him : i < (mergeIntervalFp e1 e2).size := by rw [mergeIntervalFp_size]; omega
    have hjm : i + 1 + d < (mergeIntervalFp e1 e2).size := by rw [mergeIntervalFp_size]; omega
    have hp := intervalRaceFreeB_sound hrf him hjm (by omega)
    rw [mergeIntervalFp_getElem, mergeIntervalFp_getElem] at hp
    exact (pairDisjointB_merge hp).1
  · unfold intervalRaceFreeB
    rw [List.all_eq_true]
    intro i hi
    rw [List.mem_range] at hi
    rw [List.all_eq_true]
    intro d hd
    rw [List.mem_range] at hd
    have hj : i + 1 + d < e2.size := by omega
    simp only [hi, hj, and_self, dite_true]
    have him : i < (mergeIntervalFp e1 e2).size := by rw [mergeIntervalFp_size]; omega
    have hjm : i + 1 + d < (mergeIntervalFp e1 e2).size := by rw [mergeIntervalFp_size]; omega
    have hp := intervalRaceFreeB_sound hrf him hjm (by omega)
    rw [mergeIntervalFp_getElem, mergeIntervalFp_getElem] at hp
    exact (pairDisjointB_merge hp).2

/-- **Rule 7 (`redundantBarrierElim_sound`)**: removing a threadgroup barrier certified by
`RedundantBarrier.barrierRedundantB e1 e2 = true` guarantees:
1. every distinct thread pair has zero cross-thread RAW/WAR/WAW or region conflicts across the
   merged interval (`PairConflictFree`, via `RedundantBarrier.barrierRedundantB_sound`), AND
2. exact `OptStmt` operational state equivalence (`evalStmt ... (barrierRegion e1 true e2) =
   evalStmt ... (barrierRegion e1 false e2)`). -/
theorem redundantBarrierElim_sound (o : FpOracle) (fpIn : String → Rat) (st : OptState)
    {e1 e2 : IntervalFp} (hred : barrierRedundantB e1 e2 = true) :
    (∀ {i j : Nat} (hi : i < e1.size) (hj : j < e1.size), i ≠ j →
      PairConflictFree
        (mergeThreadFp e1[i] (e2[i]'(barrierRedundantB_size hred ▸ hi)))
        (mergeThreadFp e1[j] (e2[j]'(barrierRedundantB_size hred ▸ hj)))) ∧
    evalStmt o fpIn st (.barrierRegion e1 true e2) =
      evalStmt o fpIn st (.barrierRegion e1 false e2) := by
  refine ⟨fun hi hj hne => barrierRedundantB_sound hred hi hj hne, ?_⟩
  obtain ⟨hsz, hrf1, hrf2⟩ := barrierRedundantB_implies_intervals_raceFree hred
  simp only [evalStmt, barrierRegionOkB, ↓reduceIte, Bool.false_eq_true, beq_iff_eq.mpr hsz,
    hrf1, hrf2, hred, Bool.and_true]

/-- **Rule 7 corollary (`redundantBarrierElim_epoch_final_unique`)**: bridges directly into
`RedundantBarrier.barrierRedundant_preserves_epoch_final_unique`, proving schedule independence
of the merged barrier-free epoch under arbitrary interleavings. -/
theorem redundantBarrierElim_epoch_final_unique
    {σ V : Type} (step : σ → AIRLean.Epoch.Act σ Loc V)
    (ids : List Nat) (init : Nat → σ) (m0 : Loc → V)
    {e1 e2 : IntervalFp} {R1 W1 R2 W2 : Nat → Loc → Prop}
    (hids : ∀ i ∈ ids, i < e1.size)
    (hb1 : IntervalBounded e1 R1 W1)
    (hb2 : IntervalBounded e2 R2 W2)
    (hMergeR : ∀ i ∈ ids, ∀ l, AIRLean.Epoch.Reads step (init i, m0) l → R1 i l ∨ R2 i l)
    (hMergeW : ∀ i ∈ ids, ∀ l, AIRLean.Epoch.Writes step (init i, m0) l → W1 i l ∨ W2 i l)
    (hred : barrierRedundantB e1 e2 = true)
    {c d : AIRLean.Epoch.Config σ Loc V Nat}
    (hc : AIRLean.Epoch.Reach step ids (init, m0) c) (hcd : AIRLean.Epoch.Done step ids c)
    (hd : AIRLean.Epoch.Reach step ids (init, m0) d) (hdd : AIRLean.Epoch.Done step ids d) :
    (∀ i ∈ ids, c.1 i = d.1 i) ∧ c.2 = d.2 :=
  barrierRedundant_preserves_epoch_final_unique step ids init m0 hids hb1 hb2 hMergeR hMergeW hred
    hc hcd hd hdd

/-! ### Rule 8: Dead Store Elimination -/

private theorem addrDisjointB_sound {a1 a2 : AddrExpr} (h : addrDisjointB a1 a2 = true)
    (st : OptState) :
    evalAddr st a1 ≠ evalAddr st a2 := by
  cases a1 <;> cases a2 <;> simp only [addrDisjointB, evalAddr] at h ⊢
  · simp only [Bool.or_eq_true, bne_iff_ne] at h
    intro heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    rcases h with h | h
    · exact h h1
    · exact h h2
  · simp only [bne_iff_ne] at h
    intro heq
    exact h (congrArg Prod.fst heq)
  · simp only [bne_iff_ne] at h
    intro heq
    exact h (congrArg Prod.fst heq)
  · simp only [bne_iff_ne] at h
    intro heq
    exact h (congrArg Prod.fst heq)

/-- Two states agree everywhere except possibly at one memory address `addr`. -/
private def StateAgreeExcept (addr : Nat × Nat) (s1 s2 : OptState) : Prop :=
  s1.bvReg = s2.bvReg ∧
  s1.fpOut = s2.fpOut ∧
  s1.drfSafe = s2.drfSafe ∧
  s1.epochs = s2.epochs ∧
  ∀ a, a ≠ addr → s1.mem a = s2.mem a

private theorem evalBv_eq_of_bvReg_eq {s1 s2 : OptState} (h : s1.bvReg = s2.bvReg)
    (e : OptBvExpr) : evalBv s1 e = evalBv s2 e := by
  induction e with
  | var name w => simp only [evalBv, h] ; rfl
  | const w v => rfl
  | add w a b iha ihb => simp only [evalBv, iha, ihb] ; rfl
  | sub w a b iha ihb => simp only [evalBv, iha, ihb] ; rfl
  | mul w a b iha ihb => simp only [evalBv, iha, ihb] ; rfl
  | udiv w a b iha ihb => simp only [evalBv, iha, ihb] ; rfl
  | urem w a b iha ihb => simp only [evalBv, iha, ihb] ; rfl
  | shl w a k iha => simp only [evalBv, iha] ; rfl
  | lshr w a k iha => simp only [evalBv, iha] ; rfl
  | band w a b iha ihb => simp only [evalBv, iha, ihb] ; rfl
  | zext sw dw a iha => simp only [evalBv, iha] ; rfl
  | trunc sw dw a iha => simp only [evalBv, iha] ; rfl

private theorem evalAddr_eq_of_bvReg_eq {s1 s2 : OptState} (h : s1.bvReg = s2.bvReg)
    (p : AddrExpr) : evalAddr s1 p = evalAddr s2 p := by
  cases p <;> simp [evalAddr, h]

private theorem evalAddr_setBvReg_of_not_uses {st : OptState} {ptr : AddrExpr}
    {dst : String} {w0 : Nat} {v : BitVec w0}
    (hnu : addrUsesRegB ptr dst = false) :
    evalAddr { st with bvReg := setBvReg st.bvReg dst w0 v } ptr = evalAddr st ptr := by
  cases ptr with
  | base b o => rfl
  | dynamic b idx =>
    simp only [addrUsesRegB, beq_eq_false_iff_ne] at hnu
    simp only [evalAddr, setBvReg]
    have hne : ¬ (idx = dst ∧ 32 = w0) := fun hc => hnu hc.1
    rw [dite_eq_right_iff.mpr (fun hc => absurd hc hne)]

private theorem setMem_eq_of_agreeExcept {m1 m2 : (Nat × Nat) → BitVec 32}
    {addr : Nat × Nat} (hmem : ∀ a, a ≠ addr → m1 a = m2 a) (v : BitVec 32) :
    setMem m1 addr v = setMem m2 addr v := by
  funext a
  unfold setMem
  by_cases ha : a = addr
  · subst ha; simp
  · have hbf : (a == addr) = false := beq_false_of_ne ha
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    exact hmem a ha

private theorem setMem_preserve_agreeExcept {m1 m2 : (Nat × Nat) → BitVec 32}
    {addr target : Nat × Nat} (hmem : ∀ a, a ≠ addr → m1 a = m2 a) (v : BitVec 32) :
    ∀ a, a ≠ addr → setMem m1 target v a = setMem m2 target v a := by
  intro a hne
  unfold setMem
  by_cases ht : a = target
  · subst ht; simp
  · have hbf : (a == target) = false := beq_false_of_ne ht
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    exact hmem a hne

mutual
private theorem evalStmt_preserve_agreeExcept (o : FpOracle) (fpIn : String → Rat)
    (ptr : AddrExpr) (addr : Nat × Nat) :
    ∀ (s : OptStmt) (s1 s2 : OptState),
      StateAgreeExcept addr s1 s2 →
      evalAddr s1 ptr = addr →
      stmtInterferesWithAddrB ptr s = false →
      StateAgreeExcept addr (evalStmt o fpIn s1 s) (evalStmt o fpIn s2 s) ∧
      evalAddr (evalStmt o fpIn s1 s) ptr = addr
  | .nop, s1, s2, hag, haddr, _ => ⟨hag, haddr⟩
  | .bvAssign dst w expr, s1, s2, hag, haddr, hni => by
    rcases hag with ⟨hbv, hfp, hdrf, hep, hmem⟩
    simp only [stmtInterferesWithAddrB] at hni
    simp only [evalStmt]
    have hev : evalBv s1 expr = evalBv s2 expr := evalBv_eq_of_bvReg_eq hbv expr
    refine ⟨⟨by rw [hbv, hev], hfp, hdrf, hep, hmem⟩, ?_⟩
    rw [evalAddr_setBvReg_of_not_uses hni, haddr]
  | .fpAssign dst expr, s1, s2, hag, haddr, _ => by
    rcases hag with ⟨hbv, hfp, hdrf, hep, hmem⟩
    simp only [evalStmt]
    refine ⟨⟨hbv, by rw [hfp], hdrf, hep, hmem⟩, ?_⟩
    cases ptr <;> exact haddr
  | .store p val, s1, s2, hag, haddr, hni => by
    rcases hag with ⟨hbv, hfp, hdrf, hep, hmem⟩
    simp only [stmtInterferesWithAddrB, Bool.not_eq_false'] at hni
    simp only [evalStmt]
    have hev : evalBv s1 val = evalBv s2 val := evalBv_eq_of_bvReg_eq hbv val
    have hp : evalAddr s1 p = evalAddr s2 p := evalAddr_eq_of_bvReg_eq hbv p
    refine ⟨⟨hbv, hfp, hdrf, hep, ?_⟩, ?_⟩
    · rw [hp, hev]
      exact setMem_preserve_agreeExcept hmem _
    · cases ptr <;> exact haddr
  | .load dst p, s1, s2, hag, haddr, hni => by
    rcases hag with ⟨hbv, hfp, hdrf, hep, hmem⟩
    simp only [stmtInterferesWithAddrB, Bool.or_eq_false_iff, Bool.not_eq_false'] at hni
    obtain ⟨hdisj, hnu⟩ := hni
    simp only [evalStmt]
    have hp : evalAddr s1 p = evalAddr s2 p := evalAddr_eq_of_bvReg_eq hbv p
    have hne : evalAddr s1 p ≠ addr := by
      rw [← haddr]
      exact (addrDisjointB_sound hdisj s1).symm
    have hval : s1.mem (evalAddr s1 p) = s2.mem (evalAddr s2 p) := by
      rw [← hp]
      exact hmem (evalAddr s1 p) hne
    refine ⟨⟨by rw [hbv, hval], hfp, hdrf, hep, hmem⟩, ?_⟩
    rw [evalAddr_setBvReg_of_not_uses hnu, haddr]
  | .reduceAssign dst op init elems mode, s1, s2, hag, haddr, hni => by
    rcases hag with ⟨hbv, hfp, hdrf, hep, hmem⟩
    simp only [stmtInterferesWithAddrB] at hni
    simp only [evalStmt]
    have hi : evalBv s1 init = evalBv s2 init := evalBv_eq_of_bvReg_eq hbv init
    have hel : elems.map (fun e => (evalBv s1 e).setWidth 32) =
        elems.map (fun e => (evalBv s2 e).setWidth 32) := by
      apply List.map_congr_left
      intro e _
      rw [evalBv_eq_of_bvReg_eq hbv e]
    refine ⟨⟨by rw [hbv, hi, hel], hfp, hdrf, hep, hmem⟩, ?_⟩
    rw [evalAddr_setBvReg_of_not_uses hni, haddr]
  | .barrierRegion _ _ _, _, _, _, _, hni => by
    simp [stmtInterferesWithAddrB] at hni
  | .affineLoop dst init steps unrollK, s1, s2, hag, haddr, hni => by
    rcases hag with ⟨hbv, hfp, hdrf, hep, hmem⟩
    simp only [stmtInterferesWithAddrB] at hni
    simp only [evalStmt]
    have hi : evalBv s1 init = evalBv s2 init := evalBv_eq_of_bvReg_eq hbv init
    have hst : steps.map (fun (a, b) => ((evalBv s1 a).setWidth 32, (evalBv s1 b).setWidth 32)) =
        steps.map (fun (a, b) => ((evalBv s2 a).setWidth 32, (evalBv s2 b).setWidth 32)) := by
      apply List.map_congr_left
      intro p _
      rcases p with ⟨a, b⟩
      simp only [evalBv_eq_of_bvReg_eq hbv a, evalBv_eq_of_bvReg_eq hbv b]
    refine ⟨⟨by rw [hbv, hi, hst], hfp, hdrf, hep, hmem⟩, ?_⟩
    rw [evalAddr_setBvReg_of_not_uses hni, haddr]
  | .block ss, s1, s2, hag, haddr, hni =>
    evalStmtList_preserve_agreeExcept o fpIn ptr addr ss s1 s2 hag haddr hni

private theorem evalStmtList_preserve_agreeExcept (o : FpOracle) (fpIn : String → Rat)
    (ptr : AddrExpr) (addr : Nat × Nat) :
    ∀ (ss : List OptStmt) (s1 s2 : OptState),
      StateAgreeExcept addr s1 s2 →
      evalAddr s1 ptr = addr →
      stmtListInterferesWithAddrB ptr ss = false →
      StateAgreeExcept addr (evalStmtList o fpIn s1 ss) (evalStmtList o fpIn s2 ss) ∧
      evalAddr (evalStmtList o fpIn s1 ss) ptr = addr
  | [], s1, s2, hag, haddr, _ => ⟨hag, haddr⟩
  | s :: rest, s1, s2, hag, haddr, hni => by
    simp only [stmtListInterferesWithAddrB, Bool.or_eq_false_iff] at hni
    obtain ⟨h1, h2⟩ := evalStmt_preserve_agreeExcept o fpIn ptr addr s s1 s2 hag haddr hni.1
    exact evalStmtList_preserve_agreeExcept o fpIn ptr addr rest _ _ h1 h2 hni.2
end

private theorem hasOverwritingStoreB_sound (o : FpOracle) (fpIn : String → Rat)
    (ptr : AddrExpr) (addr : Nat × Nat) :
    ∀ (ss : List OptStmt) (s1 s2 : OptState),
      StateAgreeExcept addr s1 s2 →
      evalAddr s1 ptr = addr →
      hasOverwritingStoreB ptr ss = true →
      evalStmtList o fpIn s1 ss = evalStmtList o fpIn s2 ss
  | [], _, _, _, _, h => by simp [hasOverwritingStoreB] at h
  | s :: rest, s1, s2, hag, haddr, h => by
    cases s with
    | store ptr2 val2 =>
      unfold hasOverwritingStoreB at h
      dsimp only at h
      split at h
      · rename_i heq
        have hptr : ptr = ptr2 := beq_iff_eq.mp heq
        subst hptr
        rcases hag with ⟨hbv, hfp, hdrf, hep, hmem⟩
        have hstep : evalStmt o fpIn s1 (.store ptr val2) = evalStmt o fpIn s2 (.store ptr val2) := by
          simp only [evalStmt]
          have hev : evalBv s1 val2 = evalBv s2 val2 := evalBv_eq_of_bvReg_eq hbv val2
          have hp2 : evalAddr s2 ptr = addr := by
            rw [← evalAddr_eq_of_bvReg_eq hbv ptr, haddr]
          rw [haddr, hp2, hev]
          have hm := setMem_eq_of_agreeExcept hmem ((evalBv s2 val2).setWidth 32)
          cases s1; cases s2
          simp only at hbv hfp hdrf hep hm ⊢
          subst hbv hfp hdrf hep
          rw [hm]
        simp only [evalStmtList, hstep]
      · rw [Bool.and_eq_true, Bool.not_eq_true'] at h
        obtain ⟨h1, h2⟩ := evalStmt_preserve_agreeExcept o fpIn ptr addr (.store ptr2 val2) s1 s2
          hag haddr h.1
        exact hasOverwritingStoreB_sound o fpIn ptr addr rest _ _ h1 h2 h.2
    | nop =>
      simp only [hasOverwritingStoreB, Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨h1, h2⟩ := evalStmt_preserve_agreeExcept o fpIn ptr addr .nop s1 s2 hag haddr h.1
      exact hasOverwritingStoreB_sound o fpIn ptr addr rest _ _ h1 h2 h.2
    | bvAssign dst w expr =>
      simp only [hasOverwritingStoreB, Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨h1, h2⟩ := evalStmt_preserve_agreeExcept o fpIn ptr addr (.bvAssign dst w expr)
        s1 s2 hag haddr h.1
      exact hasOverwritingStoreB_sound o fpIn ptr addr rest _ _ h1 h2 h.2
    | fpAssign dst expr =>
      simp only [hasOverwritingStoreB, Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨h1, h2⟩ := evalStmt_preserve_agreeExcept o fpIn ptr addr (.fpAssign dst expr)
        s1 s2 hag haddr h.1
      exact hasOverwritingStoreB_sound o fpIn ptr addr rest _ _ h1 h2 h.2
    | load dst p =>
      simp only [hasOverwritingStoreB, Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨h1, h2⟩ := evalStmt_preserve_agreeExcept o fpIn ptr addr (.load dst p)
        s1 s2 hag haddr h.1
      exact hasOverwritingStoreB_sound o fpIn ptr addr rest _ _ h1 h2 h.2
    | reduceAssign dst op init elems mode =>
      simp only [hasOverwritingStoreB, Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨h1, h2⟩ := evalStmt_preserve_agreeExcept o fpIn ptr addr
        (.reduceAssign dst op init elems mode) s1 s2 hag haddr h.1
      exact hasOverwritingStoreB_sound o fpIn ptr addr rest _ _ h1 h2 h.2
    | barrierRegion e1 b e2 =>
      simp [hasOverwritingStoreB, stmtInterferesWithAddrB] at h
    | affineLoop dst init steps k =>
      simp only [hasOverwritingStoreB, Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨h1, h2⟩ := evalStmt_preserve_agreeExcept o fpIn ptr addr
        (.affineLoop dst init steps k) s1 s2 hag haddr h.1
      exact hasOverwritingStoreB_sound o fpIn ptr addr rest _ _ h1 h2 h.2
    | block bss =>
      simp only [hasOverwritingStoreB, Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨h1, h2⟩ := evalStmt_preserve_agreeExcept o fpIn ptr addr (.block bss)
        s1 s2 hag haddr h.1
      exact hasOverwritingStoreB_sound o fpIn ptr addr rest _ _ h1 h2 h.2

/-- **Rule 8 (`deadStoreElim_sound`)**: whenever `checkDeadStoreListB ss1 ss2 = true`, dropping
the dead store preserves exact `OptState` (memory, registers, float outputs, DRF status, and
epochs) for every initial state `st`. -/
theorem deadStoreElim_sound (o : FpOracle) (fpIn : String → Rat) :
    ∀ {ss1 ss2 : List OptStmt} (st : OptState),
      checkDeadStoreListB ss1 ss2 = true →
      evalStmtList o fpIn st ss1 = evalStmtList o fpIn st ss2
  | [], _, _, h => by simp [checkDeadStoreListB] at h
  | s :: rest, ds, st, h => by
    unfold checkDeadStoreListB at h
    rw [Bool.or_eq_true] at h
    rcases h with hDrop | hKeep
    · cases s with
      | store ptr val =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hDrop
        obtain ⟨rfl, hov⟩ := hDrop
        simp only [evalStmtList]
        let st1 := evalStmt o fpIn st (.store ptr val)
        have hag : StateAgreeExcept (evalAddr st ptr) st1 st := by
          refine ⟨rfl, rfl, rfl, rfl, fun a hne => ?_⟩
          simp only [st1, evalStmt, setMem]
          have hbf : (a == evalAddr st ptr) = false := beq_false_of_ne hne
          simp [hbf]
        have haddr : evalAddr st1 ptr = evalAddr st ptr := by
          cases ptr <;> rfl
        exact hasOverwritingStoreB_sound o fpIn ptr (evalAddr st ptr) rest st1 st hag haddr hov
      | _ => simp at hDrop
    · cases ds with
      | nil => simp at hKeep
      | cons d ds' =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hKeep
        obtain ⟨rfl, htail⟩ := hKeep
        simp only [evalStmtList]
        exact deadStoreElim_sound o fpIn (evalStmt o fpIn st s) htail

/-! ### Rule 9: k-Way Loop Unrolling + Scalar Tail -/

private theorem chunkList_go_flatten {α : Type} (k : Nat) :
    ∀ (fuel : Nat) (rem : List α), (chunkList.go k fuel rem).flatten = rem
  | fuel, [] => by cases fuel <;> rfl
  | 0, x :: xs => by simp [chunkList.go]
  | fuel + 1, x :: xs => by
    simp only [chunkList.go]
    split
    · rename_i hemp
      have hnil : (x :: xs).drop k = [] := List.isEmpty_iff.mp hemp
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
      have ht := List.take_append_drop k (x :: xs)
      rw [hnil, List.append_nil] at ht
      exact ht
    · simp only [List.flatten_cons, chunkList_go_flatten k fuel]
      exact List.take_append_drop k (x :: xs)

theorem chunkList_flatten {α : Type} (k : Nat) (xs : List α) :
    (chunkList k xs).flatten = xs := by
  unfold chunkList
  split
  · simp
  · exact chunkList_go_flatten k xs.length xs

/-- **Rule 9 (`loopUnrollK_sound`)**: executing an affine recurrence via `k`-way unrolled chunks
plus a scalar tail equals `LoopSummary.runAffineLoop` for EVERY lawful semiring
(`LoopSummary.SemiringLaw ops`), EVERY unroll factor `k`, and EVERY step list `steps`.
Directly backed by `LoopSummary.summarizeSteps_chunks` and `LoopSummary.runAffineLoop_eq_summary`
(zero duplication). -/
theorem loopUnrollK_sound {α : Type} {ops : SemiringOps α} (law : SemiringLaw ops)
    (k : Nat) (steps : List (α × α)) (init : α) :
    runAffineLoopUnrolledK ops k steps init = runAffineLoop ops steps init := by
  unfold runAffineLoopUnrolledK applySummary
  dsimp only
  rw [← summarizeSteps_chunks law (chunkList k steps), chunkList_flatten]
  exact (runAffineLoop_eq_summary law steps init).symm

/-! ## Section 6: Compositional Soundness (`checkRewriteStepB_sound`, `checkRewriteCertB_sound`) -/

/-- Two states agree bit-exactly on all integer registers, memory, DRF status, and epoch
summaries, and differ by at most `eps` on every floating-point output channel. -/
def StatesWithinErr (eps : Rat) (s1 s2 : OptState) : Prop :=
  0 ≤ eps ∧
  s1.bvReg = s2.bvReg ∧
  s1.mem = s2.mem ∧
  s1.drfSafe = s2.drfSafe ∧
  s1.epochs = s2.epochs ∧
  ∀ name : String, (s2.fpOut name - s1.fpOut name).abs ≤ eps

theorem StatesWithinErr.refl (s : OptState) : StatesWithinErr 0 s s := by
  refine ⟨Rat.le_refl, rfl, rfl, rfl, rfl, fun name => ?_⟩
  simp only [Rat.abs]
  grind

theorem StatesWithinErr.trans {e1 e2 : Rat} {s1 s2 s3 : OptState}
    (h1 : StatesWithinErr e1 s1 s2) (h2 : StatesWithinErr e2 s2 s3) :
    StatesWithinErr (e1 + e2) s1 s3 := by
  rcases h1 with ⟨he1, hbv1, hmem1, hdrf1, hep1, hfp1⟩
  rcases h2 with ⟨he2, hbv2, hmem2, hdrf2, hep2, hfp2⟩
  refine ⟨by grind, hbv1.trans hbv2, hmem1.trans hmem2, hdrf1.trans hdrf2, hep1.trans hep2,
    fun name => ?_⟩
  have htri := rat_abs_sub_le' (s3.fpOut name) (s2.fpOut name) (s1.fpOut name)
  have h1n := hfp1 name
  have h2n := hfp2 name
  grind

theorem StatesWithinErr.of_eq {s1 s2 : OptState} (h : s1 = s2) : StatesWithinErr 0 s1 s2 := by
  subst h
  exact StatesWithinErr.refl s1

theorem StatesWithinErr.eq_of_zero {s1 s2 : OptState} (h : StatesWithinErr 0 s1 s2) : s1 = s2 := by
  rcases h with ⟨_, hbv, hmem, hdrf, hep, hfp⟩
  have hfpEq : s1.fpOut = s2.fpOut := by
    funext name
    have hn := hfp name
    unfold Rat.abs at hn
    split at hn <;> grind
  cases s1; cases s2
  simp only at hbv hmem hdrf hep hfpEq
  subst hbv hmem hdrf hep hfpEq
  rfl

private theorem evalBv_setWidth_self {w : Nat} (v : BitVec w) : v.setWidth w = v := by
  apply BitVec.eq_of_toNat_eq
  simp

private theorem checkBvRewriteRootB_sound {rule : RewriteRuleId} {wit : RewriteWitness}
    {src dst : OptBvExpr} (h : checkBvRewriteRootB rule wit src dst = true) :
    ∀ (st : OptState) (w : Nat), (evalBv st src).setWidth w = (evalBv st dst).setWidth w := by
  intro st wOut
  cases rule <;> cases wit <;> simp [checkBvRewriteRootB] at h
  · -- mulPow2ToShl
    cases src with
    | mul w1 a b =>
      cases dst with
      | shl w3 x' k' =>
        cases b with
        | const w2 c =>
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
          obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, _⟩, rfl⟩ := h
          simp only [evalBv, OptBvExpr.width, evalBv_setWidth_self]
          rw [mulPow2ToShl_sound]
        | _ => simp at h
      | _ => simp at h
    | shl w3 x' k' =>
      cases dst with
      | mul w1 a b =>
        cases b with
        | const w2 c =>
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
          obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, _⟩, rfl⟩ := h
          simp only [evalBv, OptBvExpr.width, evalBv_setWidth_self]
          rw [mulPow2ToShl_sound]
        | _ => simp at h
      | _ => simp at h
    | _ => simp at h
  · -- udivPow2ToLshr
    cases src with
    | udiv w1 a b =>
      cases dst with
      | lshr w3 x' k' =>
        cases b with
        | const w2 c =>
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
          obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hk⟩, rfl⟩ := h
          simp only [evalBv, OptBvExpr.width, evalBv_setWidth_self]
          rw [udivPow2ToLshr_sound hk]
        | _ => simp at h
      | _ => simp at h
    | lshr w3 x' k' =>
      cases dst with
      | udiv w1 a b =>
        cases b with
        | const w2 c =>
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
          obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hk⟩, rfl⟩ := h
          simp only [evalBv, OptBvExpr.width, evalBv_setWidth_self]
          rw [udivPow2ToLshr_sound hk]
        | _ => simp at h
      | _ => simp at h
    | _ => simp at h
  · -- uremPow2ToAnd
    cases src with
    | urem w1 a b =>
      cases dst with
      | band w3 x' mExpr =>
        cases b with
        | const w2 c =>
          cases mExpr with
          | const w4 mask =>
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
            obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hk⟩, rfl⟩, rfl⟩ := h
            simp only [evalBv, OptBvExpr.width, evalBv_setWidth_self]
            rw [uremPow2ToAnd_sound hk]
          | _ => simp at h
        | _ => simp at h
      | _ => simp at h
    | band w3 x' mExpr =>
      cases dst with
      | urem w1 a b =>
        cases mExpr with
        | const w4 mask =>
          cases b with
          | const w2 c =>
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
            obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hk⟩, rfl⟩, rfl⟩ := h
            simp only [evalBv, OptBvExpr.width, evalBv_setWidth_self]
            rw [uremPow2ToAnd_sound hk]
          | _ => simp at h
        | _ => simp at h
      | _ => simp at h
    | _ => simp at h
  · -- fastDivmod32
    rename_i d m s
    cases src with
    | udiv w1 x dExpr =>
      cases dst with
      | trunc sw dw body =>
        cases dExpr with
        | const w2 d' =>
          cases body with
          | lshr lw mulExpr sh =>
            cases mulExpr with
            | mul mw zExpr mExpr =>
              cases zExpr with
              | zext zsw zdw x' =>
                cases mExpr with
                | const mcw m' =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at h
                  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hchk⟩ := h
                  have hfd := fastDivmod32_sound hchk ((evalBv st x).setWidth 32)
                  unfold fastDivBV32 at hfd
                  show ((evalBv st x).setWidth 32 / (BitVec.ofNat 32 d).setWidth 32).setWidth wOut =
                    (((((((evalBv st x).setWidth 32).setWidth 64).setWidth 64 *
                      (BitVec.ofNat 64 m).setWidth 64).setWidth 64 >>> (32 + s)).setWidth 64).setWidth 32).setWidth wOut
                  simp only [evalBv_setWidth_self]
                  exact congrArg (BitVec.setWidth wOut) hfd
                | _ => simp at h
              | _ => simp at h
            | _ => simp at h
          | _ => simp at h
        | _ => simp at h
      | _ => simp at h
    | trunc sw dw body =>
      cases dst with
      | udiv w1 x dExpr =>
        cases dExpr with
        | const w2 d' =>
          cases body with
          | lshr lw mulExpr sh =>
            cases mulExpr with
            | mul mw zExpr mExpr =>
              cases zExpr with
              | zext zsw zdw x' =>
                cases mExpr with
                | const mcw m' =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at h
                  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hchk⟩ := h
                  have hfd := fastDivmod32_sound hchk ((evalBv st x).setWidth 32)
                  unfold fastDivBV32 at hfd
                  show (((((((evalBv st x).setWidth 32).setWidth 64).setWidth 64 *
                      (BitVec.ofNat 64 m).setWidth 64).setWidth 64 >>> (32 + s)).setWidth 64).setWidth 32).setWidth wOut =
                    ((evalBv st x).setWidth 32 / (BitVec.ofNat 32 d).setWidth 32).setWidth wOut
                  simp only [evalBv_setWidth_self]
                  exact congrArg (BitVec.setWidth wOut) hfd.symm
                | _ => simp at h
              | _ => simp at h
            | _ => simp at h
          | _ => simp at h
        | _ => simp at h
      | _ => simp at h
    | _ => simp at h

private theorem checkBvRewriteB_sound {rule : RewriteRuleId} {wit : RewriteWitness} :
    ∀ {src dst : OptBvExpr},
      checkBvRewriteB rule wit src dst = true →
      ∀ (st : OptState) (w : Nat), (evalBv st src).setWidth w = (evalBv st dst).setWidth w := by
  intro src
  induction src with
  | var name w =>
    intro dst h st wOut
    unfold checkBvRewriteB at h
    rw [Bool.or_eq_true] at h
    rcases h with hr | hc
    · exact checkBvRewriteRootB_sound hr st wOut
    · cases dst <;> simp at hc
  | const w v =>
    intro dst h st wOut
    unfold checkBvRewriteB at h
    rw [Bool.or_eq_true] at h
    rcases h with hr | hc
    · exact checkBvRewriteRootB_sound hr st wOut
    · cases dst <;> simp at hc
  | add w1 a1 b1 iha ihb =>
    intro dst h st wOut
    unfold checkBvRewriteB at h
    rw [Bool.or_eq_true] at h
    rcases h with hr | hc
    · exact checkBvRewriteRootB_sound hr st wOut
    · cases dst with
      | add w2 a2 b2 =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
        obtain ⟨rfl, ⟨ha, rfl⟩ | ⟨rfl, hb⟩⟩ := hc
        · show ((evalBv st a1).setWidth w1 + (evalBv st b1).setWidth w1).setWidth wOut =
            ((evalBv st a2).setWidth w1 + (evalBv st b1).setWidth w1).setWidth wOut
          rw [iha ha st w1]
        · show ((evalBv st a1).setWidth w1 + (evalBv st b1).setWidth w1).setWidth wOut =
            ((evalBv st a1).setWidth w1 + (evalBv st b2).setWidth w1).setWidth wOut
          rw [ihb hb st w1]
      | _ => simp at hc
  | sub w1 a1 b1 iha ihb =>
    intro dst h st wOut
    unfold checkBvRewriteB at h
    rw [Bool.or_eq_true] at h
    rcases h with hr | hc
    · exact checkBvRewriteRootB_sound hr st wOut
    · cases dst with
      | sub w2 a2 b2 =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
        obtain ⟨rfl, ⟨ha, rfl⟩ | ⟨rfl, hb⟩⟩ := hc
        · show ((evalBv st a1).setWidth w1 - (evalBv st b1).setWidth w1).setWidth wOut =
            ((evalBv st a2).setWidth w1 - (evalBv st b1).setWidth w1).setWidth wOut
          rw [iha ha st w1]
        · show ((evalBv st a1).setWidth w1 - (evalBv st b1).setWidth w1).setWidth wOut =
            ((evalBv st a1).setWidth w1 - (evalBv st b2).setWidth w1).setWidth wOut
          rw [ihb hb st w1]
      | _ => simp at hc
  | mul w1 a1 b1 iha ihb =>
    intro dst h st wOut
    unfold checkBvRewriteB at h
    rw [Bool.or_eq_true] at h
    rcases h with hr | hc
    · exact checkBvRewriteRootB_sound hr st wOut
    · cases dst with
      | mul w2 a2 b2 =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
        obtain ⟨rfl, ⟨ha, rfl⟩ | ⟨rfl, hb⟩⟩ := hc
        · show ((evalBv st a1).setWidth w1 * (evalBv st b1).setWidth w1).setWidth wOut =
            ((evalBv st a2).setWidth w1 * (evalBv st b1).setWidth w1).setWidth wOut
          rw [iha ha st w1]
        · show ((evalBv st a1).setWidth w1 * (evalBv st b1).setWidth w1).setWidth wOut =
            ((evalBv st a1).setWidth w1 * (evalBv st b2).setWidth w1).setWidth wOut
          rw [ihb hb st w1]
      | _ => simp at hc
  | udiv w1 a1 b1 iha ihb =>
    intro dst h st wOut
    unfold checkBvRewriteB at h
    rw [Bool.or_eq_true] at h
    rcases h with hr | hc
    · exact checkBvRewriteRootB_sound hr st wOut
    · cases dst with
      | udiv w2 a2 b2 =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
        obtain ⟨rfl, ⟨ha, rfl⟩ | ⟨rfl, hb⟩⟩ := hc
        · show ((evalBv st a1).setWidth w1 / (evalBv st b1).setWidth w1).setWidth wOut =
            ((evalBv st a2).setWidth w1 / (evalBv st b1).setWidth w1).setWidth wOut
          rw [iha ha st w1]
        · show ((evalBv st a1).setWidth w1 / (evalBv st b1).setWidth w1).setWidth wOut =
            ((evalBv st a1).setWidth w1 / (evalBv st b2).setWidth w1).setWidth wOut
          rw [ihb hb st w1]
      | _ => simp at hc
  | urem w1 a1 b1 iha ihb =>
    intro dst h st wOut
    unfold checkBvRewriteB at h
    rw [Bool.or_eq_true] at h
    rcases h with hr | hc
    · exact checkBvRewriteRootB_sound hr st wOut
    · cases dst with
      | urem w2 a2 b2 =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
        obtain ⟨rfl, ⟨ha, rfl⟩ | ⟨rfl, hb⟩⟩ := hc
        · show ((evalBv st a1).setWidth w1 % (evalBv st b1).setWidth w1).setWidth wOut =
            ((evalBv st a2).setWidth w1 % (evalBv st b1).setWidth w1).setWidth wOut
          rw [iha ha st w1]
        · show ((evalBv st a1).setWidth w1 % (evalBv st b1).setWidth w1).setWidth wOut =
            ((evalBv st a1).setWidth w1 % (evalBv st b2).setWidth w1).setWidth wOut
          rw [ihb hb st w1]
      | _ => simp at hc
  | shl w1 a1 k1 iha =>
    intro dst h st wOut
    unfold checkBvRewriteB at h
    rw [Bool.or_eq_true] at h
    rcases h with hr | hc
    · exact checkBvRewriteRootB_sound hr st wOut
    · cases dst with
      | shl w2 a2 k2 =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨rfl, rfl⟩, ha⟩ := hc
        show ((evalBv st a1).setWidth w1 <<< k1).setWidth wOut =
          ((evalBv st a2).setWidth w1 <<< k1).setWidth wOut
        rw [iha ha st w1]
      | _ => simp at hc
  | lshr w1 a1 k1 iha =>
    intro dst h st wOut
    unfold checkBvRewriteB at h
    rw [Bool.or_eq_true] at h
    rcases h with hr | hc
    · exact checkBvRewriteRootB_sound hr st wOut
    · cases dst with
      | lshr w2 a2 k2 =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨rfl, rfl⟩, ha⟩ := hc
        show ((evalBv st a1).setWidth w1 >>> k1).setWidth wOut =
          ((evalBv st a2).setWidth w1 >>> k1).setWidth wOut
        rw [iha ha st w1]
      | _ => simp at hc
  | band w1 a1 b1 iha ihb =>
    intro dst h st wOut
    unfold checkBvRewriteB at h
    rw [Bool.or_eq_true] at h
    rcases h with hr | hc
    · exact checkBvRewriteRootB_sound hr st wOut
    · cases dst with
      | band w2 a2 b2 =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
        obtain ⟨rfl, ⟨ha, rfl⟩ | ⟨rfl, hb⟩⟩ := hc
        · show ((evalBv st a1).setWidth w1 &&& (evalBv st b1).setWidth w1).setWidth wOut =
            ((evalBv st a2).setWidth w1 &&& (evalBv st b1).setWidth w1).setWidth wOut
          rw [iha ha st w1]
        · show ((evalBv st a1).setWidth w1 &&& (evalBv st b1).setWidth w1).setWidth wOut =
            ((evalBv st a1).setWidth w1 &&& (evalBv st b2).setWidth w1).setWidth wOut
          rw [ihb hb st w1]
      | _ => simp at hc
  | zext sw1 dw1 a1 iha =>
    intro dst h st wOut
    unfold checkBvRewriteB at h
    rw [Bool.or_eq_true] at h
    rcases h with hr | hc
    · exact checkBvRewriteRootB_sound hr st wOut
    · cases dst with
      | zext sw2 dw2 a2 =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨rfl, rfl⟩, ha⟩ := hc
        show (((evalBv st a1).setWidth sw1).setWidth dw1).setWidth wOut =
          (((evalBv st a2).setWidth sw1).setWidth dw1).setWidth wOut
        rw [iha ha st sw1]
      | _ => simp at hc
  | trunc sw1 dw1 a1 iha =>
    intro dst h st wOut
    unfold checkBvRewriteB at h
    rw [Bool.or_eq_true] at h
    rcases h with hr | hc
    · exact checkBvRewriteRootB_sound hr st wOut
    · cases dst with
      | trunc sw2 dw2 a2 =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨rfl, rfl⟩, ha⟩ := hc
        show (((evalBv st a1).setWidth sw1).setWidth dw1).setWidth wOut =
          (((evalBv st a2).setWidth sw1).setWidth dw1).setWidth wOut
        rw [iha ha st sw1]
      | _ => simp at hc

private theorem checkBvListRewriteB_sound {rule : RewriteRuleId} {wit : RewriteWitness} :
    ∀ {xs1 xs2 : List OptBvExpr} (st : OptState),
      checkBvListRewriteB rule wit xs1 xs2 = true →
      xs1.map (fun e => (evalBv st e).setWidth 32) =
        xs2.map (fun e => (evalBv st e).setWidth 32)
  | [], [], _, h => by simp [checkBvListRewriteB] at h
  | x1 :: r1, x2 :: r2, st, h => by
    unfold checkBvListRewriteB at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨hx, rfl⟩ | ⟨rfl, hr⟩
    · simp only [List.map_cons, checkBvRewriteB_sound hx st 32]
    · simp only [List.map_cons, checkBvListRewriteB_sound st hr]
  | [], _ :: _, _, h => by simp [checkBvListRewriteB] at h
  | _ :: _, [], _, h => by simp [checkBvListRewriteB] at h

private theorem checkBvPairListRewriteB_sound {rule : RewriteRuleId} {wit : RewriteWitness} :
    ∀ {xs1 xs2 : List (OptBvExpr × OptBvExpr)} (st : OptState),
      checkBvPairListRewriteB rule wit xs1 xs2 = true →
      xs1.map (fun (a, b) => ((evalBv st a).setWidth 32, (evalBv st b).setWidth 32)) =
        xs2.map (fun (a, b) => ((evalBv st a).setWidth 32, (evalBv st b).setWidth 32))
  | [], [], _, h => by simp [checkBvPairListRewriteB] at h
  | (a1, b1) :: r1, (a2, b2) :: r2, st, h => by
    unfold checkBvPairListRewriteB at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨ha, rfl⟩ | ⟨rfl, hb⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, hr⟩
    · simp only [List.map_cons, checkBvRewriteB_sound ha st 32]
    · simp only [List.map_cons, checkBvRewriteB_sound hb st 32]
    · simp only [List.map_cons, checkBvPairListRewriteB_sound st hr]
  | [], _ :: _, _, h => by simp [checkBvPairListRewriteB] at h
  | _ :: _, [], _, h => by simp [checkBvPairListRewriteB] at h

private theorem evalFpEst_sound {o : FpOracle} {bounds : FpVarBounds} {fpIn : String → Rat}
    (ho : o.Sound) (hb : FpBoundsHold bounds fpIn) :
    ∀ {e : OptFpExpr} {est : DyEst},
      evalFpEst bounds e = some est →
      est.Holds (evalFp o fpIn e) (evalFpExact fpIn e)
  | .fvar name, est, h => by
    unfold evalFpEst lookupFpBound at h
    cases hf : bounds.find? (fun p => p.1 == name) with
    | none => simp [hf] at h
    | some p =>
      rcases p with ⟨n, lo, hi⟩
      simp only [hf] at h
      by_cases hle : lo.leB hi = true
      · simp only [hle, ↓reduceIte, Option.some.injEq] at h
        subst h
        have hmem := List.mem_of_find?_eq_some hf
        have hpred := List.find?_some hf
        have hn : n = name := beq_iff_eq.mp hpred
        subst hn
        obtain ⟨hlo, hhi⟩ := hb n lo hi hmem
        exact DyEst.var_sound hlo hhi
      · have hlef : lo.leB hi = false := by cases hb' : lo.leB hi <;> simp_all
        simp [hlef] at h
  | .fconst c, est, h => by
    simp only [evalFpEst, Option.some.injEq] at h
    subst h
    exact DyEst.const_sound c
  | .fadd fk ftz a b, est, h => by
    unfold evalFpEst at h
    cases ha : evalFpEst bounds a with
    | none => simp [ha] at h
    | some ea =>
      cases hb' : evalFpEst bounds b with
      | none => simp [ha, hb'] at h
      | some eb =>
        simp only [ha, hb', Option.some.injEq] at h
        subst h
        exact DyEst.round_sound
          (DyEst.add_sound (evalFpEst_sound ho hb ha) (evalFpEst_sound ho hb hb'))
          (Dy.unitRoundoff_nonneg fk) (Dy.appleRoundEta_nonneg fk ftz)
          (ho.1 fk ftz _)
  | .fmul fk ftz a b, est, h => by
    unfold evalFpEst at h
    cases ha : evalFpEst bounds a with
    | none => simp [ha] at h
    | some ea =>
      cases hb' : evalFpEst bounds b with
      | none => simp [ha, hb'] at h
      | some eb =>
        simp only [ha, hb', Option.some.injEq] at h
        subst h
        exact DyEst.round_sound
          (DyEst.mul_sound (evalFpEst_sound ho hb ha) (evalFpEst_sound ho hb hb'))
          (Dy.unitRoundoff_nonneg fk) (Dy.appleRoundEta_nonneg fk ftz)
          (ho.1 fk ftz _)
  | .ffma fk ftz a b c, est, h => by
    unfold evalFpEst at h
    cases ha : evalFpEst bounds a with
    | none => simp [ha] at h
    | some ea =>
      cases hb' : evalFpEst bounds b with
      | none => simp [ha, hb'] at h
      | some eb =>
        cases hc : evalFpEst bounds c with
        | none => simp [ha, hb', hc] at h
        | some ec =>
          simp only [ha, hb', hc, Option.some.injEq] at h
          subst h
          exact DyEst.fmaRoundFmt_sound
            (DyEst.fma_sound (evalFpEst_sound ho hb ha) (evalFpEst_sound ho hb hb')
              (evalFpEst_sound ho hb hc))
            (ho.2 fk ftz _ _ _)

private theorem checkFmaContractionExprB_sound {o : FpOracle} {bounds : FpVarBounds}
    {fpIn : String → Rat} {eps : Dy} {src dst : OptFpExpr}
    (ho : o.Sound) (hb : FpBoundsHold bounds fpIn)
    (h : checkFmaContractionExprB bounds eps src dst = true) :
    0 ≤ eps.toRat ∧ (evalFp o fpIn dst - evalFp o fpIn src).abs ≤ eps.toRat := by
  cases src with
  | fadd fk1 ftz1 ab c =>
    cases ab with
    | fmul fk2 ftz2 a b =>
      cases dst with
      | ffma fk3 ftz3 a' b' c' =>
        unfold checkFmaContractionExprB at h
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hEst⟩ := h
        cases hS : evalFpEst bounds (.fadd fk1 ftz1 (.fmul fk1 ftz1 a b) c) with
        | none => simp [hS] at hEst
        | some eSrc =>
          cases hD : evalFpEst bounds (.ffma fk1 ftz1 a b c) with
          | none => simp [hS, hD] at hEst
          | some eDst =>
            simp only [hS, hD] at hEst
            have hsH := evalFpEst_sound ho hb hS
            have hdH := evalFpEst_sound ho hb hD
            have hErrS := DyEst.err_le_totalErr hsH
            have hErrD := DyEst.err_le_totalErr hdH
            have hExEq : evalFpExact fpIn (.fadd fk1 ftz1 (.fmul fk1 ftz1 a b) c) =
                evalFpExact fpIn (.ffma fk1 ftz1 a b c) := rfl
            rw [hExEq] at hErrS
            have hLe := Dy.leB_sound hEst
            rw [Dy.add_toRat] at hLe
            have htri := rat_abs_sub_le'
              (evalFp o fpIn (.ffma fk1 ftz1 a b c))
              (evalFpExact fpIn (.ffma fk1 ftz1 a b c))
              (evalFp o fpIn (.fadd fk1 ftz1 (.fmul fk1 ftz1 a b) c))
            rw [rat_abs_symm' (evalFpExact fpIn (.ffma fk1 ftz1 a b c))] at htri
            have hDiff : (evalFp o fpIn (.ffma fk1 ftz1 a b c) -
                evalFp o fpIn (.fadd fk1 ftz1 (.fmul fk1 ftz1 a b) c)).abs ≤ eps.toRat := by
              grind
            exact ⟨Rat.le_trans Rat.abs_nonneg hDiff, hDiff⟩
      | _ => simp [checkFmaContractionExprB] at h
    | _ => simp [checkFmaContractionExprB] at h
  | _ => simp [checkFmaContractionExprB] at h

mutual
/-- `StatesWithinErr eps` is a full congruence under executing any statement `s`. -/
private theorem evalStmt_congr (o : FpOracle) (fpIn : String → Rat) (eps : Rat) :
    ∀ (s : OptStmt) {s1 s2 : OptState},
      StatesWithinErr eps s1 s2 →
      StatesWithinErr eps (evalStmt o fpIn s1 s) (evalStmt o fpIn s2 s)
  | .nop, _, _, h => h
  | .bvAssign dst w expr, s1, s2, h => by
    rcases h with ⟨heps, hbv, hmem, hdrf, hep, hfp⟩
    simp only [evalStmt]
    have hev := evalBv_eq_of_bvReg_eq hbv expr
    exact ⟨heps, by rw [hbv, hev], hmem, hdrf, hep, hfp⟩
  | .fpAssign dst expr, s1, s2, h => by
    rcases h with ⟨heps, hbv, hmem, hdrf, hep, hfp⟩
    simp only [evalStmt]
    refine ⟨heps, hbv, hmem, hdrf, hep, fun name => ?_⟩
    unfold setFpOut
    by_cases hn : name = dst
    · subst hn
      simp only [beq_self_eq_true, ↓reduceIte, Rat.abs]
      grind
    · have hbf : (name == dst) = false := beq_false_of_ne hn
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      exact hfp name
  | .store ptr val, s1, s2, h => by
    rcases h with ⟨heps, hbv, hmem, hdrf, hep, hfp⟩
    simp only [evalStmt]
    have hev := evalBv_eq_of_bvReg_eq hbv val
    have hp := evalAddr_eq_of_bvReg_eq hbv ptr
    exact ⟨heps, hbv, by rw [hmem, hp, hev], hdrf, hep, hfp⟩
  | .load dst ptr, s1, s2, h => by
    rcases h with ⟨heps, hbv, hmem, hdrf, hep, hfp⟩
    simp only [evalStmt]
    have hp := evalAddr_eq_of_bvReg_eq hbv ptr
    exact ⟨heps, by rw [hbv, hmem, hp], hmem, hdrf, hep, hfp⟩
  | .reduceAssign dst op init elems mode, s1, s2, h => by
    rcases h with ⟨heps, hbv, hmem, hdrf, hep, hfp⟩
    simp only [evalStmt]
    have hi := evalBv_eq_of_bvReg_eq hbv init
    have hel : elems.map (fun e => (evalBv s1 e).setWidth 32) =
        elems.map (fun e => (evalBv s2 e).setWidth 32) := by
      apply List.map_congr_left
      intro e _; rw [evalBv_eq_of_bvReg_eq hbv e]
    exact ⟨heps, by rw [hbv, hi, hel], hmem, hdrf, hep, hfp⟩
  | .barrierRegion e1 b e2, s1, s2, h => by
    rcases h with ⟨heps, hbv, hmem, hdrf, hep, hfp⟩
    simp only [evalStmt]
    exact ⟨heps, hbv, hmem, by rw [hdrf], by rw [hep], hfp⟩
  | .affineLoop dst init steps k, s1, s2, h => by
    rcases h with ⟨heps, hbv, hmem, hdrf, hep, hfp⟩
    simp only [evalStmt]
    have hi := evalBv_eq_of_bvReg_eq hbv init
    have hst : steps.map (fun (a, b) => ((evalBv s1 a).setWidth 32, (evalBv s1 b).setWidth 32)) =
        steps.map (fun (a, b) => ((evalBv s2 a).setWidth 32, (evalBv s2 b).setWidth 32)) := by
      apply List.map_congr_left
      intro p _
      rcases p with ⟨a, b⟩
      simp only [evalBv_eq_of_bvReg_eq hbv a, evalBv_eq_of_bvReg_eq hbv b]
    exact ⟨heps, by rw [hbv, hi, hst], hmem, hdrf, hep, hfp⟩
  | .block ss, _, _, h => evalStmtList_congr o fpIn eps ss h

private theorem evalStmtList_congr (o : FpOracle) (fpIn : String → Rat) (eps : Rat) :
    ∀ (ss : List OptStmt) {s1 s2 : OptState},
      StatesWithinErr eps s1 s2 →
      StatesWithinErr eps (evalStmtList o fpIn s1 ss) (evalStmtList o fpIn s2 ss)
  | [], _, _, h => h
  | s :: rest, _, _, h =>
    evalStmtList_congr o fpIn eps rest (evalStmt_congr o fpIn eps s h)
end

private theorem evalReduce32_bvAdd_mode_eq (m1 m2 : ReduceMode) (init : BitVec 32)
    (xs : List (BitVec 32)) :
    evalReduce32 .bvAdd m1 init xs = evalReduce32 .bvAdd m2 init xs := by
  have hTree : evalReduce32 .bvAdd .tree init xs = evalReduce32 .bvAdd .seq init xs :=
    treeReductionReassoc_sound (bvSemiringLaw 32) init xs
  have hShuf : evalReduce32 .bvAdd .simdShuffle init xs = evalReduce32 .bvAdd .seq init xs :=
    simdShuffleReduction_sound (bvCommSemiringLaw 32) init xs
  cases m1 <;> cases m2 <;> simp only [hTree, hShuf]

private theorem checkStmtBvRootB_sound {o : FpOracle} {fpIn : String → Rat}
    {rule : RewriteRuleId} {wit : RewriteWitness} {src dst : OptStmt} (st : OptState)
    (h : checkStmtBvRootB rule wit src dst = true) :
    evalStmt o fpIn st src = evalStmt o fpIn st dst := by
  cases src <;> cases dst <;> simp [checkStmtBvRootB] at h
  · obtain ⟨⟨rfl, rfl⟩, he⟩ := h
    simp only [evalStmt, checkBvRewriteB_sound he st _]
  · obtain ⟨rfl, he⟩ := h
    simp only [evalStmt, checkBvRewriteB_sound he st 32]
  · obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, ⟨hi, rfl⟩ | ⟨rfl, hxs⟩⟩ := h
    · simp only [evalStmt, checkBvRewriteB_sound hi st 32]
    · simp only [evalStmt, checkBvListRewriteB_sound st hxs]
  · obtain ⟨⟨rfl, rfl⟩, ⟨hi, rfl⟩ | ⟨rfl, hst⟩⟩ := h
    · simp only [evalStmt, checkBvRewriteB_sound hi st 32]
    · simp only [evalStmt, checkBvPairListRewriteB_sound st hst]

private theorem checkStmtRewriteRootB_sound {o : FpOracle} {bounds : FpVarBounds}
    {fpIn : String → Rat} (ho : o.Sound) (hb : FpBoundsHold bounds fpIn)
    {rule : RewriteRuleId} {wit : RewriteWitness} {src dst : OptStmt} (st : OptState)
    (h : checkStmtRewriteRootB bounds rule wit src dst = true) :
    StatesWithinErr (stepErrorBound { rule, witness := wit, src, dst }).toRat
      (evalStmt o fpIn st src) (evalStmt o fpIn st dst) := by
  cases rule with
  | mulPow2ToShl =>
    simp only [stepErrorBound, Dy.zero_toRat]
    exact StatesWithinErr.of_eq (checkStmtBvRootB_sound st h)
  | udivPow2ToLshr =>
    simp only [stepErrorBound, Dy.zero_toRat]
    exact StatesWithinErr.of_eq (checkStmtBvRootB_sound st h)
  | uremPow2ToAnd =>
    simp only [stepErrorBound, Dy.zero_toRat]
    exact StatesWithinErr.of_eq (checkStmtBvRootB_sound st h)
  | fastDivmod32 =>
    simp only [stepErrorBound, Dy.zero_toRat]
    exact StatesWithinErr.of_eq (checkStmtBvRootB_sound st h)
  | fmaContraction =>
    cases wit with
    | fmaEps eps =>
      cases src <;> cases dst <;> simp [checkStmtRewriteRootB] at h
      rename_i d1 e1 d2 e2
      obtain ⟨rfl, hfma⟩ := h
      obtain ⟨hepsNN, hdiff⟩ := checkFmaContractionExprB_sound ho hb hfma
      simp only [stepErrorBound, evalStmt]
      refine ⟨hepsNN, rfl, rfl, rfl, rfl, fun name => ?_⟩
      unfold setFpOut
      by_cases hn : name = d1
      · subst hn
        simp only [beq_self_eq_true, ↓reduceIte]
        exact hdiff
      · have hbf : (name == d1) = false := beq_false_of_ne hn
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, Rat.abs]
        grind
    | _ => simp [checkStmtRewriteRootB] at h
  | treeReductionReassoc =>
    simp only [stepErrorBound, Dy.zero_toRat]
    apply StatesWithinErr.of_eq
    cases wit <;> cases src <;> cases dst <;> simp [checkStmtRewriteRootB] at h
    rename_i d1 op1 i1 xs1 m1 d2 op2 i2 xs2 m2
    cases op1 <;> cases op2 <;> simp at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    simp only [evalStmt, evalReduce32_bvAdd_mode_eq m1 m2]
  | redundantBarrierElim =>
    simp only [stepErrorBound, Dy.zero_toRat]
    apply StatesWithinErr.of_eq
    cases wit <;> cases src <;> cases dst <;> simp [checkStmtRewriteRootB] at h
    rename_i e1 b1 e2 e1' b2 e2'
    cases b1 <;> cases b2 <;> simp at h
    obtain ⟨⟨rfl, rfl⟩, hred⟩ := h
    exact (redundantBarrierElim_sound o fpIn st hred).2
  | deadStoreElim =>
    simp only [stepErrorBound, Dy.zero_toRat]
    apply StatesWithinErr.of_eq
    cases wit <;> cases src <;> cases dst <;> simp [checkStmtRewriteRootB] at h
    rename_i ss1 ss2
    simp only [evalStmt]
    exact deadStoreElim_sound o fpIn st h
  | loopUnrollK =>
    simp only [stepErrorBound, Dy.zero_toRat]
    apply StatesWithinErr.of_eq
    cases wit <;> cases src <;> cases dst <;> simp [checkStmtRewriteRootB] at h
    rename_i k d1 i1 st1 k1 d2 i2 st2 k2
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, _⟩, _⟩ := h
    simp only [evalStmt]
    have hEq1 : (if k1 ≤ 1 then runAffineLoop (bvSemiringOps 32)
        (st1.map fun x => ((evalBv st x.1).setWidth 32, (evalBv st x.2).setWidth 32))
        ((evalBv st i1).setWidth 32)
      else runAffineLoopUnrolledK (bvSemiringOps 32) k1
        (st1.map fun x => ((evalBv st x.1).setWidth 32, (evalBv st x.2).setWidth 32))
        ((evalBv st i1).setWidth 32)) =
      runAffineLoop (bvSemiringOps 32)
        (st1.map fun x => ((evalBv st x.1).setWidth 32, (evalBv st x.2).setWidth 32))
        ((evalBv st i1).setWidth 32) := by
      split
      · rfl
      · exact loopUnrollK_sound (bvSemiringLaw 32) k1 _ _
    have hEq2 : (if k ≤ 1 then runAffineLoop (bvSemiringOps 32)
        (st1.map fun x => ((evalBv st x.1).setWidth 32, (evalBv st x.2).setWidth 32))
        ((evalBv st i1).setWidth 32)
      else runAffineLoopUnrolledK (bvSemiringOps 32) k
        (st1.map fun x => ((evalBv st x.1).setWidth 32, (evalBv st x.2).setWidth 32))
        ((evalBv st i1).setWidth 32)) =
      runAffineLoop (bvSemiringOps 32)
        (st1.map fun x => ((evalBv st x.1).setWidth 32, (evalBv st x.2).setWidth 32))
        ((evalBv st i1).setWidth 32) := by
      split
      · rfl
      · exact loopUnrollK_sound (bvSemiringLaw 32) k _ _
    rw [hEq1, hEq2]

mutual
private theorem checkStmtRewriteB_sound {o : FpOracle} {bounds : FpVarBounds}
    {fpIn : String → Rat} (ho : o.Sound) (hb : FpBoundsHold bounds fpIn)
    (rule : RewriteRuleId) (wit : RewriteWitness) :
    ∀ (src dst : OptStmt) (st : OptState),
      checkStmtRewriteB bounds rule wit src dst = true →
      StatesWithinErr (stepErrorBound { rule, witness := wit, src, dst }).toRat
        (evalStmt o fpIn st src) (evalStmt o fpIn st dst)
  | src, dst, st, h => by
    unfold checkStmtRewriteB at h
    rw [Bool.or_eq_true] at h
    rcases h with hRoot | hCong
    · exact checkStmtRewriteRootB_sound ho hb st hRoot
    · cases src with
      | block ss1 =>
        cases dst with
        | block ss2 =>
          simp only [evalStmt]
          exact checkBlockCongruenceB_sound ho hb rule wit ss1 ss2 st hCong
        | _ => simp at hCong
      | _ => simp at hCong

private theorem checkBlockCongruenceB_sound {o : FpOracle} {bounds : FpVarBounds}
    {fpIn : String → Rat} (ho : o.Sound) (hb : FpBoundsHold bounds fpIn)
    (rule : RewriteRuleId) (wit : RewriteWitness) :
    ∀ (ss1 ss2 : List OptStmt) (st : OptState),
      checkBlockCongruenceB bounds rule wit ss1 ss2 = true →
      StatesWithinErr (stepErrorBound { rule, witness := wit, src := .nop, dst := .nop }).toRat
        (evalStmtList o fpIn st ss1) (evalStmtList o fpIn st ss2)
  | [], [], _, h => by simp [checkBlockCongruenceB] at h
  | [], _ :: _, _, h => by simp [checkBlockCongruenceB] at h
  | _ :: _, [], _, h => by simp [checkBlockCongruenceB] at h
  | s1 :: r1, s2 :: r2, st, h => by
    unfold checkBlockCongruenceB at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨hs, rfl⟩ | ⟨rfl, hr⟩
    · have hHead := checkStmtRewriteB_sound ho hb rule wit s1 s2 st hs
      have hErrEq : stepErrorBound { rule, witness := wit, src := s1, dst := s2 } =
          stepErrorBound { rule, witness := wit, src := .nop, dst := .nop } := rfl
      rw [hErrEq] at hHead
      exact evalStmtList_congr o fpIn _ r1 hHead
    · exact checkBlockCongruenceB_sound ho hb rule wit r1 r2 (evalStmt o fpIn st s1) hr
end

/-- **Single-step soundness theorem (`checkRewriteStepB_sound`)**: any step passing
`checkRewriteStepB` preserves bit-exact integer/memory/DRF/epoch semantics and bounds
floating-point output divergence by `(stepErrorBound step).toRat`. -/
theorem checkRewriteStepB_sound {o : FpOracle} {bounds : FpVarBounds} {fpIn : String → Rat}
    (ho : o.Sound) (hb : FpBoundsHold bounds fpIn)
    (step : RewriteStep) (st : OptState)
    (h : checkRewriteStepB bounds step = true) :
    StatesWithinErr (stepErrorBound step).toRat
      (evalStmt o fpIn st step.src) (evalStmt o fpIn st step.dst) :=
  checkStmtRewriteB_sound ho hb step.rule step.witness step.src step.dst st h

private theorem foldl_stepErrorBound_toRat (steps : List RewriteStep) :
    ∀ (acc : Dy),
      (steps.foldl (fun a s => a.add (stepErrorBound s)) acc).toRat =
        acc.toRat + (steps.foldl (fun a s => a.add (stepErrorBound s)) Dy.zero).toRat := by
  induction steps with
  | nil =>
    intro acc
    simp only [List.foldl_nil, Dy.zero_toRat]
    grind
  | cons st rest ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [ih (acc.add (stepErrorBound st)), ih (Dy.zero.add (stepErrorBound st))]
    simp only [Dy.add_toRat, Dy.zero_toRat]
    grind

private theorem checkStepChainB_sound {o : FpOracle} {bounds : FpVarBounds} {fpIn : String → Rat}
    (ho : o.Sound) (hb : FpBoundsHold bounds fpIn) :
    ∀ (steps : List RewriteStep) (cur target : OptStmt) (st : OptState),
      checkStepChainB bounds cur steps target = true →
      StatesWithinErr
        (steps.foldl (fun acc s => acc.add (stepErrorBound s)) Dy.zero).toRat
        (evalStmt o fpIn st cur) (evalStmt o fpIn st target)
  | [], cur, target, st, h => by
    simp only [checkStepChainB, beq_iff_eq] at h
    subst h
    simpa [List.foldl_nil, Dy.zero_toRat] using StatesWithinErr.refl (evalStmt o fpIn st cur)
  | step :: rest, cur, target, st, h => by
    simp only [checkStepChainB, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, hStep⟩, hRest⟩ := h
    have h1 := checkRewriteStepB_sound ho hb step st hStep
    have h2 := checkStepChainB_sound ho hb rest step.dst target st hRest
    have hTrans := StatesWithinErr.trans h1 h2
    have hSum :
        ((step :: rest).foldl (fun acc s => acc.add (stepErrorBound s)) Dy.zero).toRat =
          (stepErrorBound step).toRat +
            (rest.foldl (fun acc s => acc.add (stepErrorBound s)) Dy.zero).toRat := by
      simp only [List.foldl_cons]
      rw [foldl_stepErrorBound_toRat rest (Dy.zero.add (stepErrorBound step))]
      simp only [Dy.add_toRat, Dy.zero_toRat]
      grind
    rw [hSum]
    exact hTrans

/-- **Compositional multi-step chain soundness theorem (`checkRewriteCertB_sound`)**:
if a multi-step optimization certificate `cert` passes `checkRewriteCertB cert = true`, then
for every sound Apple Silicon `FpOracle`, every input valuation satisfying `cert.fpBounds`, and
every initial state `st`:
* bitvector registers, memory, DRF status, and merged barrier epochs are **bit-exactly equal**, AND
* every floating-point output channel differs by at most `(totalErrorBound cert).toRat`. -/
theorem checkRewriteCertB_sound {o : FpOracle} {fpIn : String → Rat}
    (ho : o.Sound) (cert : RewriteCert) (hb : FpBoundsHold cert.fpBounds fpIn)
    (st : OptState) (hchk : checkRewriteCertB cert = true) :
    StatesWithinErr (totalErrorBound cert).toRat
      (evalStmt o fpIn st cert.src) (evalStmt o fpIn st cert.dst) :=
  checkStepChainB_sound ho hb cert.steps cert.src cert.dst st hchk

/-- **Exact-chain corollary (`checkRewriteCertB_exact_sound`)**: when a verified certificate
contains only exact optimization rules (`(totalErrorBound cert).toRat = 0`), the source and
transformed programs produce **propositionally identical** `OptState`s. -/
theorem checkRewriteCertB_exact_sound {o : FpOracle} {fpIn : String → Rat}
    (ho : o.Sound) (cert : RewriteCert) (hb : FpBoundsHold cert.fpBounds fpIn)
    (st : OptState) (hchk : checkRewriteCertB cert = true)
    (hexact : (totalErrorBound cert).toRat = 0) :
    evalStmt o fpIn st cert.src = evalStmt o fpIn st cert.dst := by
  have h := checkRewriteCertB_sound ho cert hb st hchk
  rw [hexact] at h
  exact StatesWithinErr.eq_of_zero h

/-! ## Section 7: JSON Serializer & Fuel-Bounded Parser (Zero `partial def`) -/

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
