import Lean.Data.Json
import AIRLean.Taint.TaintNI

/-!
# `TaintNI`-Backed Constant-Time Checker with Lean-Verified 2-Run Relational Witnesses

Strictly separates static secret-taint leads (`SUSPECT` ONLY — NEVER `DEFINITE`!) from
Lean-verified concrete 2-run relational witnesses `(s1, s2)` that agree on ALL public inputs
(`AIRLean.TaintNI.LowEq`) and differ ONLY on `--secret-buf` allocations, yet diverge on:

1. **Branch target (`ct-branch-leak`)**: two public-agreeing runs execute different branch
   outcomes `(pc, t1)` vs `(pc, t2)` with `t1 ≠ t2`.
2. **Memory address (`ct-addr-leak`)**: two public-agreeing runs access different addresses
   `(pc, a1, o1)` vs `(pc, a2, o2)` with `(a1, o1) ≠ (a2, o2)`.
3. **Post-compiler `select`-to-branch regression (`ct-select-regression`)**: source shader used a
   constant-time `select`, compiled AIR lowered it to a conditional branch on secret data, AND a
   verified 2-run relational witness exhibits branch divergence.

## Headline Theorems
* `taintOnly_never_definite` -- a static secret-taint lead without a verified 2-run relational
  witness NEVER emits `DEFINITE` (zero false positives by design!).
* `twoRunWitness_branchLeak_sound` -- if `checkBranchLeakWitnessB w = some (pc, t1, t2)`, then
  `TaintNI.LowEq (secretTaint w.secretBufs) w.state1 w.state2` holds (exact agreement on EVERY
  public register and non-secret buffer byte) AND `w.obs1.branchTrace ≠ w.obs2.branchTrace` with
  `t1 ≠ t2` at the exact same trace step.
* `twoRunWitness_addrLeak_sound` -- if `checkAddrLeakWitnessB w = some (pc, a1, o1, a2, o2)`, then
  `TaintNI.LowEq (secretTaint w.secretBufs) w.state1 w.state2` holds AND
  `w.obs1.addrTrace ≠ w.obs2.addrTrace` with `(a1, o1) ≠ (a2, o2)` at the exact same trace step.
* `selectRegression_sound` -- if `checkSelectRegressionB w = true`, then `sourceHasSelect = true`,
  `airHasCondBrOnSecret = true`, `TaintNI.LowEq`, and `branchTrace` diverges.

All definitions are total (0 `partial def`, 0 `sorry`, standard 3 axioms only).
-/

namespace AIRLean.Taint.ConstTimeCheck

open Lean (Json)
open AIRLean.TaintNI

/-- Finding tier for constant-time analysis. -/
inductive CtFindingTier where
  | suspect
  | definite
  deriving Repr, DecidableEq, Inhabited

/-- Constant-time leak classification. -/
inductive CtKind where
  | ctBranchLeak
  | ctAddrLeak
  | ctSelectRegression
  deriving Repr, DecidableEq, Inhabited

/-- Static taint-only candidate lead (NEVER promoted to `DEFINITE` without a 2-run witness!). -/
structure CtStaticLead where
  kernel     : String := ""
  line       : Nat := 0
  kind       : CtKind
  taintedReg : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- Observable microarchitectural trace of one concrete run:
* `branchTrace`: sequence of `(pc, taken)` conditional branch outcomes
* `addrTrace`: sequence of `(pc, alloc, offset)` memory access addresses. -/
structure CtRunObs where
  branchTrace : List (Nat × Bool) := []
  addrTrace   : List (Nat × Nat × Int) := []
  deriving Repr, DecidableEq, Inhabited

/-- Concrete 2-run relational witness:
* `secretBufs`: buffer allocation indices marked secret via `--secret-buf`
* `regs1`, `regs2`: initial register maps (default 0)
* `mem1`, `mem2`: initial memory maps `(alloc, offset, value)` (default 0)
* `obs1`, `obs2`: concrete observable branch and memory-address traces of the two runs. -/
structure CtTwoRunWitness where
  kernel     : String := ""
  secretBufs : List Nat
  regs1      : List (Nat × Int) := []
  regs2      : List (Nat × Int) := []
  mem1       : List (Nat × Int × Int) := []
  mem2       : List (Nat × Int × Int) := []
  obs1       : CtRunObs
  obs2       : CtRunObs
  deriving Repr, DecidableEq, Inhabited

/-- Lookup register `r` in an association list (default 0). -/
def lookupReg (rs : List (Nat × Int)) (r : Nat) : Int :=
  match rs.find? (fun p => p.1 == r) with
  | some (_, v) => v
  | none => 0

/-- Lookup memory cell `(b, o)` in an association list (default 0). -/
def lookupMem (ms : List (Nat × Int × Int)) (b : Nat) (o : Int) : Int :=
  match ms.find? (fun p => p.1 == b && p.2.1 == o) with
  | some (_, _, v) => v
  | none => 0

/-- Materialize a `TaintNI.St` from finite initial register and memory tables. -/
def toTaintState (rs : List (Nat × Int)) (ms : List (Nat × Int × Int)) : TaintNI.St where
  reg := lookupReg rs
  mem := lookupMem ms

/-- Initial state of run 1 as `AIRLean.TaintNI.St`. -/
def CtTwoRunWitness.state1 (w : CtTwoRunWitness) : TaintNI.St :=
  toTaintState w.regs1 w.mem1

/-- Initial state of run 2 as `AIRLean.TaintNI.St`. -/
def CtTwoRunWitness.state2 (w : CtTwoRunWitness) : TaintNI.St :=
  toTaintState w.regs2 w.mem2

/-- `TaintNI.Tn` marking ONLY allocations in `secretBufs` as tainted (high/secret); all initial
registers and all non-secret allocations are public (`false`). -/
def secretTaint (secretBufs : List Nat) : TaintNI.Tn where
  reg _ := false
  mem b _ := secretBufs.contains b

/-- Filter a memory association list down to public (non-secret) entries. -/
def publicMemEntries (secretBufs : List Nat) (ms : List (Nat × Int × Int)) :
    List (Nat × Int × Int) :=
  ms.filter fun p => !secretBufs.contains p.1

/-- Executable public-input agreement check:
1. `w.regs1 == w.regs2` (exact agreement on all initial registers), AND
2. `publicMemEntries w.secretBufs w.mem1 == publicMemEntries w.secretBufs w.mem2`
   (exact agreement on every public memory entry; only `--secret-buf` cells may differ!). -/
def checkPublicAgreeB (w : CtTwoRunWitness) : Bool :=
  (w.regs1 == w.regs2) &&
  (publicMemEntries w.secretBufs w.mem1 == publicMemEntries w.secretBufs w.mem2)

/-- Find the first step where `b1` and `b2` execute the same branch `pc` with opposite outcomes. -/
def findBranchDiv : List (Nat × Bool) → List (Nat × Bool) → Option (Nat × Bool × Bool)
  | (pc1, t1) :: r1, (pc2, t2) :: r2 =>
    if pc1 == pc2 && t1 != t2 then some (pc1, t1, t2)
    else findBranchDiv r1 r2
  | _, _ => none

/-- Find the first step where `a1` and `a2` execute the same access `pc` at different addresses. -/
def findAddrDiv :
    List (Nat × Nat × Int) → List (Nat × Nat × Int) → Option (Nat × Nat × Int × Nat × Int)
  | (pc1, al1, o1) :: r1, (pc2, al2, o2) :: r2 =>
    if pc1 == pc2 && (al1 != al2 || o1 != o2) then some (pc1, al1, o1, al2, o2)
    else findAddrDiv r1 r2
  | _, _ => none

/-- **Lean-Verified 2-Run Branch-Leak Witness Checker (`ct-branch-leak`)**. -/
def checkBranchLeakWitnessB (w : CtTwoRunWitness) : Option (Nat × Bool × Bool) :=
  if checkPublicAgreeB w then findBranchDiv w.obs1.branchTrace w.obs2.branchTrace
  else none

/-- **Lean-Verified 2-Run Address-Leak Witness Checker (`ct-addr-leak`)**. -/
def checkAddrLeakWitnessB (w : CtTwoRunWitness) : Option (Nat × Nat × Int × Nat × Int) :=
  if checkPublicAgreeB w then findAddrDiv w.obs1.addrTrace w.obs2.addrTrace
  else none

/-- Witness for post-compiler `select`-to-branch constant-time regression (`ct-select-regression`):
source used a branchless `select`, AIR lowered it to a conditional branch on secret data, and a
2-run relational witness exhibits concrete branch divergence. -/
structure SelectRegressionWitness where
  sourceHasSelect      : Bool
  airHasCondBrOnSecret : Bool
  pc                   : Nat
  twoRun               : CtTwoRunWitness
  deriving Repr, DecidableEq, Inhabited

/-- Verify a post-compiler `select`-to-branch constant-time regression witness. -/
def checkSelectRegressionB (w : SelectRegressionWitness) : Bool :=
  w.sourceHasSelect &&
  w.airHasCondBrOnSecret &&
  (checkBranchLeakWitnessB w.twoRun).isSome

/-- Unified constant-time tier classifier:
* Verified 2-run branch leak witness => `some (.definite, .ctBranchLeak)`
* Verified 2-run addr leak witness => `some (.definite, .ctAddrLeak)`
* Static taint lead alone (no verified 2-run witness) => `some (.suspect, lead.kind)` (NEVER `.definite`!). -/
def classifyCtFinding (staticLead : Option CtStaticLead) (wit : Option CtTwoRunWitness) :
    Option (CtFindingTier × CtKind) :=
  match wit with
  | some w =>
    if (checkBranchLeakWitnessB w).isSome then some (.definite, .ctBranchLeak)
    else if (checkAddrLeakWitnessB w).isSome then some (.definite, .ctAddrLeak)
    else
      match staticLead with
      | some lead => some (.suspect, lead.kind)
      | none => none
  | none =>
    match staticLead with
    | some lead => some (.suspect, lead.kind)
    | none => none

/-! ## Headline Theorems -/

/-- **Headline Theorem 1 (`taintOnly_never_definite`)**:
a static secret-taint lead without a verified 2-run relational witness NEVER produces `DEFINITE`. -/
theorem taintOnly_never_definite (lead : CtStaticLead) (k : CtKind) :
    classifyCtFinding (some lead) none ≠ some (.definite, k) := by
  simp [classifyCtFinding]

private theorem find?_public_eq_filter (secretBufs : List Nat) (b : Nat) (o : Int)
    (hpub : secretBufs.contains b = false) :
    ∀ (ms : List (Nat × Int × Int)),
      ms.find? (fun p => p.1 == b && p.2.1 == o) =
      (publicMemEntries secretBufs ms).find? (fun p => p.1 == b && p.2.1 == o)
  | [] => rfl
  | p :: rest => by
    unfold publicMemEntries
    simp only [List.filter_cons]
    by_cases hmatch : (p.1 == b && p.2.1 == o) = true
    · have hp1 : p.1 = b := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
        exact hmatch.1
      have hnotSec : (!secretBufs.contains p.1) = true := by
        rw [hp1, hpub]; rfl
      simp only [hnotSec, ↓reduceIte, List.find?, hmatch]
    · have hfalse : (p.1 == b && p.2.1 == o) = false := Bool.eq_false_iff.mpr hmatch
      by_cases hnotSec : (!secretBufs.contains p.1) = true
      · simp only [hnotSec, ↓reduceIte, List.find?, hfalse]
        exact find?_public_eq_filter secretBufs b o hpub rest
      · have hsec : (!secretBufs.contains p.1) = false := Bool.eq_false_iff.mpr hnotSec
        simp only [hsec, Bool.false_eq_true, ↓reduceIte, List.find?, hfalse]
        exact find?_public_eq_filter secretBufs b o hpub rest

private theorem checkPublicAgreeB_implies_lowEq (w : CtTwoRunWitness)
    (h : checkPublicAgreeB w = true) :
    TaintNI.LowEq (secretTaint w.secretBufs) w.state1 w.state2 := by
  unfold checkPublicAgreeB at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hregs, hpubMem⟩ := h
  constructor
  · intro r _
    simp only [CtTwoRunWitness.state1, CtTwoRunWitness.state2, toTaintState, hregs]
  · intro b o hpub
    simp only [secretTaint] at hpub
    simp only [CtTwoRunWitness.state1, CtTwoRunWitness.state2, toTaintState, lookupMem]
    rw [find?_public_eq_filter w.secretBufs b o hpub w.mem1,
      find?_public_eq_filter w.secretBufs b o hpub w.mem2, hpubMem]

private theorem findBranchDiv_sound :
    ∀ (b1 b2 : List (Nat × Bool)) {pc : Nat} {t1 t2 : Bool},
      findBranchDiv b1 b2 = some (pc, t1, t2) →
      t1 ≠ t2 ∧ ∃ idx : Nat, b1[idx]? = some (pc, t1) ∧ b2[idx]? = some (pc, t2)
  | [], _, _, _, _, h => by simp [findBranchDiv] at h
  | _ :: _, [], _, _, _, h => by simp [findBranchDiv] at h
  | (pc1, x1) :: r1, (pc2, x2) :: r2, pc, t1, t2, h => by
    unfold findBranchDiv at h
    split at h
    · rename_i hcond
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
      obtain ⟨rfl, hne⟩ := hcond
      exact ⟨hne, 0, rfl, rfl⟩
    · obtain ⟨hne, idx, h1, h2⟩ := findBranchDiv_sound r1 r2 h
      exact ⟨hne, idx + 1, h1, h2⟩

private theorem findAddrDiv_sound :
    ∀ (a1 a2 : List (Nat × Nat × Int)) {pc al1 al2 : Nat} {o1 o2 : Int},
      findAddrDiv a1 a2 = some (pc, al1, o1, al2, o2) →
      (al1 ≠ al2 ∨ o1 ≠ o2) ∧
      ∃ idx : Nat, a1[idx]? = some (pc, al1, o1) ∧ a2[idx]? = some (pc, al2, o2)
  | [], _, _, _, _, _, _, h => by simp [findAddrDiv] at h
  | _ :: _, [], _, _, _, _, _, h => by simp [findAddrDiv] at h
  | (pc1, b1, x1) :: r1, (pc2, b2, x2) :: r2, pc, al1, al2, o1, o2, h => by
    unfold findAddrDiv at h
    split at h
    · rename_i hcond
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne] at hcond
      obtain ⟨rfl, hne⟩ := hcond
      exact ⟨hne, 0, rfl, rfl⟩
    · obtain ⟨hne, idx, h1, h2⟩ := findAddrDiv_sound r1 r2 h
      exact ⟨hne, idx + 1, h1, h2⟩

/-- **Headline Theorem 2 (`twoRunWitness_branchLeak_sound`)**:
if `checkBranchLeakWitnessB w = some (pc, t1, t2)`, then:
1. `TaintNI.LowEq (secretTaint w.secretBufs) w.state1 w.state2` (exact agreement on ALL public
   registers and ALL non-secret memory bytes),
2. `t1 ≠ t2` and there exists a trace index `idx` where run 1 observes `(pc, t1)` and run 2
   observes `(pc, t2)`,
3. Therefore `w.obs1.branchTrace ≠ w.obs2.branchTrace` (verified `DEFINITE` `ct-branch-leak`). -/
theorem twoRunWitness_branchLeak_sound (w : CtTwoRunWitness)
    {pc : Nat} {t1 t2 : Bool}
    (h : checkBranchLeakWitnessB w = some (pc, t1, t2)) :
    TaintNI.LowEq (secretTaint w.secretBufs) w.state1 w.state2 ∧
    t1 ≠ t2 ∧
    (∃ idx : Nat, w.obs1.branchTrace[idx]? = some (pc, t1) ∧
      w.obs2.branchTrace[idx]? = some (pc, t2)) ∧
    w.obs1.branchTrace ≠ w.obs2.branchTrace := by
  unfold checkBranchLeakWitnessB at h
  split at h
  · rename_i hag
    have hlow := checkPublicAgreeB_implies_lowEq w hag
    obtain ⟨hne, idx, h1, h2⟩ := findBranchDiv_sound w.obs1.branchTrace w.obs2.branchTrace h
    refine ⟨hlow, hne, ⟨idx, h1, h2⟩, ?_⟩
    intro heq
    rw [heq] at h1
    rw [h1] at h2
    have hp := Option.some.inj h2
    exact hne (congrArg Prod.snd hp)
  · cases h

/-- **Headline Theorem 3 (`twoRunWitness_addrLeak_sound`)**:
if `checkAddrLeakWitnessB w = some (pc, a1, o1, a2, o2)`, then:
1. `TaintNI.LowEq (secretTaint w.secretBufs) w.state1 w.state2` (exact agreement on ALL public
   registers and ALL non-secret memory bytes),
2. `(a1 ≠ a2 ∨ o1 ≠ o2)` and there exists a trace index `idx` where run 1 accesses `(pc, a1, o1)`
   and run 2 accesses `(pc, a2, o2)`,
3. Therefore `w.obs1.addrTrace ≠ w.obs2.addrTrace` (verified `DEFINITE` `ct-addr-leak`). -/
theorem twoRunWitness_addrLeak_sound (w : CtTwoRunWitness)
    {pc a1 a2 : Nat} {o1 o2 : Int}
    (h : checkAddrLeakWitnessB w = some (pc, a1, o1, a2, o2)) :
    TaintNI.LowEq (secretTaint w.secretBufs) w.state1 w.state2 ∧
    (a1 ≠ a2 ∨ o1 ≠ o2) ∧
    (∃ idx : Nat, w.obs1.addrTrace[idx]? = some (pc, a1, o1) ∧
      w.obs2.addrTrace[idx]? = some (pc, a2, o2)) ∧
    w.obs1.addrTrace ≠ w.obs2.addrTrace := by
  unfold checkAddrLeakWitnessB at h
  split at h
  · rename_i hag
    have hlow := checkPublicAgreeB_implies_lowEq w hag
    obtain ⟨hne, idx, h1, h2⟩ := findAddrDiv_sound w.obs1.addrTrace w.obs2.addrTrace h
    refine ⟨hlow, hne, ⟨idx, h1, h2⟩, ?_⟩
    intro heq
    rw [heq] at h1
    rw [h1] at h2
    have hp := Option.some.inj h2
    have hp2 : (a1, o1) = (a2, o2) := congrArg Prod.snd hp
    rcases hne with ha | ho
    · exact ha (congrArg Prod.fst hp2)
    · exact ho (congrArg Prod.snd hp2)
  · cases h

/-- **Post-Compiler `select`-to-Branch Regression Soundness (`selectRegression_sound`)**. -/
theorem selectRegression_sound (w : SelectRegressionWitness)
    (h : checkSelectRegressionB w = true) :
    w.sourceHasSelect = true ∧
    w.airHasCondBrOnSecret = true ∧
    TaintNI.LowEq (secretTaint w.twoRun.secretBufs) w.twoRun.state1 w.twoRun.state2 ∧
    w.twoRun.obs1.branchTrace ≠ w.twoRun.obs2.branchTrace := by
  unfold checkSelectRegressionB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hsel, hbr⟩, hsome⟩ := h
  cases hchk : checkBranchLeakWitnessB w.twoRun with
  | none => rw [hchk] at hsome; cases hsome
  | some triple =>
    rcases triple with ⟨pc, t1, t2⟩
    have ⟨hlow, _, _, hdiv⟩ := twoRunWitness_branchLeak_sound w.twoRun hchk
    exact ⟨hsel, hbr, hlow, hdiv⟩

/-! ## JSON Serialization -/

def CtFindingTier.toString : CtFindingTier → String
  | .suspect => "suspect"
  | .definite => "definite"

def CtKind.toString : CtKind → String
  | .ctBranchLeak => "ct-branch-leak"
  | .ctAddrLeak => "ct-addr-leak"
  | .ctSelectRegression => "ct-select-regression"

def CtTwoRunWitness.toJson (w : CtTwoRunWitness) : Json :=
  Json.mkObj [
    ("kernel", Json.str w.kernel),
    ("secret_bufs", Json.arr (w.secretBufs.toArray.map fun (x : Nat) => Json.num x)),
    ("public_agree", Json.bool (checkPublicAgreeB w)),
    ("branch_leak", Json.bool (checkBranchLeakWitnessB w).isSome),
    ("addr_leak", Json.bool (checkAddrLeakWitnessB w).isSome)
  ]

end AIRLean.Taint.ConstTimeCheck
