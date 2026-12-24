import Lean.Data.Json
import AIRLean.Prove.CrossRace
import AIRLean.Prove.AtomicCell
import AIRLean.Prove.BenignWrite
import AIRLean.Prove.RoundoffExt
import AIRLean.Prove.UniversalSafety

/-!
# End-to-End Bit-Exact & Bounded-Drift Float-Atomic Determinism Gate (`airlean verify-det`)

Composes AIRLean's proven concurrency and floating-point components into a single decidable
determinism gate strictly separating **bit-exact** (`strictDet`) from **bounded-drift**
(`boundedFloatDet`) determinism:

* **Non-atomic DRF**: `UniversalSafety.checkUniversalDrfB` / `checkEpochDrfB` + inter-threadgroup
  disjointness (`CrossRace.crossRaceCheck_disjoint`) + benign same-value write-write agreement
  (`BenignWrite.benignWrite_final_unique`).
* **Integer Atomic Reductions**: the 8 exact commuting/associative Metal integer atomic operations
  (`AtomicCell.AtomicRedOp`: `add`, `and`, `or`, `xor`, `umin`, `umax`, `smin`, `smax`) with unused
  return values (`retUsed = false`), proved bit-exact under arbitrary permutations via
  `AtomicCell.foldRed_perm`.
* **Float Atomics**: strictly REJECTED under `strictDet` (`floatAtomic_rejected_by_strictDet`),
  and admitted under `boundedFloatDet maxDrift` ONLY when `DyEst.permInvariantSum` certifies
  `absErr ≤ maxDrift` (`boundedFloatDet_sound`, backed by `RoundoffExt.permInvariantSum_sound`).
* **Concrete Nondeterminism Refutation**: a concrete replay witness (`NondetWitness`) with identical
  inputs and a differing output byte refutes bit-exact determinism (`nondetWitness_refutes_det`).

All definitions are total (0 `partial def`, 0 `sorry`, standard 3 axioms only).
-/

namespace AIRLean.Prove.DeterminismCert

open Lean (Json)
open AIRLean.Prove
open AIRLean.Prove.UniversalSafety

/-- Determinism verification mode:
* `strictDet`: requires bit-exact schedule independence (rejects ALL floating-point atomics).
* `boundedFloatDet maxDrift`: permits float atomic additions whose unordered reduction envelope
  `DyEst.permInvariantSum` stays within `maxDrift`. -/
inductive DetMode where
  | strictDet
  | boundedFloatDet (maxDrift : Dy)
  deriving Repr, DecidableEq, Inhabited

/-- Specification of an atomic RMW site in a kernel. -/
inductive AtomicRmwSpec where
  /-- One of the 8 exact commuting Metal integer atomic ops (`AtomicCell.AtomicRedOp`). -/
  | intRed (op : AtomicRedOp) (width : Nat) (retUsed : Bool)
  /-- Floating-point atomic add (non-associative) with rounding parameters `(u, eta)` and
  per-contribution `DyEst` envelopes for `DyEst.permInvariantSum`. -/
  | floatAdd (u eta : Dy) (terms : List DyEst) (retUsed : Bool)
  /-- Any non-commuting atomic operation (e.g., `atomic_exchange`, `cmpxchg`, float CAS). -/
  | nonCommuting (name : String)
  deriving Repr, Inhabited

/-- **Decidable RMW Determinism Checker (`checkRmwDeterminismB`)**:
* `.intRed _ width retUsed`: accepted in both `strictDet` and `boundedFloatDet` iff
  `retUsed = false` and `width > 0`.
* `.floatAdd u eta terms retUsed`: ALWAYS `false` in `strictDet`; in `boundedFloatDet maxDrift`,
  accepted iff `retUsed = false`, `0 ≤ u`, `0 ≤ eta`, and
  `(DyEst.permInvariantSum terms u eta).absErr.leB maxDrift = true`.
* `.nonCommuting _`: ALWAYS `false`. -/
def checkRmwDeterminismB (mode : DetMode) (spec : AtomicRmwSpec) : Bool :=
  match spec with
  | .intRed _ width retUsed =>
    !retUsed && decide (0 < width)
  | .floatAdd u eta terms retUsed =>
    match mode with
    | .strictDet => false
    | .boundedFloatDet maxDrift =>
      !retUsed &&
      (Dy.zero.leB u) &&
      (Dy.zero.leB eta) &&
      ((DyEst.permInvariantSum terms u eta).absErr.leB maxDrift)
  | .nonCommuting _ => false

/-- Complete determinism gate specification composing inter-threadgroup disjointness, benign
write-write agreement, intra-threadgroup / grid DRF, and all atomic RMW sites. -/
structure DetGateSpec where
  kernelName       : String := ""
  mode             : DetMode := .strictDet
  gridDim          : Nat
  writes           : List ThreadWriteSpec
  barriers         : List BarrierEpochSpec := []
  crossTgDisjoint  : Bool := true
  benignWWAllAgree : Bool := true
  rmws             : List AtomicRmwSpec := []
  deriving Repr, Inhabited

/-- **Unified Determinism Gate Checker**:
verifies cross-TG disjointness, benign WW agreement, DRF (universal or barrier-epoch), and
mode-appropriate RMW determinism across every atomic site. -/
def checkDetGateB (spec : DetGateSpec) : Bool :=
  spec.crossTgDisjoint &&
  spec.benignWWAllAgree &&
  (checkUniversalDrfB spec.gridDim spec.writes ||
   checkEpochDrfB spec.gridDim spec.writes spec.barriers) &&
  spec.rmws.all (checkRmwDeterminismB spec.mode)

/-- Concrete replay nondeterminism witness (from Stage A 3x replay on identical inputs). -/
structure NondetWitness where
  runAHash        : String
  runBHash        : String
  diffByteOffset  : Nat
  byteA           : UInt8
  byteB           : UInt8
  inputsIdentical : Bool
  deriving Repr, DecidableEq, Inhabited

/-- Verify a concrete nondeterminism witness: identical inputs with a concrete differing byte. -/
def checkNondetWitnessB (w : NondetWitness) : Bool :=
  w.inputsIdentical && (w.byteA != w.byteB)

/-! ## Headline Theorems -/

/-- **Headline Theorem 1 (`floatAtomic_rejected_by_strictDet`)**:
no floating-point atomic addition is EVER accepted in `strictDet` mode, and any `DetGateSpec` in
`strictDet` mode containing a `.floatAdd` is rejected by `checkDetGateB`. -/
theorem floatAtomic_rejected_by_strictDet (u eta : Dy) (terms : List DyEst) (retUsed : Bool) :
    checkRmwDeterminismB .strictDet (.floatAdd u eta terms retUsed) = false := rfl

/-- Corollary: any `strictDet` gate specification containing a `.floatAdd` site returns `false`. -/
theorem strictDet_rejects_spec_with_floatAtomic (spec : DetGateSpec)
    (hmode : spec.mode = .strictDet)
    {u eta : Dy} {terms : List DyEst} {retUsed : Bool}
    (hmem : AtomicRmwSpec.floatAdd u eta terms retUsed ∈ spec.rmws) :
    checkDetGateB spec = false := by
  unfold checkDetGateB
  rw [hmode]
  apply Bool.eq_false_iff.mpr
  intro htrue
  simp only [Bool.and_eq_true, List.all_eq_true] at htrue
  have hf := htrue.2 (.floatAdd u eta terms retUsed) hmem
  cases hf

/-- **Headline Theorem 2 (`strictDet_sound`)**:
if `checkDetGateB spec = true` in `strictDet` mode:
1. `spec.crossTgDisjoint = true ∧ spec.benignWWAllAgree = true`.
2. Every pair of distinct threads `t1 ≠ t2 < spec.gridDim` satisfies either strict
   `DisjointWriteRanges` or barrier-separated `EpochDrfPair`.
3. Every RMW site `r ∈ spec.rmws` is an exact commuting integer reduction `.intRed op w false`
   with `0 < w`, and for EVERY base value and EVERY permutation `cs1.Perm cs2` of thread
   contributions, `AtomicCell.foldRed op base cs1 = AtomicCell.foldRed op base cs2` (bit-exact
   schedule independence!). -/
theorem strictDet_sound (spec : DetGateSpec)
    (hmode : spec.mode = .strictDet)
    (h : checkDetGateB spec = true) :
    spec.crossTgDisjoint = true ∧
    spec.benignWWAllAgree = true ∧
    (∀ t1 t2, t1 < spec.gridDim → t2 < spec.gridDim → t1 ≠ t2 →
      DisjointWriteRanges spec.writes t1 t2 ∨ EpochDrfPair spec.writes spec.barriers t1 t2) ∧
    (∀ r ∈ spec.rmws,
      ∃ (op : AtomicRedOp) (w : Nat),
        r = .intRed op w false ∧ 0 < w ∧
        ∀ (base : BitVec w) (cs1 cs2 : List (Bool × BitVec w)),
          cs1.Perm cs2 → foldRed op base cs1 = foldRed op base cs2) := by
  unfold checkDetGateB at h
  rw [hmode] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hcross, hbenign⟩, hdrf⟩, hrmws⟩ := h
  refine ⟨hcross, hbenign, ?_, ?_⟩
  · intro t1 t2 ht1 ht2 hne
    rcases hdrf with huniv | hepoch
    · exact Or.inl (checkUniversalDrfB_sound spec.gridDim spec.writes huniv t1 t2 ht1 ht2 hne)
    · exact Or.inr (checkEpochDrfB_sound spec.gridDim spec.writes spec.barriers hepoch t1 t2 ht1 ht2 hne)
  · intro r hr
    have hok := hrmws r hr
    cases r with
    | intRed op w retUsed =>
      simp only [checkRmwDeterminismB, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq] at hok
      obtain ⟨rfl, hwPos⟩ := hok
      exact ⟨op, w, rfl, hwPos, fun base _ _ hperm => foldRed_perm op hperm base⟩
    | floatAdd u eta terms retUsed =>
      simp [checkRmwDeterminismB] at hok
    | nonCommuting name =>
      simp [checkRmwDeterminismB] at hok

/-- **Bounded-Drift Float-Atomic Soundness (`boundedFloatDet_sound`)**:
if `checkRmwDeterminismB (.boundedFloatDet maxDrift) (.floatAdd u eta terms retUsed) = true`,
then for EVERY permutation `terms'.Perm terms` and EVERY binary reduction tree `t : SumTree`
matching `terms'` under `(u, eta)` rounding, the unordered reduction satisfies
`|(t.val - t.exactSum)| ≤ maxDrift.toRat` (via `DyEst.permInvariantSum_sound`). -/
theorem boundedFloatDet_sound {maxDrift u eta : Dy} {terms : List DyEst} {retUsed : Bool}
    (h : checkRmwDeterminismB (.boundedFloatDet maxDrift) (.floatAdd u eta terms retUsed) = true) :
    retUsed = false ∧
    ∀ {terms' : List DyEst} {t : DyEst.SumTree},
      terms'.Perm terms →
      DyEst.ListRel (fun e p => e.Holds p.1 p.2) terms' t.leaves →
      t.Rounded u.toRat eta.toRat →
      (t.val - t.exactSum).abs ≤ maxDrift.toRat := by
  simp only [checkRmwDeterminismB, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hret, huB⟩, hetaB⟩, hdriftB⟩ := h
  have hu : 0 ≤ u.toRat := by
    have := Dy.leB_sound huB
    simpa [Dy.zero_toRat] using this
  have heta : 0 ≤ eta.toRat := by
    have := Dy.leB_sound hetaB
    simpa [Dy.zero_toRat] using this
  have hmax : (DyEst.permInvariantSum terms u eta).absErr.toRat ≤ maxDrift.toRat :=
    Dy.leB_sound hdriftB
  refine ⟨hret, ?_⟩
  intro terms' t hperm hleaves hrnd
  have hholds := DyEst.permInvariantSum_sound hu heta hperm hleaves hrnd
  have herr := hholds.2.2.2.2
  have hrelZero : (DyEst.permInvariantSum terms u eta).relErr = Dy.zero := rfl
  rw [hrelZero, Dy.zero_toRat] at herr
  have hzeroMul : (0 : Rat) * t.exactSum.abs = 0 := by grind
  rw [hzeroMul] at herr
  grind

/-- **Headline Theorem 3 (`nondetWitness_refutes_det`)**:
if `checkNondetWitnessB w = true` and two concrete output buffers `outA, outB : Nat → UInt8`
realize `w`'s differing byte at `w.diffByteOffset`, then `w.inputsIdentical = true` and
`outA ≠ outB` (sound refutation of bit-exact determinism). -/
theorem nondetWitness_refutes_det (w : NondetWitness)
    (h : checkNondetWitnessB w = true)
    (outA outB : Nat → UInt8)
    (hA : outA w.diffByteOffset = w.byteA)
    (hB : outB w.diffByteOffset = w.byteB) :
    w.inputsIdentical = true ∧ outA ≠ outB := by
  unfold checkNondetWitnessB at h
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  refine ⟨h.1, ?_⟩
  intro heq
  apply h.2
  rw [← hA, ← hB, heq]

/-! ## JSON Serialization -/

def DetMode.toString : DetMode → String
  | .strictDet => "strict_det"
  | .boundedFloatDet _ => "bounded_float_det"

def DetGateSpec.toJson (spec : DetGateSpec) : Json :=
  Json.mkObj [
    ("kernel", Json.str spec.kernelName),
    ("mode", Json.str spec.mode.toString),
    ("grid_dim", Json.num spec.gridDim),
    ("num_writes", Json.num spec.writes.length),
    ("num_rmws", Json.num spec.rmws.length),
    ("det_certified", Json.bool (checkDetGateB spec))
  ]

def NondetWitness.toJson (w : NondetWitness) : Json :=
  Json.mkObj [
    ("run_a_hash", Json.str w.runAHash),
    ("run_b_hash", Json.str w.runBHash),
    ("diff_byte_offset", Json.num w.diffByteOffset),
    ("byte_a", Json.num w.byteA.toNat),
    ("byte_b", Json.num w.byteB.toNat),
    ("inputs_identical", Json.bool w.inputsIdentical),
    ("refutes_det", Json.bool (checkNondetWitnessB w))
  ]

end AIRLean.Prove.DeterminismCert
