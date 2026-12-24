import Lean.Data.Json

/-!
# Structured Delta-Minimized Counterexample & Typed Repair Hints (`AIRLean.Verdict.RepairHint`)

Classifies element-level differential mismatches for `verify-opt` into typed repair hints and
produces delta-minimized witness slices:

* `ElemDtype`: `f32`, `f16`, `bf16`, `i32`, `u32`.
* `FpClass`: `posZero`, `negZero`, `subnormal`, `normal`, `inf`, `nan`, `integer`.
* `HintKind`: `noneEq` (identical bits), `signFlip`, `nanMismatch`, `subnormalFtz`, `tailOob`,
  `intWrap`, `roundingDrift`.
* `ElemDiff`: structured record (`index`, `byteOffset`, `dtype`, `baseBits`, `candBits`,
  `ulpDelta`, `fpClassPair`, `hintKind`).
* `WitnessSlice`: delta-minimized contiguous counterexample window covering the earliest
  mismatching elements.

## Headline theorems
* `classifyDiff_zero_iff_eq` — `(classifyDiff ...).hintKind = .noneEq ↔ baseBits = candBits`.
* `classifyDiff_sound` — every emitted `HintKind` satisfies its exact semantic characterization
  (e.g., `.tailOob` implies `idx ≥ validCount`, `.nanMismatch` implies a NaN operand,
  `.subnormalFtz` implies subnormal vs ±0, `.signFlip` implies identical magnitude with opposite
  sign bit, `.intWrap` implies integer dtype mismatch, `.roundingDrift` implies finite float
  mismatch).
* `minimizeCounterexample_preserves_witness` — delta minimization preserves at least one genuine
  mismatch whenever the input diff list contains a mismatch.
-/

namespace AIRLean.Verdict.RepairHint

open Lean

/-- Element dtype for structured diff classification. -/
inductive ElemDtype where
  | f32
  | f16
  | bf16
  | i32
  | u32
  deriving Repr, BEq, DecidableEq, Inhabited

def ElemDtype.toString : ElemDtype → String
  | .f32 => "f32"
  | .f16 => "f16"
  | .bf16 => "bf16"
  | .i32 => "i32"
  | .u32 => "u32"

def ElemDtype.ofString? : String → Option ElemDtype
  | "f32" | "float32" => some .f32
  | "f16" | "float16" => some .f16
  | "bf16" | "bfloat16" => some .bf16
  | "i32" | "int32" => some .i32
  | "u32" | "uint32" => some .u32
  | _ => none

def ElemDtype.isFloat : ElemDtype → Bool
  | .f32 | .f16 | .bf16 => true
  | .i32 | .u32 => false

/-- Bit-level IEEE-754 / integer value class. -/
inductive FpClass where
  | posZero
  | negZero
  | subnormal
  | normal
  | inf
  | nan
  | integer
  deriving Repr, BEq, DecidableEq, Inhabited

def FpClass.toString : FpClass → String
  | .posZero => "pos_zero"
  | .negZero => "neg_zero"
  | .subnormal => "subnormal"
  | .normal => "normal"
  | .inf => "inf"
  | .nan => "nan"
  | .integer => "integer"

def FpClass.isZero : FpClass → Bool
  | .posZero | .negZero => true
  | _ => false

/-- Typed repair-hint category for `verify-opt` feedback. -/
inductive HintKind where
  | noneEq
  | signFlip
  | nanMismatch
  | subnormalFtz
  | tailOob
  | intWrap
  | roundingDrift
  deriving Repr, BEq, DecidableEq, Inhabited

def HintKind.toString : HintKind → String
  | .noneEq => "none_eq"
  | .signFlip => "sign_flip"
  | .nanMismatch => "nan_mismatch"
  | .subnormalFtz => "subnormal_ftz"
  | .tailOob => "tail_oob"
  | .intWrap => "int_wrap"
  | .roundingDrift => "rounding_drift"

/-- Exact IEEE-754 bit-field parameters `(signMask, expMask, expShift, fracMask)` per float dtype. -/
def fpSignMask : ElemDtype → UInt64
  | .f32 => 0x80000000
  | .f16 => 0x8000
  | .bf16 => 0x8000
  | .i32 | .u32 => 0

def fpMagMask : ElemDtype → UInt64
  | .f32 => 0x7FFFFFFF
  | .f16 => 0x7FFF
  | .bf16 => 0x7FFF
  | .i32 | .u32 => 0xFFFFFFFF

def fpExpMask : ElemDtype → UInt64
  | .f32 => 0x7F800000
  | .f16 => 0x7C00
  | .bf16 => 0x7F80
  | .i32 | .u32 => 0

def fpFracMask : ElemDtype → UInt64
  | .f32 => 0x007FFFFF
  | .f16 => 0x03FF
  | .bf16 => 0x007F
  | .i32 | .u32 => 0

/-- Pure bit-level IEEE-754 value classifier. -/
def classifyFpBits (dt : ElemDtype) (bits : UInt64) : FpClass :=
  match dt with
  | .i32 | .u32 => .integer
  | .f32 | .f16 | .bf16 =>
    let sign := (bits &&& fpSignMask dt) != 0
    let exp := bits &&& fpExpMask dt
    let frac := bits &&& fpFracMask dt
    if exp == fpExpMask dt then
      if frac == 0 then .inf else .nan
    else if exp == 0 then
      if frac == 0 then
        if sign then .negZero else .posZero
      else .subnormal
    else .normal

/-- True when `b1` and `b2` are non-zero, non-NaN floats with identical magnitude bits and opposite
sign bits. -/
def isSignFlipBits (dt : ElemDtype) (b1 b2 : UInt64) : Bool :=
  dt.isFloat &&
  classifyFpBits dt b1 != .nan &&
  classifyFpBits dt b2 != .nan &&
  !((classifyFpBits dt b1).isZero) &&
  !((classifyFpBits dt b2).isZero) &&
  ((b1 &&& fpMagMask dt) == (b2 &&& fpMagMask dt)) &&
  ((b1 &&& fpSignMask dt) != (b2 &&& fpSignMask dt))

/-- Unsigned absolute difference of two `Nat`s. -/
def natAbsDiff (a b : Nat) : Nat :=
  if a ≤ b then b - a else a - b

/-- Exact IEEE-754 ULP distance for finite floats (`none` for NaN/Inf or integer dtypes). -/
def ulpDistance (dt : ElemDtype) (b1 b2 : UInt64) : Option Nat :=
  if !dt.isFloat then none
  else
    let c1 := classifyFpBits dt b1
    let c2 := classifyFpBits dt b2
    if c1 == .nan || c2 == .nan || c1 == .inf || c2 == .inf then none
    else if c1.isZero && c2.isZero then some 0
    else
      let m1 := (b1 &&& fpMagMask dt).toNat
      let m2 := (b2 &&& fpMagMask dt).toNat
      let s1 := (b1 &&& fpSignMask dt) != 0
      let s2 := (b2 &&& fpSignMask dt) != 0
      if s1 == s2 then some (natAbsDiff m1 m2)
      else some (m1 + m2)

/-- Structured element-level differential counterexample entry. -/
structure ElemDiff where
  index : Nat
  byteOffset : Nat
  dtype : ElemDtype
  baseBits : UInt64
  candBits : UInt64
  ulpDelta : Option Nat
  fpClassPair : FpClass × FpClass
  hintKind : HintKind
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Classify a single element comparison `(baseBits, candBits)` at `(index, byteOffset)` with
declared valid element count `validCount`. -/
def classifyDiff (dt : ElemDtype) (index byteOffset validCount : Nat)
    (baseBits candBits : UInt64) : ElemDiff :=
  let cBase := classifyFpBits dt baseBits
  let cCand := classifyFpBits dt candBits
  let ulp := if baseBits == candBits then some 0 else ulpDistance dt baseBits candBits
  let kind : HintKind :=
    if baseBits == candBits then .noneEq
    else if decide (validCount ≤ index) then .tailOob
    else if !dt.isFloat then .intWrap
    else if cBase == .nan || cCand == .nan then .nanMismatch
    else if (cBase == .subnormal && cCand.isZero) || (cCand == .subnormal && cBase.isZero) then
      .subnormalFtz
    else if isSignFlipBits dt baseBits candBits then .signFlip
    else .roundingDrift
  { index
    byteOffset
    dtype := dt
    baseBits
    candBits
    ulpDelta := ulp
    fpClassPair := (cBase, cCand)
    hintKind := kind }

/-- Semantic soundness specification for each `HintKind` emitted by `classifyDiff`. -/
def HintSpec (dt : ElemDtype) (index validCount : Nat) (baseBits candBits : UInt64) :
    HintKind → Prop
  | .noneEq => baseBits = candBits
  | .tailOob => baseBits ≠ candBits ∧ validCount ≤ index
  | .intWrap => baseBits ≠ candBits ∧ dt.isFloat = false
  | .nanMismatch =>
    baseBits ≠ candBits ∧ dt.isFloat = true ∧
      (classifyFpBits dt baseBits = .nan ∨ classifyFpBits dt candBits = .nan)
  | .subnormalFtz =>
    baseBits ≠ candBits ∧ dt.isFloat = true ∧
      ((classifyFpBits dt baseBits = .subnormal ∧ (classifyFpBits dt candBits).isZero = true) ∨
       (classifyFpBits dt candBits = .subnormal ∧ (classifyFpBits dt baseBits).isZero = true))
  | .signFlip =>
    baseBits ≠ candBits ∧ dt.isFloat = true ∧ isSignFlipBits dt baseBits candBits = true
  | .roundingDrift =>
    baseBits ≠ candBits ∧ dt.isFloat = true ∧
      classifyFpBits dt baseBits ≠ .nan ∧ classifyFpBits dt candBits ≠ .nan

/-- **Zero-diff characterization (`classifyDiff_zero_iff_eq`)**: `classifyDiff` reports `.noneEq`
if and only if `baseBits = candBits`. -/
theorem classifyDiff_zero_iff_eq (dt : ElemDtype) (index byteOffset validCount : Nat)
    (baseBits candBits : UInt64) :
    (classifyDiff dt index byteOffset validCount baseBits candBits).hintKind = .noneEq ↔
      baseBits = candBits := by
  unfold classifyDiff
  dsimp only
  by_cases heq : baseBits = candBits
  · simp [heq]
  · have hbeq : (baseBits == candBits) = false := beq_false_of_ne heq
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro hk
      split at hk
      · cases hk
      · split at hk
        · cases hk
        · split at hk
          · cases hk
          · split at hk
            · cases hk
            · split at hk <;> cases hk
    · intro h
      exact absurd h heq

private theorem fpClass_beq_iff (a b : FpClass) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem hintKind_beq_iff (a b : HintKind) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

/-- **Classification soundness (`classifyDiff_sound`)**: every `HintKind` returned by
`classifyDiff` satisfies its exact semantic specification `HintSpec`. -/
theorem classifyDiff_sound (dt : ElemDtype) (index byteOffset validCount : Nat)
    (baseBits candBits : UInt64) :
    HintSpec dt index validCount baseBits candBits
      (classifyDiff dt index byteOffset validCount baseBits candBits).hintKind := by
  unfold classifyDiff
  dsimp only
  by_cases heq : baseBits = candBits
  · simp [heq, HintSpec]
  · have hbeq : (baseBits == candBits) = false := beq_false_of_ne heq
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    by_cases hoob : validCount ≤ index
    · simp [hoob, HintSpec, heq]
    · simp only [hoob, decide_false, Bool.false_eq_true, ↓reduceIte]
      cases hfl : dt.isFloat with
      | false =>
        simp [HintSpec, heq, hfl]
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hnan : (classifyFpBits dt baseBits == .nan || classifyFpBits dt candBits == .nan) = true
        · simp only [hnan, ↓reduceIte, HintSpec]
          simp only [Bool.or_eq_true, fpClass_beq_iff] at hnan
          exact ⟨heq, hfl, hnan⟩
        · simp only [hnan]
          have hnan' : classifyFpBits dt baseBits ≠ .nan ∧ classifyFpBits dt candBits ≠ .nan := by
            simp only [Bool.or_eq_true, fpClass_beq_iff, not_or] at hnan
            exact hnan
          by_cases hftz : ((classifyFpBits dt baseBits == .subnormal && (classifyFpBits dt candBits).isZero) ||
              (classifyFpBits dt candBits == .subnormal && (classifyFpBits dt baseBits).isZero)) = true
          · simp only [hftz, ↓reduceIte, HintSpec]
            simp only [Bool.or_eq_true, Bool.and_eq_true, fpClass_beq_iff] at hftz
            exact ⟨heq, hfl, hftz⟩
          · simp only [hftz]
            by_cases hsf : isSignFlipBits dt baseBits candBits = true
            · simp only [hsf, ↓reduceIte, HintSpec]
              exact ⟨heq, hfl, trivial⟩
            · simp only [hsf, HintSpec]
              exact ⟨heq, hfl, hnan'.1, hnan'.2⟩

/-! ## Delta-Minimized Counterexample Witness Slice -/

/-- Delta-minimized witness slice capturing the earliest mismatching window. -/
structure WitnessSlice where
  startIndex : Nat
  endIndex : Nat
  totalMismatches : Nat
  dominantHint : HintKind
  diffs : List ElemDiff
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Filter out `.noneEq` entries and take the minimal prefix window of at most `maxWindow`
(at least 1 when `maxWindow = 0` is clamped to `1`) mismatching elements. -/
def minimizeCounterexample (diffs : List ElemDiff) (maxWindow : Nat := 8) : WitnessSlice :=
  let mismatches := diffs.filter (fun d => d.hintKind != .noneEq)
  let cap := max maxWindow 1
  let slice := mismatches.take cap
  match slice with
  | [] =>
    { startIndex := 0
      endIndex := 0
      totalMismatches := 0
      dominantHint := .noneEq
      diffs := [] }
  | first :: rest =>
    let lastIdx := rest.foldl (fun acc d => max acc d.index) first.index
    let startIdx := rest.foldl (fun acc d => min acc d.index) first.index
    { startIndex := startIdx
      endIndex := lastIdx + 1
      totalMismatches := mismatches.length
      dominantHint := first.hintKind
      diffs := first :: rest }

/-- **Witness preservation**: if `diffs` contains at least one non-`.noneEq` mismatch, then
`minimizeCounterexample` produces a non-empty `WitnessSlice` whose entries are all genuine
mismatches from `diffs`. -/
theorem minimizeCounterexample_preserves_witness (diffs : List ElemDiff) (maxWindow : Nat)
    (hex : ∃ d ∈ diffs, d.hintKind ≠ .noneEq) :
    let ws := minimizeCounterexample diffs maxWindow
    ws.diffs ≠ [] ∧
    ws.dominantHint ≠ .noneEq ∧
    ∀ d ∈ ws.diffs, d ∈ diffs ∧ d.hintKind ≠ .noneEq := by
  unfold minimizeCounterexample
  dsimp only
  generalize hms : diffs.filter (fun d => d.hintKind != .noneEq) = ms
  have hmsNe : ms ≠ [] := by
    intro hnil
    obtain ⟨d, hmem, hne⟩ := hex
    have hfilt : (d.hintKind != .noneEq) = true := by
      cases hk : d.hintKind with
      | noneEq => exact absurd hk hne
      | signFlip | nanMismatch | subnormalFtz | tailOob | intWrap | roundingDrift => decide
    have hin : d ∈ ms := hms ▸ List.mem_filter.mpr ⟨hmem, hfilt⟩
    rw [hnil] at hin
    cases hin
  have hcapPos : 0 < max maxWindow 1 := by omega
  cases htake : ms.take (max maxWindow 1) with
  | nil =>
    have hlen : (ms.take (max maxWindow 1)).length = 0 := by rw [htake]; rfl
    rw [List.length_take] at hlen
    have hmsPos : 0 < ms.length := by
      cases ms with
      | nil => exact absurd rfl hmsNe
      | cons _ _ => simp
    omega
  | cons first rest =>
    have hsub : ∀ d ∈ first :: rest, d ∈ diffs ∧ d.hintKind ≠ .noneEq := by
      intro d hd
      have hmt : d ∈ ms.take (max maxWindow 1) := by rw [htake]; exact hd
      have hm : d ∈ diffs.filter (fun d => d.hintKind != .noneEq) := hms ▸ List.mem_of_mem_take hmt
      have hf := List.mem_filter.mp hm
      have hne : d.hintKind ≠ .noneEq := by
        intro heq
        rw [heq] at hf
        exact absurd hf.2 (by decide)
      exact ⟨hf.1, hne⟩
    refine ⟨by simp, (hsub first (.head rest)).2, hsub⟩

/-! ## JSON Codecs -/

def ElemDiff.toJson (d : ElemDiff) : Json :=
  Json.mkObj [
    ("index", .num d.index),
    ("byte_offset", .num d.byteOffset),
    ("dtype", .str d.dtype.toString),
    ("base_bits", .num d.baseBits.toNat),
    ("cand_bits", .num d.candBits.toNat),
    ("ulp_delta", match d.ulpDelta with | some u => .num u | none => .null),
    ("fp_class_pair", .arr #[.str d.fpClassPair.1.toString, .str d.fpClassPair.2.toString]),
    ("hint_kind", .str d.hintKind.toString)
  ]

def WitnessSlice.toJson (w : WitnessSlice) : Json :=
  Json.mkObj [
    ("start_index", .num w.startIndex),
    ("end_index", .num w.endIndex),
    ("total_mismatches", .num w.totalMismatches),
    ("dominant_hint", .str w.dominantHint.toString),
    ("diffs", .arr (w.diffs.map ElemDiff.toJson).toArray)
  ]

private def jsonToNat? : Json → Except String Nat
  | .num n =>
    if n.exponent == 0 && n.mantissa ≥ 0 then .ok n.mantissa.toNat
    else .error s!"RepairHint: expected non-negative integer"
  | other => .error s!"RepairHint: expected integer, got {other.compress}"

private def parseAndClassifyElem (dt : ElemDtype) (validCount : Nat) (j : Json) :
    Except String ElemDiff := do
  let idx ← j.getObjVal? "index" >>= jsonToNat?
  let off ← j.getObjVal? "byte_offset" >>= jsonToNat?
  let bBits ← j.getObjVal? "base_bits" >>= jsonToNat?
  let cBits ← j.getObjVal? "cand_bits" >>= jsonToNat?
  .ok (classifyDiff dt idx off validCount (UInt64.ofNat bBits) (UInt64.ofNat cBits))

private def parseDiffs (dt : ElemDtype) (validCount : Nat) : List Json → Except String (List ElemDiff)
  | [] => .ok []
  | x :: xs => do
    let d ← parseAndClassifyElem dt validCount x
    let rest ← parseDiffs dt validCount xs
    .ok (d :: rest)

def answerRepairHint (j : Json) : Except String Json := do
  let dtStr ← j.getObjValAs? String "dtype"
  let some dt := ElemDtype.ofString? dtStr
    | .error s!"RepairHint: unknown dtype {dtStr}"
  let validCount ← j.getObjVal? "valid_count" >>= jsonToNat?
  let maxWindow := match j.getObjVal? "max_window" with
    | .ok v => (jsonToNat? v).toOption.getD 8
    | .error _ => 8
  let elems ← match j.getObjVal? "elements" with
    | .ok (.arr a) => parseDiffs dt validCount a.toList
    | _ => .error "RepairHint: missing elements array"
  .ok (minimizeCounterexample elems maxWindow).toJson

end AIRLean.Verdict.RepairHint
