import AIRLean.JsonUtil

/-! # Structured Delta-Minimized Counterexample & Typed Repair Hints (`AIRLean.Verdict.RepairHint`) -/

namespace AIRLean.Verdict.RepairHint
open Lean AIRLean.JsonUtil

inductive ElemDtype where | f32 | f16 | bf16 | i32 | u32
  deriving Repr, BEq, DecidableEq, Inhabited

def ElemDtype.toString : ElemDtype → String
  | .f32 => "f32" | .f16 => "f16" | .bf16 => "bf16" | .i32 => "i32" | .u32 => "u32"

def ElemDtype.ofString? : String → Option ElemDtype
  | "f32" | "float32" => some .f32 | "f16" | "float16" => some .f16 | "bf16" | "bfloat16" => some .bf16
  | "i32" | "int32" => some .i32 | "u32" | "uint32" => some .u32 | _ => none

def ElemDtype.isFloat : ElemDtype → Bool
  | .f32 | .f16 | .bf16 => true | .i32 | .u32 => false

inductive FpClass where | posZero | negZero | subnormal | normal | inf | nan | integer
  deriving Repr, BEq, DecidableEq, Inhabited

def FpClass.toString : FpClass → String
  | .posZero => "pos_zero" | .negZero => "neg_zero" | .subnormal => "subnormal"
  | .normal => "normal" | .inf => "inf" | .nan => "nan" | .integer => "integer"

def FpClass.isZero : FpClass → Bool | .posZero | .negZero => true | _ => false

inductive HintKind where
  | noneEq | signFlip | nanMismatch | subnormalFtz | tailOob | intWrap | roundingDrift
  deriving Repr, BEq, DecidableEq, Inhabited

def HintKind.toString : HintKind → String
  | .noneEq => "none_eq" | .signFlip => "sign_flip" | .nanMismatch => "nan_mismatch"
  | .subnormalFtz => "subnormal_ftz" | .tailOob => "tail_oob"
  | .intWrap => "int_wrap" | .roundingDrift => "rounding_drift"

private def fpMasks : ElemDtype → UInt64 × UInt64 × UInt64 × UInt64
  | .f32 => (0x80000000, 0x7FFFFFFF, 0x7F800000, 0x007FFFFF)
  | .f16 => (0x8000, 0x7FFF, 0x7C00, 0x03FF)
  | .bf16 => (0x8000, 0x7FFF, 0x7F80, 0x007F)
  | .i32 | .u32 => (0, 0xFFFFFFFF, 0, 0)

def fpSignMask (dt : ElemDtype) : UInt64 := (fpMasks dt).1
def fpMagMask (dt : ElemDtype) : UInt64 := (fpMasks dt).2.1
def fpExpMask (dt : ElemDtype) : UInt64 := (fpMasks dt).2.2.1
def fpFracMask (dt : ElemDtype) : UInt64 := (fpMasks dt).2.2.2

def classifyFpBits (dt : ElemDtype) (bits : UInt64) : FpClass :=
  match dt with
  | .i32 | .u32 => .integer
  | .f32 | .f16 | .bf16 =>
    let sign := (bits &&& fpSignMask dt) != 0
    let exp := bits &&& fpExpMask dt; let frac := bits &&& fpFracMask dt
    if exp == fpExpMask dt then if frac == 0 then .inf else .nan
    else if exp == 0 then if frac == 0 then (if sign then .negZero else .posZero) else .subnormal
    else .normal

def isSignFlipBits (dt : ElemDtype) (b1 b2 : UInt64) : Bool :=
  dt.isFloat && classifyFpBits dt b1 != .nan && classifyFpBits dt b2 != .nan &&
  !(classifyFpBits dt b1).isZero && !(classifyFpBits dt b2).isZero &&
  (b1 &&& fpMagMask dt) == (b2 &&& fpMagMask dt) && (b1 &&& fpSignMask dt) != (b2 &&& fpSignMask dt)

def natAbsDiff (a b : Nat) : Nat := if a ≤ b then b - a else a - b

def ulpDistance (dt : ElemDtype) (b1 b2 : UInt64) : Option Nat :=
  if !dt.isFloat then none
  else
    let c1 := classifyFpBits dt b1; let c2 := classifyFpBits dt b2
    if c1 == .nan || c2 == .nan || c1 == .inf || c2 == .inf then none
    else if c1.isZero && c2.isZero then some 0
    else
      let m1 := (b1 &&& fpMagMask dt).toNat; let m2 := (b2 &&& fpMagMask dt).toNat
      some (if ((b1 &&& fpSignMask dt) != 0) == ((b2 &&& fpSignMask dt) != 0) then natAbsDiff m1 m2 else m1 + m2)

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

def classifyDiff (dt : ElemDtype) (index byteOffset validCount : Nat)
    (baseBits candBits : UInt64) : ElemDiff :=
  let cBase := classifyFpBits dt baseBits; let cCand := classifyFpBits dt candBits
  let ulp := if baseBits == candBits then some 0 else ulpDistance dt baseBits candBits
  let kind : HintKind :=
    if baseBits == candBits then .noneEq
    else if decide (validCount ≤ index) then .tailOob
    else if !dt.isFloat then .intWrap
    else if cBase == .nan || cCand == .nan then .nanMismatch
    else if (cBase == .subnormal && cCand.isZero) || (cCand == .subnormal && cBase.isZero) then .subnormalFtz
    else if isSignFlipBits dt baseBits candBits then .signFlip
    else .roundingDrift
  { index, byteOffset, dtype := dt, baseBits, candBits, ulpDelta := ulp,
    fpClassPair := (cBase, cCand), hintKind := kind }

def HintSpec (dt : ElemDtype) (index validCount : Nat) (baseBits candBits : UInt64) : HintKind → Prop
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
  | .signFlip => baseBits ≠ candBits ∧ dt.isFloat = true ∧ isSignFlipBits dt baseBits candBits = true
  | .roundingDrift =>
    baseBits ≠ candBits ∧ dt.isFloat = true ∧
      classifyFpBits dt baseBits ≠ .nan ∧ classifyFpBits dt candBits ≠ .nan

theorem classifyDiff_zero_iff_eq (dt : ElemDtype) (index byteOffset validCount : Nat)
    (baseBits candBits : UInt64) :
    (classifyDiff dt index byteOffset validCount baseBits candBits).hintKind = .noneEq ↔
      baseBits = candBits := by
  unfold classifyDiff; dsimp only
  by_cases heq : baseBits = candBits
  · simp [heq]
  · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun hk => by repeat' (split at hk <;> first | cases hk | skip), fun h => absurd h heq⟩

private theorem fpClass_beq_iff (a b : FpClass) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

theorem classifyDiff_sound (dt : ElemDtype) (index byteOffset validCount : Nat)
    (baseBits candBits : UInt64) :
    HintSpec dt index validCount baseBits candBits
      (classifyDiff dt index byteOffset validCount baseBits candBits).hintKind := by
  unfold classifyDiff; dsimp only
  by_cases heq : baseBits = candBits
  · simp [heq, HintSpec]
  · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
    split; · simp_all [HintSpec]
    split; · simp_all [HintSpec]
    split; · rename_i hfl hnan; simp_all [HintSpec, Bool.or_eq_true, fpClass_beq_iff]
    split; · rename_i hfl _ hftz; simp_all [HintSpec, Bool.or_eq_true, Bool.and_eq_true, fpClass_beq_iff]
    split <;> simp_all [HintSpec, Bool.or_eq_true, fpClass_beq_iff]

/-! ## Delta-Minimized Counterexample Witness Slice -/

structure WitnessSlice where
  startIndex : Nat
  endIndex : Nat
  totalMismatches : Nat
  dominantHint : HintKind
  diffs : List ElemDiff
  deriving Repr, BEq, DecidableEq, Inhabited

def minimizeCounterexample (diffs : List ElemDiff) (maxWindow : Nat := 8) : WitnessSlice :=
  let mismatches := diffs.filter (·.hintKind != .noneEq)
  match mismatches.take (max maxWindow 1) with
  | [] => { startIndex := 0, endIndex := 0, totalMismatches := 0, dominantHint := .noneEq, diffs := [] }
  | first :: rest =>
    { startIndex := rest.foldl (fun acc d => min acc d.index) first.index,
      endIndex := rest.foldl (fun acc d => max acc d.index) first.index + 1,
      totalMismatches := mismatches.length, dominantHint := first.hintKind, diffs := first :: rest }

theorem minimizeCounterexample_preserves_witness (diffs : List ElemDiff) (maxWindow : Nat)
    (hex : ∃ d ∈ diffs, d.hintKind ≠ .noneEq) :
    let ws := minimizeCounterexample diffs maxWindow
    ws.diffs ≠ [] ∧ ws.dominantHint ≠ .noneEq ∧ ∀ d ∈ ws.diffs, d ∈ diffs ∧ d.hintKind ≠ .noneEq := by
  unfold minimizeCounterexample; dsimp only
  generalize hms : diffs.filter (·.hintKind != .noneEq) = ms
  have hmsNe : ms ≠ [] := fun hnil => by
    obtain ⟨d, hmem, hne⟩ := hex
    have hfilt : (d.hintKind != .noneEq) = true := by cases hk : d.hintKind <;> first | exact absurd hk hne | decide
    have hin : d ∈ ms := hms ▸ List.mem_filter.mpr ⟨hmem, hfilt⟩
    rw [hnil] at hin; cases hin
  cases htake : ms.take (max maxWindow 1) with
  | nil =>
    have hlen : (ms.take (max maxWindow 1)).length = 0 := by rw [htake]; rfl
    rw [List.length_take] at hlen
    have : 0 < ms.length := by cases ms with | nil => exact absurd rfl hmsNe | cons _ _ => simp
    omega
  | cons first rest =>
    have hsub : ∀ d ∈ first :: rest, d ∈ diffs ∧ d.hintKind ≠ .noneEq := fun d hd => by
      have hf := List.mem_filter.mp (hms ▸ List.mem_of_mem_take (htake ▸ hd))
      exact ⟨hf.1, fun heq => by rw [heq] at hf; exact absurd hf.2 (by decide)⟩
    exact ⟨by simp, (hsub first (.head rest)).2, hsub⟩

/-! ## JSON Codecs -/

def ElemDiff.toJson (d : ElemDiff) : Json :=
  Json.mkObj [
    ("index", .num d.index), ("byte_offset", .num d.byteOffset), ("dtype", .str d.dtype.toString),
    ("base_bits", .num d.baseBits.toNat), ("cand_bits", .num d.candBits.toNat),
    ("ulp_delta", jOptNat d.ulpDelta),
    ("fp_class_pair", .arr #[.str d.fpClassPair.1.toString, .str d.fpClassPair.2.toString]),
    ("hint_kind", .str d.hintKind.toString)]

def WitnessSlice.toJson (w : WitnessSlice) : Json :=
  Json.mkObj [
    ("start_index", .num w.startIndex), ("end_index", .num w.endIndex),
    ("total_mismatches", .num w.totalMismatches), ("dominant_hint", .str w.dominantHint.toString),
    ("diffs", .arr (w.diffs.map ElemDiff.toJson).toArray)]

private def rhReq {α} (e : Except String α) : Except String α := e.mapError ("RepairHint: " ++ ·)

private def parseAndClassifyElem (dt : ElemDtype) (validCount : Nat) (j : Json) : Except String ElemDiff := do
  .ok (classifyDiff dt (← rhReq (reqNat j "index")) (← rhReq (reqNat j "byte_offset")) validCount
    (UInt64.ofNat (← rhReq (reqNat j "base_bits"))) (UInt64.ofNat (← rhReq (reqNat j "cand_bits"))))

def answerRepairHint (j : Json) : Except String Json := do
  let dtStr ← rhReq (reqStr j "dtype")
  let some dt := ElemDtype.ofString? dtStr | .error s!"RepairHint: unknown dtype {dtStr}"
  let validCount ← rhReq (reqNat j "valid_count")
  let rawElems ← (reqArr j "elements").mapError fun _ => "RepairHint: missing elements array"
  .ok (minimizeCounterexample (← rawElems.mapM (parseAndClassifyElem dt validCount)) (jNat j "max_window" 8)).toJson

end AIRLean.Verdict.RepairHint
