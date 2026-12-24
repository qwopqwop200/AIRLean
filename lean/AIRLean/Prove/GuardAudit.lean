import Lean.Data.Json

/-!
# WebGPU / Vulkan Bit-Vector Bounds-Guard Completeness Auditor

Audits software-injected (Naga / Tint / SPIRV-Cross) or hand-written Metal bounds guards in exact
32-bit `BitVec 32` semantics, catching four real-world WebGPU/Vulkan translation defects:

1. **Unsigned `len == 0` underflow (`zeroLenUnderflow`)**:
   `min(idx, len - 1)` and `clamp(idx, 0, len - 1)` underflow `(0#32 - 1#32) = 0xFFFFFFFF#32` when
   a dynamic storage buffer has `len == 0`, turning the clamp into a no-op and letting arbitrary
   `idx` escape out of bounds!
2. **Signed/unsigned comparison mix-up (`signedNegativeBypass`)**:
   `if ((int)idx < (int)len)` passes for negative signed indices such as `0xFFFFFFFF#32` (`-1`),
   which then index element `4294967295` as unsigned!
3. **32-bit byte-offset wraparound (`strideWraparound`)**:
   even with `idx <u len`, `idx * stride + elemBytes` can wrap 32-bit unsigned arithmetic unless
   `(maxLen - 1) * stride + elemBytes < 2^32` (or `maxLen == 0`).
4. **Missing Naga/Tint `sideEffectBarrier` (`missingSideEffectBarrier`)** or undersized backing
   buffer (`bufTooSmall`).

## Headline Theorems
* `guardAudit_zeroLen_underflow_caught` -- proves `minLenMinusOne` and `clampZeroLenMinusOne`
  underflow at `len = 0#32` (`(0#32 - 1#32) = 0xFFFFFFFF#32`), allowing `idx = 1#32` to pass with
  `1 ≥ 0 = len.toNat`, AND proves `auditGuard` catches both (`checkGuardCompleteB s = false`).
* `guardAudit_signedBypass_caught` -- proves `ifSltLen` lets `idx = 0xFFFFFFFF#32` bypass
  `len = 1#32` (`slt = true`, `toNat = 4294967295 ≥ 1`) AND proves `auditGuard` catches it.
* `guardAudit_complete_implies_inBounds` -- if `checkGuardCompleteB s = true`, then for EVERY
  `idx, len : BitVec 32` with `len.toNat ≤ s.maxLen.toNat` (and `0 < len.toNat` when
  `allowZeroLen = false`), whenever `evalGuardPass s.guard idx len = true`, the guarded index
  `gIdx` satisfies:
  (a) `gIdx.toNat < len.toNat`,
  (b) `gIdx.toNat * s.stride.toNat + s.elemBytes.toNat < 2 ^ 32` (zero 32-bit wraparound!),
  (c) `gIdx.toNat * s.stride.toNat + s.elemBytes.toNat ≤ s.bufBytes`, and
  (d) `s.hasSideEffectBarrier = true`.

All definitions are total (0 `partial def`, 0 `sorry`, standard 3 axioms only).
-/

namespace AIRLean.Prove.GuardAudit

open Lean (Json)

/-- Recognized software bounds-guard idioms emitted by Naga / Tint / Metal shaders. -/
inductive GuardKind where
  /-- `min(idx, len - 1)` in unsigned 32-bit arithmetic (BUGGY if `len == 0` is reachable!). -/
  | minLenMinusOne
  /-- `clamp(idx, 0, len - 1)` in unsigned 32-bit arithmetic (BUGGY if `len == 0` is reachable!). -/
  | clampZeroLenMinusOne
  /-- `if (idx <u len)` unsigned branch guard (SAFE for all `len`, including `len == 0`). -/
  | ifUltLen
  /-- `if ((int)idx <s (int)len)` signed branch guard (BUGGY: negative signed `idx` bypasses!). -/
  | ifSltLen
  /-- `if (len > 0) { idx = min(idx, len - 1); ... }` guarded zero-length check + clamp (SAFE). -/
  | ifLenPosThenMin
  /-- No bounds guard at all. -/
  | none
  deriving Repr, DecidableEq, Inhabited

/-- Specification of one guarded buffer access audited in exact `BitVec 32` arithmetic. -/
structure GuardAuditSpec where
  accessName           : String := ""
  guard                : GuardKind
  allowZeroLen         : Bool := true
  stride               : UInt32 := 4
  elemBytes            : UInt32 := 4
  maxLen               : UInt32
  bufBytes             : Nat
  hasSideEffectBarrier : Bool := true
  deriving Repr, DecidableEq, Inhabited

/-- Concrete bounds-guard defect returned by `auditGuard`. -/
inductive GuardDefect where
  | zeroLenUnderflow (witnessIdx : BitVec 32)
  | signedNegativeBypass (witnessIdx : BitVec 32)
  | strideWraparound (witnessIdx : BitVec 32)
  | bufTooSmall (neededBytes bufBytes : Nat)
  | missingSideEffectBarrier
  | unguarded
  deriving Repr, DecidableEq, Inhabited

/-- Exact `BitVec 32` predicate: does the guarded memory access execute at `(idx, len)`? -/
def evalGuardPass (g : GuardKind) (idx len : BitVec 32) : Bool :=
  match g with
  | .minLenMinusOne => true
  | .clampZeroLenMinusOne => true
  | .ifUltLen => idx.ult len
  | .ifSltLen => idx.slt len
  | .ifLenPosThenMin => (0#32).ult len
  | .none => true

/-- Exact `BitVec 32` guarded element index computed by `g` at `(idx, len)`. -/
def evalGuardedIdx (g : GuardKind) (idx len : BitVec 32) : BitVec 32 :=
  match g with
  | .minLenMinusOne =>
    let hi := len - 1#32
    if idx.ult hi then idx else hi
  | .clampZeroLenMinusOne =>
    let hi := len - 1#32
    if idx.ult hi then idx else hi
  | .ifUltLen => idx
  | .ifSltLen => idx
  | .ifLenPosThenMin =>
    let hi := len - 1#32
    if idx.ult hi then idx else hi
  | .none => idx

/-- Exact 32-bit wrapped byte end address `idx * stride + elemBytes` (`BitVec 32`). -/
def byteEnd32 (idx stride elemBytes : BitVec 32) : BitVec 32 :=
  idx * stride + elemBytes

/-- Maximum exact byte end address across all valid indices `0 .. maxLen - 1`. -/
def maxNeededBytes (s : GuardAuditSpec) : Nat :=
  if s.maxLen.toNat == 0 then 0
  else (s.maxLen.toNat - 1) * s.stride.toNat + s.elemBytes.toNat

/-- **Executable Bounds-Guard Auditor (`auditGuard`)**:
returns `none` iff the guard is complete and sound in exact `BitVec 32` semantics; otherwise
returns the first concrete `GuardDefect`. -/
def auditGuard (s : GuardAuditSpec) : Option GuardDefect :=
  if !s.hasSideEffectBarrier then
    some .missingSideEffectBarrier
  else
    match s.guard with
    | .none => some .unguarded
    | .ifSltLen => some (.signedNegativeBypass 0xFFFFFFFF#32)
    | .minLenMinusOne | .clampZeroLenMinusOne =>
      if s.allowZeroLen then
        some (.zeroLenUnderflow 1#32)
      else
        let needed := maxNeededBytes s
        if s.maxLen.toNat > 0 && needed ≥ 2 ^ 32 then
          some (.strideWraparound (BitVec.ofNat 32 (s.maxLen.toNat - 1)))
        else if needed > s.bufBytes then
          some (.bufTooSmall needed s.bufBytes)
        else
          none
    | .ifUltLen | .ifLenPosThenMin =>
      let needed := maxNeededBytes s
      if s.maxLen.toNat > 0 && needed ≥ 2 ^ 32 then
        some (.strideWraparound (BitVec.ofNat 32 (s.maxLen.toNat - 1)))
      else if needed > s.bufBytes then
        some (.bufTooSmall needed s.bufBytes)
      else
        none

/-- Boolean completeness gate: `true` iff `auditGuard s = none`. -/
def checkGuardCompleteB (s : GuardAuditSpec) : Bool :=
  (auditGuard s).isNone

/-! ## Headline Soundness & Counterexample Theorems -/

/-- **Headline Theorem 1 (`guardAudit_zeroLen_underflow_caught`)**:
for both `min(idx, len - 1)` and `clamp(idx, 0, len - 1)` when `allowZeroLen = true` and
`hasSideEffectBarrier = true`:
1. `auditGuard s = some (.zeroLenUnderflow 1#32)` and `checkGuardCompleteB s = false`.
2. In exact `BitVec 32` semantics at `len = 0#32`, `(0#32 - 1#32) = 0xFFFFFFFF#32`,
   `evalGuardPass s.guard 1#32 0#32 = true`, and
   `(evalGuardedIdx s.guard 1#32 0#32).toNat = 1 ≥ 0 = (0#32).toNat` (OOB!). -/
theorem guardAudit_zeroLen_underflow_caught (s : GuardAuditSpec)
    (hbar : s.hasSideEffectBarrier = true)
    (hzero : s.allowZeroLen = true)
    (hg : s.guard = .minLenMinusOne ∨ s.guard = .clampZeroLenMinusOne) :
    auditGuard s = some (.zeroLenUnderflow 1#32) ∧
    checkGuardCompleteB s = false ∧
    (0#32 - 1#32 : BitVec 32) = 0xFFFFFFFF#32 ∧
    evalGuardPass s.guard 1#32 0#32 = true ∧
    (evalGuardedIdx s.guard 1#32 0#32).toNat ≥ (0#32 : BitVec 32).toNat + 1 := by
  rcases hg with h1 | h2
  · refine ⟨?_, ?_, by decide, ?_, ?_⟩
    · simp [auditGuard, hbar, h1, hzero]
    · simp [checkGuardCompleteB, auditGuard, hbar, h1, hzero]
    · simp [evalGuardPass, h1]
    · simp only [evalGuardedIdx, h1]; decide
  · refine ⟨?_, ?_, by decide, ?_, ?_⟩
    · simp [auditGuard, hbar, h2, hzero]
    · simp [checkGuardCompleteB, auditGuard, hbar, h2, hzero]
    · simp [evalGuardPass, h2]
    · simp only [evalGuardedIdx, h2]; decide

/-- **Signed/Unsigned Bypass Caught (`guardAudit_signedBypass_caught`)**:
for `if ((int)idx <s (int)len)`, `idx = 0xFFFFFFFF#32` (`-1`) passes the guard at `len = 1#32`
despite `idx.toNat = 4294967295 ≥ 1`, and `auditGuard` catches it. -/
theorem guardAudit_signedBypass_caught (s : GuardAuditSpec)
    (hbar : s.hasSideEffectBarrier = true)
    (hg : s.guard = .ifSltLen) :
    auditGuard s = some (.signedNegativeBypass 0xFFFFFFFF#32) ∧
    checkGuardCompleteB s = false ∧
    evalGuardPass .ifSltLen 0xFFFFFFFF#32 1#32 = true ∧
    (evalGuardedIdx .ifSltLen 0xFFFFFFFF#32 1#32).toNat ≥ (1#32 : BitVec 32).toNat := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · simp [auditGuard, hbar, hg]
  · simp [checkGuardCompleteB, auditGuard, hbar, hg]

private theorem clamp_sub1_lt_of_pos (idx len : BitVec 32) (hpos : 0 < len.toNat) :
    (if idx.ult (len - 1#32) then idx else (len - 1#32)).toNat < len.toNat := by
  have hsub : (len - 1#32).toNat = len.toNat - 1 := by
    rw [BitVec.toNat_sub]
    have hlt := len.isLt
    have h1 : (1#32 : BitVec 32).toNat = 1 := rfl
    rw [h1]
    have hmod : (2 ^ 32 - 1 + len.toNat) % 2 ^ 32 = len.toNat - 1 := by
      have : 2 ^ 32 - 1 + len.toNat = (len.toNat - 1) + 2 ^ 32 := by omega
      rw [this, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    exact hmod
  split
  · rename_i hult
    simp only [BitVec.ult, decide_eq_true_eq] at hult
    omega
  · omega

/-- **Headline Theorem 2 (`guardAudit_complete_implies_inBounds`)**:
if `checkGuardCompleteB s = true`, then:
1. `s.hasSideEffectBarrier = true` (Naga/Tint side-effect barrier present).
2. For EVERY `idx, len : BitVec 32` with `len.toNat ≤ s.maxLen.toNat` and
   `(s.allowZeroLen = false → 0 < len.toNat)`, whenever `evalGuardPass s.guard idx len = true`:
   let `gIdx := evalGuardedIdx s.guard idx len`:
   * `gIdx.toNat < len.toNat` (strictly in element bounds),
   * `gIdx.toNat * s.stride.toNat + s.elemBytes.toNat < 2 ^ 32` (ZERO 32-bit wraparound!),
   * `gIdx.toNat * s.stride.toNat + s.elemBytes.toNat ≤ s.bufBytes` (strictly in buffer bytes!),
   * `(byteEnd32 gIdx s.stride.toBitVec s.elemBytes.toBitVec).toNat = gIdx.toNat * s.stride.toNat + s.elemBytes.toNat`
     (exact agreement between wrapped 32-bit address arithmetic and unbounded natural arithmetic!). -/
theorem guardAudit_complete_implies_inBounds (s : GuardAuditSpec)
    (h : checkGuardCompleteB s = true) :
    s.hasSideEffectBarrier = true ∧
    ∀ (idx len : BitVec 32),
      len.toNat ≤ s.maxLen.toNat →
      (s.allowZeroLen = false → 0 < len.toNat) →
      evalGuardPass s.guard idx len = true →
      let gIdx := evalGuardedIdx s.guard idx len
      gIdx.toNat < len.toNat ∧
      gIdx.toNat * s.stride.toNat + s.elemBytes.toNat < 2 ^ 32 ∧
      gIdx.toNat * s.stride.toNat + s.elemBytes.toNat ≤ s.bufBytes ∧
      (byteEnd32 gIdx s.stride.toBitVec s.elemBytes.toBitVec).toNat =
        gIdx.toNat * s.stride.toNat + s.elemBytes.toNat := by
  unfold checkGuardCompleteB at h
  have hnone : auditGuard s = none := Option.isNone_iff_eq_none.mp h
  have hbar : s.hasSideEffectBarrier = true := by
    cases hb : s.hasSideEffectBarrier
    · simp [auditGuard, hb] at hnone
    · rfl
  refine ⟨hbar, ?_⟩
  intro idx len hlenLe hnz hpass
  -- Helper: given gIdx.toNat < len.toNat, derive no-wrap + bufBytes from needed bounds
  have hfinish : ∀ (gIdx : BitVec 32),
      gIdx.toNat < len.toNat →
      ¬ (s.maxLen.toNat > 0 ∧ maxNeededBytes s ≥ 2 ^ 32) →
      ¬ (maxNeededBytes s > s.bufBytes) →
      gIdx.toNat < len.toNat ∧
      gIdx.toNat * s.stride.toNat + s.elemBytes.toNat < 2 ^ 32 ∧
      gIdx.toNat * s.stride.toNat + s.elemBytes.toNat ≤ s.bufBytes ∧
      (byteEnd32 gIdx s.stride.toBitVec s.elemBytes.toBitVec).toNat =
        gIdx.toNat * s.stride.toNat + s.elemBytes.toNat := by
    intro gIdx hlt hnowrap hbuf
    have hmaxPos : 0 < s.maxLen.toNat := by omega
    have hneedEq : maxNeededBytes s = (s.maxLen.toNat - 1) * s.stride.toNat + s.elemBytes.toNat := by
      unfold maxNeededBytes
      have hne0 : (s.maxLen.toNat == 0) = false := by simp [Nat.ne_of_gt hmaxPos]
      simp [hne0]
    have hmul : gIdx.toNat * s.stride.toNat ≤ (s.maxLen.toNat - 1) * s.stride.toNat :=
      Nat.mul_le_mul_right s.stride.toNat (by omega)
    have hlt32 : gIdx.toNat * s.stride.toNat + s.elemBytes.toNat < 2 ^ 32 := by omega
    have hleBuf : gIdx.toNat * s.stride.toNat + s.elemBytes.toNat ≤ s.bufBytes := by omega
    have hexact : (byteEnd32 gIdx s.stride.toBitVec s.elemBytes.toBitVec).toNat =
        gIdx.toNat * s.stride.toNat + s.elemBytes.toNat := by
      unfold byteEnd32
      rw [BitVec.toNat_add, BitVec.toNat_mul]
      have hs : s.stride.toBitVec.toNat = s.stride.toNat := rfl
      have he : s.elemBytes.toBitVec.toNat = s.elemBytes.toNat := rfl
      rw [hs, he]
      have hmulLt : gIdx.toNat * s.stride.toNat < 2 ^ 32 := by omega
      rw [Nat.mod_eq_of_lt hmulLt, Nat.mod_eq_of_lt hlt32]
    exact ⟨hlt, hlt32, hleBuf, hexact⟩
  unfold auditGuard at hnone
  simp only [hbar, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnone
  cases hg : s.guard with
  | none => rw [hg] at hnone; cases hnone
  | ifSltLen => rw [hg] at hnone; cases hnone
  | minLenMinusOne =>
    rw [hg] at hnone hpass
    dsimp only at hnone
    cases haz : s.allowZeroLen with
    | true => rw [haz] at hnone; simp at hnone
    | false =>
      rw [haz] at hnone
      simp only [Bool.false_eq_true, ↓reduceIte] at hnone
      split at hnone
      · cases hnone
      · rename_i hnw
        split at hnone
        · cases hnone
        · rename_i hbf
          simp only [evalGuardedIdx, hg]
          have hlt := clamp_sub1_lt_of_pos idx len (hnz haz)
          exact hfinish _ hlt (by simpa [Bool.and_eq_true, decide_eq_true_eq] using hnw)
            (by simpa [decide_eq_true_eq] using hbf)
  | clampZeroLenMinusOne =>
    rw [hg] at hnone hpass
    dsimp only at hnone
    cases haz : s.allowZeroLen with
    | true => rw [haz] at hnone; simp at hnone
    | false =>
      rw [haz] at hnone
      simp only [Bool.false_eq_true, ↓reduceIte] at hnone
      split at hnone
      · cases hnone
      · rename_i hnw
        split at hnone
        · cases hnone
        · rename_i hbf
          simp only [evalGuardedIdx, hg]
          have hlt := clamp_sub1_lt_of_pos idx len (hnz haz)
          exact hfinish _ hlt (by simpa [Bool.and_eq_true, decide_eq_true_eq] using hnw)
            (by simpa [decide_eq_true_eq] using hbf)
  | ifUltLen =>
    rw [hg] at hnone hpass
    dsimp only at hnone
    split at hnone
    · cases hnone
    · rename_i hnw
      split at hnone
      · cases hnone
      · rename_i hbf
        simp only [evalGuardPass] at hpass
        simp only [BitVec.ult, decide_eq_true_eq] at hpass
        simp only [evalGuardedIdx, hg]
        exact hfinish idx hpass (by simpa [Bool.and_eq_true, decide_eq_true_eq] using hnw)
          (by simpa [decide_eq_true_eq] using hbf)
  | ifLenPosThenMin =>
    rw [hg] at hnone hpass
    dsimp only at hnone
    split at hnone
    · cases hnone
    · rename_i hnw
      split at hnone
      · cases hnone
      · rename_i hbf
        simp only [evalGuardPass, BitVec.ult, decide_eq_true_eq] at hpass
        have hpos : 0 < len.toNat := by simpa using hpass
        simp only [evalGuardedIdx, hg]
        have hlt := clamp_sub1_lt_of_pos idx len hpos
        exact hfinish _ hlt (by simpa [Bool.and_eq_true, decide_eq_true_eq] using hnw)
          (by simpa [decide_eq_true_eq] using hbf)

/-! ## JSON Serialization -/

def GuardDefect.toJson : GuardDefect → Json
  | .zeroLenUnderflow idx =>
    Json.mkObj [("defect", Json.str "zero_len_underflow"), ("witness_idx", Json.num idx.toNat)]
  | .signedNegativeBypass idx =>
    Json.mkObj [("defect", Json.str "signed_negative_bypass"), ("witness_idx", Json.num idx.toNat)]
  | .strideWraparound idx =>
    Json.mkObj [("defect", Json.str "stride_wraparound"), ("witness_idx", Json.num idx.toNat)]
  | .bufTooSmall needed buf =>
    Json.mkObj [("defect", Json.str "buf_too_small"), ("needed_bytes", Json.num needed),
      ("buf_bytes", Json.num buf)]
  | .missingSideEffectBarrier =>
    Json.mkObj [("defect", Json.str "missing_side_effect_barrier")]
  | .unguarded =>
    Json.mkObj [("defect", Json.str "unguarded")]

def GuardAuditSpec.toJson (s : GuardAuditSpec) : Json :=
  Json.mkObj [
    ("access_name", Json.str s.accessName),
    ("complete", Json.bool (checkGuardCompleteB s)),
    ("defect", match auditGuard s with | none => Json.null | some d => d.toJson)
  ]

end AIRLean.Prove.GuardAudit
