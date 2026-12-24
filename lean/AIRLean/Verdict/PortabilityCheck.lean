import Lean.Data.Json
import AIRLean.Verdict.HwProfiles

/-!
# Cross-Generation Apple Silicon Portability Audit (`AIRLean.Verdict.PortabilityCheck`)

Evaluates a recorded `LaunchMeta` across all `HardwareProfile`s in `AIRLean.Verdict.HwProfiles`
(for `--target-profile all` or a selected profile subset):

* Flags M1/M2 (`Apple7`/`Apple8`) 48 KiB threadgroup memory cliff (`tgMemoryWorks < totalTg`),
* Flags M4/M5/M6 >64 KiB threadgroup panic/silent drop (`65536 < totalTg`),
* Flags `maxThreadsPerTg > p.maxThreads`,
* Flags native `bfloat16` unavailability on M1/M2 (`Apple7`/`Apple8`),
* Flags M1–M5 (`fp32Ftz = true`) vs M6 (`fp32Ftz = false`) FP32 subnormal FTZ divergence risk,
* Flags `ls_tg` threadgroup lockstep (`usesTgLockstep`) and relaxed message-passing memory-model
  (`usesRelaxedMp`) portability hazards,
* Flags NAX (`tensorNax = false`) mismatch when `usesNax = true`.

## Headline theorems
* `portabilityCheck_sound` — `compatible = true` on profile `p` guarantees every hard portability
  invariant holds on `p`.
* `portabilityCheckAll_sound` — `allCompatible = true` guarantees every profile in `profiles`
  passes all hard portability invariants.
* `portabilityCheck_monotone_tg` — increasing `totalTgBytes` is monotone: if a larger TG allocation
  is compatible on `p`, any smaller TG allocation (with identical feature flags) is also compatible
  on `p` (equivalently, increasing TG memory never masks a portability failure).
-/

namespace AIRLean.Verdict.PortabilityCheck

open Lean
open AIRLean.Verdict

/-- Recorded launch metadata audited for cross-chip Apple Silicon portability. -/
structure LaunchMeta where
  staticTgBytes : Nat := 0
  dynamicTgBytes : Nat := 0
  usesBfloat16 : Bool := false
  usesF32SubnormalSensitive : Bool := false
  usesTgLockstep : Bool := false
  usesRelaxedMp : Bool := false
  usesNax : Bool := false
  maxThreadsPerTg : Nat := 1
  /-- Host `fp32Ftz` mode under which the launch was recorded (default `true`, matching M1–M5). -/
  sourceFtz : Option Bool := none
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Total threadgroup memory bytes (static + dynamic) requested by the launch. -/
def LaunchMeta.totalTgBytes (m : LaunchMeta) : Nat :=
  m.staticTgBytes + m.dynamicTgBytes

/-- Closed enumeration of cross-generation Apple Silicon portability issue kinds. -/
inductive PortabilityIssueKind where
  | tgMemoryCliff
  | tgMemoryOver64k
  | tgMemoryOverApiLimit
  | maxThreadsExceeded
  | bfloat16Unsupported
  | fp32FtzDivergence
  | tgLockstepRisk
  | relaxedMpDivergence
  | naxUnsupported
  deriving Repr, BEq, DecidableEq, Inhabited

def PortabilityIssueKind.toString : PortabilityIssueKind → String
  | .tgMemoryCliff => "tg_memory_cliff"
  | .tgMemoryOver64k => "tg_memory_over_64k"
  | .tgMemoryOverApiLimit => "tg_memory_over_api_limit"
  | .maxThreadsExceeded => "max_threads_exceeded"
  | .bfloat16Unsupported => "bfloat16_unsupported"
  | .fp32FtzDivergence => "fp32_ftz_divergence"
  | .tgLockstepRisk => "tg_lockstep_risk"
  | .relaxedMpDivergence => "relaxed_mp_divergence"
  | .naxUnsupported => "nax_unsupported"

/-- Hard portability issues for `m` on target hardware profile `p`. -/
def hardIssues (p : HardwareProfile) (m : LaunchMeta) : List PortabilityIssueKind :=
  let totalTg : Int := Int.ofNat m.totalTgBytes
  let maxTh : Int := Int.ofNat m.maxThreadsPerTg
  let srcFtz : Bool := m.sourceFtz.getD true
  (if decide (p.tgMemoryWorks < totalTg) then [.tgMemoryCliff] else []) ++
  (if decide (65536 < m.totalTgBytes) then [.tgMemoryOver64k] else []) ++
  (if decide (p.maxThreads < maxTh) then [.maxThreadsExceeded] else []) ++
  (if m.usesBfloat16 && (p.family == "Apple7" || p.family == "Apple8") then [.bfloat16Unsupported] else []) ++
  (if m.usesF32SubnormalSensitive && (srcFtz != p.fp32Ftz) then [.fp32FtzDivergence] else []) ++
  (if m.usesTgLockstep then [.tgLockstepRisk] else []) ++
  (if m.usesRelaxedMp then [.relaxedMpDivergence] else []) ++
  (if m.usesNax && !p.tensorNax then [.naxUnsupported] else [])

/-- Advisory (non-fatal) portability notices for `m` on target hardware profile `p`. -/
def advisoryIssues (p : HardwareProfile) (m : LaunchMeta) : List PortabilityIssueKind :=
  let totalTg : Int := Int.ofNat m.totalTgBytes
  if decide (p.tgMemoryApiLimit < totalTg) && decide (totalTg ≤ p.tgMemoryWorks) then
    [.tgMemoryOverApiLimit]
  else []

/-- Per-profile portability verdict. -/
structure ProfilePortabilityResult where
  profileId : String
  chip : String
  family : String
  compatible : Bool
  hardIssues : List PortabilityIssueKind
  advisoryIssues : List PortabilityIssueKind
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Evaluate `LaunchMeta` against a single `HardwareProfile`. -/
def checkProfile (p : HardwareProfile) (m : LaunchMeta) : ProfilePortabilityResult :=
  let hard := hardIssues p m
  let adv := advisoryIssues p m
  { profileId := p.id
    chip := p.chip
    family := p.family
    compatible := hard.isEmpty
    hardIssues := hard
    advisoryIssues := adv }

/-- Fleet-wide portability report (`--target-profile all`). -/
structure PortabilityReport where
  allCompatible : Bool
  results : List ProfilePortabilityResult
  incompatibleProfiles : List String
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Evaluate `LaunchMeta` across all profiles in `profiles` (defaults to all committed
`HwProfiles.testedProfiles`). -/
def checkAllProfiles (m : LaunchMeta) (profiles : List HardwareProfile := testedProfiles) :
    PortabilityReport :=
  let results := profiles.map (fun p => checkProfile p m)
  let bad := (results.filter (fun r => !r.compatible)).map (·.profileId)
  { allCompatible := results.all (·.compatible)
    results
    incompatibleProfiles := bad }

/-! ## Soundness & Monotonicity Theorems -/

private theorem hardIssues_nil_iff (p : HardwareProfile) (m : LaunchMeta) :
    hardIssues p m = [] ↔
      Int.ofNat m.totalTgBytes ≤ p.tgMemoryWorks ∧
      m.totalTgBytes ≤ 65536 ∧
      Int.ofNat m.maxThreadsPerTg ≤ p.maxThreads ∧
      (m.usesBfloat16 = true → p.family ≠ "Apple7" ∧ p.family ≠ "Apple8") ∧
      (m.usesF32SubnormalSensitive = true → m.sourceFtz.getD true = p.fp32Ftz) ∧
      m.usesTgLockstep = false ∧
      m.usesRelaxedMp = false ∧
      (m.usesNax = true → p.tensorNax = true) := by
  unfold hardIssues
  simp only [List.append_eq_nil_iff, ite_eq_right_iff, reduceCtorEq, imp_false,
    Bool.not_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq, bne_iff_ne, not_and, not_or, Bool.not_eq_false',
    Int.not_lt, Nat.not_lt, Decidable.not_not]
  constructor
  · intro ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
    refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩
    intro hnax
    cases hp : p.tensorNax with
    | true => rfl
    | false =>
      have := h8 hnax
      simp [hp] at this
  · intro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, ?_⟩
    intro hnax
    simp [h8 hnax]

/-- **Soundness of `checkProfile` (`portabilityCheck_sound`)**: if `(checkProfile p m).compatible = true`,
then `m` satisfies every hard hardware compatibility invariant on profile `p` (threadgroup memory
within `p.tgMemoryWorks` and `64 KiB`, threads per TG within `p.maxThreads`, native `bfloat16`
availability, matching FP32 FTZ mode when subnormal-sensitive, no lockstep/relaxed-MP portability
hazards, and NAX availability when required). -/
theorem portabilityCheck_sound (p : HardwareProfile) (m : LaunchMeta)
    (h : (checkProfile p m).compatible = true) :
    Int.ofNat m.totalTgBytes ≤ p.tgMemoryWorks ∧
    m.totalTgBytes ≤ 65536 ∧
    Int.ofNat m.maxThreadsPerTg ≤ p.maxThreads ∧
    (m.usesBfloat16 = true → p.family ≠ "Apple7" ∧ p.family ≠ "Apple8") ∧
    (m.usesF32SubnormalSensitive = true → m.sourceFtz.getD true = p.fp32Ftz) ∧
    m.usesTgLockstep = false ∧
    m.usesRelaxedMp = false ∧
    (m.usesNax = true → p.tensorNax = true) := by
  unfold checkProfile at h
  dsimp only at h
  have hnil : hardIssues p m = [] := List.isEmpty_iff.mp h
  exact (hardIssues_nil_iff p m).mp hnil

/-- Fleet-wide soundness: `(checkAllProfiles m profiles).allCompatible = true` guarantees every
profile `p ∈ profiles` is compatible with `m`. -/
theorem portabilityCheckAll_sound (m : LaunchMeta) (profiles : List HardwareProfile)
    (h : (checkAllProfiles m profiles).allCompatible = true) :
    ∀ p ∈ profiles, (checkProfile p m).compatible = true := by
  unfold checkAllProfiles at h
  dsimp only at h
  rw [List.all_eq_true] at h
  intro p hp
  exact h (checkProfile p m) (List.mem_map_of_mem hp)

/-- **Monotonicity in threadgroup memory (`portabilityCheck_monotone_tg`)**: for any profile `p`
and two launches `m1, m2` with identical feature flags and `m1.totalTgBytes ≤ m2.totalTgBytes`,
if `m2` is compatible on `p` then `m1` is also compatible on `p` (equivalently, increasing
threadgroup bytes never turns an incompatible launch into a compatible one). -/
theorem portabilityCheck_monotone_tg (p : HardwareProfile) (m1 m2 : LaunchMeta)
    (htg : m1.totalTgBytes ≤ m2.totalTgBytes)
    (hbf : m1.usesBfloat16 = m2.usesBfloat16)
    (hsub : m1.usesF32SubnormalSensitive = m2.usesF32SubnormalSensitive)
    (hlock : m1.usesTgLockstep = m2.usesTgLockstep)
    (hmp : m1.usesRelaxedMp = m2.usesRelaxedMp)
    (hnax : m1.usesNax = m2.usesNax)
    (hth : m1.maxThreadsPerTg = m2.maxThreadsPerTg)
    (hftz : m1.sourceFtz = m2.sourceFtz)
    (hcompat : (checkProfile p m2).compatible = true) :
    (checkProfile p m1).compatible = true := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := portabilityCheck_sound p m2 hcompat
  unfold checkProfile
  dsimp only
  rw [List.isEmpty_iff, hardIssues_nil_iff]
  have htgInt : Int.ofNat m1.totalTgBytes ≤ Int.ofNat m2.totalTgBytes := Int.ofNat_le.mpr htg
  refine ⟨Int.le_trans htgInt h1, Nat.le_trans htg h2, hth ▸ h3, ?_, ?_, hlock ▸ h6, hmp ▸ h7, ?_⟩
  · rw [hbf]; exact h4
  · rw [hsub, hftz]; exact h5
  · rw [hnax]; exact h8

/-- Contrapositive form of `portabilityCheck_monotone_tg`: if `m1` fails compatibility on `p`,
any launch `m2` with `m1.totalTgBytes ≤ m2.totalTgBytes` (and identical feature flags) also fails. -/
theorem portabilityCheck_monotone_tg_fail (p : HardwareProfile) (m1 m2 : LaunchMeta)
    (htg : m1.totalTgBytes ≤ m2.totalTgBytes)
    (hbf : m1.usesBfloat16 = m2.usesBfloat16)
    (hsub : m1.usesF32SubnormalSensitive = m2.usesF32SubnormalSensitive)
    (hlock : m1.usesTgLockstep = m2.usesTgLockstep)
    (hmp : m1.usesRelaxedMp = m2.usesRelaxedMp)
    (hnax : m1.usesNax = m2.usesNax)
    (hth : m1.maxThreadsPerTg = m2.maxThreadsPerTg)
    (hftz : m1.sourceFtz = m2.sourceFtz)
    (hfail : (checkProfile p m1).compatible = false) :
    (checkProfile p m2).compatible = false := by
  cases hc2 : (checkProfile p m2).compatible with
  | false => rfl
  | true =>
    have hc1 := portabilityCheck_monotone_tg p m1 m2 htg hbf hsub hlock hmp hnax hth hftz hc2
    rw [hfail] at hc1
    cases hc1

/-! ## JSON Codecs -/

private def getBoolD (j : Json) (k : String) (d : Bool) : Except String Bool :=
  match j.getObjVal? k with
  | .error _ | .ok .null => .ok d
  | .ok (.bool b) => .ok b
  | .ok v => .error s!"PortabilityCheck: {k} is not a bool: {v.compress}"

private def getOptBool (j : Json) (k : String) : Except String (Option Bool) :=
  match j.getObjVal? k with
  | .error _ | .ok .null => .ok none
  | .ok (.bool b) => .ok (some b)
  | .ok v => .error s!"PortabilityCheck: {k} is not a bool: {v.compress}"

private def getNatD (j : Json) (k : String) (d : Nat) : Except String Nat :=
  match j.getObjVal? k with
  | .error _ | .ok .null => .ok d
  | .ok (.num n) =>
    if n.exponent == 0 && n.mantissa ≥ 0 then .ok n.mantissa.toNat
    else .error s!"PortabilityCheck: {k} is not a non-negative integer"
  | .ok v => .error s!"PortabilityCheck: {k} is not an integer: {v.compress}"

def LaunchMeta.ofJson? (j : Json) : Except String LaunchMeta := do
  let staticTgBytes ← getNatD j "static_tg_bytes" 0
  let dynamicTgBytes ← getNatD j "dynamic_tg_bytes" 0
  let usesBfloat16 ← getBoolD j "uses_bfloat16" false
  let usesF32SubnormalSensitive ← getBoolD j "uses_f32_subnormal_sensitive" false
  let usesTgLockstep ← getBoolD j "uses_tg_lockstep" false
  let usesRelaxedMp ← getBoolD j "uses_relaxed_mp" false
  let usesNax ← getBoolD j "uses_nax" false
  let maxThreadsPerTg ← getNatD j "max_threads_per_tg" 1
  let sourceFtz ← getOptBool j "source_ftz"
  .ok {
    staticTgBytes, dynamicTgBytes, usesBfloat16, usesF32SubnormalSensitive,
    usesTgLockstep, usesRelaxedMp, usesNax, maxThreadsPerTg, sourceFtz
  }

def ProfilePortabilityResult.toJson (r : ProfilePortabilityResult) : Json :=
  Json.mkObj [
    ("profile_id", .str r.profileId),
    ("chip", .str r.chip),
    ("family", .str r.family),
    ("compatible", .bool r.compatible),
    ("hard_issues", .arr (r.hardIssues.map fun i => .str i.toString).toArray),
    ("advisory_issues", .arr (r.advisoryIssues.map fun i => .str i.toString).toArray)
  ]

def PortabilityReport.toJson (rep : PortabilityReport) : Json :=
  Json.mkObj [
    ("all_compatible", .bool rep.allCompatible),
    ("incompatible_profiles", .arr (rep.incompatibleProfiles.map .str).toArray),
    ("results", .arr (rep.results.map ProfilePortabilityResult.toJson).toArray)
  ]

def answerPortabilityCheck (j : Json) : Except String Json := do
  let launchMeta ← LaunchMeta.ofJson? j
  let rep := checkAllProfiles launchMeta testedProfiles
  .ok rep.toJson

end AIRLean.Verdict.PortabilityCheck
