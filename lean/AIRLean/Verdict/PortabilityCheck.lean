import AIRLean.JsonUtil
import AIRLean.Verdict.HwProfiles
import AIRLean.Verdict.Py

/-! # Cross-Generation Apple Silicon Portability Audit (`AIRLean.Verdict.PortabilityCheck`) -/

namespace AIRLean.Verdict.PortabilityCheck
open Lean AIRLean.JsonUtil AIRLean.Verdict

structure LaunchMeta where
  staticTgBytes : Nat := 0
  dynamicTgBytes : Nat := 0
  usesBfloat16 : Bool := false
  usesF32SubnormalSensitive : Bool := false
  usesTgLockstep : Bool := false
  usesRelaxedMp : Bool := false
  usesNax : Bool := false
  maxThreadsPerTg : Nat := 1
  sourceFtz : Option Bool := none
  deriving Repr, BEq, DecidableEq, Inhabited

def LaunchMeta.totalTgBytes (m : LaunchMeta) : Nat := m.staticTgBytes + m.dynamicTgBytes

inductive PortabilityIssueKind where
  | tgMemoryCliff | tgMemoryOver64k | tgMemoryOverApiLimit | maxThreadsExceeded
  | bfloat16Unsupported | fp32FtzDivergence | tgLockstepRisk | relaxedMpDivergence | naxUnsupported
  deriving Repr, BEq, DecidableEq, Inhabited

def PortabilityIssueKind.toString : PortabilityIssueKind → String
  | .tgMemoryCliff => "tg_memory_cliff" | .tgMemoryOver64k => "tg_memory_over_64k"
  | .tgMemoryOverApiLimit => "tg_memory_over_api_limit" | .maxThreadsExceeded => "max_threads_exceeded"
  | .bfloat16Unsupported => "bfloat16_unsupported" | .fp32FtzDivergence => "fp32_ftz_divergence"
  | .tgLockstepRisk => "tg_lockstep_risk" | .relaxedMpDivergence => "relaxed_mp_divergence"
  | .naxUnsupported => "nax_unsupported"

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

def advisoryIssues (p : HardwareProfile) (m : LaunchMeta) : List PortabilityIssueKind :=
  let totalTg : Int := Int.ofNat m.totalTgBytes
  if decide (p.tgMemoryApiLimit < totalTg) && decide (totalTg ≤ p.tgMemoryWorks) then [.tgMemoryOverApiLimit] else []

structure ProfilePortabilityResult where
  profileId : String
  chip : String
  family : String
  compatible : Bool
  hardIssues : List PortabilityIssueKind
  advisoryIssues : List PortabilityIssueKind
  deriving Repr, BEq, DecidableEq, Inhabited

def checkProfile (p : HardwareProfile) (m : LaunchMeta) : ProfilePortabilityResult :=
  let hard := hardIssues p m
  { profileId := p.id, chip := p.chip, family := p.family, compatible := hard.isEmpty,
    hardIssues := hard, advisoryIssues := advisoryIssues p m }

structure PortabilityReport where
  allCompatible : Bool
  results : List ProfilePortabilityResult
  incompatibleProfiles : List String
  deriving Repr, BEq, DecidableEq, Inhabited

def checkAllProfiles (m : LaunchMeta) (profiles : List HardwareProfile := testedProfiles) : PortabilityReport :=
  let results := profiles.map (checkProfile · m)
  { allCompatible := results.all (·.compatible), results,
    incompatibleProfiles := (results.filter (!·.compatible)).map (·.profileId) }

/-! ## Soundness & Monotonicity Theorems -/

private theorem hardIssues_nil_iff (p : HardwareProfile) (m : LaunchMeta) :
    hardIssues p m = [] ↔
      Int.ofNat m.totalTgBytes ≤ p.tgMemoryWorks ∧ m.totalTgBytes ≤ 65536 ∧
      Int.ofNat m.maxThreadsPerTg ≤ p.maxThreads ∧
      (m.usesBfloat16 = true → p.family ≠ "Apple7" ∧ p.family ≠ "Apple8") ∧
      (m.usesF32SubnormalSensitive = true → m.sourceFtz.getD true = p.fp32Ftz) ∧
      m.usesTgLockstep = false ∧ m.usesRelaxedMp = false ∧ (m.usesNax = true → p.tensorNax = true) := by
  unfold hardIssues
  simp only [List.append_eq_nil_iff, ite_eq_right_iff, reduceCtorEq, imp_false,
    Bool.not_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq, bne_iff_ne, not_and, not_or, Bool.not_eq_false',
    Int.not_lt, Nat.not_lt, Decidable.not_not]
  cases p.tensorNax <;> grind

theorem portabilityCheck_sound (p : HardwareProfile) (m : LaunchMeta)
    (h : (checkProfile p m).compatible = true) :
    Int.ofNat m.totalTgBytes ≤ p.tgMemoryWorks ∧ m.totalTgBytes ≤ 65536 ∧
    Int.ofNat m.maxThreadsPerTg ≤ p.maxThreads ∧
    (m.usesBfloat16 = true → p.family ≠ "Apple7" ∧ p.family ≠ "Apple8") ∧
    (m.usesF32SubnormalSensitive = true → m.sourceFtz.getD true = p.fp32Ftz) ∧
    m.usesTgLockstep = false ∧ m.usesRelaxedMp = false ∧ (m.usesNax = true → p.tensorNax = true) :=
  (hardIssues_nil_iff p m).mp (List.isEmpty_iff.mp h)

theorem portabilityCheckAll_sound (m : LaunchMeta) (profiles : List HardwareProfile)
    (h : (checkAllProfiles m profiles).allCompatible = true) :
    ∀ p ∈ profiles, (checkProfile p m).compatible = true := fun p hp =>
  List.all_eq_true.mp h (checkProfile p m) (List.mem_map_of_mem hp)

theorem portabilityCheck_monotone_tg (p : HardwareProfile) (m1 m2 : LaunchMeta)
    (htg : m1.totalTgBytes ≤ m2.totalTgBytes) (hbf : m1.usesBfloat16 = m2.usesBfloat16)
    (hsub : m1.usesF32SubnormalSensitive = m2.usesF32SubnormalSensitive)
    (hlock : m1.usesTgLockstep = m2.usesTgLockstep) (hmp : m1.usesRelaxedMp = m2.usesRelaxedMp)
    (hnax : m1.usesNax = m2.usesNax) (hth : m1.maxThreadsPerTg = m2.maxThreadsPerTg)
    (hftz : m1.sourceFtz = m2.sourceFtz) (hcompat : (checkProfile p m2).compatible = true) :
    (checkProfile p m1).compatible = true := by
  have ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := portabilityCheck_sound p m2 hcompat
  rw [checkProfile, List.isEmpty_iff, hardIssues_nil_iff]
  exact ⟨Int.le_trans (Int.ofNat_le.mpr htg) h1, Nat.le_trans htg h2, hth ▸ h3,
    hbf ▸ h4, hsub ▸ hftz ▸ h5, hlock ▸ h6, hmp ▸ h7, hnax ▸ h8⟩

theorem portabilityCheck_monotone_tg_fail (p : HardwareProfile) (m1 m2 : LaunchMeta)
    (htg : m1.totalTgBytes ≤ m2.totalTgBytes) (hbf : m1.usesBfloat16 = m2.usesBfloat16)
    (hsub : m1.usesF32SubnormalSensitive = m2.usesF32SubnormalSensitive)
    (hlock : m1.usesTgLockstep = m2.usesTgLockstep) (hmp : m1.usesRelaxedMp = m2.usesRelaxedMp)
    (hnax : m1.usesNax = m2.usesNax) (hth : m1.maxThreadsPerTg = m2.maxThreadsPerTg)
    (hftz : m1.sourceFtz = m2.sourceFtz) (hfail : (checkProfile p m1).compatible = false) :
    (checkProfile p m2).compatible = false := by
  cases hc2 : (checkProfile p m2).compatible
  · rfl
  · have := portabilityCheck_monotone_tg p m1 m2 htg hbf hsub hlock hmp hnax hth hftz hc2; simp_all

/-! ## JSON Codecs -/

private def getBoolD := AIRLean.Verdict.jOptVal "PortabilityCheck" asBool? "bool"
private def getNatD := AIRLean.Verdict.jOptVal "PortabilityCheck" asNat? "non-negative integer"
private def getOptBool := AIRLean.Verdict.jOptVal "PortabilityCheck" (fun v => (asBool? v).map some) "bool"

def LaunchMeta.ofJson? (j : Json) : Except String LaunchMeta := do
  .ok { staticTgBytes := ← getNatD j "static_tg_bytes" 0, dynamicTgBytes := ← getNatD j "dynamic_tg_bytes" 0,
        usesBfloat16 := ← getBoolD j "uses_bfloat16" false,
        usesF32SubnormalSensitive := ← getBoolD j "uses_f32_subnormal_sensitive" false,
        usesTgLockstep := ← getBoolD j "uses_tg_lockstep" false, usesRelaxedMp := ← getBoolD j "uses_relaxed_mp" false,
        usesNax := ← getBoolD j "uses_nax" false, maxThreadsPerTg := ← getNatD j "max_threads_per_tg" 1,
        sourceFtz := ← getOptBool j "source_ftz" none }

def ProfilePortabilityResult.toJson (r : ProfilePortabilityResult) : Json :=
  Json.mkObj [("profile_id", .str r.profileId), ("chip", .str r.chip), ("family", .str r.family),
    ("compatible", .bool r.compatible), ("hard_issues", jStrArr (r.hardIssues.map PortabilityIssueKind.toString)),
    ("advisory_issues", jStrArr (r.advisoryIssues.map PortabilityIssueKind.toString))]

def PortabilityReport.toJson (rep : PortabilityReport) : Json :=
  Json.mkObj [("all_compatible", .bool rep.allCompatible),
    ("incompatible_profiles", jStrArr rep.incompatibleProfiles),
    ("results", .arr (rep.results.map ProfilePortabilityResult.toJson).toArray)]

def answerPortabilityCheck (j : Json) : Except String Json := do
  .ok (checkAllProfiles (← LaunchMeta.ofJson? j) testedProfiles).toJson

end AIRLean.Verdict.PortabilityCheck
