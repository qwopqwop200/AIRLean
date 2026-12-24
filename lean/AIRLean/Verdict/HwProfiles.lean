import AIRLean.Verdict.RuleIds

/-!
# Hardware validation profiles (generated from `airlean/hw/profiles/*.json`)

Do not hand-edit this file: add or update a JSON profile under `airlean/hw/profiles/`
(via `scripts/hw_profile.py --write`) and run `scripts/sync_hw_profiles.py`.
`tests/cli/test_hw_profiles.py` fails if this file drifts from `airlean/hw/profiles/*.json`.
-/

namespace AIRLean.Verdict

/-- Producers whose verdicts depend on hardware-measured floating-point, rounding, flush,
math-table, or ULP bounds (`diffexec`, `fuzz`, `op-cpu-check`). -/
def measuredSources : List String := ["diffexec", "fuzz", "op-cpu-check"]

/-- One validated Apple Silicon chip + macOS build profile (`docs/schema/hw-profile-v1.json`).
A partial profile unlocks only the `verifiedRules` / `verifiedSources` / `allowsMeasuredTags`
confirmed by GPU probes on that build; unverified measured evidence stays capped at SUSPECT. -/
structure HardwareProfile where
  id : String
  family : String
  macos : String
  osBuild : String
  chip : String
  simdWidth : Int := 32
  maxThreads : Int := 1024
  tgMemoryApiLimit : Int := 32768
  tgMemoryWorks : Int := 65536
  gridAxisWrap : Int := 4294967296
  verifiedRules : List String := measuredRules
  verifiedSources : List String := measuredSources
  allowsMeasuredTags : Bool := true
  fp32Ftz : Bool := true
  tensorNax : Bool := false
  naxCoopTensorLayoutVerified : Bool := false
  naxConv2dLayoutVerified : Bool := false
  mmaBlockWidth : Option Nat := none
  deriving Repr, BEq

def normFamily (s : String) : String :=
  match s.toList with
  | [] => ""
  | c :: cs => String.ofList (c.toUpper :: cs.map Char.toLower)

def normMacos (s : String) : String :=
  match s.splitOn "." with
  | a :: b :: _ => s!"{a}.{b}"
  | _ => s

def normBuild (s : String) : String :=
  s.trimAscii.toString.toUpper

def normChip (s : String) : String :=
  s.trimAscii.toString

/-- Generated from `airlean/hw/profiles/*.json` by `scripts/sync_hw_profiles.py`. -/
def testedProfiles : List HardwareProfile := [
  { id := "apple-m5-pro-macos-27.3-26c62"
    family := "Apple10"
    macos := "27.3"
    osBuild := "26C62"
    chip := "Apple M5 Pro"
    simdWidth := 32
    maxThreads := 1024
    tgMemoryApiLimit := 32768
    tgMemoryWorks := 65536
    gridAxisWrap := 4294967296
    verifiedRules := [
      "race-relaxed-flag",
      "grid-axis-wrap",
      "launch-threads",
      "launch-tg-memory",
      "dispatch-race",
      "dispatch-race-war-waw",
      "gpu-interp-mismatch",
      "format-signature",
      "misaligned-merged-load"
    ]
    verifiedSources := [
      "diffexec",
      "fuzz",
      "op-cpu-check"
    ]
    allowsMeasuredTags := true
    fp32Ftz := true
    tensorNax := true
    naxCoopTensorLayoutVerified := true
    naxConv2dLayoutVerified := true
    mmaBlockWidth := none },
  { id := "apple-m5-pro-macos-27.3-26c91"
    family := "Apple10"
    macos := "27.3"
    osBuild := "26C91"
    chip := "Apple M5 Pro"
    simdWidth := 32
    maxThreads := 1024
    tgMemoryApiLimit := 32768
    tgMemoryWorks := 65536
    gridAxisWrap := 4294967296
    verifiedRules := [
      "race-relaxed-flag",
      "grid-axis-wrap",
      "launch-threads",
      "launch-tg-memory",
      "dispatch-race",
      "dispatch-race-war-waw",
      "gpu-interp-mismatch",
      "format-signature",
      "misaligned-merged-load"
    ]
    verifiedSources := [
      "diffexec",
      "fuzz",
      "op-cpu-check"
    ]
    allowsMeasuredTags := true
    fp32Ftz := true
    tensorNax := true
    naxCoopTensorLayoutVerified := true
    naxConv2dLayoutVerified := true
    mmaBlockWidth := none },
  { id := "apple-m6-macos-27.2-26b123"
    family := "Apple11"
    macos := "27.2"
    osBuild := "26B123"
    chip := "Apple M6"
    simdWidth := 32
    maxThreads := 1024
    tgMemoryApiLimit := 32768
    tgMemoryWorks := 65536
    gridAxisWrap := 4294967296
    verifiedRules := [
      "race-relaxed-flag",
      "grid-axis-wrap",
      "launch-threads",
      "launch-tg-memory",
      "dispatch-race",
      "dispatch-race-war-waw",
      "gpu-interp-mismatch",
      "format-signature",
      "misaligned-merged-load"
    ]
    verifiedSources := [
      "diffexec",
      "fuzz",
      "op-cpu-check"
    ]
    allowsMeasuredTags := true
    fp32Ftz := false
    tensorNax := true
    naxCoopTensorLayoutVerified := false
    naxConv2dLayoutVerified := false
    mmaBlockWidth := none },
  { id := "apple-m1-macos-26.7-25g342"
    family := "Apple7"
    macos := "26.7"
    osBuild := "25G342"
    chip := "Apple M1"
    simdWidth := 32
    maxThreads := 1024
    tgMemoryApiLimit := 32768
    tgMemoryWorks := 49152
    gridAxisWrap := 4294967296
    verifiedRules := [
      "grid-axis-wrap",
      "launch-threads",
      "launch-tg-memory",
      "dispatch-race",
      "dispatch-race-war-waw",
      "misaligned-merged-load",
      "gpu-interp-mismatch"
    ]
    verifiedSources := [
      "fuzz",
      "op-cpu-check",
      "diffexec"
    ]
    allowsMeasuredTags := false
    fp32Ftz := true
    tensorNax := false
    naxCoopTensorLayoutVerified := false
    naxConv2dLayoutVerified := false
    mmaBlockWidth := none },
  { id := "apple-m1-macos-27.2-26b131"
    family := "Apple7"
    macos := "27.2"
    osBuild := "26B131"
    chip := "Apple M1"
    simdWidth := 32
    maxThreads := 1024
    tgMemoryApiLimit := 32768
    tgMemoryWorks := 49152
    gridAxisWrap := 4294967296
    verifiedRules := [
      "grid-axis-wrap",
      "launch-threads",
      "launch-tg-memory",
      "dispatch-race",
      "dispatch-race-war-waw",
      "misaligned-merged-load",
      "gpu-interp-mismatch"
    ]
    verifiedSources := [
      "fuzz",
      "op-cpu-check",
      "diffexec"
    ]
    allowsMeasuredTags := false
    fp32Ftz := true
    tensorNax := false
    naxCoopTensorLayoutVerified := false
    naxConv2dLayoutVerified := false
    mmaBlockWidth := none },
  { id := "apple-m2-macos-26.7-25g342"
    family := "Apple8"
    macos := "26.7"
    osBuild := "25G342"
    chip := "Apple M2"
    simdWidth := 32
    maxThreads := 1024
    tgMemoryApiLimit := 32768
    tgMemoryWorks := 49152
    gridAxisWrap := 4294967296
    verifiedRules := [
      "grid-axis-wrap",
      "launch-threads",
      "launch-tg-memory",
      "dispatch-race",
      "dispatch-race-war-waw",
      "misaligned-merged-load",
      "gpu-interp-mismatch"
    ]
    verifiedSources := [
      "fuzz",
      "op-cpu-check",
      "diffexec"
    ]
    allowsMeasuredTags := false
    fp32Ftz := true
    tensorNax := false
    naxCoopTensorLayoutVerified := false
    naxConv2dLayoutVerified := false
    mmaBlockWidth := none },
  { id := "apple-m2-macos-27.2-26b131"
    family := "Apple8"
    macos := "27.2"
    osBuild := "26B131"
    chip := "Apple M2"
    simdWidth := 32
    maxThreads := 1024
    tgMemoryApiLimit := 32768
    tgMemoryWorks := 49152
    gridAxisWrap := 4294967296
    verifiedRules := [
      "grid-axis-wrap",
      "launch-threads",
      "launch-tg-memory",
      "dispatch-race",
      "dispatch-race-war-waw",
      "misaligned-merged-load",
      "gpu-interp-mismatch"
    ]
    verifiedSources := [
      "fuzz",
      "op-cpu-check",
      "diffexec"
    ]
    allowsMeasuredTags := false
    fp32Ftz := true
    tensorNax := false
    naxCoopTensorLayoutVerified := false
    naxConv2dLayoutVerified := false
    mmaBlockWidth := none },
  { id := "apple-m4-pro-macos-27.2-26b123"
    family := "Apple9"
    macos := "27.2"
    osBuild := "26B123"
    chip := "Apple M4 Pro"
    simdWidth := 32
    maxThreads := 1024
    tgMemoryApiLimit := 32768
    tgMemoryWorks := 65536
    gridAxisWrap := 4294967296
    verifiedRules := [
      "race-relaxed-flag",
      "grid-axis-wrap",
      "launch-threads",
      "launch-tg-memory",
      "dispatch-race",
      "dispatch-race-war-waw",
      "gpu-interp-mismatch",
      "format-signature",
      "misaligned-merged-load"
    ]
    verifiedSources := [
      "diffexec",
      "fuzz",
      "op-cpu-check"
    ]
    allowsMeasuredTags := true
    fp32Ftz := true
    tensorNax := false
    naxCoopTensorLayoutVerified := false
    naxConv2dLayoutVerified := false
    mmaBlockWidth := none }
]

/-- Builds `(GPU family, macOS major.minor, OS build, chip)` with a committed hardware profile. -/
def testedBuilds : List (String × String × String × String) :=
  testedProfiles.map fun p => (p.family, p.macos, p.osBuild, p.chip)

def profileMatches (p : HardwareProfile) (family macos osBuild chip : String) : Bool :=
  p.family == normFamily family &&
  p.macos == normMacos macos &&
  p.osBuild == normBuild osBuild &&
  p.chip == normChip chip

def profileFor (family macos osBuild chip : String) : Option HardwareProfile :=
  testedProfiles.find? fun p => profileMatches p family macos osBuild chip

def buildTested (family macos osBuild chip : String) : Bool :=
  (profileFor family macos osBuild chip).isSome

/-- Every `verifiedRules` entry in every committed profile is a declared `measuredRules` id. -/
theorem testedProfiles_rules_subset :
    ∀ p ∈ testedProfiles, ∀ r ∈ p.verifiedRules, r ∈ measuredRules := by decide

/-- Every `verifiedSources` entry in every committed profile is a declared `measuredSources` id. -/
theorem testedProfiles_sources_subset :
    ∀ p ∈ testedProfiles, ∀ s ∈ p.verifiedSources, s ∈ measuredSources := by decide

/-- No committed profile may claim verified NAX layouts unless `tensorNax` is enabled. -/
theorem testedProfiles_nax_layouts_require_nax :
    ∀ p ∈ testedProfiles,
      (p.naxCoopTensorLayoutVerified = true ∨ p.naxConv2dLayoutVerified = true) →
        p.tensorNax = true := by decide

end AIRLean.Verdict
