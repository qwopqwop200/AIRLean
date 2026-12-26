import Lean.Data.Json
import AIRLean.JsonUtil
import AIRLean.Verdict.JsonLax

/-!
# Pure Lean 4 Findings Diff & Regression Gate (`AIRLean.Verdict.DiffCheck`)

Deterministic, kernel-checked Lean 4 findings diff (`Cmd.ReportCmd`): compares a baseline
and current `airlean-findings` schema-v1 document by fingerprint (falling back to
`(kind, kernel, line)` when `fingerprint` is empty), computes `added`, `resolved`, `escalated`,
`demoted`, `unchanged`, and `coverageDrop`, and decides the canonical CI exit code
(`0` = clean, `1` = finding regression, `3` = coverage drop).

100% pure Lean 4: zero `sorry`, zero `partial def`, zero FFI, standard axioms only.

## Headline soundness theorems
* `diff_identical_no_regressions` — diffing identical findings documents produces
  `added = []`, `escalated = []`, `demoted = []`, `resolved = []`, `coverageDrop = false`,
  and exit code `0`.
* `decideDiffExit_added_strong_exits_one` — any unsuppressed added `CONFIRMED` or `DEFINITE`
  finding under default `--fail-on` exits `1`.
* `decideDiffExit_escalated_strong_exits_one` — any unsuppressed escalated finding landing in
  `CONFIRMED` or `DEFINITE` under default `--fail-on` exits `1`.
* `decideDiffExit_coverage_drop_exits_three` — when no finding fails the tier gate,
  `failOnCoverageDrop = true`, and `coverageDrop = true`, exit code is `3`.
-/

namespace AIRLean.Verdict.DiffCheck
open Lean
open AIRLean.JsonUtil (jBool jGet? jNat jStr jStr? jStrList)

/-- Canonical finding confidence tier. -/
inductive Tier where
  | confirmed
  | definite
  | suspect
  | other (raw : String)
  deriving Repr, BEq, DecidableEq, Inhabited

def Tier.ofString : String → Tier
  | "confirmed" | "CONFIRMED" => .confirmed
  | "definite"  | "DEFINITE"  => .definite
  | "suspect"   | "SUSPECT"   => .suspect
  | s => .other s

def Tier.toString : Tier → String
  | .confirmed => "confirmed"
  | .definite  => "definite"
  | .suspect   => "suspect"
  | .other s   => s

/-- Severity rank: smaller is stronger (`0 = confirmed`, `1 = definite`, `2 = suspect`, `3 = other`). -/
def Tier.rank : Tier → Nat
  | .confirmed => 0
  | .definite  => 1
  | .suspect   => 2
  | .other _   => 3

/-- Default `--fail-on` tiers: `CONFIRMED` and `DEFINITE`. -/
def defaultFailOnTiers : List Tier := [.confirmed, .definite]

/-- Prefix used for baseline-suppressed findings (which still count as active for diffing). -/
def baselineSuppressedPrefix : String := "baseline ("

/-- True when a suppression string represents a user suppression (not a baseline suppression). -/
def isUserSuppressedStr (sup : String) : Bool :=
  !sup.isEmpty && !sup.startsWith baselineSuppressedPrefix

/-- Minimal authoritative representation of one finding in an `airlean-findings` document. -/
structure FindingEntry where
  fingerprint : String := ""
  tier : Tier := .suspect
  kind : String := ""
  kernel : String := ""
  src : String := ""
  line : Nat := 0
  message : String := ""
  suppressed : String := ""
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Canonical identity key: explicit `fingerprint` if non-empty, else `(kind, kernel, line)` fallback. -/
def FindingEntry.identityKey (f : FindingEntry) : String :=
  if !f.fingerprint.isEmpty then f.fingerprint
  else s!"{f.kind}\x00{f.kernel}\x00{f.line}"

/-- True when `f` carries a non-baseline user suppression. -/
def FindingEntry.isUserSuppressed (f : FindingEntry) : Bool :=
  isUserSuppressedStr f.suppressed

def FindingEntry.toJson (f : FindingEntry) : Json :=
  Json.mkObj [
    ("fingerprint", .str f.identityKey),
    ("tier", .str f.tier.toString),
    ("kind", .str f.kind),
    ("kernel", .str f.kernel),
    ("src", .str f.src),
    ("line", .num f.line),
    ("message", .str f.message),
    ("suppressed", .str f.suppressed)
  ]

/-- Tier transition for a finding present in both baseline and current documents. -/
structure TierMove where
  fingerprint : String
  kind : String
  kernel : String
  src : String := ""
  line : Nat := 0
  message : String := ""
  oldTier : Tier
  newTier : Tier
  suppressed : String := ""
  deriving Repr, BEq, DecidableEq, Inhabited

def TierMove.toJson (direction : String) (m : TierMove) : Json :=
  Json.mkObj [
    ("fingerprint", .str m.fingerprint),
    ("kind", .str m.kind),
    ("kernel", .str m.kernel),
    ("src", .str m.src),
    ("line", .num m.line),
    ("message", .str m.message),
    ("old_tier", .str m.oldTier.toString),
    ("new_tier", .str m.newTier.toString),
    ("direction", .str direction),
    ("suppressed", .str m.suppressed)
  ]

/-- Coverage metadata extracted from an `airlean-findings` document. -/
structure CoverageSummary where
  launches : Nat := 0
  full : Nat := 0
  crashed : Bool := false
  recordingGaps : List String := []
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Parsed `airlean-findings` document for diffing. -/
structure FindingsDoc where
  findings : List FindingEntry := []
  coverage : CoverageSummary := {}
  exitCode : Nat := 0
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Complete structured diff between a baseline and a current `FindingsDoc`. -/
structure DiffResult where
  added : List FindingEntry := []
  resolved : List FindingEntry := []
  escalated : List TierMove := []
  demoted : List TierMove := []
  unchanged : List FindingEntry := []
  coverageDrop : Bool := false
  baselineFull : Nat := 0
  currentFull : Nat := 0
  baselineLaunches : Nat := 0
  currentLaunches : Nat := 0
  deriving Repr, BEq, DecidableEq, Inhabited

/-! ## Pure association-list indexing & diffing -/

/-- Look up the first entry matching key `k` in an association list. -/
def lookupKey : List (String × FindingEntry) → String → Option FindingEntry
  | [], _ => none
  | (k', v) :: rest, k => if k' == k then some v else lookupKey rest k

/-- Insert or update `k -> item` keeping whichever entry has the stronger (smaller-rank) tier.
Preserves uniqueness of keys. -/
def upsertStrongest (k : String) (item : FindingEntry) :
    List (String × FindingEntry) → List (String × FindingEntry)
  | [] => [(k, item)]
  | (k', prev) :: rest =>
    if k' == k then
      if item.tier.rank < prev.tier.rank then (k', item) :: rest
      else (k', prev) :: rest
    else
      (k', prev) :: upsertStrongest k item rest

/-- Index findings by `identityKey`, keeping strongest tier per key and optionally omitting
user-suppressed entries. -/
def indexFindingsAux (includeSuppressed : Bool) (acc : List (String × FindingEntry)) :
    List FindingEntry → List (String × FindingEntry)
  | [] => acc
  | f :: fs =>
    if !includeSuppressed && f.isUserSuppressed then
      indexFindingsAux includeSuppressed acc fs
    else
      indexFindingsAux includeSuppressed (upsertStrongest f.identityKey f acc) fs

def indexFindings (fs : List FindingEntry) (includeSuppressed : Bool := false) :
    List (String × FindingEntry) :=
  indexFindingsAux includeSuppressed [] fs

/-- Compute `coverageDrop`: true when `current.full < baseline.full`, or a new crash occurred,
or a new recording gap appeared. -/
def computeCoverageDrop (baseline current : CoverageSummary) : Bool :=
  (current.full < baseline.full) ||
  (current.crashed && !baseline.crashed) ||
  current.recordingGaps.any (fun g => !baseline.recordingGaps.contains g)

private def mkTierMove (k : String) (oldItem item : FindingEntry) : TierMove :=
  { fingerprint := k, kind := item.kind, kernel := item.kernel, src := item.src,
    line := item.line, message := item.message, oldTier := oldItem.tier,
    newTier := item.tier, suppressed := item.suppressed }

/-- Diff a `baseline` and `current` `FindingsDoc`. -/
def diffDocs (baseline current : FindingsDoc) (includeSuppressed : Bool := false) : DiffResult :=
  let oldIdx := indexFindings baseline.findings includeSuppressed
  let newIdx := indexFindings current.findings includeSuppressed
  let added := newIdx.filterMap fun (k, item) =>
    if (lookupKey oldIdx k).isNone then some item else none
  let resolved := oldIdx.filterMap fun (k, item) =>
    if (lookupKey newIdx k).isNone then some item else none
  let tierMoves (cmp : Nat → Nat → Bool) := newIdx.filterMap fun (k, item) =>
    (lookupKey oldIdx k).bind fun oldItem =>
      if cmp item.tier.rank oldItem.tier.rank then some (mkTierMove k oldItem item) else none
  let unchanged := newIdx.filterMap fun (k, item) =>
    (lookupKey oldIdx k).bind fun oldItem =>
      if item.tier.rank == oldItem.tier.rank then some item else none
  { added
    resolved
    escalated := tierMoves (· < ·)
    demoted := tierMoves (fun n o => o < n)
    unchanged
    coverageDrop := computeCoverageDrop baseline.coverage current.coverage
    baselineFull := baseline.coverage.full
    currentFull := current.coverage.full
    baselineLaunches := baseline.coverage.launches
    currentLaunches := current.coverage.launches }

/-- True when an added finding triggers CI failure under `failOnTiers`. -/
def isFailingAdded (failOnTiers : List Tier) (f : FindingEntry) : Bool :=
  !f.isUserSuppressed && failOnTiers.contains f.tier

/-- True when an escalated finding triggers CI failure under `failOnTiers`. -/
def isFailingEscalated (failOnTiers : List Tier) (m : TierMove) : Bool :=
  !isUserSuppressedStr m.suppressed && failOnTiers.contains m.newTier

/-- Pure Lean CI exit-code decider for `airlean diff`:
* `1` if any unsuppressed added or escalated finding lands in `failOnTiers`
* `3` if no finding fails, `failOnCoverageDrop = true`, and `diff.coverageDrop = true`
* `0` otherwise. -/
def decideDiffExit (failOnTiers : List Tier) (failOnCoverageDrop : Bool) (diff : DiffResult) : Nat :=
  if diff.added.any (isFailingAdded failOnTiers) then 1
  else if diff.escalated.any (isFailingEscalated failOnTiers) then 1
  else if failOnCoverageDrop && diff.coverageDrop then 3
  else 0

/-! ## JSON codecs (`airlean-findings` schema v1 -> `airlean-diff` JSON) -/

private def reqFindingStr (j : Json) (k : String) : Except String String :=
  match jStr? j k with
  | some s => pure s
  | none => throw s!"diff: finding missing string field '{k}'"

def FindingEntry.ofJson (j : Json) : Except String FindingEntry := do
  match j with
  | .obj _ => pure ()
  | _ => throw "diff: finding entry must be a JSON object"
  let tierStr ← reqFindingStr j "tier"
  let kind ← reqFindingStr j "kind"
  let kernel ← reqFindingStr j "kernel"
  let suppressed := match jGet? j "details" with
    | some det => jStr det "suppressed"
    | none => jStr j "suppressed"
  pure {
    fingerprint := jStr j "fingerprint"
    tier := Tier.ofString tierStr
    kind, kernel
    src := jStr j "src"
    line := jNat j "line"
    message := jStr j "message"
    suppressed
  }

def FindingsDoc.ofJson (j : Json) : Except String FindingsDoc := do
  match j with
  | .obj _ => pure ()
  | _ => throw "diff: findings document must be a JSON object"
  match jGet? j "schema" with
  | some (.str "airlean-findings") | none => pure ()
  | some v => throw s!"diff: unexpected schema {v.compress} (expected \"airlean-findings\")"
  match jGet? j "schema_version" with
  | none => pure ()
  | some v =>
    match v.getInt? with
    | .ok 1 => pure ()
    | _ => throw s!"diff: unsupported schema_version {v.compress} (expected 1)"
  let findings ← match jGet? j "findings" with
    | none | some .null => pure []
    | some (.arr a) => a.toList.mapM FindingEntry.ofJson
    | some _ => throw "diff: 'findings' must be a JSON array"
  let coverage : CoverageSummary := match jGet? j "coverage" with
    | some cov => {
        launches := jNat cov "launches"
        full := jNat cov "full"
        crashed := jBool cov "crashed"
        recordingGaps := jStrList cov "recording"
      }
    | none => {}
  pure { findings, coverage, exitCode := jNat j "exit_code" }

def DiffResult.toJson (r : DiffResult) (exitCode : Nat) : Json :=
  let tierChanges :=
    r.escalated.map (TierMove.toJson "upgraded") ++
    r.demoted.map (TierMove.toJson "downgraded")
  Json.mkObj [
    ("schema", .str "airlean-diff"),
    ("schema_version", .num 1),
    ("exit_code", .num exitCode),
    ("summary", Json.mkObj [
      ("added", .num r.added.length),
      ("resolved", .num r.resolved.length),
      ("escalated", .num r.escalated.length),
      ("demoted", .num r.demoted.length),
      ("tier_changed", .num tierChanges.length),
      ("unchanged", .num r.unchanged.length)
    ]),
    ("added", .arr (r.added.map FindingEntry.toJson).toArray),
    ("resolved", .arr (r.resolved.map FindingEntry.toJson).toArray),
    ("escalated", .arr (r.escalated.map (TierMove.toJson "upgraded")).toArray),
    ("demoted", .arr (r.demoted.map (TierMove.toJson "downgraded")).toArray),
    ("tier_changes", .arr tierChanges.toArray),
    ("unchanged", .arr (r.unchanged.map FindingEntry.toJson).toArray),
    ("coverage", Json.mkObj [
      ("dropped", .bool r.coverageDrop),
      ("baseline_full", .num r.baselineFull),
      ("current_full", .num r.currentFull),
      ("baseline_launches", .num r.baselineLaunches),
      ("current_launches", .num r.currentLaunches)
    ])
  ]

/-! ## Soundness theorems -/

private theorem lookupKey_mem_of_nodup :
    ∀ (xs : List (String × FindingEntry)) (k : String) (v : FindingEntry),
      (xs.map Prod.fst).Nodup → (k, v) ∈ xs → lookupKey xs k = some v
  | [], _, _, _, hMem => by cases hMem
  | (k', v') :: rest, k, v, hNodup, hMem => by
    simp only [List.map_cons, List.nodup_cons] at hNodup
    rcases List.mem_cons.mp hMem with hEq | hTail
    · cases hEq; simp [lookupKey]
    · have hNe : k' ≠ k := fun h => hNodup.1 (h ▸ List.mem_map.mpr ⟨(k, v), hTail, rfl⟩)
      simp [lookupKey, beq_false_of_ne hNe, lookupKey_mem_of_nodup rest k v hNodup.2 hTail]

private theorem mem_map_fst_upsertStrongest (k : String) (item : FindingEntry)
    (xs : List (String × FindingEntry)) (x : String) :
    x ∈ (upsertStrongest k item xs).map Prod.fst ↔ x = k ∨ x ∈ xs.map Prod.fst := by
  induction xs with
  | nil => simp [upsertStrongest]
  | cons p rest ih =>
    rcases p with ⟨k', prev⟩
    simp only [upsertStrongest]
    by_cases hEq : k' = k
    · subst hEq; simp only [beq_self_eq_true, ↓reduceIte]; split <;> simp
    · simp only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.mem_cons, ih]
      grind

private theorem nodup_upsertStrongest (k : String) (item : FindingEntry)
    (xs : List (String × FindingEntry)) (h : (xs.map Prod.fst).Nodup) :
    ((upsertStrongest k item xs).map Prod.fst).Nodup := by
  induction xs with
  | nil => simp [upsertStrongest]
  | cons p rest ih =>
    rcases p with ⟨k', prev⟩
    simp only [List.map_cons, List.nodup_cons] at h
    simp only [upsertStrongest]
    by_cases hEq : k' = k
    · subst hEq; simp only [beq_self_eq_true, ↓reduceIte]; split <;> simp [h.1, h.2]
    · simp only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.nodup_cons,
        mem_map_fst_upsertStrongest]
      exact ⟨fun hOr => hOr.elim hEq h.1, ih h.2⟩

private theorem nodup_indexFindingsAux (includeSuppressed : Bool)
    (acc : List (String × FindingEntry)) (fs : List FindingEntry)
    (hAcc : (acc.map Prod.fst).Nodup) :
    ((indexFindingsAux includeSuppressed acc fs).map Prod.fst).Nodup := by
  induction fs generalizing acc with
  | nil => exact hAcc
  | cons f rest ih =>
    simp only [indexFindingsAux]
    split
    · exact ih acc hAcc
    · exact ih _ (nodup_upsertStrongest f.identityKey f acc hAcc)

private theorem nodup_indexFindings (fs : List FindingEntry) (includeSuppressed : Bool) :
    ((indexFindings fs includeSuppressed).map Prod.fst).Nodup :=
  nodup_indexFindingsAux includeSuppressed [] fs (by simp)

private theorem computeCoverageDrop_self (c : CoverageSummary) :
    computeCoverageDrop c c = false := by
  unfold computeCoverageDrop
  have h3 : c.recordingGaps.any (fun g => !c.recordingGaps.contains g) = false :=
    List.any_eq_false.mpr fun g hg => by simp [hg]
  cases c.crashed <;> simp [h3]

/-- **Identity theorem (`diff_identical_no_regressions`)**: diffing a findings document against
itself produces empty `added`, `escalated`, `demoted`, and `resolved`, `coverageDrop = false`,
and exit code `0` for any `--fail-on` policy and `--fail-on-coverage-drop` setting. -/
theorem diff_identical_no_regressions (doc : FindingsDoc)
    (failOnTiers : List Tier := defaultFailOnTiers)
    (failOnCoverageDrop : Bool := true)
    (includeSuppressed : Bool := false) :
    let d := diffDocs doc doc includeSuppressed
    d.added = [] ∧ d.escalated = [] ∧ d.demoted = [] ∧ d.resolved = [] ∧
      d.coverageDrop = false ∧ decideDiffExit failOnTiers failOnCoverageDrop d = 0 := by
  dsimp only
  have hLookup : ∀ p ∈ indexFindings doc.findings includeSuppressed,
      lookupKey (indexFindings doc.findings includeSuppressed) p.1 = some p.2 := fun p hp =>
    lookupKey_mem_of_nodup _ p.1 p.2 (nodup_indexFindings doc.findings includeSuppressed) hp
  have hNone : (indexFindings doc.findings includeSuppressed).filterMap
      (fun (k, item) => if (lookupKey (indexFindings doc.findings includeSuppressed) k).isNone then some item else none) = [] :=
    List.filterMap_eq_nil_iff.mpr fun p hp => by simp [hLookup p hp]
  have hMove (cmp : Nat → Nat → Bool) (hirr : ∀ n, cmp n n = false) :
      (indexFindings doc.findings includeSuppressed).filterMap (fun (k, item) =>
        (lookupKey (indexFindings doc.findings includeSuppressed) k).bind fun oldItem =>
          if cmp item.tier.rank oldItem.tier.rank then some (mkTierMove k oldItem item) else none) = [] :=
    List.filterMap_eq_nil_iff.mpr fun p hp => by simp [hLookup p hp, hirr]
  have hAdded : (diffDocs doc doc includeSuppressed).added = [] := hNone
  have hEsc : (diffDocs doc doc includeSuppressed).escalated = [] := hMove (· < ·) (fun n => by simp)
  have hDem : (diffDocs doc doc includeSuppressed).demoted = [] := hMove (fun n o => o < n) (fun n => by simp)
  have hCov : (diffDocs doc doc includeSuppressed).coverageDrop = false := computeCoverageDrop_self doc.coverage
  exact ⟨hAdded, hEsc, hDem, hNone, hCov, by simp [decideDiffExit, hAdded, hEsc, hCov]⟩

private theorem strong_defaultFailOn {sup : Bool} {t : Tier}
    (hUnsup : sup = false) (hStrong : t = .confirmed ∨ t = .definite) :
    (!sup && defaultFailOnTiers.contains t) = true := by
  rcases hStrong with rfl | rfl <;> simp [hUnsup, defaultFailOnTiers] <;> decide

/-- **Regression gate soundness (added findings)**: any unsuppressed added `CONFIRMED` or
`DEFINITE` finding under `defaultFailOnTiers` exits `1`. -/
theorem decideDiffExit_added_strong_exits_one
    (diff : DiffResult) (f : FindingEntry) (failOnCoverageDrop : Bool)
    (hMem : f ∈ diff.added)
    (hUnsup : f.isUserSuppressed = false)
    (hStrong : f.tier = .confirmed ∨ f.tier = .definite) :
    decideDiffExit defaultFailOnTiers failOnCoverageDrop diff = 1 := by
  have hAny : diff.added.any (isFailingAdded defaultFailOnTiers) = true :=
    List.any_eq_true.mpr ⟨f, hMem, strong_defaultFailOn hUnsup hStrong⟩
  simp [decideDiffExit, hAny]

/-- **Regression gate soundness (escalated findings)**: any unsuppressed escalated finding
landing in `CONFIRMED` or `DEFINITE` under `defaultFailOnTiers` exits `1`. -/
theorem decideDiffExit_escalated_strong_exits_one
    (diff : DiffResult) (m : TierMove) (failOnCoverageDrop : Bool)
    (hMem : m ∈ diff.escalated)
    (hUnsup : isUserSuppressedStr m.suppressed = false)
    (hStrong : m.newTier = .confirmed ∨ m.newTier = .definite) :
    decideDiffExit defaultFailOnTiers failOnCoverageDrop diff = 1 := by
  have hAny : diff.escalated.any (isFailingEscalated defaultFailOnTiers) = true :=
    List.any_eq_true.mpr ⟨m, hMem, strong_defaultFailOn hUnsup hStrong⟩
  unfold decideDiffExit; split <;> simp [hAny]

/-- **Coverage-drop gate soundness**: when no added or escalated findings fail `failOnTiers`,
`failOnCoverageDrop = true`, and `diff.coverageDrop = true`, `decideDiffExit` returns `3`. -/
theorem decideDiffExit_coverage_drop_exits_three
    (failOnTiers : List Tier) (diff : DiffResult)
    (hNoAdded : diff.added.any (isFailingAdded failOnTiers) = false)
    (hNoEsc : diff.escalated.any (isFailingEscalated failOnTiers) = false)
    (hDrop : diff.coverageDrop = true) :
    decideDiffExit failOnTiers true diff = 3 := by
  simp [decideDiffExit, hNoAdded, hNoEsc, hDrop]

end AIRLean.Verdict.DiffCheck
