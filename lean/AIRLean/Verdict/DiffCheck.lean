import Lean.Data.Json
import AIRLean.Verdict.JsonLax

/-!
# Pure Lean 4 Findings Diff & Regression Gate (`AIRLean.Verdict.DiffCheck`)

Deterministic, kernel-checked Lean 4 port of `airlean/report/diff.py`: compares a baseline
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

/-- Diff a `baseline` and `current` `FindingsDoc`. -/
def diffDocs (baseline current : FindingsDoc) (includeSuppressed : Bool := false) : DiffResult :=
  let oldIdx := indexFindings baseline.findings includeSuppressed
  let newIdx := indexFindings current.findings includeSuppressed
  let added := newIdx.filterMap fun (k, item) =>
    match lookupKey oldIdx k with
    | none => some item
    | some _ => none
  let resolved := oldIdx.filterMap fun (k, item) =>
    match lookupKey newIdx k with
    | none => some item
    | some _ => none
  let escalated := newIdx.filterMap fun (k, item) =>
    match lookupKey oldIdx k with
    | some oldItem =>
      if item.tier.rank < oldItem.tier.rank then
        some {
          fingerprint := k
          kind := item.kind
          kernel := item.kernel
          src := item.src
          line := item.line
          message := item.message
          oldTier := oldItem.tier
          newTier := item.tier
          suppressed := item.suppressed
        }
      else none
    | none => none
  let demoted := newIdx.filterMap fun (k, item) =>
    match lookupKey oldIdx k with
    | some oldItem =>
      if oldItem.tier.rank < item.tier.rank then
        some {
          fingerprint := k
          kind := item.kind
          kernel := item.kernel
          src := item.src
          line := item.line
          message := item.message
          oldTier := oldItem.tier
          newTier := item.tier
          suppressed := item.suppressed
        }
      else none
    | none => none
  let unchanged := newIdx.filterMap fun (k, item) =>
    match lookupKey oldIdx k with
    | some oldItem =>
      if item.tier.rank == oldItem.tier.rank then some item else none
    | none => none
  { added
    resolved
    escalated
    demoted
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

private def getOptStr (j : Json) (k : String) (d : String := "") : String :=
  match j.getObjVal? k with
  | .ok (.str s) => s
  | _ => d

private def getOptNat (j : Json) (k : String) (d : Nat := 0) : Nat :=
  match j.getObjVal? k with
  | .ok v =>
    match v.getInt? with
    | .ok i => if i ≥ 0 then i.toNat else d
    | .error _ => d
  | .error _ => d

private def getOptBool (j : Json) (k : String) (d : Bool := false) : Bool :=
  match j.getObjVal? k with
  | .ok (.bool b) => b
  | _ => d

private def getOptStrList (j : Json) (k : String) : List String :=
  match j.getObjVal? k with
  | .ok (.arr a) => a.toList.filterMap fun v => match v with | .str s => some s | _ => none
  | _ => []

def FindingEntry.ofJson (j : Json) : Except String FindingEntry := do
  match j with
  | .obj _ => pure ()
  | _ => throw "diff: finding entry must be a JSON object"
  let tierStr ← match j.getObjVal? "tier" with
    | .ok (.str s) => pure s
    | _ => throw "diff: finding missing string field 'tier'"
  let kind ← match j.getObjVal? "kind" with
    | .ok (.str s) => pure s
    | _ => throw "diff: finding missing string field 'kind'"
  let kernel ← match j.getObjVal? "kernel" with
    | .ok (.str s) => pure s
    | _ => throw "diff: finding missing string field 'kernel'"
  let suppressed := match j.getObjVal? "details" with
    | .ok det => getOptStr det "suppressed" ""
    | .error _ => getOptStr j "suppressed" ""
  pure {
    fingerprint := getOptStr j "fingerprint" ""
    tier := Tier.ofString tierStr
    kind
    kernel
    src := getOptStr j "src" ""
    line := getOptNat j "line" 0
    message := getOptStr j "message" ""
    suppressed
  }

def FindingsDoc.ofJson (j : Json) : Except String FindingsDoc := do
  match j with
  | .obj _ => pure ()
  | _ => throw "diff: findings document must be a JSON object"
  match j.getObjVal? "schema" with
  | .ok (.str "airlean-findings") => pure ()
  | .ok v => throw s!"diff: unexpected schema {v.compress} (expected \"airlean-findings\")"
  | .error _ => pure ()
  match j.getObjVal? "schema_version" with
  | .ok v =>
    match v.getInt? with
    | .ok 1 => pure ()
    | _ => throw s!"diff: unsupported schema_version {v.compress} (expected 1)"
  | .error _ => pure ()
  let findings ← match j.getObjVal? "findings" with
    | .error _ => pure []
    | .ok .null => pure []
    | .ok (.arr a) => a.toList.mapM FindingEntry.ofJson
    | .ok _ => throw "diff: 'findings' must be a JSON array"
  let coverage : CoverageSummary := match j.getObjVal? "coverage" with
    | .ok cov => {
        launches := getOptNat cov "launches" 0
        full := getOptNat cov "full" 0
        crashed := getOptBool cov "crashed" false
        recordingGaps := getOptStrList cov "recording"
      }
    | .error _ => {}
  let exitCode := getOptNat j "exit_code" 0
  pure { findings, coverage, exitCode }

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
    obtain ⟨hNotIn, hRestNodup⟩ := hNodup
    rcases List.mem_cons.mp hMem with hEq | hTail
    · cases hEq
      simp [lookupKey]
    · have hNe : k' ≠ k := by
        intro hEq
        subst hEq
        exact hNotIn (List.mem_map.mpr ⟨(k', v), hTail, rfl⟩)
      have hBeqFalse : (k' == k) = false := beq_false_of_ne hNe
      simp only [lookupKey, hBeqFalse, Bool.false_eq_true, ↓reduceIte]
      exact lookupKey_mem_of_nodup rest k v hRestNodup hTail

private theorem mem_map_fst_upsertStrongest (k : String) (item : FindingEntry)
    (xs : List (String × FindingEntry)) (x : String) :
    x ∈ (upsertStrongest k item xs).map Prod.fst ↔ x = k ∨ x ∈ xs.map Prod.fst := by
  induction xs with
  | nil => simp [upsertStrongest]
  | cons p rest ih =>
    rcases p with ⟨k', prev⟩
    simp only [upsertStrongest]
    by_cases hEq : k' = k
    · subst hEq
      by_cases hLt : item.tier.rank < prev.tier.rank
      · simp [hLt]
      · simp [hLt]
    · have hBeq : (k' == k) = false := beq_false_of_ne hEq
      simp only [hBeq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.mem_cons, ih]
      constructor
      · intro hOr
        rcases hOr with h1 | h2 | h3
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h2
        · exact Or.inr (Or.inr h3)
      · intro hOr
        rcases hOr with h1 | h2 | h3
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h2
        · exact Or.inr (Or.inr h3)

private theorem nodup_upsertStrongest (k : String) (item : FindingEntry)
    (xs : List (String × FindingEntry)) (h : (xs.map Prod.fst).Nodup) :
    ((upsertStrongest k item xs).map Prod.fst).Nodup := by
  induction xs with
  | nil => simp [upsertStrongest]
  | cons p rest ih =>
    rcases p with ⟨k', prev⟩
    simp only [List.map_cons, List.nodup_cons] at h
    obtain ⟨hNotIn, hRest⟩ := h
    simp only [upsertStrongest]
    by_cases hEq : k' = k
    · subst hEq
      by_cases hLt : item.tier.rank < prev.tier.rank
      · simp [hLt, hNotIn, hRest]
      · simp [hLt, hNotIn, hRest]
    · have hBeq : (k' == k) = false := beq_false_of_ne hEq
      simp only [hBeq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hRest⟩
      rw [mem_map_fst_upsertStrongest]
      intro hOr
      rcases hOr with rfl | hIn
      · exact hEq rfl
      · exact hNotIn hIn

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
  have h2 : (c.crashed && !c.crashed) = false := by cases c.crashed <;> rfl
  have h3 : c.recordingGaps.any (fun g => !c.recordingGaps.contains g) = false := by
    rw [List.any_eq_false]
    intro g hg
    have hMem : c.recordingGaps.contains g = true := List.contains_iff_mem.mpr hg
    rw [hMem]
    decide
  rw [h2, h3]
  simp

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
  have hNodup : ((indexFindings doc.findings includeSuppressed).map Prod.fst).Nodup :=
    nodup_indexFindings doc.findings includeSuppressed
  have hLookup : ∀ p ∈ indexFindings doc.findings includeSuppressed,
      lookupKey (indexFindings doc.findings includeSuppressed) p.1 = some p.2 := fun p hp =>
    lookupKey_mem_of_nodup (indexFindings doc.findings includeSuppressed) p.1 p.2 hNodup hp
  have hAdded : (diffDocs doc doc includeSuppressed).added = [] := by
    unfold diffDocs
    dsimp only
    rw [List.filterMap_eq_nil_iff]
    intro p hp
    rw [hLookup p hp]
  have hResolved : (diffDocs doc doc includeSuppressed).resolved = [] := by
    unfold diffDocs
    dsimp only
    rw [List.filterMap_eq_nil_iff]
    intro p hp
    rw [hLookup p hp]
  have hEscalated : (diffDocs doc doc includeSuppressed).escalated = [] := by
    unfold diffDocs
    dsimp only
    rw [List.filterMap_eq_nil_iff]
    intro p hp
    rw [hLookup p hp]
    simp
  have hDemoted : (diffDocs doc doc includeSuppressed).demoted = [] := by
    unfold diffDocs
    dsimp only
    rw [List.filterMap_eq_nil_iff]
    intro p hp
    rw [hLookup p hp]
    simp
  have hCov : (diffDocs doc doc includeSuppressed).coverageDrop = false := by
    unfold diffDocs
    exact computeCoverageDrop_self doc.coverage
  have hExit : decideDiffExit failOnTiers failOnCoverageDrop (diffDocs doc doc includeSuppressed) = 0 := by
    unfold decideDiffExit
    simp [hAdded, hEscalated, hCov]
  exact ⟨hAdded, hEscalated, hDemoted, hResolved, hCov, hExit⟩

/-- **Regression gate soundness (added findings)**: any unsuppressed added `CONFIRMED` or
`DEFINITE` finding under `defaultFailOnTiers` exits `1`. -/
theorem decideDiffExit_added_strong_exits_one
    (diff : DiffResult) (f : FindingEntry) (failOnCoverageDrop : Bool)
    (hMem : f ∈ diff.added)
    (hUnsup : f.isUserSuppressed = false)
    (hStrong : f.tier = .confirmed ∨ f.tier = .definite) :
    decideDiffExit defaultFailOnTiers failOnCoverageDrop diff = 1 := by
  have hPred : isFailingAdded defaultFailOnTiers f = true := by
    unfold isFailingAdded defaultFailOnTiers
    rcases hStrong with h | h <;> rw [hUnsup, h] <;> decide
  have hAny : diff.added.any (isFailingAdded defaultFailOnTiers) = true :=
    List.any_eq_true.mpr ⟨f, hMem, hPred⟩
  unfold decideDiffExit
  simp [hAny]

/-- **Regression gate soundness (escalated findings)**: any unsuppressed escalated finding
landing in `CONFIRMED` or `DEFINITE` under `defaultFailOnTiers` exits `1`. -/
theorem decideDiffExit_escalated_strong_exits_one
    (diff : DiffResult) (m : TierMove) (failOnCoverageDrop : Bool)
    (hMem : m ∈ diff.escalated)
    (hUnsup : isUserSuppressedStr m.suppressed = false)
    (hStrong : m.newTier = .confirmed ∨ m.newTier = .definite) :
    decideDiffExit defaultFailOnTiers failOnCoverageDrop diff = 1 := by
  have hPred : isFailingEscalated defaultFailOnTiers m = true := by
    unfold isFailingEscalated defaultFailOnTiers
    rcases hStrong with h | h <;> rw [hUnsup, h] <;> decide
  have hAny : diff.escalated.any (isFailingEscalated defaultFailOnTiers) = true :=
    List.any_eq_true.mpr ⟨m, hMem, hPred⟩
  unfold decideDiffExit
  by_cases hAdd : diff.added.any (isFailingAdded defaultFailOnTiers) = true
  · simp [hAdd]
  · simp [hAdd, hAny]

/-- **Coverage-drop gate soundness**: when no added or escalated findings fail `failOnTiers`,
`failOnCoverageDrop = true`, and `diff.coverageDrop = true`, `decideDiffExit` returns `3`. -/
theorem decideDiffExit_coverage_drop_exits_three
    (failOnTiers : List Tier) (diff : DiffResult)
    (hNoAdded : diff.added.any (isFailingAdded failOnTiers) = false)
    (hNoEsc : diff.escalated.any (isFailingEscalated failOnTiers) = false)
    (hDrop : diff.coverageDrop = true) :
    decideDiffExit failOnTiers true diff = 3 := by
  unfold decideDiffExit
  simp [hNoAdded, hNoEsc, hDrop]

end AIRLean.Verdict.DiffCheck
