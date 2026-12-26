import AIRLean.JsonUtil
import AIRLean.Rec.Sha256
import AIRLean.Verdict.StopReasons
import AIRLean.Engine.ShardMerge

/-!
# Pure Lean 4 Findings Core, Fingerprinting, Suppression, Sorting & Telemetry (`AIRLean.Engine.FindingsCore`)

Pure Lean 4 engine core (`Cmd.EngineCmd` / `Cmd.ReportCmd` / `AIRLean.Report.Formats`):
- Canonical 16-hex SHA-256 fingerprinting via `AIRLean.Rec.Sha256` (matching
  `AIRLean.Report.Formats.computeFingerprint`).
- Non-destructive suppression rule matching: marks matched findings with `suppressed = true`
  and `suppressedReason = rule.reason` without ever dropping them.
- Deterministic grouping by `(tier, kind, kernel, rule)` preserving total finding count.
- Deterministic sorting by `(tierRank, kind, kernel, line)`.
- Journal header validation & entry rollup + telemetry stage timing rollups
  (`count`, `total`, `mean`, `min`, `p50`, `p95`, `max`, `peak_rss_bytes`).

All definitions are total (zero `sorry`, zero `partial def`, standard 3 axioms only).
-/

namespace AIRLean.Engine.FindingsCore

open Lean
open AIRLean.JsonUtil
open AIRLean.Engine.ShardMerge (Tier)

/-! ## Core finding and suppression structures -/

/-- Engine-level finding record. -/
structure EngineFinding where
  tier : Tier
  kind : String
  kernel : String
  rule : String := ""
  line : Nat := 0
  src : String := ""
  airAnchor : String := ""
  message : String := ""
  owner : String := ""
  suppressed : Bool := false
  suppressedReason : String := ""
  deriving DecidableEq, Repr, Inhabited

/-- Suppression rule from `.airlean.toml` / `.airlean-suppress.toml` (`AIRLean.Engine.ConfigParse`). -/
structure SuppressionRule where
  reason : String
  fingerprint : Option String := none
  kind : Option String := none
  kernel : Option String := none
  rule : Option String := none
  expired : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Grouping key `(tier, kind, kernel, rule)`. -/
structure GroupKey where
  tier : Tier
  kind : String
  kernel : String
  rule : String
  deriving DecidableEq, Repr, Inhabited

/-- A group of findings sharing one `GroupKey`. -/
structure FindingGroup where
  key : GroupKey
  items : List EngineFinding
  deriving DecidableEq, Repr, Inhabited

/-! ## Canonical SHA-256 fingerprinting (`AIRLean.Rec.Sha256`) -/

private def isAsciiDigit (c : Char) : Bool :=
  c >= '0' && c <= '9'

private def isWs (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- Basename of a POSIX path (substring after the last `/`). -/
private def posixBasename (p : String) : String :=
  match p.splitOn "/" |>.reverse with
  | [] => p
  | last :: _ => last

/-- Split `s` at its last `:` into `(prefix, suffix)`. -/
private def splitLastColon (s : String) : Option (String × String) :=
  match s.splitOn ":" |>.reverse with
  | [] => none
  | [_] => none
  | last :: revInit =>
    some (String.intercalate ":" revInit.reverse, last)

/-- Normalize `src` for canonical finding fingerprinting (`place` computation):
    - `<path>:<digits>` -> `<basename(path)>:<digits>`
    - else non-empty `src` verbatim
    - else `"AIR " ++ airAnchor` when `airAnchor` is non-empty
    - else `"AIR line " ++ toString line`. -/
def canonicalPlace (src : String) (line : Nat) (airAnchor : String := "") : String :=
  let parsed : Option String :=
    match splitLastColon src with
    | none => none
    | some (path, ln) =>
      if ln.isEmpty || !ln.toList.all isAsciiDigit || path.toList.any isWs then
        none
      else if path.startsWith "/" || path.startsWith "~" then
        some s!"{posixBasename path}:{ln}"
      else if !path.isEmpty && !path.toList.contains ':' then
        some s!"{posixBasename path}:{ln}"
      else
        none
  match parsed with
  | some p => p
  | none =>
    if !src.isEmpty then src
    else if !airAnchor.isEmpty then s!"AIR {airAnchor}"
    else s!"AIR line {line}"

/-- Canonical 16-hex-character SHA-256 fingerprint of `(kind, kernel, src, line, airAnchor)`,
    matching `AIRLean.Report.Formats.computeFingerprint` byte-for-byte. -/
def fingerprintParts (kind kernel src : String) (line : Nat) (airAnchor : String := "") : String :=
  let place := canonicalPlace src line airAnchor
  let nul := ByteArray.mk #[0]
  let payload := kind.toUTF8 ++ nul ++ kernel.toUTF8 ++ nul ++ place.toUTF8
  let digestHex := AIRLean.Rec.Sha256.hex (AIRLean.Rec.Sha256.hash payload)
  String.ofList (digestHex.toList.take 16)

/-- Canonical SHA-256 fingerprint of an `EngineFinding`. -/
def fingerprintFinding (f : EngineFinding) : String :=
  fingerprintParts f.kind f.kernel f.src f.line f.airAnchor

/-- **Headline Theorem 1**: Canonical fingerprinting is deterministic and invariant under
    non-identity metadata (tier, message, suppression status, owner). -/
theorem fingerprint_deterministic (f₁ f₂ : EngineFinding)
    (hk : f₁.kind = f₂.kind) (hkn : f₁.kernel = f₂.kernel)
    (hsrc : f₁.src = f₂.src) (hln : f₁.line = f₂.line)
    (hanc : f₁.airAnchor = f₂.airAnchor) :
    fingerprintFinding f₁ = fingerprintFinding f₂ := by
  unfold fingerprintFinding
  rw [hk, hkn, hsrc, hln, hanc]

/-! ## Non-destructive suppression matching -/

/-- Simple wildcard pattern match (`*` matches any sequence of chars, total fuel-bounded). -/
private def globMatchFuel : Nat → List Char → List Char → Bool
  | 0, _, _ => false
  | _, [], [] => true
  | _, [], _ :: _ => false
  | fuel + 1, '*' :: ps, [] => globMatchFuel fuel ps []
  | fuel + 1, '*' :: ps, _ :: ss =>
    globMatchFuel fuel ps ss || globMatchFuel fuel ('*' :: ps) ss || globMatchFuel fuel ps ('*' :: ss |> fun _ => ss)
  | _, _ :: _, [] => false
  | fuel + 1, p :: ps, s :: ss =>
    if p == s then globMatchFuel fuel ps ss else false

private def globMatch (pat text : String) : Bool :=
  if !pat.toList.contains '*' then
    pat == text
  else
    globMatchFuel (pat.length + text.length + 2) pat.toList text.toList

/-- True iff an active `SuppressionRule` matches `f`.
    An expired rule or a rule with no selectors never matches. -/
def SuppressionRule.matchesFinding (r : SuppressionRule) (f : EngineFinding) : Bool :=
  if r.expired then
    false
  else
    let hasSelector :=
      r.fingerprint.isSome || r.kind.isSome || r.kernel.isSome || r.rule.isSome
    if !hasSelector then
      false
    else
      let okFp := match r.fingerprint with
        | none => true
        | some fp => fp == fingerprintFinding f
      let okKind := match r.kind with
        | none => true
        | some k => k == f.kind
      let okKernel := match r.kernel with
        | none => true
        | some pat => globMatch pat f.kernel
      let okRule := match r.rule with
        | none => true
        | some rl => rl == f.rule
      okFp && okKind && okKernel && okRule

/-- Apply the first matching suppression rule to `f`, marking `suppressed = true` without dropping. -/
def applyOneSuppression (rules : List SuppressionRule) (f : EngineFinding) : EngineFinding :=
  match rules.find? (fun r => r.matchesFinding f) with
  | some r => { f with suppressed := true, suppressedReason := r.reason }
  | none => f

/-- Apply suppression rules to all findings. Matched findings are tagged `suppressed = true`
    and preserved in the list (never silently dropped). -/
def applySuppressions (rules : List SuppressionRule) (fs : List EngineFinding) :
    List EngineFinding :=
  fs.map (applyOneSuppression rules)

/-- **Headline Theorem 2**: Suppression marks matching findings rather than dropping them —
    the total number of findings is strictly preserved. -/
theorem suppress_preserves_count (rules : List SuppressionRule) (fs : List EngineFinding) :
    (applySuppressions rules fs).length = fs.length := by
  unfold applySuppressions
  exact List.length_map _

/-- Suppression never alters a finding's tier. -/
theorem suppress_preserves_tier (rules : List SuppressionRule) (f : EngineFinding) :
    (applyOneSuppression rules f).tier = f.tier := by
  unfold applyOneSuppression
  cases rules.find? (fun r => r.matchesFinding f) <;> rfl

/-- If any rule in `rules` matches `f`, `applyOneSuppression` marks `f` with `suppressed = true`. -/
theorem suppress_marks_when_matched (rules : List SuppressionRule) (f : EngineFinding)
    {r : SuppressionRule} (hr : r ∈ rules) (hm : r.matchesFinding f = true) :
    (applyOneSuppression rules f).suppressed = true := by
  unfold applyOneSuppression
  cases hf : rules.find? (fun x => x.matchesFinding f) with
  | some r' => rfl
  | none =>
    have hnone := List.find?_eq_none.mp hf r hr
    rw [hm] at hnone
    exact absurd rfl hnone

/-! ## Deterministic grouping by `(tier, kind, kernel, rule)` -/

/-- Extract the grouping key `(tier, kind, kernel, rule)` of a finding. -/
def findingGroupKey (f : EngineFinding) : GroupKey :=
  { tier := f.tier, kind := f.kind, kernel := f.kernel, rule := f.rule }

/-- Insert a finding into the matching group (preserving first-seen group order). -/
def insertIntoGroup (f : EngineFinding) : List FindingGroup → List FindingGroup
  | [] => [{ key := findingGroupKey f, items := [f] }]
  | g :: gs =>
    if g.key == findingGroupKey f then
      { g with items := g.items ++ [f] } :: gs
    else
      g :: insertIntoGroup f gs

/-- Group findings by `(tier, kind, kernel, rule)`. -/
def groupFindings (fs : List EngineFinding) : List FindingGroup :=
  fs.foldl (fun acc f => insertIntoGroup f acc) []

private theorem insertIntoGroup_sum_items (f : EngineFinding) (gs : List FindingGroup) :
    ((insertIntoGroup f gs).map (fun g => g.items.length)).sum =
    (gs.map (fun g => g.items.length)).sum + 1 := by
  induction gs with
  | nil => simp [insertIntoGroup]
  | cons g rest ih =>
    simp only [insertIntoGroup]
    split
    · simp only [List.map_cons, List.sum_cons, List.length_append, List.length_singleton]
      omega
    · simp only [List.map_cons, List.sum_cons, ih]
      omega

private theorem foldl_insertIntoGroup_sum (fs : List EngineFinding) (acc : List FindingGroup) :
    ((fs.foldl (fun a f => insertIntoGroup f a) acc).map (fun g => g.items.length)).sum =
    (acc.map (fun g => g.items.length)).sum + fs.length := by
  induction fs generalizing acc with
  | nil => simp
  | cons f rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (insertIntoGroup f acc), insertIntoGroup_sum_items]
    omega

/-- **Headline Theorem 3**: Grouping findings by `(tier, kind, kernel, rule)` preserves the
    exact total number of findings across all groups. -/
theorem groupFindings_preserves_total (fs : List EngineFinding) :
    ((groupFindings fs).map (fun g => g.items.length)).sum = fs.length := by
  unfold groupFindings
  rw [foldl_insertIntoGroup_sum]
  simp

/-! ## Deterministic sorting by `(tierRank, kind, kernel, line)` -/

/-- Total lexicographic comparator on `(tier.rank, kind, kernel, line)`. -/
def engineFindingLe (a b : EngineFinding) : Bool :=
  if a.tier.rank != b.tier.rank then a.tier.rank < b.tier.rank
  else if a.kind != b.kind then a.kind < b.kind
  else if a.kernel != b.kernel then a.kernel < b.kernel
  else a.line ≤ b.line

private def insertSortedBy {α : Type} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: insertSortedBy le x ys

private def sortBy {α : Type} (le : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => insertSortedBy le x (sortBy le xs)

private theorem mem_insertSortedBy_imp {α : Type} {le : α → α → Bool} {x w : α} {ys : List α}
    (h : w ∈ insertSortedBy le x ys) : w = x ∨ w ∈ ys := by
  induction ys with
  | nil => simp only [insertSortedBy, List.mem_singleton] at h; exact .inl h
  | cons y _ ih =>
    simp only [insertSortedBy] at h
    split at h <;> rcases List.mem_cons.mp h with rfl | hmem
    · exact .inl rfl
    · exact .inr hmem
    · exact .inr List.mem_cons_self
    · rcases ih hmem with rfl | hr; exact .inl rfl; exact .inr (List.mem_cons_of_mem _ hr)

private theorem pairwise_insertSortedBy {α : Type} {le : α → α → Bool} {R : α → α → Prop}
    (hT : ∀ a b, le a b = true → R a b) (hF : ∀ a b, le a b = false → R b a)
    (hTrans : ∀ {a b c}, R a b → R b c → R a c)
    (x : α) (ys : List α) (hp : List.Pairwise R ys) :
    List.Pairwise R (insertSortedBy le x ys) := by
  induction ys with
  | nil => simp [insertSortedBy]
  | cons y rest ih =>
    simp only [insertSortedBy]
    rcases List.pairwise_cons.mp hp with ⟨hyAll, hrest⟩
    cases hcmp : le x y
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine List.pairwise_cons.mpr ⟨fun w hw => ?_, ih hrest⟩
      rcases mem_insertSortedBy_imp hw with rfl | hm
      · exact hF w y hcmp
      · exact hyAll w hm
    · simp only [↓reduceIte]
      refine List.pairwise_cons.mpr ⟨fun w hw => ?_, List.pairwise_cons.mpr ⟨hyAll, hrest⟩⟩
      rcases List.mem_cons.mp hw with rfl | hm
      · exact hT x w hcmp
      · exact hTrans (hT x y hcmp) (hyAll w hm)

private theorem pairwise_sortBy {α : Type} {le : α → α → Bool} {R : α → α → Prop}
    (hT : ∀ a b, le a b = true → R a b) (hF : ∀ a b, le a b = false → R b a)
    (hTrans : ∀ {a b c}, R a b → R b c → R a c) (xs : List α) :
    List.Pairwise R (sortBy le xs) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x _ ih => exact pairwise_insertSortedBy hT hF hTrans x _ ih

private theorem length_insertSortedBy {α : Type} (le : α → α → Bool) (x : α) (ys : List α) :
    (insertSortedBy le x ys).length = ys.length + 1 := by
  induction ys with
  | nil => rfl
  | cons _ _ ih => simp only [insertSortedBy]; split <;> simp [ih]

private theorem length_sortBy {α : Type} (le : α → α → Bool) (xs : List α) :
    (sortBy le xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x _ ih => simp only [sortBy, List.length_cons, length_insertSortedBy, ih]

private theorem engineFindingLe_true_tier (a b : EngineFinding)
    (h : engineFindingLe a b = true) : a.tier.rank ≤ b.tier.rank := by
  unfold engineFindingLe at h; split at h <;> simp_all <;> omega

private theorem engineFindingLe_false_tier (a b : EngineFinding)
    (h : engineFindingLe a b = false) : b.tier.rank ≤ a.tier.rank := by
  unfold engineFindingLe at h; split at h <;> simp_all <;> omega

/-- Deterministically sort findings by `(tierRank, kind, kernel, line)`. -/
def sortFindings (fs : List EngineFinding) : List EngineFinding :=
  sortBy engineFindingLe fs

/-- **Headline Theorem 4**: `sortFindings` always produces a tier-ordered list
    (`confirmed` before `definite` before `suspect`, i.e., non-decreasing `tier.rank`). -/
theorem sortFindings_tier_ordered (fs : List EngineFinding) :
    List.Pairwise (fun a b => a.tier.rank ≤ b.tier.rank) (sortFindings fs) :=
  pairwise_sortBy engineFindingLe_true_tier engineFindingLe_false_tier Nat.le_trans fs

theorem sortFindings_length (fs : List EngineFinding) :
    (sortFindings fs).length = fs.length :=
  length_sortBy engineFindingLe fs

/-! ## Journal & telemetry aggregation (`mean` / `p50` / `p95` / `max` stage timings) -/

/-- One recorded stage timing sample (durations in microseconds for exact 0.001ms precision). -/
structure StageTiming where
  stage : String
  durationUs : Nat
  rssBytes : Nat := 0
  calls : Nat := 1
  stopReason : String := "ok"
  deriving DecidableEq, Repr, Inhabited

/-- Summary statistics over a list of `Nat` timings (in microseconds). -/
structure TimingStats where
  count : Nat := 0
  total : Nat := 0
  mean : Nat := 0
  min : Nat := 0
  p50 : Nat := 0
  p95 : Nat := 0
  max : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- Per-stage aggregated telemetry rollup. -/
structure StageRollup where
  stage : String
  stats : TimingStats
  totalCalls : Nat
  peakRssBytes : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Overall telemetry summary across all stage samples. -/
structure TelemetrySummary where
  overall : TimingStats
  totalCalls : Nat
  peakRssBytes : Nat
  stages : List StageRollup
  stopReasonCounts : List (String × Nat)
  deriving DecidableEq, Repr, Inhabited

def sortNats (xs : List Nat) : List Nat :=
  sortBy (fun a b => decide (a ≤ b)) xs

/-- Indexed lookup on a list returning `0` if out of bounds. -/
private def nthD0 (xs : List Nat) (i : Nat) : Nat :=
  (xs[i]?).getD 0

/-- Compute exact `count`, `total`, `mean`, `min`, `p50`, `p95`, `max` statistics over `xs`.
    Uses nearest-rank percentiles on sorted `xs`:
    - `p50` at index `(n - 1) / 2`
    - `p95` at index `(95 * (n - 1)) / 100`
    - `max` at index `n - 1`. -/
def computeStats (xs : List Nat) : TimingStats :=
  let sorted := sortNats xs
  let n := sorted.length
  if n == 0 then
    {}
  else
    let total := sorted.sum
    let mean := total / n
    let idx50 := (n - 1) / 2
    let idx95 := (95 * (n - 1)) / 100
    { count := n
      total := total
      mean := mean
      min := nthD0 sorted 0
      p50 := nthD0 sorted idx50
      p95 := nthD0 sorted idx95
      max := nthD0 sorted (n - 1) }

private theorem sortNats_pairwise (xs : List Nat) : List.Pairwise (· ≤ ·) (sortNats xs) :=
  pairwise_sortBy (le := fun a b => decide (a ≤ b)) (R := (· ≤ ·))
    (fun _ _ h => of_decide_eq_true h)
    (fun _ _ h => Nat.le_of_not_ge (of_decide_eq_false h)) Nat.le_trans xs

private theorem nthD0_le_of_pairwise {xs : List Nat} (hp : List.Pairwise (· ≤ ·) xs)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (hij : i ≤ j) :
    nthD0 xs i ≤ nthD0 xs j := by
  unfold nthD0
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
  by_cases h : i = j
  · subst h; exact Nat.le_refl _
  · exact List.pairwise_iff_getElem.mp hp i j hi hj (by omega)

/-- Percentile monotonicity: `min ≤ p50 ≤ p95 ≤ max` for every input timing sample list. -/
theorem computeStats_percentile_monotone (xs : List Nat) :
    let s := computeStats xs
    s.min ≤ s.p50 ∧ s.p50 ≤ s.p95 ∧ s.p95 ≤ s.max := by
  dsimp only [computeStats]
  by_cases hn : ((sortNats xs).length == 0) = true
  · simp only [hn, ↓reduceIte]
    exact ⟨Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0⟩
  · simp only [hn, Bool.false_eq_true, ↓reduceIte]
    have hpos : 0 < (sortNats xs).length := by
      simp only [beq_iff_eq] at hn
      omega
    have hp : List.Pairwise (· ≤ ·) (sortNats xs) := sortNats_pairwise xs
    have h0 : 0 < (sortNats xs).length := hpos
    have h50 : ((sortNats xs).length - 1) / 2 < (sortNats xs).length := by omega
    have h95 : (95 * ((sortNats xs).length - 1)) / 100 < (sortNats xs).length := by omega
    have hmax : (sortNats xs).length - 1 < (sortNats xs).length := by omega
    have hle1 : 0 ≤ ((sortNats xs).length - 1) / 2 := Nat.zero_le _
    have hle2 : ((sortNats xs).length - 1) / 2 ≤ (95 * ((sortNats xs).length - 1)) / 100 := by omega
    have hle3 : (95 * ((sortNats xs).length - 1)) / 100 ≤ (sortNats xs).length - 1 := by omega
    exact ⟨nthD0_le_of_pairwise hp h0 h50 hle1,
           nthD0_le_of_pairwise hp h50 h95 hle2,
           nthD0_le_of_pairwise hp h95 hmax hle3⟩

/-- Group stage timings by stage name (preserving first-seen stage order). -/
private def collectStageNames (records : List StageTiming) : List String :=
  records.foldl (fun acc r => if acc.contains r.stage then acc else acc ++ [r.stage]) []

/-- Summarize a list of `StageTiming` records into overall + per-stage rollups and
    canonical stop-reason counts (via `AIRLean.Verdict.StopReasons.StopReason.fromLegacy`). -/
def summarizeTelemetry (records : List StageTiming) : TelemetrySummary :=
  let overall := computeStats (records.map (·.durationUs))
  let totalCalls := (records.map (·.calls)).sum
  let peakRss := records.foldl (fun m r => max m r.rssBytes) 0
  let stageNames := collectStageNames records
  let stages := stageNames.map fun nm =>
    let rs := records.filter (fun r => r.stage == nm)
    { stage := nm
      stats := computeStats (rs.map (·.durationUs))
      totalCalls := (rs.map (·.calls)).sum
      peakRssBytes := rs.foldl (fun m r => max m r.rssBytes) 0 }
  let stopCounts := records.foldl (fun acc r =>
    let code := (AIRLean.Verdict.StopReasons.StopReason.fromLegacy r.stopReason).code
    AIRLean.Engine.ShardMerge.addCountEntry code 1 acc) []
  { overall := overall
    totalCalls := totalCalls
    peakRssBytes := peakRss
    stages := stages
    stopReasonCounts := stopCounts }

/-! ## Journal header validation and rollup (`Cmd.EngineCmd`) -/

/-- Journal header metadata for incremental analysis resume journals. -/
structure JournalHeader where
  schema : String
  schemaVersion : Nat
  context : String
  recordingPath : String := ""
  recordingSize : Nat := 0
  recordingSha256 : String := ""
  deriving DecidableEq, Repr, Inhabited

/-- One journal line entry (`stage = "a" | "b" | "complete"`). -/
structure JournalEntry where
  stage : String
  key : String := ""
  deriving DecidableEq, Repr, Inhabited

/-- Summary of a resumed run journal. -/
structure JournalSummary where
  headerValid : Bool
  stageACount : Nat
  stageBCount : Nat
  resumedCount : Nat
  complete : Bool
  deriving DecidableEq, Repr, Inhabited

/-! ## JSON codecs for `EngineCmd` -/

/-- Parse a JSON number representing milliseconds into integer microseconds (`ms * 1000`). -/
def parseMsToUs (j : Json) : Nat :=
  match j with
  | .num ⟨m, e⟩ =>
    if m < 0 then 0
    else
      let mag := m.natAbs
      if e ≤ 3 then mag * (10 ^ (3 - e))
      else mag / (10 ^ (e - 3))
  | _ => 0

/-- Format microseconds as a millisecond `JsonNumber` (`us * 10^(-3)`). -/
def usToMsJson (us : Nat) : Json :=
  .num ⟨(us : Int), 3⟩

def EngineFinding.fromJson (j : Json) : EngineFinding :=
  let det := jGet j "details"
  let supReason := jStr j "suppressed_reason" (jStr det "suppressed")
  let sup := jBool j "suppressed" || !supReason.isEmpty
  { tier := Tier.ofString (jStr j "tier" "suspect")
    kind := jStr j "kind"
    kernel := jStr j "kernel"
    rule := jStr j "rule" (jStr det "rule")
    line := jNat j "line"
    src := jStr j "src"
    airAnchor := jStr j "air_anchor" (jStr det "air_anchor")
    message := jStr j "message"
    owner := jStr j "owner" (jStr det "owner")
    suppressed := sup
    suppressedReason := supReason }

def EngineFinding.toJson (f : EngineFinding) : Json :=
  Json.mkObj [
    ("tier", .str f.tier.toString),
    ("kind", .str f.kind),
    ("kernel", .str f.kernel),
    ("rule", .str f.rule),
    ("line", .num f.line),
    ("src", .str f.src),
    ("air_anchor", .str f.airAnchor),
    ("message", .str f.message),
    ("owner", .str f.owner),
    ("suppressed", .bool f.suppressed),
    ("suppressed_reason", .str f.suppressedReason),
    ("fingerprint", .str (fingerprintFinding f))
  ]

def SuppressionRule.fromJson (j : Json) : SuppressionRule :=
  { reason := jStr j "reason"
    fingerprint := jStrNE? j "fingerprint"
    kind := jStrNE? j "kind"
    kernel := jStrNE? j "kernel"
    rule := jStrNE? j "rule"
    expired := jBool j "expired" }

def FindingGroup.toJson (g : FindingGroup) : Json :=
  Json.mkObj [
    ("key", Json.mkObj [
      ("tier", .str g.key.tier.toString),
      ("kind", .str g.key.kind),
      ("kernel", .str g.key.kernel),
      ("rule", .str g.key.rule)
    ]),
    ("count", .num g.items.length),
    ("findings", .arr (g.items.map EngineFinding.toJson).toArray)
  ]

def StageTiming.fromJson (j : Json) : StageTiming :=
  let durUs :=
    match jGet? j "duration_us" with
    | some v => (asNat? v).getD 0
    | none => parseMsToUs (jGet j "duration_ms")
  { stage := jStr j "stage" (jStr j "name" "unknown")
    durationUs := durUs
    rssBytes := jNat j "peak_rss_bytes" (jNat j "rss_bytes")
    calls := jNat j "calls" 1
    stopReason := jStr j "stop_reason" "ok" }

def TimingStats.toJson (s : TimingStats) : Json :=
  Json.mkObj [
    ("count", .num s.count),
    ("total_ms", usToMsJson s.total),
    ("mean_ms", usToMsJson s.mean),
    ("min_ms", usToMsJson s.min),
    ("p50_ms", usToMsJson s.p50),
    ("p95_ms", usToMsJson s.p95),
    ("max_ms", usToMsJson s.max)
  ]

def StageRollup.toJson (r : StageRollup) : Json :=
  Json.mkObj [
    ("stage", .str r.stage),
    ("calls", .num r.totalCalls),
    ("peak_rss_bytes", .num r.peakRssBytes),
    ("timings", r.stats.toJson)
  ]

def TelemetrySummary.toJson (t : TelemetrySummary) : Json :=
  Json.mkObj [
    ("overall", t.overall.toJson),
    ("total_calls", .num t.totalCalls),
    ("peak_rss_bytes", .num t.peakRssBytes),
    ("stages", .arr (t.stages.map StageRollup.toJson).toArray),
    ("stop_reasons", Json.mkObj (t.stopReasonCounts.map fun (k, v) => (k, Json.num v)))
  ]

end AIRLean.Engine.FindingsCore
