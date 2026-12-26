import AIRLean.JsonUtil
import AIRLean.Rec.Sha256
import AIRLean.Verdict.StopReasons
import AIRLean.Engine.ShardMerge

/-!
# Pure Lean 4 Findings Core, Fingerprinting, Suppression, Sorting & Telemetry (`AIRLean.Engine.FindingsCore`)
-/

namespace AIRLean.Engine.FindingsCore

open Lean AIRLean.JsonUtil
open AIRLean.Engine.ShardMerge (Tier)

/-! ## Core finding and suppression structures -/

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

structure SuppressionRule where
  reason : String
  fingerprint : Option String := none
  kind : Option String := none
  kernel : Option String := none
  rule : Option String := none
  expired : Bool := false
  deriving DecidableEq, Repr, Inhabited

structure GroupKey where
  tier : Tier
  kind : String
  kernel : String
  rule : String
  deriving DecidableEq, Repr, Inhabited

structure FindingGroup where
  key : GroupKey
  items : List EngineFinding
  deriving DecidableEq, Repr, Inhabited

/-! ## Canonical SHA-256 fingerprinting (`AIRLean.Rec.Sha256`) -/

private def isWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

private def posixBasename (p : String) : String :=
  (p.splitOn "/").reverse.headD p

private def splitLastColon (s : String) : Option (String × String) :=
  match (s.splitOn ":").reverse with
  | [] | [_] => none
  | last :: revInit => some (String.intercalate ":" revInit.reverse, last)

/-- Normalize `src` for canonical finding fingerprinting (`place` computation). -/
def canonicalPlace (src : String) (line : Nat) (airAnchor : String := "") : String :=
  let parsed : Option String :=
    match splitLastColon src with
    | none => none
    | some (path, ln) =>
      if ln.isEmpty || !ln.toList.all Char.isDigit || path.toList.any isWs then none
      else if path.startsWith "/" || path.startsWith "~" || (!path.isEmpty && !path.toList.contains ':') then
        some s!"{posixBasename path}:{ln}"
      else none
  match parsed with
  | some p => p
  | none =>
    if !src.isEmpty then src
    else if !airAnchor.isEmpty then s!"AIR {airAnchor}"
    else s!"AIR line {line}"

def fingerprintParts (kind kernel src : String) (line : Nat) (airAnchor : String := "") : String :=
  let nul := ByteArray.mk #[0]
  let payload := kind.toUTF8 ++ nul ++ kernel.toUTF8 ++ nul ++ (canonicalPlace src line airAnchor).toUTF8
  String.ofList ((AIRLean.Rec.Sha256.hex (AIRLean.Rec.Sha256.hash payload)).toList.take 16)

def fingerprintFinding (f : EngineFinding) : String :=
  fingerprintParts f.kind f.kernel f.src f.line f.airAnchor

theorem fingerprint_deterministic (f₁ f₂ : EngineFinding)
    (hk : f₁.kind = f₂.kind) (hkn : f₁.kernel = f₂.kernel)
    (hsrc : f₁.src = f₂.src) (hln : f₁.line = f₂.line) (hanc : f₁.airAnchor = f₂.airAnchor) :
    fingerprintFinding f₁ = fingerprintFinding f₂ := by
  simp [fingerprintFinding, hk, hkn, hsrc, hln, hanc]

/-! ## Non-destructive suppression matching -/

private def globMatchFuel : Nat → List Char → List Char → Bool
  | 0, _, _ => false
  | _, [], [] => true
  | _, [], _ :: _ => false
  | fuel + 1, '*' :: ps, [] => globMatchFuel fuel ps []
  | fuel + 1, '*' :: ps, _ :: ss => globMatchFuel fuel ps ss || globMatchFuel fuel ('*' :: ps) ss
  | _, _ :: _, [] => false
  | fuel + 1, p :: ps, s :: ss => p == s && globMatchFuel fuel ps ss

private def globMatch (pat text : String) : Bool :=
  if !pat.toList.contains '*' then pat == text
  else globMatchFuel (pat.length + text.length + 2) pat.toList text.toList

def SuppressionRule.matchesFinding (r : SuppressionRule) (f : EngineFinding) : Bool :=
  !r.expired &&
    (r.fingerprint.isSome || r.kind.isSome || r.kernel.isSome || r.rule.isSome) &&
    r.fingerprint.all (· == fingerprintFinding f) &&
    r.kind.all (· == f.kind) &&
    r.kernel.all (globMatch · f.kernel) &&
    r.rule.all (· == f.rule)

def applyOneSuppression (rules : List SuppressionRule) (f : EngineFinding) : EngineFinding :=
  match rules.find? (·.matchesFinding f) with
  | some r => { f with suppressed := true, suppressedReason := r.reason }
  | none => f

def applySuppressions (rules : List SuppressionRule) (fs : List EngineFinding) : List EngineFinding :=
  fs.map (applyOneSuppression rules)

theorem suppress_preserves_count (rules : List SuppressionRule) (fs : List EngineFinding) :
    (applySuppressions rules fs).length = fs.length := List.length_map _

theorem suppress_preserves_tier (rules : List SuppressionRule) (f : EngineFinding) :
    (applyOneSuppression rules f).tier = f.tier := by
  unfold applyOneSuppression; cases rules.find? (·.matchesFinding f) <;> rfl

theorem suppress_marks_when_matched (rules : List SuppressionRule) (f : EngineFinding)
    {r : SuppressionRule} (hr : r ∈ rules) (hm : r.matchesFinding f = true) :
    (applyOneSuppression rules f).suppressed = true := by
  unfold applyOneSuppression
  cases hf : rules.find? (·.matchesFinding f) with
  | some _ => rfl
  | none => exact absurd hm (by simpa using List.find?_eq_none.mp hf r hr)

/-! ## Deterministic grouping by `(tier, kind, kernel, rule)` -/

def findingGroupKey (f : EngineFinding) : GroupKey :=
  { tier := f.tier, kind := f.kind, kernel := f.kernel, rule := f.rule }

def insertIntoGroup (f : EngineFinding) : List FindingGroup → List FindingGroup
  | [] => [{ key := findingGroupKey f, items := [f] }]
  | g :: gs =>
    if g.key == findingGroupKey f then { g with items := g.items ++ [f] } :: gs
    else g :: insertIntoGroup f gs

def groupFindings (fs : List EngineFinding) : List FindingGroup :=
  fs.foldl (fun acc f => insertIntoGroup f acc) []

private theorem insertIntoGroup_sum_items (f : EngineFinding) (gs : List FindingGroup) :
    ((insertIntoGroup f gs).map (·.items.length)).sum = (gs.map (·.items.length)).sum + 1 := by
  induction gs with
  | nil => simp [insertIntoGroup]
  | cons _ _ ih => simp only [insertIntoGroup]; split <;> simp [ih] <;> omega

private theorem foldl_insertIntoGroup_sum (fs : List EngineFinding) (acc : List FindingGroup) :
    ((fs.foldl (fun a f => insertIntoGroup f a) acc).map (·.items.length)).sum =
    (acc.map (·.items.length)).sum + fs.length := by
  induction fs generalizing acc with
  | nil => simp
  | cons f _ ih => simp only [List.foldl_cons, List.length_cons, ih, insertIntoGroup_sum_items]; omega

theorem groupFindings_preserves_total (fs : List EngineFinding) :
    ((groupFindings fs).map (fun g => g.items.length)).sum = fs.length := by
  simp [groupFindings, foldl_insertIntoGroup_sum]

/-! ## Deterministic sorting by `(tierRank, kind, kernel, line)` -/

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
  | nil => simpa [insertSortedBy] using h
  | cons y _ ih =>
    simp only [insertSortedBy] at h
    split at h <;> rcases List.mem_cons.mp h with rfl | hm <;> grind

private theorem pairwise_insertSortedBy {α : Type} {le : α → α → Bool} {R : α → α → Prop}
    (hT : ∀ a b, le a b = true → R a b) (hF : ∀ a b, le a b = false → R b a)
    (hTrans : ∀ {a b c}, R a b → R b c → R a c)
    (x : α) (ys : List α) (hp : List.Pairwise R ys) : List.Pairwise R (insertSortedBy le x ys) := by
  induction ys with
  | nil => simp [insertSortedBy]
  | cons y _ ih =>
    simp only [insertSortedBy]; rcases List.pairwise_cons.mp hp with ⟨hyAll, hrest⟩
    cases hcmp : le x y
    · refine List.pairwise_cons.mpr ⟨fun w hw => ?_, ih hrest⟩
      rcases mem_insertSortedBy_imp hw with rfl | hm; exact hF w y hcmp; exact hyAll w hm
    · refine List.pairwise_cons.mpr ⟨fun w hw => ?_, List.pairwise_cons.mpr ⟨hyAll, hrest⟩⟩
      rcases List.mem_cons.mp hw with rfl | hm; exact hT x w hcmp; exact hTrans (hT x y hcmp) (hyAll w hm)

private theorem pairwise_sortBy {α : Type} {le : α → α → Bool} {R : α → α → Prop}
    (hT : ∀ a b, le a b = true → R a b) (hF : ∀ a b, le a b = false → R b a)
    (hTrans : ∀ {a b c}, R a b → R b c → R a c) (xs : List α) : List.Pairwise R (sortBy le xs) := by
  induction xs with | nil => exact .nil | cons x _ ih => exact pairwise_insertSortedBy hT hF hTrans x _ ih

private theorem length_insertSortedBy {α : Type} (le : α → α → Bool) (x : α) (ys : List α) :
    (insertSortedBy le x ys).length = ys.length + 1 := by
  induction ys with | nil => rfl | cons _ _ ih => simp only [insertSortedBy]; split <;> simp [ih]

private theorem length_sortBy {α : Type} (le : α → α → Bool) (xs : List α) :
    (sortBy le xs).length = xs.length := by
  induction xs with | nil => rfl | cons _ _ ih => simp [sortBy, length_insertSortedBy, ih]

def sortFindings (fs : List EngineFinding) : List EngineFinding := sortBy engineFindingLe fs

theorem sortFindings_tier_ordered (fs : List EngineFinding) :
    List.Pairwise (fun a b => a.tier.rank ≤ b.tier.rank) (sortFindings fs) :=
  pairwise_sortBy (le := engineFindingLe) (R := fun a b => a.tier.rank ≤ b.tier.rank)
    (fun _ _ h => by unfold engineFindingLe at h; split at h <;> simp_all <;> omega)
    (fun _ _ h => by unfold engineFindingLe at h; split at h <;> simp_all <;> omega)
    Nat.le_trans fs

theorem sortFindings_length (fs : List EngineFinding) : (sortFindings fs).length = fs.length :=
  length_sortBy engineFindingLe fs

/-! ## Telemetry aggregation (`mean` / `p50` / `p95` / `max` stage timings) -/

structure StageTiming where
  stage : String
  durationUs : Nat
  rssBytes : Nat := 0
  calls : Nat := 1
  stopReason : String := "ok"
  deriving DecidableEq, Repr, Inhabited

structure TimingStats where
  count : Nat := 0
  total : Nat := 0
  mean : Nat := 0
  min : Nat := 0
  p50 : Nat := 0
  p95 : Nat := 0
  max : Nat := 0
  deriving DecidableEq, Repr, Inhabited

structure StageRollup where
  stage : String
  stats : TimingStats
  totalCalls : Nat
  peakRssBytes : Nat
  deriving DecidableEq, Repr, Inhabited

structure TelemetrySummary where
  overall : TimingStats
  totalCalls : Nat
  peakRssBytes : Nat
  stages : List StageRollup
  stopReasonCounts : List (String × Nat)
  deriving DecidableEq, Repr, Inhabited

def sortNats (xs : List Nat) : List Nat := sortBy (fun a b => decide (a ≤ b)) xs
private def nthD0 (xs : List Nat) (i : Nat) : Nat := (xs[i]?).getD 0

def computeStats (xs : List Nat) : TimingStats :=
  let sorted := sortNats xs
  let n := sorted.length
  if n == 0 then {}
  else
    let total := sorted.sum
    { count := n, total, mean := total / n, min := nthD0 sorted 0,
      p50 := nthD0 sorted ((n - 1) / 2), p95 := nthD0 sorted ((95 * (n - 1)) / 100),
      max := nthD0 sorted (n - 1) }

private theorem sortNats_pairwise (xs : List Nat) : List.Pairwise (· ≤ ·) (sortNats xs) :=
  pairwise_sortBy (le := fun a b => decide (a ≤ b)) (R := (· ≤ ·))
    (fun _ _ h => of_decide_eq_true h) (fun _ _ h => Nat.le_of_not_ge (of_decide_eq_false h)) Nat.le_trans xs

private theorem nthD0_le_of_pairwise {xs : List Nat} (hp : List.Pairwise (· ≤ ·) xs)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (hij : i ≤ j) : nthD0 xs i ≤ nthD0 xs j := by
  unfold nthD0; rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
  by_cases h : i = j
  · subst h; exact Nat.le_refl _
  · exact List.pairwise_iff_getElem.mp hp i j hi hj (by omega)

theorem computeStats_percentile_monotone (xs : List Nat) :
    let s := computeStats xs
    s.min ≤ s.p50 ∧ s.p50 ≤ s.p95 ∧ s.p95 ≤ s.max := by
  dsimp only [computeStats]
  by_cases hn : ((sortNats xs).length == 0) = true
  · simp [hn]
  · simp only [hn, Bool.false_eq_true, ↓reduceIte]
    have hpos : 0 < (sortNats xs).length := by simp only [beq_iff_eq] at hn; omega
    have hp := sortNats_pairwise xs
    exact ⟨nthD0_le_of_pairwise hp hpos (by omega) (by omega),
           nthD0_le_of_pairwise hp (by omega) (by omega) (by omega),
           nthD0_le_of_pairwise hp (by omega) (by omega) (by omega)⟩

def summarizeTelemetry (records : List StageTiming) : TelemetrySummary :=
  let mkRollup (nm : String) (rs : List StageTiming) : StageRollup :=
    { stage := nm, stats := computeStats (rs.map (·.durationUs)),
      totalCalls := (rs.map (·.calls)).sum, peakRssBytes := rs.foldl (fun m r => max m r.rssBytes) 0 }
  let ov := mkRollup "" records
  let stageNames := records.foldl (fun acc r => if acc.contains r.stage then acc else acc ++ [r.stage]) []
  let stages := stageNames.map fun nm => mkRollup nm (records.filter (·.stage == nm))
  let stopCounts := records.foldl (fun acc r =>
    AIRLean.Engine.ShardMerge.addCountEntry (AIRLean.Verdict.StopReasons.StopReason.fromLegacy r.stopReason).code 1 acc) []
  { overall := ov.stats, totalCalls := ov.totalCalls, peakRssBytes := ov.peakRssBytes,
    stages, stopReasonCounts := stopCounts }

/-! ## JSON codecs for `EngineCmd` -/

def parseMsToUs : Json → Nat
  | .num ⟨m, e⟩ => if m < 0 then 0 else if e ≤ 3 then m.natAbs * (10 ^ (3 - e)) else m.natAbs / (10 ^ (e - 3))
  | _ => 0

def usToMsJson (us : Nat) : Json := .num ⟨(us : Int), 3⟩

def EngineFinding.fromJson (j : Json) : EngineFinding :=
  let det := jGet j "details"
  let supReason := jStr j "suppressed_reason" (jStr det "suppressed")
  { tier := Tier.ofString (jStr j "tier" "suspect"), kind := jStr j "kind", kernel := jStr j "kernel",
    rule := jStr j "rule" (jStr det "rule"), line := jNat j "line", src := jStr j "src",
    airAnchor := jStr j "air_anchor" (jStr det "air_anchor"), message := jStr j "message",
    owner := jStr j "owner" (jStr det "owner"), suppressed := jBool j "suppressed" || !supReason.isEmpty,
    suppressedReason := supReason }

def EngineFinding.toJson (f : EngineFinding) : Json :=
  Json.mkObj [("tier", .str f.tier.toString), ("kind", .str f.kind), ("kernel", .str f.kernel),
    ("rule", .str f.rule), ("line", .num f.line), ("src", .str f.src), ("air_anchor", .str f.airAnchor),
    ("message", .str f.message), ("owner", .str f.owner), ("suppressed", .bool f.suppressed),
    ("suppressed_reason", .str f.suppressedReason), ("fingerprint", .str (fingerprintFinding f))]

def SuppressionRule.fromJson (j : Json) : SuppressionRule :=
  { reason := jStr j "reason", fingerprint := jStrNE? j "fingerprint", kind := jStrNE? j "kind",
    kernel := jStrNE? j "kernel", rule := jStrNE? j "rule", expired := jBool j "expired" }

def FindingGroup.toJson (g : FindingGroup) : Json :=
  Json.mkObj [("key", Json.mkObj [("tier", .str g.key.tier.toString), ("kind", .str g.key.kind),
    ("kernel", .str g.key.kernel), ("rule", .str g.key.rule)]),
    ("count", .num g.items.length), ("findings", .arr (g.items.map EngineFinding.toJson).toArray)]

def StageTiming.fromJson (j : Json) : StageTiming :=
  let durUs := match jGet? j "duration_us" with | some v => (asNat? v).getD 0 | none => parseMsToUs (jGet j "duration_ms")
  { stage := jStr j "stage" (jStr j "name" "unknown"), durationUs := durUs,
    rssBytes := jNat j "peak_rss_bytes" (jNat j "rss_bytes"), calls := jNat j "calls" 1,
    stopReason := jStr j "stop_reason" "ok" }

def TimingStats.toJson (s : TimingStats) : Json :=
  Json.mkObj [("count", .num s.count), ("total_ms", usToMsJson s.total), ("mean_ms", usToMsJson s.mean),
    ("min_ms", usToMsJson s.min), ("p50_ms", usToMsJson s.p50), ("p95_ms", usToMsJson s.p95), ("max_ms", usToMsJson s.max)]

def StageRollup.toJson (r : StageRollup) : Json :=
  Json.mkObj [("stage", .str r.stage), ("calls", .num r.totalCalls),
    ("peak_rss_bytes", .num r.peakRssBytes), ("timings", r.stats.toJson)]

def TelemetrySummary.toJson (t : TelemetrySummary) : Json :=
  Json.mkObj [("overall", t.overall.toJson), ("total_calls", .num t.totalCalls),
    ("peak_rss_bytes", .num t.peakRssBytes), ("stages", .arr (t.stages.map StageRollup.toJson).toArray),
    ("stop_reasons", Json.mkObj (t.stopReasonCounts.map fun (k, v) => (k, Json.num v)))]

end AIRLean.Engine.FindingsCore
