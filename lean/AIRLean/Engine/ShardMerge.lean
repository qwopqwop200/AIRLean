import AIRLean.JsonUtil

/-!
# Pure Lean 4 Sharded Report Merger (`AIRLean.Engine.ShardMerge`)
-/

namespace AIRLean.Engine.ShardMerge

open Lean AIRLean.JsonUtil

/-! ## Tiers and canonical ordering -/

inductive Tier where
  | confirmed | definite | suspect
  deriving DecidableEq, Repr, Inhabited

def Tier.rank : Tier → Nat
  | .confirmed => 0 | .definite => 1 | .suspect => 2

def Tier.toString : Tier → String
  | .confirmed => "confirmed" | .definite => "definite" | .suspect => "suspect"

instance : ToString Tier := ⟨Tier.toString⟩

def Tier.ofString (s : String) : Tier :=
  match s.toLower with | "confirmed" => .confirmed | "definite" => .definite | _ => .suspect

/-- Strict tier parser returning `none` for unknown tier strings (for CLI `--fail-on` validation). -/
def Tier.parseStrict? (s : String) : Option Tier :=
  match s.trimAscii.toString.toLower with
  | "confirmed" => some .confirmed
  | "definite" => some .definite
  | "suspect" => some .suspect
  | _ => none

theorem Tier.rank_le_zero_eq_confirmed {t : Tier} (h : t.rank ≤ 0) : t = .confirmed := by
  cases t <;> simp [Tier.rank] at h ⊢

theorem Tier.rank_le_one_strong {t : Tier} (h : t.rank ≤ 1) : t = .confirmed ∨ t = .definite := by
  cases t <;> simp [Tier.rank] at h ⊢

/-! ## Finding records and canonical deduplication -/

structure FindingKey where
  kind : String
  kernel : String
  line : Nat
  message : String
  rule : String
  code : String
  deriving DecidableEq, Repr, Inhabited

structure ShardFinding where
  kind : String
  tier : Tier
  kernel : String
  line : Nat := 0
  message : String := ""
  rule : String := ""
  code : String := ""
  src : String := ""
  address : String := ""
  dispatchOrigin : String := ""
  suppressed : Bool := false
  group : Nat := 0
  deriving DecidableEq, Repr, Inhabited

def ShardFinding.canonicalKey (f : ShardFinding) : FindingKey :=
  { kind := f.kind, kernel := f.kernel, line := f.line, message := f.message, rule := f.rule, code := f.code }

def preferFinding (cur cand : ShardFinding) : ShardFinding :=
  if cur.suppressed && !cand.suppressed then cand
  else if !cur.suppressed && cand.suppressed then cur
  else if cand.tier.rank < cur.tier.rank then cand
  else cur

theorem preferFinding_unsuppressed_wins (cur cand : ShardFinding)
    (hs : cur.suppressed = true ∧ cand.suppressed = false) :
    preferFinding cur cand = cand := by
  simp [preferFinding, hs.1, hs.2]

theorem preferFinding_rank_le_left (cur cand : ShardFinding)
    (hs : cur.suppressed = false ∨ cand.suppressed = true) :
    (preferFinding cur cand).tier.rank ≤ cur.tier.rank := by
  unfold preferFinding
  rcases hs with h | h <;> cases hcu : cur.suppressed <;> cases hca : cand.suppressed <;> simp_all
  · by_cases hlt : cand.tier.rank < cur.tier.rank <;> simp [hlt, Nat.le_of_lt]
  · by_cases hlt : cand.tier.rank < cur.tier.rank <;> simp [hlt, Nat.le_of_lt]

theorem preferFinding_rank_le_right (cur cand : ShardFinding)
    (hs : cand.suppressed = false ∨ cur.suppressed = true) :
    (preferFinding cur cand).tier.rank ≤ cand.tier.rank := by
  unfold preferFinding
  rcases hs with h | h <;> cases hcu : cur.suppressed <;> cases hca : cand.suppressed <;> simp_all
  · by_cases hlt : cand.tier.rank < cur.tier.rank <;> simp [hlt, Nat.le_of_not_lt]
  · by_cases hlt : cand.tier.rank < cur.tier.rank <;> simp [hlt, Nat.le_of_not_lt]

theorem preferFinding_key (cur cand : ShardFinding) (hk : cur.canonicalKey = cand.canonicalKey) :
    (preferFinding cur cand).canonicalKey = cur.canonicalKey := by
  unfold preferFinding; (split <;> try split); all_goals grind

def insertFinding (cand : ShardFinding) : List ShardFinding → List ShardFinding
  | [] => [cand]
  | cur :: rest => if cur.canonicalKey == cand.canonicalKey then preferFinding cur cand :: rest else cur :: insertFinding cand rest

def dedupFindings (fs : List ShardFinding) : List ShardFinding :=
  fs.foldl (fun acc f => insertFinding f acc) []

def shardFindingLe (a b : ShardFinding) : Bool :=
  if a.tier.rank != b.tier.rank then a.tier.rank < b.tier.rank
  else if a.kind != b.kind then a.kind < b.kind
  else if a.kernel != b.kernel then a.kernel < b.kernel
  else a.line ≤ b.line

def insertSortedFinding (x : ShardFinding) : List ShardFinding → List ShardFinding
  | [] => [x]
  | y :: ys => if shardFindingLe x y then x :: y :: ys else y :: insertSortedFinding x ys

def sortShardFindings : List ShardFinding → List ShardFinding
  | [] => []
  | x :: xs => insertSortedFinding x (sortShardFindings xs)

def assignGroups (fs : List ShardFinding) : List ShardFinding :=
  fs.mapIdx fun i f => { f with group := i + 1 }

/-! ## Coverage counters and stop-reason maps -/

structure CoverageCounters where
  launches : Nat := 0
  full : Nat := 0
  generatedInputs : Nat := 0
  represented : Nat := 0
  fromCache : Nat := 0
  appleReplayed : Nat := 0
  sampledCount : Nat := 0
  timeLimitedCount : Nat := 0
  deriving DecidableEq, Repr, Inhabited

def CoverageCounters.zero : CoverageCounters := {}

def CoverageCounters.add (a b : CoverageCounters) : CoverageCounters :=
  { launches := a.launches + b.launches, full := a.full + b.full,
    generatedInputs := a.generatedInputs + b.generatedInputs, represented := a.represented + b.represented,
    fromCache := a.fromCache + b.fromCache, appleReplayed := a.appleReplayed + b.appleReplayed,
    sampledCount := a.sampledCount + b.sampledCount, timeLimitedCount := a.timeLimitedCount + b.timeLimitedCount }

theorem CoverageCounters.zero_add (a : CoverageCounters) :
    CoverageCounters.add CoverageCounters.zero a = a := by
  cases a; simp [CoverageCounters.add, CoverageCounters.zero]

theorem CoverageCounters.add_assoc (a b c : CoverageCounters) :
    CoverageCounters.add (CoverageCounters.add a b) c =
    CoverageCounters.add a (CoverageCounters.add b c) := by
  cases a; cases b; cases c; simp [CoverageCounters.add, Nat.add_assoc]

def sumCoverage : List CoverageCounters → CoverageCounters
  | [] => CoverageCounters.zero
  | c :: cs => CoverageCounters.add c (sumCoverage cs)

theorem sumCoverage_append (xs ys : List CoverageCounters) :
    sumCoverage (xs ++ ys) = CoverageCounters.add (sumCoverage xs) (sumCoverage ys) := by
  induction xs with
  | nil => simp [sumCoverage, CoverageCounters.zero_add]
  | cons _ _ ih => simp [sumCoverage, ih, CoverageCounters.add_assoc]

def addCountEntry (k : String) (v : Nat) : List (String × Nat) → List (String × Nat)
  | [] => if v == 0 then [] else [(k, v)]
  | (k', v') :: rest =>
    if k == k' then (k', v' + v) :: rest
    else if k < k' then (if v == 0 then (k', v') :: rest else (k, v) :: (k', v') :: rest)
    else (k', v') :: addCountEntry k v rest

def mergeCountList (acc entries : List (String × Nat)) : List (String × Nat) :=
  entries.foldl (fun m (k, v) => addCountEntry k v m) acc

def mergeUniqueStrings (acc xs : List String) : List String :=
  xs.foldl (fun a s => if s.isEmpty || a.contains s then a else a ++ [s]) acc

/-! ## Shard completeness over `{0..N-1}` -/

def shardComplete (total : Nat) (indices : List Nat) : Bool :=
  (0 < total) && (List.range total).all (indices.contains ·) &&
    indices.all (fun i => decide (i < total)) && (indices.length == total)

def missingShards (total : Nat) (indices : List Nat) : List Nat :=
  (List.range total).filter (!indices.contains ·)

def outOfRangeShards (total : Nat) (indices : List Nat) : List Nat :=
  indices.filter (fun i => !decide (i < total))

def duplicateShardsAux (seen : List Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if seen.contains x then x :: duplicateShardsAux seen xs else duplicateShardsAux (x :: seen) xs

def duplicateShards (indices : List Nat) : List Nat := (duplicateShardsAux [] indices).eraseDups

/-! ## Shard report and merger -/

structure ShardReport where
  shardIndex : Nat := 0
  shardTotal : Nat := 1
  findings : List ShardFinding := []
  coverage : CoverageCounters := {}
  stopReasons : List (String × Nat) := []
  notes : List String := []
  toolFailures : List String := []
  untrusted : List String := []
  interrupted : Bool := false
  exitCode : Nat := 0
  deriving DecidableEq, Repr, Inhabited

structure MergedReport where
  findings : List ShardFinding
  coverage : CoverageCounters
  stopReasons : List (String × Nat)
  shardTotal : Nat
  shardIndices : List Nat
  shardsComplete : Bool
  missingShardIndices : List Nat
  duplicateShardIndices : List Nat
  notes : List String
  toolFailures : List String
  untrusted : List String
  interrupted : Bool
  exitCode : Nat
  confirmedCount : Nat
  definiteCount : Nat
  suspectCount : Nat
  deriving DecidableEq, Repr, Inhabited

def computeExitCode (findings : List ShardFinding) (toolFailures untrusted : List String)
    (interrupted : Bool) (failOn : List Tier := [.confirmed, .definite]) : Nat :=
  if findings.any (fun f => !f.suppressed && failOn.contains f.tier) then 1
  else if !toolFailures.isEmpty then 4
  else if interrupted || !untrusted.isEmpty then 3
  else 0

def mergeShards (reports : List ShardReport) (failOn : List Tier := [.confirmed, .definite]) : MergedReport :=
  let grouped := assignGroups (sortShardFindings (dedupFindings (reports.flatMap (·.findings))))
  let indices := reports.map (·.shardIndex)
  let totals := (reports.map (·.shardTotal)).eraseDups
  let declaredTotal := match totals with | [t] => t | _ => 0
  let missing := if totals.length == 1 then missingShards declaredTotal indices else []
  let dups := duplicateShards indices
  let mergeWithFallback (get : ShardReport → List String) (cond : ShardReport → Bool) (msg : String) :=
    reports.foldl (fun acc r =>
      let a := mergeUniqueStrings acc (get r)
      if cond r then mergeUniqueStrings a [msg] else a) []
  let baseTool := mergeWithFallback (·.toolFailures) (fun r => r.exitCode == 4 && r.toolFailures.isEmpty)
    "a shard report exited with tool failure (exit 4)"
  let baseUntrusted := mergeWithFallback (·.untrusted) (fun r => r.exitCode == 3 && r.untrusted.isEmpty && !r.interrupted)
    "a shard report exited with untrusted status (exit 3)"
  let isUnknownExit (c : Nat) : Bool := c != 0 && c != 1 && c != 2 && c != 3 && c != 4
  let unknownExit? := (reports.map (·.exitCode)).find? isUnknownExit
  let baseNotes := reports.foldl (fun acc r =>
    let a := mergeUniqueStrings acc r.notes
    if r.exitCode == 2 && r.toolFailures.isEmpty then mergeUniqueStrings a ["a shard report exited with usage error (exit 2)"]
    else if isUnknownExit r.exitCode then mergeUniqueStrings a [s!"a shard report exited with status {r.exitCode}"]
    else a) []
  let bad := outOfRangeShards declaredTotal indices
  let untrusted1 :=
    if reports.isEmpty then mergeUniqueStrings baseUntrusted ["no shard reports to merge"]
    else if totals.length != 1 then mergeUniqueStrings baseUntrusted ["merged shards have mismatched totals"]
    else [(dups.isEmpty, s!"duplicate shard index(es): {dups}"),
          (bad.isEmpty, s!"out-of-range shard index(es) {bad} for total {declaredTotal}"),
          (missing.isEmpty, s!"missing shard(s) {missing} of {declaredTotal}")].foldl
      (fun acc (skip, msg) => if skip then acc else mergeUniqueStrings acc [msg]) baseUntrusted
  let interrupted := reports.any (·.interrupted)
  let countTier t := (grouped.filter fun f => !f.suppressed && f.tier == t).length
  let baseExit := computeExitCode grouped baseTool untrusted1 interrupted failOn
  let exitCode :=
    if reports.isEmpty then 2
    else if baseExit == 0 then
      if reports.any (·.exitCode == 4) then 4
      else if reports.any (·.exitCode == 3) then 3
      else if reports.any (·.exitCode == 2) then 2
      else if reports.any (·.exitCode == 1) then 1
      else match unknownExit? with | some c => c | none => 0
    else baseExit
  { findings := grouped, coverage := sumCoverage (reports.map (·.coverage)),
    stopReasons := reports.foldl (fun acc r => mergeCountList acc r.stopReasons) [],
    shardTotal := declaredTotal, shardIndices := indices,
    shardsComplete := totals.length == 1 && shardComplete declaredTotal indices,
    missingShardIndices := missing, duplicateShardIndices := dups,
    notes := mergeUniqueStrings (mergeUniqueStrings [] baseTool) (mergeUniqueStrings untrusted1 baseNotes),
    toolFailures := baseTool, untrusted := untrusted1, interrupted,
    exitCode,
    confirmedCount := countTier .confirmed, definiteCount := countTier .definite, suspectCount := countTier .suspect }

/-! ## Proved theorems -/

private theorem preferFinding_unsup_preserved (cur cand : ShardFinding)
    {g : ShardFinding} (hg : g = cur ∨ g = cand) (hu : g.suppressed = false) :
    (preferFinding cur cand).suppressed = false ∧ (preferFinding cur cand).tier.rank ≤ g.tier.rank := by
  unfold preferFinding
  rcases hg with rfl | rfl
  · cases hca : cand.suppressed
    · by_cases hlt : cand.tier.rank < g.tier.rank <;> simp [hu, hca, hlt, Nat.le_of_lt]
    · simp [hu, hca]
  · cases hcu : cur.suppressed
    · by_cases hlt : g.tier.rank < cur.tier.rank <;> simp [hcu, hu, hlt, Nat.le_of_not_lt]
    · simp [hcu, hu]

private theorem insertFinding_step (cand : ShardFinding) (acc : List ShardFinding)
    {g : ShardFinding} (hg : g ∈ cand :: acc) (hu : g.suppressed = false) :
    ∃ g' ∈ insertFinding cand acc, g'.canonicalKey = g.canonicalKey ∧ g'.suppressed = false ∧ g'.tier.rank ≤ g.tier.rank := by
  induction acc with
  | nil => rcases List.mem_cons.mp hg with rfl | h; exact ⟨g, .head _, rfl, hu, Nat.le_refl _⟩; cases h
  | cons cur rest ih =>
    simp only [insertFinding]
    by_cases hkey : (cur.canonicalKey == cand.canonicalKey) = true
    · have hkeq := eq_of_beq hkey
      simp only [hkey, ↓reduceIte]
      rcases List.mem_cons.mp hg with rfl | hacc
      · obtain ⟨hs, hr⟩ := preferFinding_unsup_preserved cur g (.inr rfl) hu
        exact ⟨preferFinding cur g, .head _, (preferFinding_key cur g hkeq).trans hkeq, hs, hr⟩
      · rcases List.mem_cons.mp hacc with rfl | hmem
        · obtain ⟨hs, hr⟩ := preferFinding_unsup_preserved g cand (.inl rfl) hu
          exact ⟨preferFinding g cand, .head _, preferFinding_key g cand hkeq, hs, hr⟩
        · exact ⟨g, .tail _ hmem, rfl, hu, Nat.le_refl _⟩
    · simp only [hkey, Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp hg with rfl | hacc
      · obtain ⟨g', hm, hk, hs, hr⟩ := ih (.head _); exact ⟨g', .tail _ hm, hk, hs, hr⟩
      · rcases List.mem_cons.mp hacc with rfl | hmem
        · exact ⟨g, .head _, rfl, hu, Nat.le_refl _⟩
        · obtain ⟨g', hm, hk, hs, hr⟩ := ih (.tail _ hmem); exact ⟨g', .tail _ hm, hk, hs, hr⟩

private theorem foldl_insertFinding_step (fs acc : List ShardFinding) {g : ShardFinding}
    (hg : g ∈ acc ∨ g ∈ fs) (hu : g.suppressed = false) :
    ∃ g' ∈ fs.foldl (fun a f => insertFinding f a) acc,
      g'.canonicalKey = g.canonicalKey ∧ g'.suppressed = false ∧ g'.tier.rank ≤ g.tier.rank := by
  induction fs generalizing acc g with
  | nil => rcases hg with h | h; exact ⟨g, h, rfl, hu, Nat.le_refl _⟩; cases h
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have step (hm : g ∈ x :: acc) :
        ∃ g' ∈ xs.foldl (fun a f => insertFinding f a) (insertFinding x acc),
          g'.canonicalKey = g.canonicalKey ∧ g'.suppressed = false ∧ g'.tier.rank ≤ g.tier.rank := by
      obtain ⟨g1, hm1, hk1, hs1, hr1⟩ := insertFinding_step x acc hm hu
      obtain ⟨g2, hm2, hk2, hs2, hr2⟩ := ih (insertFinding x acc) (.inl hm1) hs1
      exact ⟨g2, hm2, hk2.trans hk1, hs2, Nat.le_trans hr2 hr1⟩
    rcases hg with hacc | hfs
    · exact step (.tail _ hacc)
    · rcases List.mem_cons.mp hfs with rfl | hxs; exact step (.head _); exact ih _ (.inr hxs) hu

private theorem mem_insertSortedFinding {x y : ShardFinding} {ys : List ShardFinding}
    (h : y ∈ x :: ys) : y ∈ insertSortedFinding x ys := by
  induction ys generalizing y with
  | nil => simpa [insertSortedFinding] using h
  | cons z zs ih =>
    simp only [insertSortedFinding]; split
    · exact h
    · rcases List.mem_cons.mp h with rfl | hmem
      · exact .tail _ (ih (.head _))
      · rcases List.mem_cons.mp hmem with rfl | hzs; exact .head _; exact .tail _ (ih (.tail _ hzs))

private theorem mem_sortShardFindings {f : ShardFinding} {fs : List ShardFinding} (h : f ∈ fs) :
    f ∈ sortShardFindings fs := by
  induction fs with
  | nil => cases h
  | cons _ _ ih =>
    simp only [sortShardFindings]
    rcases List.mem_cons.mp h with rfl | hm; exact mem_insertSortedFinding (.head _); exact mem_insertSortedFinding (.tail _ (ih hm))

private theorem mem_assignGroups {f : ShardFinding} {fs : List ShardFinding} (h : f ∈ fs) :
    ∃ g ∈ assignGroups fs, g.canonicalKey = f.canonicalKey ∧ g.tier = f.tier ∧ g.suppressed = f.suppressed := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
  exact ⟨{ fs[i] with group := i + 1 }, List.mem_mapIdx.mpr ⟨i, hi, rfl⟩, rfl, rfl, rfl⟩

theorem shardMerge_tier_monotone (reports : List ShardReport) (failOn : List Tier)
    {r : ShardReport} (hr : r ∈ reports) {f : ShardFinding} (hf : f ∈ r.findings)
    (hunsup : f.suppressed = false) :
    ∃ f' ∈ (mergeShards reports failOn).findings,
      f'.canonicalKey = f.canonicalKey ∧ f'.suppressed = false ∧ f'.tier.rank ≤ f.tier.rank ∧
      (f.tier = .confirmed → f'.tier = .confirmed) ∧
      (f.tier = .definite → f'.tier = .confirmed ∨ f'.tier = .definite) := by
  obtain ⟨g1, hg1mem, hg1k, hg1s, hg1r⟩ :=
    foldl_insertFinding_step (reports.flatMap (·.findings)) [] (.inr (List.mem_flatMap.mpr ⟨r, hr, hf⟩)) hunsup
  obtain ⟨f', hf'mem, hf'k, hf't, hf's⟩ := mem_assignGroups (mem_sortShardFindings hg1mem)
  refine ⟨f', hf'mem, hf'k.trans hg1k, hf's.trans hg1s, hf't ▸ hg1r,
    fun h => Tier.rank_le_zero_eq_confirmed (by rw [hf't]; rw [h] at hg1r; exact hg1r),
    fun h => Tier.rank_le_one_strong (by rw [hf't]; rw [h] at hg1r; exact hg1r)⟩

theorem shardMerge_coverage_additive (rs₁ rs₂ : List ShardReport) (failOn : List Tier) :
    (mergeShards (rs₁ ++ rs₂) failOn).coverage =
    CoverageCounters.add (mergeShards rs₁ failOn).coverage (mergeShards rs₂ failOn).coverage := by
  simp only [mergeShards, List.map_append, sumCoverage_append]

private theorem shardComplete_iff (total : Nat) (indices : List Nat) :
    shardComplete total indices = true ↔
      0 < total ∧ (∀ i, i < total → i ∈ indices) ∧ (∀ i, i ∈ indices → i < total) ∧ indices.length = total := by
  simp [shardComplete, and_assoc]

theorem shardComplete_all_present {total : Nat} {indices : List Nat} (h : shardComplete total indices = true) :
    0 < total ∧ (∀ i, i < total → i ∈ indices) ∧ (∀ i, i ∈ indices → i < total) ∧ indices.length = total :=
  (shardComplete_iff total indices).mp h

theorem shardComplete_range {total : Nat} (hpos : 0 < total) : shardComplete total (List.range total) = true :=
  (shardComplete_iff total _).mpr ⟨hpos, fun _ => List.mem_range.mpr, fun _ => List.mem_range.mp, List.length_range⟩

/-! ## JSON codecs for `EngineCmd` -/

def ShardFinding.fromJson (j : Json) : ShardFinding :=
  let det := jGet j "details"
  let topSup := match jGet j "suppressed" with
    | .bool true => true | .str s => !s.isEmpty | _ => false
  let detSup := match jGet det "suppressed" with
    | .bool true => true | .str s => !s.isEmpty | _ => false
  let sup := topSup || jBool j "suppressed_bool" || detSup
  { kind := jStr j "kind" "unknown", tier := Tier.ofString (jStr j "tier" "suspect"),
    kernel := jStr j "kernel", line := jNat j "line", message := jStr j "message",
    rule := jStr j "rule" (jStr det "rule"), code := jStr j "code" (jStr det "code"),
    src := jStr j "src", address := jStr j "address", dispatchOrigin := jStr j "dispatch_origin",
    suppressed := sup, group := jNat j "group" }

def ShardFinding.toJson (f : ShardFinding) : Json :=
  Json.mkObj [("kind", .str f.kind), ("tier", .str f.tier.toString), ("kernel", .str f.kernel),
    ("line", .num f.line), ("message", .str f.message), ("rule", .str f.rule), ("code", .str f.code),
    ("src", .str f.src), ("address", .str f.address), ("dispatch_origin", .str f.dispatchOrigin),
    ("suppressed", .bool f.suppressed), ("group", .num f.group)]

private def countField (j : Json) (k fallback : String) : Nat :=
  match jGet j k with | .arr a => a.size | .num n => (asNat? (.num n)).getD 0 | _ => jNat j fallback

def CoverageCounters.fromJson (j : Json) : CoverageCounters :=
  { launches := jNat j "launches", full := jNat j "full", generatedInputs := jNat j "generated_inputs",
    represented := jNat j "represented", fromCache := jNat j "from_cache", appleReplayed := jNat j "apple_replayed",
    sampledCount := countField j "sampled" "sampled_count",
    timeLimitedCount := countField j "time_limited" "time_limited_count" }

def CoverageCounters.toJson (c : CoverageCounters) : Json :=
  Json.mkObj [("launches", .num c.launches), ("full", .num c.full), ("generated_inputs", .num c.generatedInputs),
    ("represented", .num c.represented), ("from_cache", .num c.fromCache), ("apple_replayed", .num c.appleReplayed),
    ("sampled_count", .num c.sampledCount), ("time_limited_count", .num c.timeLimitedCount)]

private def parseCountObj (j : Json) : List (String × Nat) :=
  (jObjEntries j).map fun (k, v) => (k, (asNat? v).getD 0)

/-- Strict shard report parser rejecting empty `{}` or malformed shard JSON objects.
    Converts 1-based `findings-v1` `shard.index` (`schema == "airlean-findings"`) into internal
    0-based `shardIndex` while keeping legacy 0-based shard payloads working. -/
def ShardReport.fromJsonChecked (j : Json) : Except String ShardReport := do
  match j with
  | .obj kv =>
    if kv.isEmpty then throw "ShardReport: empty JSON object"
  | _ => throw "ShardReport: expected JSON object"
  let findingsJson ← match jGet? j "findings" with
    | some (.arr a) =>
      if a.toList.all (fun | .obj _ => true | _ => false) then .ok a.toList
      else throw "ShardReport: every element of 'findings' must be an object"
    | some _ => throw "ShardReport: 'findings' must be an array"
    | none => throw "ShardReport: missing required field 'findings'"
  let covObj ← match jGet? j "coverage" with
    | some c@(.obj _) => .ok c
    | some _ => throw "ShardReport: 'coverage' must be an object"
    | none => throw "ShardReport: missing required field 'coverage'"
  let shardField := jGet? j "shard"
  let shardIdxField := jGet? j "shard_index"
  let hasShard := match shardField with | some .null | none => false | some _ => true
  let hasShardIdx := match shardIdxField with | some .null | none => false | some _ => true
  let (shardObj, statusObj) := (jGet j "shard", jGet j "status")
  let isV1 := jStr j "schema" == "airlean-findings"
  let rawIdx ← match jNat? shardObj "index" <|> jNat? j "shard_index" with
    | some i => .ok i
    | none =>
      if hasShard || hasShardIdx then
        throw "ShardReport: invalid shard index"
      else .ok 0
  let shardTotal ← match jGet? shardObj "total" with
    | some .null => .ok 1
    | some v =>
      match asNat? v with
      | some n => .ok n
      | none => throw "ShardReport: 'shard.total' must be a non-negative integer"
    | none =>
      match jGet? j "shard_total" with
      | none | some .null => .ok 1
      | some v =>
        match asNat? v with
        | some n => .ok n
        | none => throw "ShardReport: 'shard_total' must be a non-negative integer"
  let shardIndex ←
    if isV1 && (hasShard || hasShardIdx) then
      if rawIdx == 0 then throw "ShardReport: findings-v1 shard.index must be >= 1"
      else .ok (rawIdx - 1)
    else .ok rawIdx
  let exitCode ← match jGet? j "exit_code" with
    | none | some .null => .ok 0
    | some v =>
      match asInt? v with
      | some i =>
        if i < 0 then throw "ShardReport: 'exit_code' must be a non-negative integer"
        else .ok i.toNat
      | none => throw "ShardReport: 'exit_code' must be an integer"
  let statusIsObj := match statusObj with | .obj _ => true | _ => false
  let toolFailures := if statusIsObj then jStrList statusObj "tool_failures" else jStrList j "tool_failures"
  let untrusted := if statusIsObj then jStrList statusObj "untrusted" else jStrList j "untrusted"
  let interrupted := if statusIsObj then jBool statusObj "interrupted" || jBool j "interrupted" else jBool j "interrupted"
  .ok {
    shardIndex, shardTotal,
    findings := findingsJson.map ShardFinding.fromJson,
    coverage := CoverageCounters.fromJson covObj,
    stopReasons := mergeCountList (parseCountObj (jGet j "stop_reasons")) (parseCountObj (jGet covObj "not_analysed")),
    notes := jStrList j "notes", toolFailures, untrusted, interrupted,
    exitCode
  }

def ShardReport.fromJson (j : Json) : ShardReport :=
  match ShardReport.fromJsonChecked j with
  | .ok r => r
  | .error _ =>
    let (shardObj, covObj, statusObj) := (jGet j "shard", jGet j "coverage", jGet j "status")
    let isV1 := jStr j "schema" == "airlean-findings"
    let rawIdx := jNat shardObj "index" (jNat j "shard_index")
    let shardIndex := if isV1 && rawIdx ≥ 1 then rawIdx - 1 else rawIdx
    let statusIsObj := match statusObj with | .obj _ => true | _ => false
    let toolFailures := if statusIsObj then jStrList statusObj "tool_failures" else jStrList j "tool_failures"
    let untrusted := if statusIsObj then jStrList statusObj "untrusted" else jStrList j "untrusted"
    let interrupted := if statusIsObj then jBool statusObj "interrupted" || jBool j "interrupted" else jBool j "interrupted"
    { shardIndex,
      shardTotal := jNat shardObj "total" (jNat j "shard_total" 1),
      findings := (jArr j "findings").map ShardFinding.fromJson,
      coverage := CoverageCounters.fromJson covObj,
      stopReasons := mergeCountList (parseCountObj (jGet j "stop_reasons")) (parseCountObj (jGet covObj "not_analysed")),
      notes := jStrList j "notes", toolFailures, untrusted, interrupted,
      exitCode := jNat j "exit_code" }

def MergedReport.toJson (m : MergedReport) : Json :=
  Json.mkObj [("schema", .str "airlean-findings"), ("schema_version", .num 1), ("exit_code", .num m.exitCode),
    ("findings", .arr (m.findings.map ShardFinding.toJson).toArray), ("coverage", m.coverage.toJson),
    ("stop_reasons", Json.mkObj (m.stopReasons.map fun (k, v) => (k, Json.num v))), ("notes", jStrArr m.notes),
    ("shards", Json.mkObj [("total", .num m.shardTotal), ("indices", jNatArr m.shardIndices),
      ("complete", .bool m.shardsComplete), ("missing", jNatArr m.missingShardIndices),
      ("duplicates", jNatArr m.duplicateShardIndices)]),
    ("summary", Json.mkObj [("total", .num m.findings.length), ("confirmed", .num m.confirmedCount),
      ("definite", .num m.definiteCount), ("suspect", .num m.suspectCount)]),
    ("status", Json.mkObj [("interrupted", .bool m.interrupted), ("untrusted", jStrArr m.untrusted),
      ("tool_failures", jStrArr m.toolFailures)])]

end AIRLean.Engine.ShardMerge
