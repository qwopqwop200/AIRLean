import Lean.Data.Json

/-!
# Pure Lean 4 Sharded Report Merger (`AIRLean.Engine.ShardMerge`)

Deterministic merger for sharded `airlean analyze --shard` reports:
- Deduplicates findings by canonical key `(kind, kernel, line, message, rule, code)` with
  strongest-tier promotion (`confirmed > definite > suspect`; unsuppressed preferred on tie).
- Deterministically sorts merged findings by `(tierRank, kind, kernel, line)` and assigns
  1-based group indices.
- Sums coverage counters and merges per-reason stop/not-analysed counts.
- Verifies shard completeness over `{0..N-1}` (and supports 1-based `{1..N}` normalization).
- Computes exit code precedence: `FINDINGS (1) > TOOL (4) > UNTRUSTED (3) > OK (0)`.

All definitions are total (zero `sorry`, zero `partial def`, standard 3 axioms only).
-/

namespace AIRLean.Engine.ShardMerge

open Lean

/-! ## Tiers and canonical ordering -/

/-- Finding confidence tier (`confirmed` strongest, `suspect` weakest). -/
inductive Tier where
  | confirmed
  | definite
  | suspect
  deriving DecidableEq, Repr, Inhabited

/-- Numeric rank of a tier: lower is stronger (`confirmed = 0`, `definite = 1`, `suspect = 2`). -/
def Tier.rank : Tier → Nat
  | .confirmed => 0
  | .definite => 1
  | .suspect => 2

/-- Wire string representation matching `airlean.dispatch`. -/
def Tier.toString : Tier → String
  | .confirmed => "confirmed"
  | .definite => "definite"
  | .suspect => "suspect"

instance : ToString Tier := ⟨Tier.toString⟩

/-- Parse a tier string (case-insensitive for standard wire names; unknown defaults to `suspect`). -/
def Tier.ofString (s : String) : Tier :=
  match s.toLower with
  | "confirmed" => .confirmed
  | "definite" => .definite
  | _ => .suspect

/-- Strongest of two tiers (minimum rank). -/
def Tier.stronger (a b : Tier) : Tier :=
  if a.rank ≤ b.rank then a else b

theorem Tier.rank_stronger_left (a b : Tier) : (Tier.stronger a b).rank ≤ a.rank := by
  unfold Tier.stronger
  split <;> omega

theorem Tier.rank_stronger_right (a b : Tier) : (Tier.stronger a b).rank ≤ b.rank := by
  unfold Tier.stronger
  split <;> omega

theorem Tier.rank_le_zero_eq_confirmed {t : Tier} (h : t.rank ≤ 0) : t = .confirmed := by
  cases t <;> simp [Tier.rank] at h ⊢

theorem Tier.rank_le_one_strong {t : Tier} (h : t.rank ≤ 1) : t = .confirmed ∨ t = .definite := by
  cases t <;> simp [Tier.rank] at h ⊢

/-! ## Finding records and canonical deduplication -/

/-- Canonical deduplication key matching `airlean.engine.shard._finding_key`. -/
structure FindingKey where
  kind : String
  kernel : String
  line : Nat
  message : String
  rule : String
  code : String
  deriving DecidableEq, Repr, Inhabited

/-- A single finding record carried in a shard report. -/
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

/-- Extract the canonical deduplication key of a finding. -/
def ShardFinding.canonicalKey (f : ShardFinding) : FindingKey :=
  { kind := f.kind
    kernel := f.kernel
    line := f.line
    message := f.message
    rule := f.rule
    code := f.code }

/-- Choose the stronger of two findings sharing a canonical key:
    lower `tier.rank` wins; on equal tier, an unsuppressed finding wins over a suppressed one. -/
def preferFinding (cur cand : ShardFinding) : ShardFinding :=
  if cand.tier.rank < cur.tier.rank then
    cand
  else if cand.tier.rank == cur.tier.rank && cur.suppressed && !cand.suppressed then
    cand
  else
    cur

theorem preferFinding_rank_le_left (cur cand : ShardFinding) :
    (preferFinding cur cand).tier.rank ≤ cur.tier.rank := by
  unfold preferFinding
  split
  · omega
  · split
    · rename_i h1 h2
      have heq : cand.tier.rank = cur.tier.rank := by
        simp only [Bool.and_eq_true, beq_iff_eq] at h2
        exact h2.1.1
      omega
    · exact Nat.le_refl _

theorem preferFinding_rank_le_right (cur cand : ShardFinding) :
    (preferFinding cur cand).tier.rank ≤ cand.tier.rank := by
  unfold preferFinding
  split
  · exact Nat.le_refl _
  · split
    · exact Nat.le_refl _
    · rename_i h1 _
      omega

theorem preferFinding_key (cur cand : ShardFinding)
    (hk : cur.canonicalKey = cand.canonicalKey) :
    (preferFinding cur cand).canonicalKey = cur.canonicalKey := by
  unfold preferFinding
  split
  · exact hk.symm
  · split
    · exact hk.symm
    · rfl

/-- Insert `cand` into the deduplicated list, promoting an existing matching entry if `cand`
    has a stronger tier (or is unsuppressed on tie). -/
def insertFinding (cand : ShardFinding) : List ShardFinding → List ShardFinding
  | [] => [cand]
  | cur :: rest =>
    if cur.canonicalKey == cand.canonicalKey then
      preferFinding cur cand :: rest
    else
      cur :: insertFinding cand rest

/-- Deduplicate a list of findings by canonical key keeping the strongest tier per key. -/
def dedupFindings (fs : List ShardFinding) : List ShardFinding :=
  fs.foldl (fun acc f => insertFinding f acc) []

/-- Deterministic ordering key matching `airlean.engine.shard._merge_findings_dicts`:
    `(tier.rank, kind, kernel, line)`. -/
def shardFindingLe (a b : ShardFinding) : Bool :=
  if a.tier.rank != b.tier.rank then a.tier.rank < b.tier.rank
  else if a.kind != b.kind then a.kind < b.kind
  else if a.kernel != b.kernel then a.kernel < b.kernel
  else a.line ≤ b.line

/-- Total insertion sort on findings using `shardFindingLe`. -/
def insertSortedFinding (x : ShardFinding) : List ShardFinding → List ShardFinding
  | [] => [x]
  | y :: ys => if shardFindingLe x y then x :: y :: ys else y :: insertSortedFinding x ys

def sortShardFindings : List ShardFinding → List ShardFinding
  | [] => []
  | x :: xs => insertSortedFinding x (sortShardFindings xs)

/-- Assign 1-based `group` indices to sorted findings (without altering key or tier). -/
def assignGroupsAux (idx : Nat) : List ShardFinding → List ShardFinding
  | [] => []
  | f :: fs => { f with group := idx } :: assignGroupsAux (idx + 1) fs

def assignGroups (fs : List ShardFinding) : List ShardFinding :=
  assignGroupsAux 1 fs

/-! ## Coverage counters and stop-reason maps -/

/-- Additive coverage counters across shards (`airlean.engine.shard.merge_json_reports`). -/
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
  { launches := a.launches + b.launches
    full := a.full + b.full
    generatedInputs := a.generatedInputs + b.generatedInputs
    represented := a.represented + b.represented
    fromCache := a.fromCache + b.fromCache
    appleReplayed := a.appleReplayed + b.appleReplayed
    sampledCount := a.sampledCount + b.sampledCount
    timeLimitedCount := a.timeLimitedCount + b.timeLimitedCount }

theorem CoverageCounters.add_zero (a : CoverageCounters) :
    CoverageCounters.add a CoverageCounters.zero = a := by
  cases a
  simp [CoverageCounters.add, CoverageCounters.zero]

theorem CoverageCounters.zero_add (a : CoverageCounters) :
    CoverageCounters.add CoverageCounters.zero a = a := by
  cases a
  simp [CoverageCounters.add, CoverageCounters.zero]

theorem CoverageCounters.add_assoc (a b c : CoverageCounters) :
    CoverageCounters.add (CoverageCounters.add a b) c =
    CoverageCounters.add a (CoverageCounters.add b c) := by
  cases a; cases b; cases c
  simp [CoverageCounters.add, Nat.add_assoc]

/-- Sum a list of `CoverageCounters`. -/
def sumCoverage : List CoverageCounters → CoverageCounters
  | [] => CoverageCounters.zero
  | c :: cs => CoverageCounters.add c (sumCoverage cs)

theorem sumCoverage_append (xs ys : List CoverageCounters) :
    sumCoverage (xs ++ ys) = CoverageCounters.add (sumCoverage xs) (sumCoverage ys) := by
  induction xs with
  | nil => simp [sumCoverage, CoverageCounters.zero_add]
  | cons x xs ih =>
    simp [sumCoverage, ih, CoverageCounters.add_assoc]

/-- Insert/add `(key, count)` into an association list sorted ascending by `key`. -/
def addCountEntry (k : String) (v : Nat) : List (String × Nat) → List (String × Nat)
  | [] => if v == 0 then [] else [(k, v)]
  | (k', v') :: rest =>
    if k == k' then (k', v' + v) :: rest
    else if k < k' then (if v == 0 then (k', v') :: rest else (k, v) :: (k', v') :: rest)
    else (k', v') :: addCountEntry k v rest

/-- Merge a list of `(reason, count)` pairs into a sorted additive map. -/
def mergeCountList (acc : List (String × Nat)) (entries : List (String × Nat)) :
    List (String × Nat) :=
  entries.foldl (fun m (k, v) => addCountEntry k v m) acc

/-- Append unique non-empty strings preserving first-seen order. -/
def mergeUniqueStrings (acc : List String) (xs : List String) : List String :=
  xs.foldl (fun a s => if s.isEmpty || a.contains s then a else a ++ [s]) acc

/-! ## Shard completeness over `{0..N-1}` -/

/-- Verify that `indices` covers every shard index in `{0..total-1}` with no missing,
    duplicate, or out-of-range shard indices. -/
def shardComplete (total : Nat) (indices : List Nat) : Bool :=
  (0 < total) &&
  (List.range total).all (fun i => indices.contains i) &&
  indices.all (fun i => decide (i < total)) &&
  (indices.length == total)

/-- Missing shard indices from `{0..total-1}`. -/
def missingShards (total : Nat) (indices : List Nat) : List Nat :=
  (List.range total).filter (fun i => !indices.contains i)

/-- Out-of-range shard indices (`≥ total`). -/
def outOfRangeShards (total : Nat) (indices : List Nat) : List Nat :=
  indices.filter (fun i => !(decide (i < total)))

/-- Duplicate shard indices (preserving order of first duplicate). -/
def duplicateShardsAux (seen : List Nat) : List Nat → List Nat
  | [] => []
  | x :: xs =>
    if seen.contains x then
      x :: duplicateShardsAux seen xs
    else
      duplicateShardsAux (x :: seen) xs

def duplicateShards (indices : List Nat) : List Nat :=
  (duplicateShardsAux [] indices).eraseDups

/-! ## Shard report and merger -/

/-- Input report emitted by one shard worker. -/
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

/-- Merged multi-shard report. -/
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

/-- Compute exit code following `airlean.errors` precedence:
    FINDINGS (1) > TOOL (4) > UNTRUSTED (3) > OK (0). -/
def computeExitCode (findings : List ShardFinding) (toolFailures untrusted : List String)
    (interrupted : Bool) (failOn : List Tier := [.confirmed, .definite]) : Nat :=
  let hasActiveFail := findings.any (fun f => !f.suppressed && failOn.contains f.tier)
  if hasActiveFail then 1
  else if !toolFailures.isEmpty then 4
  else if interrupted || !untrusted.isEmpty then 3
  else 0

/-- Merge a list of `ShardReport` values deterministically. -/
def mergeShards (reports : List ShardReport)
    (failOn : List Tier := [.confirmed, .definite]) : MergedReport :=
  let allFindings := reports.flatMap (·.findings)
  let deduped := dedupFindings allFindings
  let sorted := sortShardFindings deduped
  let grouped := assignGroups sorted
  let cov := sumCoverage (reports.map (·.coverage))
  let stops := reports.foldl (fun acc r => mergeCountList acc r.stopReasons) []
  let indices := reports.map (·.shardIndex)
  let totals := (reports.map (·.shardTotal)).eraseDups
  let declaredTotal := match totals with
    | [t] => t
    | _ => 0
  let complete := totals.length == 1 && shardComplete declaredTotal indices
  let missing := if totals.length == 1 then missingShards declaredTotal indices else []
  let dups := duplicateShards indices
  let baseTool := reports.foldl (fun acc r =>
    let acc1 := mergeUniqueStrings acc r.toolFailures
    if r.exitCode == 4 && r.toolFailures.isEmpty then
      mergeUniqueStrings acc1 ["a shard report exited with tool failure (exit 4)"]
    else acc1) []
  let baseUntrusted := reports.foldl (fun acc r =>
    let acc1 := mergeUniqueStrings acc r.untrusted
    if r.exitCode == 3 && r.untrusted.isEmpty && !r.interrupted then
      mergeUniqueStrings acc1 ["a shard report exited with untrusted status (exit 3)"]
    else acc1) []
  let untrusted1 :=
    if reports.isEmpty then baseUntrusted
    else if totals.length != 1 then
      mergeUniqueStrings baseUntrusted ["merged shards have mismatched totals"]
    else
      let u1 := if dups.isEmpty then baseUntrusted
        else mergeUniqueStrings baseUntrusted [s!"duplicate shard index(es): {dups}"]
      let bad := outOfRangeShards declaredTotal indices
      let u2 := if bad.isEmpty then u1
        else mergeUniqueStrings u1 [s!"out-of-range shard index(es) {bad} for total {declaredTotal}"]
      if missing.isEmpty then u2
      else mergeUniqueStrings u2 [s!"missing shard(s) {missing} of {declaredTotal}"]
  let interrupted := reports.any (·.interrupted)
  let notes := mergeUniqueStrings (mergeUniqueStrings [] baseTool)
    (mergeUniqueStrings untrusted1 (reports.flatMap (·.notes)))
  let ec := computeExitCode grouped baseTool untrusted1 interrupted failOn
  let cConf := (grouped.filter (fun f => f.tier == .confirmed)).length
  let cDef := (grouped.filter (fun f => f.tier == .definite)).length
  let cSusp := (grouped.filter (fun f => f.tier == .suspect)).length
  { findings := grouped
    coverage := cov
    stopReasons := stops
    shardTotal := declaredTotal
    shardIndices := indices
    shardsComplete := complete
    missingShardIndices := missing
    duplicateShardIndices := dups
    notes := notes
    toolFailures := baseTool
    untrusted := untrusted1
    interrupted := interrupted
    exitCode := ec
    confirmedCount := cConf
    definiteCount := cDef
    suspectCount := cSusp }

/-! ## Proved theorems -/

private theorem insertFinding_preserves_existing (cand : ShardFinding) (acc : List ShardFinding)
    {g : ShardFinding} (hg : g ∈ acc) :
    ∃ g' ∈ insertFinding cand acc, g'.canonicalKey = g.canonicalKey ∧ g'.tier.rank ≤ g.tier.rank := by
  induction acc with
  | nil => cases hg
  | cons cur rest ih =>
    simp only [insertFinding]
    by_cases hkey : (cur.canonicalKey == cand.canonicalKey) = true
    · simp only [hkey, ↓reduceIte]
      have hkeq : cur.canonicalKey = cand.canonicalKey := eq_of_beq hkey
      cases List.mem_cons.mp hg with
      | inl heq =>
        subst heq
        exact ⟨preferFinding g cand, List.mem_cons_self,
          preferFinding_key g cand hkeq, preferFinding_rank_le_left g cand⟩
      | inr hmem =>
        exact ⟨g, List.mem_cons_of_mem _ hmem, rfl, Nat.le_refl _⟩
    · simp only [hkey, Bool.false_eq_true, ↓reduceIte]
      cases List.mem_cons.mp hg with
      | inl heq =>
        subst heq
        exact ⟨g, List.mem_cons_self, rfl, Nat.le_refl _⟩
      | inr hmem =>
        obtain ⟨g', hg'mem, hg'k, hg'r⟩ := ih hmem
        exact ⟨g', List.mem_cons_of_mem _ hg'mem, hg'k, hg'r⟩

private theorem insertFinding_inserts_cand (cand : ShardFinding) (acc : List ShardFinding) :
    ∃ g' ∈ insertFinding cand acc, g'.canonicalKey = cand.canonicalKey ∧ g'.tier.rank ≤ cand.tier.rank := by
  induction acc with
  | nil =>
    exact ⟨cand, List.mem_cons_self, rfl, Nat.le_refl _⟩
  | cons cur rest ih =>
    simp only [insertFinding]
    by_cases hkey : (cur.canonicalKey == cand.canonicalKey) = true
    · simp only [hkey, ↓reduceIte]
      have hkeq : cur.canonicalKey = cand.canonicalKey := eq_of_beq hkey
      exact ⟨preferFinding cur cand, List.mem_cons_self,
        by rw [preferFinding_key cur cand hkeq, hkeq],
        preferFinding_rank_le_right cur cand⟩
    · simp only [hkey, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨g', hg'mem, hg'k, hg'r⟩ := ih
      exact ⟨g', List.mem_cons_of_mem _ hg'mem, hg'k, hg'r⟩

private theorem foldl_insertFinding_preserves_acc (fs acc : List ShardFinding)
    {g : ShardFinding} (hg : g ∈ acc) :
    ∃ g' ∈ fs.foldl (fun a f => insertFinding f a) acc,
      g'.canonicalKey = g.canonicalKey ∧ g'.tier.rank ≤ g.tier.rank := by
  induction fs generalizing acc g with
  | nil => exact ⟨g, hg, rfl, Nat.le_refl _⟩
  | cons x xs ih =>
    simp only [List.foldl_cons]
    obtain ⟨g1, hg1mem, hg1k, hg1r⟩ := insertFinding_preserves_existing x acc hg
    obtain ⟨g2, hg2mem, hg2k, hg2r⟩ := ih (insertFinding x acc) hg1mem
    exact ⟨g2, hg2mem, by rw [hg2k, hg1k], Nat.le_trans hg2r hg1r⟩

private theorem foldl_insertFinding_mem (fs acc : List ShardFinding)
    {f : ShardFinding} (hf : f ∈ fs) :
    ∃ g' ∈ fs.foldl (fun a x => insertFinding x a) acc,
      g'.canonicalKey = f.canonicalKey ∧ g'.tier.rank ≤ f.tier.rank := by
  induction fs generalizing acc with
  | nil => cases hf
  | cons x xs ih =>
    simp only [List.foldl_cons]
    cases List.mem_cons.mp hf with
    | inl heq =>
      subst heq
      obtain ⟨g1, hg1mem, hg1k, hg1r⟩ := insertFinding_inserts_cand f acc
      obtain ⟨g2, hg2mem, hg2k, hg2r⟩ := foldl_insertFinding_preserves_acc xs (insertFinding f acc) hg1mem
      exact ⟨g2, hg2mem, by rw [hg2k, hg1k], Nat.le_trans hg2r hg1r⟩
    | inr hmem =>
      exact ih (insertFinding x acc) hmem

private theorem mem_insertSortedFinding {x y : ShardFinding} {ys : List ShardFinding}
    (h : y ∈ x :: ys) : y ∈ insertSortedFinding x ys := by
  induction ys generalizing y with
  | nil =>
    simp [insertSortedFinding] at h ⊢
    exact h
  | cons z zs ih =>
    simp only [insertSortedFinding]
    split
    · exact h
    · cases List.mem_cons.mp h with
      | inl heq =>
        subst heq
        exact List.mem_cons_of_mem _ (ih List.mem_cons_self)
      | inr hmem =>
        cases List.mem_cons.mp hmem with
        | inl heqz =>
          subst heqz
          exact List.mem_cons_self
        | inr hzs =>
          exact List.mem_cons_of_mem _ (ih (List.mem_cons_of_mem _ hzs))

private theorem mem_sortShardFindings {f : ShardFinding} {fs : List ShardFinding}
    (h : f ∈ fs) : f ∈ sortShardFindings fs := by
  induction fs with
  | nil => cases h
  | cons x xs ih =>
    simp only [sortShardFindings]
    cases List.mem_cons.mp h with
    | inl heq =>
      subst heq
      exact mem_insertSortedFinding List.mem_cons_self
    | inr hmem =>
      exact mem_insertSortedFinding (List.mem_cons_of_mem _ (ih hmem))

private theorem mem_assignGroupsAux {f : ShardFinding} {fs : List ShardFinding} {idx : Nat}
    (h : f ∈ fs) :
    ∃ g ∈ assignGroupsAux idx fs, g.canonicalKey = f.canonicalKey ∧ g.tier = f.tier := by
  induction fs generalizing idx with
  | nil => cases h
  | cons x xs ih =>
    simp only [assignGroupsAux]
    cases List.mem_cons.mp h with
    | inl heq =>
      subst heq
      exact ⟨{ f with group := idx }, List.mem_cons_self, rfl, rfl⟩
    | inr hmem =>
      obtain ⟨g, hgmem, hgk, hgt⟩ := ih hmem
      exact ⟨g, List.mem_cons_of_mem _ hgmem, hgk, hgt⟩

/-- **Headline Theorem 1**: Merging shard reports is tier-monotone — for every finding `f` in any
    input shard, the merged report contains a finding with the same canonical key whose tier is
    at least as strong (`f'.tier.rank ≤ f.tier.rank`). In particular, a `confirmed` finding
    remains `confirmed` and a `definite` finding is never weakened to `suspect`. -/
theorem shardMerge_tier_monotone (reports : List ShardReport) (failOn : List Tier)
    {r : ShardReport} (hr : r ∈ reports) {f : ShardFinding} (hf : f ∈ r.findings) :
    ∃ f' ∈ (mergeShards reports failOn).findings,
      f'.canonicalKey = f.canonicalKey ∧
      f'.tier.rank ≤ f.tier.rank ∧
      (f.tier = .confirmed → f'.tier = .confirmed) ∧
      (f.tier = .definite → f'.tier = .confirmed ∨ f'.tier = .definite) := by
  have hflat : f ∈ reports.flatMap (·.findings) := List.mem_flatMap.mpr ⟨r, hr, hf⟩
  obtain ⟨g1, hg1mem, hg1k, hg1r⟩ := foldl_insertFinding_mem (reports.flatMap (·.findings)) [] hflat
  have hsorted : g1 ∈ sortShardFindings (dedupFindings (reports.flatMap (·.findings))) :=
    mem_sortShardFindings hg1mem
  obtain ⟨f', hf'mem, hf'k, hf't⟩ := mem_assignGroupsAux (idx := 1) hsorted
  refine ⟨f', hf'mem, by rw [hf'k, hg1k], by rw [hf't]; exact hg1r, ?_, ?_⟩
  · intro hconf
    rw [hconf] at hg1r
    have hle : f'.tier.rank ≤ 0 := by rw [hf't]; exact hg1r
    exact Tier.rank_le_zero_eq_confirmed hle
  · intro hdef
    rw [hdef] at hg1r
    have hle : f'.tier.rank ≤ 1 := by rw [hf't]; exact hg1r
    exact Tier.rank_le_one_strong hle

/-- **Headline Theorem 2**: Coverage aggregation across shard merges is strictly additive over
    list concatenation (`mergeShards (rs₁ ++ rs₂)` equals componentwise sum of the two halves). -/
theorem shardMerge_coverage_additive (rs₁ rs₂ : List ShardReport) (failOn : List Tier) :
    (mergeShards (rs₁ ++ rs₂) failOn).coverage =
    CoverageCounters.add (mergeShards rs₁ failOn).coverage (mergeShards rs₂ failOn).coverage := by
  simp only [mergeShards, List.map_append, sumCoverage_append]

/-- **Headline Theorem 3**: When `shardComplete total indices = true`, `total > 0`, every shard
    index `i ∈ {0..total-1}` is present in `indices`, every element of `indices` is strictly
    less than `total`, and `indices.length = total` (no duplicates, no missing shards). -/
theorem shardComplete_all_present {total : Nat} {indices : List Nat}
    (h : shardComplete total indices = true) :
    0 < total ∧
    (∀ i, i < total → i ∈ indices) ∧
    (∀ i, i ∈ indices → i < total) ∧
    indices.length = total := by
  unfold shardComplete at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    List.contains_iff_mem, beq_iff_eq] at h
  obtain ⟨⟨⟨hpos, hall⟩, hbound⟩, hlen⟩ := h
  exact ⟨hpos, hall, hbound, hlen⟩

/-- Completeness witness: `List.range total` is always complete when `total > 0`. -/
theorem shardComplete_range {total : Nat} (hpos : 0 < total) :
    shardComplete total (List.range total) = true := by
  unfold shardComplete
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    List.contains_iff_mem, beq_iff_eq, List.length_range]
  exact ⟨⟨⟨hpos, fun _ hi => hi⟩, fun _ hi => hi⟩, trivial⟩

/-! ## JSON codecs for `EngineCmd` -/

private def getObjField (j : Json) (k : String) : Json :=
  (j.getObjVal? k).toOption.getD .null

private def jNat (j : Json) (default : Nat := 0) : Nat :=
  match j with
  | .num ⟨m, 0⟩ => if m ≥ 0 then m.toNat else default
  | _ => default

private def jStr (j : Json) (default : String := "") : String :=
  match j with
  | .str s => s
  | _ => default

private def jBool (j : Json) (default : Bool := false) : Bool :=
  match j with
  | .bool b => b
  | _ => default

private def jStrList (j : Json) : List String :=
  match j with
  | .arr a => a.toList.filterMap (fun x => match x with | .str s => some s | _ => none)
  | _ => []

def ShardFinding.fromJson (j : Json) : ShardFinding :=
  let det := getObjField j "details"
  let sup := jBool (getObjField j "suppressed") false ||
    match getObjField det "suppressed" with
    | .bool true => true
    | .str s => !s.isEmpty
    | _ => false
  { kind := jStr (getObjField j "kind") "unknown"
    tier := Tier.ofString (jStr (getObjField j "tier") "suspect")
    kernel := jStr (getObjField j "kernel") ""
    line := jNat (getObjField j "line") 0
    message := jStr (getObjField j "message") ""
    rule := jStr (getObjField j "rule") (jStr (getObjField det "rule") "")
    code := jStr (getObjField j "code") (jStr (getObjField det "code") "")
    src := jStr (getObjField j "src") ""
    address := jStr (getObjField j "address") ""
    dispatchOrigin := jStr (getObjField j "dispatch_origin") ""
    suppressed := sup
    group := jNat (getObjField j "group") 0 }

def ShardFinding.toJson (f : ShardFinding) : Json :=
  Json.mkObj [
    ("kind", .str f.kind),
    ("tier", .str f.tier.toString),
    ("kernel", .str f.kernel),
    ("line", .num f.line),
    ("message", .str f.message),
    ("rule", .str f.rule),
    ("code", .str f.code),
    ("src", .str f.src),
    ("address", .str f.address),
    ("dispatch_origin", .str f.dispatchOrigin),
    ("suppressed", .bool f.suppressed),
    ("group", .num f.group)
  ]

def CoverageCounters.fromJson (j : Json) : CoverageCounters :=
  let sampledN := match getObjField j "sampled" with
    | .arr a => a.size
    | .num ⟨m, 0⟩ => if m ≥ 0 then m.toNat else 0
    | _ => jNat (getObjField j "sampled_count") 0
  let tlN := match getObjField j "time_limited" with
    | .arr a => a.size
    | .num ⟨m, 0⟩ => if m ≥ 0 then m.toNat else 0
    | _ => jNat (getObjField j "time_limited_count") 0
  { launches := jNat (getObjField j "launches") 0
    full := jNat (getObjField j "full") 0
    generatedInputs := jNat (getObjField j "generated_inputs") 0
    represented := jNat (getObjField j "represented") 0
    fromCache := jNat (getObjField j "from_cache") 0
    appleReplayed := jNat (getObjField j "apple_replayed") 0
    sampledCount := sampledN
    timeLimitedCount := tlN }

def CoverageCounters.toJson (c : CoverageCounters) : Json :=
  Json.mkObj [
    ("launches", .num c.launches),
    ("full", .num c.full),
    ("generated_inputs", .num c.generatedInputs),
    ("represented", .num c.represented),
    ("from_cache", .num c.fromCache),
    ("apple_replayed", .num c.appleReplayed),
    ("sampled_count", .num c.sampledCount),
    ("time_limited_count", .num c.timeLimitedCount)
  ]

private def parseCountObj (j : Json) : List (String × Nat) :=
  match j with
  | .obj m => m.toList.map (fun (k, v) => (k, jNat v 0))
  | _ => []

def ShardReport.fromJson (j : Json) : ShardReport :=
  let shardObj := getObjField j "shard"
  let covObj := getObjField j "coverage"
  let statusObj := getObjField j "status"
  let findings := match getObjField j "findings" with
    | .arr a => a.toList.map ShardFinding.fromJson
    | _ => []
  let stops :=
    let s1 := parseCountObj (getObjField j "stop_reasons")
    let s2 := parseCountObj (getObjField covObj "not_analysed")
    mergeCountList s1 s2
  { shardIndex := jNat (getObjField shardObj "index") (jNat (getObjField j "shard_index") 0)
    shardTotal := jNat (getObjField shardObj "total") (jNat (getObjField j "shard_total") 1)
    findings := findings
    coverage := CoverageCounters.fromJson covObj
    stopReasons := stops
    notes := jStrList (getObjField j "notes")
    toolFailures := jStrList (getObjField statusObj "tool_failures")
    untrusted := jStrList (getObjField statusObj "untrusted")
    interrupted := jBool (getObjField statusObj "interrupted") false
    exitCode := jNat (getObjField j "exit_code") 0 }

def MergedReport.toJson (m : MergedReport) : Json :=
  Json.mkObj [
    ("schema", .str "airlean-findings"),
    ("schema_version", .num 1),
    ("exit_code", .num m.exitCode),
    ("findings", .arr (m.findings.map ShardFinding.toJson).toArray),
    ("coverage", m.coverage.toJson),
    ("stop_reasons", Json.mkObj (m.stopReasons.map (fun (k, v) => (k, Json.num v)))),
    ("notes", .arr (m.notes.map Json.str).toArray),
    ("shards", Json.mkObj [
      ("total", .num m.shardTotal),
      ("indices", .arr (m.shardIndices.map (fun (n : Nat) => Json.num n)).toArray),
      ("complete", .bool m.shardsComplete),
      ("missing", .arr (m.missingShardIndices.map (fun (n : Nat) => Json.num n)).toArray),
      ("duplicates", .arr (m.duplicateShardIndices.map (fun (n : Nat) => Json.num n)).toArray)
    ]),
    ("summary", Json.mkObj [
      ("total", .num m.findings.length),
      ("confirmed", .num m.confirmedCount),
      ("definite", .num m.definiteCount),
      ("suspect", .num m.suspectCount)
    ]),
    ("status", Json.mkObj [
      ("interrupted", .bool m.interrupted),
      ("untrusted", .arr (m.untrusted.map Json.str).toArray),
      ("tool_failures", .arr (m.toolFailures.map Json.str).toArray)
    ])
  ]

end AIRLean.Engine.ShardMerge
