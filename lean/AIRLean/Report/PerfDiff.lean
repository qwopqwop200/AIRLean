import Lean.Data.Json

/-!
# Pure Lean 4 Performance Rollup & `perf diff OLD NEW` Regression Classifier

Pure-Lean performance summary rollup and `perf diff` logic (`Cmd.ExplainPerfCmd` / `Cmd.ReportCmd`):
- Uses exact integer arithmetic (`Nat`/`Int` nanoseconds and basis points, serialized to
  exact decimal seconds via `Lean.JsonNumber`) so every rollup and regression law is
  kernel-provable without floating-point opacity.
- Computes per-kernel GPU time statistics (`count`, `launches`, `totalNs`, `meanNs`, `minNs`,
  `p50Ns`, `p95Ns`, `maxNs`), dead/no-op write totals & ratios (`deadRatioBps`, `noopRatioBps`),
  and SIMD memory coalescing summaries (`segments64B`, `minSegments64B`, `unsharedSegments64B`,
  `sameWordMod32`, `segmentsPerAccessMilli`).
- Computes `perf diff OLD NEW` deltas across timing, dead/no-op writes, and SIMD access sites,
  classifying kernels as `speedup`, `regression`, `unchanged`, `added`, or `removed`.

All definitions are total (zero `sorry`, zero `partial def`).

## Headline Theorems
* `perfSummary_empty_zero`: summarizing an empty record list yields all-zero totals.
* `perfDiff_refl_zero_delta`: diffing any perf trace against itself yields zero total delta,
  zero per-kernel timing deltas, `unchanged` classification, and empty byte/access diffs.
* `perfDiff_regression_iff_slower`: `classifyTimingDelta oldNs newNs = .regression ↔ newNs > oldNs`.
-/

namespace AIRLean.Report.PerfDiff

open Lean

/-! ## Core Performance Record & Summary Types -/

inductive PerfKind where
  | time
  | deadWrite
  | noopWrite
  | access
  deriving Repr, BEq, DecidableEq

def PerfKind.toString : PerfKind → String
  | .time => "perf-time"
  | .deadWrite => "perf-dead-write"
  | .noopWrite => "perf-noop-write"
  | .access => "perf-access"

def PerfKind.ofString (s : String) : PerfKind :=
  match s.trimAscii.toString.toLower with
  | "perf-time" | "time" => .time
  | "perf-dead-write" | "dead-write" | "dead_write" => .deadWrite
  | "perf-noop-write" | "noop-write" | "noop_write" => .noopWrite
  | "perf-access" | "access" => .access
  | _ => .time

structure PerfRecord where
  kind : PerfKind := .time
  kernel : String := ""
  -- timing fields (exact nanoseconds)
  durationNs : Nat := 0
  launches : Nat := 1
  -- dead/no-op write fields (bytes)
  bytes : Nat := 0
  writtenBytes : Nat := 0
  -- SIMD access coalescing fields
  line : Nat := 0
  space : String := "device"
  access : String := "load"
  simdAccesses : Nat := 0
  segments64B : Nat := 0
  minSegments64B : Nat := 0
  unsharedSegments64B : Nat := 0
  sameWordMod32 : Nat := 0
  mostWordsSameMod32 : Nat := 0
  deriving Repr, BEq, DecidableEq

structure KernelTimeStats where
  kernel : String
  count : Nat
  launches : Nat
  totalNs : Nat
  meanNs : Nat
  minNs : Nat
  p50Ns : Nat
  p95Ns : Nat
  maxNs : Nat
  deriving Repr, BEq, DecidableEq

structure WriteWasteStats where
  kernel : String
  deadBytes : Nat
  noopBytes : Nat
  writtenBytes : Nat
  deadRatioBps : Nat
  noopRatioBps : Nat
  deriving Repr, BEq, DecidableEq

structure SimdAccessSummary where
  kernel : String
  line : Nat
  space : String
  access : String
  simdAccesses : Nat
  segments64B : Nat
  minSegments64B : Nat
  unsharedSegments64B : Nat
  sameWordMod32 : Nat
  mostWordsSameMod32 : Nat
  segmentsPerAccessMilli : Nat
  deriving Repr, BEq, DecidableEq

structure PerfSummary where
  kernelCount : Nat
  totalLaunches : Nat
  totalTimeNs : Nat
  totalDeadBytes : Nat
  totalNoopBytes : Nat
  totalWrittenBytes : Nat
  deadRatioBps : Nat
  noopRatioBps : Nat
  kernels : List KernelTimeStats
  writeWaste : List WriteWasteStats
  simdAccess : List SimdAccessSummary
  deriving Repr, BEq, DecidableEq

inductive DiffClass where
  | unchanged
  | speedup
  | regression
  | added
  | removed
  deriving Repr, BEq, DecidableEq

def DiffClass.toString : DiffClass → String
  | .unchanged => "unchanged"
  | .speedup => "speedup"
  | .regression => "regression"
  | .added => "added"
  | .removed => "removed"

structure TimingDiffRow where
  kernel : String
  status : String
  classification : DiffClass
  oldLaunches : Nat
  newLaunches : Nat
  oldTotalNs : Nat
  newTotalNs : Nat
  deltaTotalNs : Int
  oldP50Ns : Nat
  newP50Ns : Nat
  deltaP50Ns : Int
  deriving Repr, BEq, DecidableEq

structure BytesDiffRow where
  kernel : String
  oldBytes : Nat
  newBytes : Nat
  deltaBytes : Int
  deriving Repr, BEq, DecidableEq

structure AccessDiffRow where
  kernel : String
  line : Nat
  space : String
  access : String
  metric : String
  oldVal : Option Nat
  newVal : Option Nat
  delta : Option Int
  deriving Repr, BEq, DecidableEq

structure PerfDiffResult where
  oldTotalNs : Nat
  newTotalNs : Nat
  deltaTotalNs : Int
  timing : List TimingDiffRow
  deadWrites : List BytesDiffRow
  noopWrites : List BytesDiffRow
  access : List AccessDiffRow
  regressions : Nat
  speedups : Nat
  added : Nat
  removed : Nat
  deriving Repr, BEq, DecidableEq

/-! ## Total Sorting, Percentiles & Ratios -/

def insertNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

def sortNat : List Nat → List Nat
  | [] => []
  | x :: xs => insertNat x (sortNat xs)

def insertStr (x : String) : List String → List String
  | [] => [x]
  | y :: ys =>
    if x == y then y :: ys
    else if x < y then x :: y :: ys
    else y :: insertStr x ys

def sortUniqueStr : List String → List String
  | [] => []
  | x :: xs => insertStr x (sortUniqueStr xs)

def computeP50 (sorted : List Nat) : Nat :=
  let n := sorted.length
  if n == 0 then 0
  else if n % 2 == 1 then sorted.getD (n / 2) 0
  else (sorted.getD (n / 2 - 1) 0 + sorted.getD (n / 2) 0) / 2

def computeP95 (sorted : List Nat) : Nat :=
  let n := sorted.length
  if n == 0 then 0
  else
    let idx := min (n - 1) ((95 * (n - 1) + 99) / 100)
    sorted.getD idx 0

def ratioBps (num denom : Nat) : Nat :=
  if denom == 0 then 0 else (num * 10000) / denom

def segmentsPerAccessMilli (segs accesses : Nat) : Nat :=
  if accesses == 0 then 0 else (segs * 1000) / accesses

/-! ## Performance Rollup (`perfSummary`) -/

def computeKernelTimeStats (kernel : String) (recs : List PerfRecord) : KernelTimeStats :=
  let times := recs.map (·.durationNs)
  let sorted := sortNat times
  let count := sorted.length
  let launches := recs.foldl (fun acc r => acc + r.launches) 0
  let totalNs := recs.foldl (fun acc r => acc + r.durationNs * r.launches) 0
  let sumSamples := sorted.foldl (· + ·) 0
  let meanNs := if count == 0 then 0 else sumSamples / count
  let minNs := sorted.headD 0
  let p50Ns := computeP50 sorted
  let p95Ns := computeP95 sorted
  let maxNs := sorted.getLastD 0
  { kernel, count, launches, totalNs, meanNs, minNs, p50Ns, p95Ns, maxNs }

def computeWriteWaste (kernel : String) (recs : List PerfRecord) : WriteWasteStats :=
  let deadBytes := recs.foldl (fun acc r => if r.kind == .deadWrite then acc + r.bytes else acc) 0
  let noopBytes := recs.foldl (fun acc r => if r.kind == .noopWrite then acc + r.bytes else acc) 0
  let writtenExplicit := recs.foldl (fun acc r =>
    if r.kind == .deadWrite || r.kind == .noopWrite then acc + r.writtenBytes else acc) 0
  let writtenBytes := max writtenExplicit (max deadBytes noopBytes)
  { kernel
    deadBytes
    noopBytes
    writtenBytes
    deadRatioBps := ratioBps deadBytes writtenBytes
    noopRatioBps := ratioBps noopBytes writtenBytes }

def computeSimdAccess (recs : List PerfRecord) : List SimdAccessSummary :=
  let accRecs := recs.filter fun r => r.kind == .access
  accRecs.map fun r =>
    { kernel := r.kernel
      line := r.line
      space := r.space
      access := r.access
      simdAccesses := r.simdAccesses
      segments64B := r.segments64B
      minSegments64B := r.minSegments64B
      unsharedSegments64B := r.unsharedSegments64B
      sameWordMod32 := r.sameWordMod32
      mostWordsSameMod32 := r.mostWordsSameMod32
      segmentsPerAccessMilli := segmentsPerAccessMilli r.segments64B r.simdAccesses }

/-- Aggregate per-kernel GPU time stats, dead/no-op write ratios, and SIMD coalescing summaries. -/
def perfSummary (records : List PerfRecord) : PerfSummary :=
  let timeRecs := records.filter fun r => r.kind == .time
  let timeKernels := sortUniqueStr (timeRecs.map (·.kernel))
  let kernels := timeKernels.map fun k =>
    computeKernelTimeStats k (timeRecs.filter fun r => r.kernel == k)
  let writeRecs := records.filter fun r => r.kind == .deadWrite || r.kind == .noopWrite
  let writeKernels := sortUniqueStr (writeRecs.map (·.kernel))
  let writeWaste := writeKernels.map fun k =>
    computeWriteWaste k (writeRecs.filter fun r => r.kernel == k)
  let simdAccess := computeSimdAccess records
  let totalLaunches := kernels.foldl (fun acc k => acc + k.launches) 0
  let totalTimeNs := kernels.foldl (fun acc k => acc + k.totalNs) 0
  let totalDeadBytes := writeWaste.foldl (fun acc w => acc + w.deadBytes) 0
  let totalNoopBytes := writeWaste.foldl (fun acc w => acc + w.noopBytes) 0
  let totalWrittenBytes := writeWaste.foldl (fun acc w => acc + w.writtenBytes) 0
  { kernelCount := kernels.length
    totalLaunches
    totalTimeNs
    totalDeadBytes
    totalNoopBytes
    totalWrittenBytes
    deadRatioBps := ratioBps totalDeadBytes totalWrittenBytes
    noopRatioBps := ratioBps totalNoopBytes totalWrittenBytes
    kernels
    writeWaste
    simdAccess }

/-! ## Regression Classifier & `perf diff OLD NEW` -/

/-- Exact regression classifier for a kernel present in both old and new runs. -/
def classifyTimingDelta (oldNs newNs : Nat) : DiffClass :=
  if newNs > oldNs then .regression
  else if newNs < oldNs then .speedup
  else .unchanged

/-- Thresholded regression classifier with tolerance `tolNs`. -/
def classifyTimingDeltaTol (oldNs newNs tolNs : Nat) : DiffClass :=
  if newNs > oldNs + tolNs then .regression
  else if oldNs > newNs + tolNs then .speedup
  else .unchanged

def findKernelStats (ks : List KernelTimeStats) (name : String) : Option KernelTimeStats :=
  ks.find? (fun k => k.kernel == name)

def bytesByKernel (records : List PerfRecord) (kind : PerfKind) (kernel : String) : Nat :=
  records.foldl (fun acc r => if r.kind == kind && r.kernel == kernel then acc + r.bytes else acc) 0

def diffBytes (oldRecs newRecs : List PerfRecord) (kind : PerfKind) : List BytesDiffRow :=
  let oK := (oldRecs.filter fun r => r.kind == kind).map (·.kernel)
  let nK := (newRecs.filter fun r => r.kind == kind).map (·.kernel)
  let keys := sortUniqueStr (oK ++ nK)
  keys.filterMap fun k =>
    let o := bytesByKernel oldRecs kind k
    let n := bytesByKernel newRecs kind k
    if o == n then none
    else some { kernel := k, oldBytes := o, newBytes := n, deltaBytes := (n : Int) - (o : Int) }

abbrev AccessSiteKey := String × Nat × String × String

def accessKey (r : SimdAccessSummary) : AccessSiteKey :=
  (r.kernel, r.line, r.space, r.access)

def accessMetricVal (r : SimdAccessSummary) : String × Nat :=
  if r.space == "device" then ("segments_64B_per_simd_access_milli", r.segmentsPerAccessMilli)
  else ("same_word_mod_32", r.sameWordMod32)

def uniqueAccessKeys (xs : List AccessSiteKey) : List AccessSiteKey :=
  xs.foldl (fun acc k => if acc.contains k then acc else acc ++ [k]) []

def diffAccess (oldAcc newAcc : List SimdAccessSummary) : List AccessDiffRow :=
  let keys := uniqueAccessKeys (oldAcc.map accessKey ++ newAcc.map accessKey)
  keys.filterMap fun key =>
    let (k, line, space, acc) := key
    let oa := oldAcc.find? (fun r => accessKey r == key)
    let na := newAcc.find? (fun r => accessKey r == key)
    let metric := if space == "device" then "segments_64B_per_simd_access_milli" else "same_word_mod_32"
    let ov := oa.map (fun r => (accessMetricVal r).2)
    let nv := na.map (fun r => (accessMetricVal r).2)
    if ov == nv then none
    else
      let delta := match ov, nv with
        | some o, some n => some ((n : Int) - (o : Int))
        | _, _ => none
      some { kernel := k, line, space, access := acc, metric, oldVal := ov, newVal := nv, delta }

/-- Compare two performance record sets (`perf diff OLD NEW`). -/
def perfDiff (oldRecords newRecords : List PerfRecord) : PerfDiffResult :=
  let oldSum := perfSummary oldRecords
  let newSum := perfSummary newRecords
  let allKernels := sortUniqueStr (oldSum.kernels.map (·.kernel) ++ newSum.kernels.map (·.kernel))
  let timing := allKernels.map fun k =>
    match findKernelStats oldSum.kernels k, findKernelStats newSum.kernels k with
    | some a, some b =>
      { kernel := k
        status := "both"
        classification := classifyTimingDelta a.totalNs b.totalNs
        oldLaunches := a.launches
        newLaunches := b.launches
        oldTotalNs := a.totalNs
        newTotalNs := b.totalNs
        deltaTotalNs := (b.totalNs : Int) - (a.totalNs : Int)
        oldP50Ns := a.p50Ns
        newP50Ns := b.p50Ns
        deltaP50Ns := (b.p50Ns : Int) - (a.p50Ns : Int) }
    | none, some b =>
      { kernel := k
        status := "added"
        classification := .added
        oldLaunches := 0
        newLaunches := b.launches
        oldTotalNs := 0
        newTotalNs := b.totalNs
        deltaTotalNs := (b.totalNs : Int)
        oldP50Ns := 0
        newP50Ns := b.p50Ns
        deltaP50Ns := (b.p50Ns : Int) }
    | some a, none =>
      { kernel := k
        status := "removed"
        classification := .removed
        oldLaunches := a.launches
        newLaunches := 0
        oldTotalNs := a.totalNs
        newTotalNs := 0
        deltaTotalNs := -(a.totalNs : Int)
        oldP50Ns := a.p50Ns
        newP50Ns := 0
        deltaP50Ns := -(a.p50Ns : Int) }
    | none, none =>
      { kernel := k
        status := "both"
        classification := .unchanged
        oldLaunches := 0
        newLaunches := 0
        oldTotalNs := 0
        newTotalNs := 0
        deltaTotalNs := 0
        oldP50Ns := 0
        newP50Ns := 0
        deltaP50Ns := 0 }
  let deadWrites := diffBytes oldRecords newRecords .deadWrite
  let noopWrites := diffBytes oldRecords newRecords .noopWrite
  let access := diffAccess oldSum.simdAccess newSum.simdAccess
  { oldTotalNs := oldSum.totalTimeNs
    newTotalNs := newSum.totalTimeNs
    deltaTotalNs := (newSum.totalTimeNs : Int) - (oldSum.totalTimeNs : Int)
    timing
    deadWrites
    noopWrites
    access
    regressions := (timing.filter fun r => r.classification == .regression).length
    speedups := (timing.filter fun r => r.classification == .speedup).length
    added := (timing.filter fun r => r.classification == .added).length
    removed := (timing.filter fun r => r.classification == .removed).length }

/-! ## Headline Theorems -/

/-- Headline theorem 1: summarizing an empty list yields all-zero metrics. -/
theorem perfSummary_empty_zero :
    let s := perfSummary []
    s.kernelCount = 0 ∧ s.totalLaunches = 0 ∧ s.totalTimeNs = 0 ∧
    s.totalDeadBytes = 0 ∧ s.totalNoopBytes = 0 ∧ s.totalWrittenBytes = 0 ∧
    s.deadRatioBps = 0 ∧ s.noopRatioBps = 0 ∧ s.kernels = [] := by
  decide

/-- Headline theorem 2: `classifyTimingDelta` classifies a kernel as `.regression`
if and only if `newNs > oldNs`. -/
theorem perfDiff_regression_iff_slower (oldNs newNs : Nat) :
    classifyTimingDelta oldNs newNs = .regression ↔ newNs > oldNs := by
  unfold classifyTimingDelta
  by_cases h1 : newNs > oldNs
  · simp [h1]
  · by_cases h2 : newNs < oldNs
    · simp [h1, h2]
    · simp [h1, h2]

/-- Companion theorem: `classifyTimingDelta` classifies `.speedup` iff `newNs < oldNs`. -/
theorem perfDiff_speedup_iff_faster (oldNs newNs : Nat) :
    classifyTimingDelta oldNs newNs = .speedup ↔ newNs < oldNs := by
  unfold classifyTimingDelta
  by_cases h1 : newNs > oldNs
  · have h2 : ¬ (newNs < oldNs) := by omega
    simp [h1, h2]
  · by_cases h2 : newNs < oldNs
    · simp [h1, h2]
    · simp [h1, h2]

theorem classifyTimingDelta_refl (x : Nat) :
    classifyTimingDelta x x = .unchanged := by
  unfold classifyTimingDelta
  simp

private theorem filterMap_const_none {α β : Type} (xs : List α) :
    xs.filterMap (fun _ => (none : Option β)) = [] := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem diffBytes_refl (records : List PerfRecord) (kind : PerfKind) :
    diffBytes records records kind = [] := by
  unfold diffBytes
  have h : (fun k =>
      let o := bytesByKernel records kind k
      let n := bytesByKernel records kind k
      if o == n then (none : Option BytesDiffRow)
      else some { kernel := k, oldBytes := o, newBytes := n, deltaBytes := (n : Int) - (o : Int) }) =
      (fun _ => none) := by
    funext k; simp
  rw [h, filterMap_const_none]

theorem diffAccess_refl (acc : List SimdAccessSummary) :
    diffAccess acc acc = [] := by
  unfold diffAccess
  have h : (fun key : AccessSiteKey =>
      let (k, line, space, a) := key
      let oa := acc.find? (fun r => accessKey r == key)
      let na := acc.find? (fun r => accessKey r == key)
      let metric := if space == "device" then "segments_64B_per_simd_access_milli" else "same_word_mod_32"
      let ov := oa.map (fun r => (accessMetricVal r).2)
      let nv := na.map (fun r => (accessMetricVal r).2)
      if ov == nv then (none : Option AccessDiffRow)
      else
        let delta := match ov, nv with
          | some o, some n => some ((n : Int) - (o : Int))
          | _, _ => none
        some { kernel := k, line, space, access := a, metric, oldVal := ov, newVal := nv, delta }) =
      (fun _ => none) := by
    funext ⟨k, line, space, a⟩; simp
  rw [h, filterMap_const_none]

/-- Headline theorem 3: diffing any perf trace against itself produces zero total delta,
zero per-kernel timing/p50 deltas, `.unchanged` classification, and empty byte/access diffs. -/
theorem perfDiff_refl_zero_delta (records : List PerfRecord) :
    let d := perfDiff records records
    d.deltaTotalNs = 0 ∧
    (∀ r ∈ d.timing, r.deltaTotalNs = 0 ∧ r.deltaP50Ns = 0 ∧ r.classification = .unchanged) ∧
    d.deadWrites = [] ∧ d.noopWrites = [] ∧ d.access = [] := by
  dsimp only [perfDiff]
  refine ⟨by omega, ?_, diffBytes_refl records .deadWrite, diffBytes_refl records .noopWrite,
    diffAccess_refl (perfSummary records).simdAccess⟩
  intro r hr
  simp only [List.mem_map] at hr
  rcases hr with ⟨k, _, rfl⟩
  cases hf : findKernelStats (perfSummary records).kernels k with
  | none =>
    simp
  | some a =>
    simp [classifyTimingDelta_refl]

/-! ## JSON Serialization, Parsing & Plain-Text Formatting -/

/-- Exact seconds JSON number from nanoseconds (`ns * 10^-9`). -/
def nsToSecJson (ns : Int) : Json :=
  .num ⟨ns, 9⟩

def KernelTimeStats.toJson (k : KernelTimeStats) : Json :=
  Json.mkObj [
    ("kernel", .str k.kernel),
    ("count", .num k.count),
    ("launches", .num k.launches),
    ("total_ns", .num k.totalNs),
    ("mean_ns", .num k.meanNs),
    ("min_ns", .num k.minNs),
    ("p50_ns", .num k.p50Ns),
    ("p95_ns", .num k.p95Ns),
    ("max_ns", .num k.maxNs),
    ("total_s", nsToSecJson k.totalNs),
    ("median_s", nsToSecJson k.p50Ns)
  ]

def WriteWasteStats.toJson (w : WriteWasteStats) : Json :=
  Json.mkObj [
    ("kernel", .str w.kernel),
    ("dead_bytes", .num w.deadBytes),
    ("noop_bytes", .num w.noopBytes),
    ("written_bytes", .num w.writtenBytes),
    ("dead_ratio_bps", .num w.deadRatioBps),
    ("noop_ratio_bps", .num w.noopRatioBps)
  ]

def SimdAccessSummary.toJson (a : SimdAccessSummary) : Json :=
  Json.mkObj [
    ("kernel", .str a.kernel),
    ("line", .num a.line),
    ("space", .str a.space),
    ("access", .str a.access),
    ("simd_accesses", .num a.simdAccesses),
    ("segments_64B", .num a.segments64B),
    ("minimum_segments_64B", .num a.minSegments64B),
    ("unshared_segments_64B", .num a.unsharedSegments64B),
    ("same_word_mod_32", .num a.sameWordMod32),
    ("most_words_same_mod_32", .num a.mostWordsSameMod32),
    ("segments_per_access", .num ⟨a.segmentsPerAccessMilli, 3⟩)
  ]

def PerfSummary.toJson (s : PerfSummary) : Json :=
  Json.mkObj [
    ("schema", .str "airlean-perf-summary"),
    ("schema_version", .num 1),
    ("tiered", .bool false),
    ("kernel_count", .num s.kernelCount),
    ("total_launches", .num s.totalLaunches),
    ("total_time_ns", .num s.totalTimeNs),
    ("total_time_s", nsToSecJson s.totalTimeNs),
    ("total_dead_bytes", .num s.totalDeadBytes),
    ("total_noop_bytes", .num s.totalNoopBytes),
    ("total_written_bytes", .num s.totalWrittenBytes),
    ("dead_ratio_bps", .num s.deadRatioBps),
    ("noop_ratio_bps", .num s.noopRatioBps),
    ("kernels", .arr (s.kernels.map KernelTimeStats.toJson).toArray),
    ("write_waste", .arr (s.writeWaste.map WriteWasteStats.toJson).toArray),
    ("simd_access", .arr (s.simdAccess.map SimdAccessSummary.toJson).toArray)
  ]

def TimingDiffRow.toJson (r : TimingDiffRow) : Json :=
  Json.mkObj [
    ("kernel", .str r.kernel),
    ("status", .str r.status),
    ("classification", .str r.classification.toString),
    ("old_launches", .num r.oldLaunches),
    ("new_launches", .num r.newLaunches),
    ("old_total_ns", .num r.oldTotalNs),
    ("new_total_ns", .num r.newTotalNs),
    ("delta_total_ns", .num r.deltaTotalNs),
    ("old_total_s", nsToSecJson r.oldTotalNs),
    ("new_total_s", nsToSecJson r.newTotalNs),
    ("delta_total_s", nsToSecJson r.deltaTotalNs),
    ("old_p50_ns", .num r.oldP50Ns),
    ("new_p50_ns", .num r.newP50Ns),
    ("delta_p50_ns", .num r.deltaP50Ns),
    ("old_median_s", nsToSecJson r.oldP50Ns),
    ("new_median_s", nsToSecJson r.newP50Ns),
    ("delta_median_s", nsToSecJson r.deltaP50Ns)
  ]

def BytesDiffRow.toJson (r : BytesDiffRow) : Json :=
  Json.mkObj [
    ("kernel", .str r.kernel),
    ("old_bytes", .num r.oldBytes),
    ("new_bytes", .num r.newBytes),
    ("delta_bytes", .num r.deltaBytes)
  ]

def AccessDiffRow.toJson (r : AccessDiffRow) : Json :=
  Json.mkObj [
    ("kernel", .str r.kernel),
    ("line", .num r.line),
    ("space", .str r.space),
    ("access", .str r.access),
    ("metric", .str r.metric),
    ("old", match r.oldVal with | some v => .num v | none => .null),
    ("new", match r.newVal with | some v => .num v | none => .null),
    ("delta", match r.delta with | some d => .num d | none => .null)
  ]

def PerfDiffResult.toJson (d : PerfDiffResult) : Json :=
  Json.mkObj [
    ("schema", .str "airlean-perf-diff"),
    ("schema_version", .num 1),
    ("tiered", .bool false),
    ("old_total_ns", .num d.oldTotalNs),
    ("new_total_ns", .num d.newTotalNs),
    ("delta_total_ns", .num d.deltaTotalNs),
    ("old_total_s", nsToSecJson d.oldTotalNs),
    ("new_total_s", nsToSecJson d.newTotalNs),
    ("delta_total_s", nsToSecJson d.deltaTotalNs),
    ("regressions", .num d.regressions),
    ("speedups", .num d.speedups),
    ("added", .num d.added),
    ("removed", .num d.removed),
    ("timing", .arr (d.timing.map TimingDiffRow.toJson).toArray),
    ("dead_writes", .arr (d.deadWrites.map BytesDiffRow.toJson).toArray),
    ("noop_writes", .arr (d.noopWrites.map BytesDiffRow.toJson).toArray),
    ("access", .arr (d.access.map AccessDiffRow.toJson).toArray)
  ]

/-- Convert a JSON number representing seconds (`mantissa * 10^(-exponent)`) into exact
non-negative integer nanoseconds. -/
def jsonSecToNs (jn : JsonNumber) : Nat :=
  if jn.mantissa ≤ 0 then 0
  else
    let m := jn.mantissa.toNat
    if jn.exponent ≤ 9 then m * (10 ^ (9 - jn.exponent))
    else m / (10 ^ (jn.exponent - 9))

private def jGet (j : Json) (k : String) : Json :=
  (j.getObjVal? k).toOption.getD .null

private def jStr (j : Json) (k : String) (d : String := "") : String :=
  match jGet j k with | .str s => s | _ => d

private def jNat (j : Json) (k : String) (d : Nat := 0) : Nat :=
  match jGet j k with
  | .num ⟨m, 0⟩ => if m ≥ 0 then m.toNat else d
  | _ => d

/-- Parse either a flat `PerfRecord` or an `airlean-perf` JSONL row (`{kind, kernel, quantity, extra}`). -/
def PerfRecord.fromJson (j : Json) : PerfRecord :=
  let kind := PerfKind.ofString (jStr j "kind" "perf-time")
  let kernel := jStr j "kernel" ""
  let q := match jGet j "quantity" with | .obj _ => jGet j "quantity" | _ => j
  let x := match jGet j "extra" with | .obj _ => jGet j "extra" | _ => j
  let durationNs :=
    match jGet q "duration_ns" with
    | .num ⟨m, 0⟩ => if m ≥ 0 then m.toNat else 0
    | _ =>
      match jGet q "median_ns" with
      | .num ⟨m, 0⟩ => if m ≥ 0 then m.toNat else 0
      | _ =>
        match jGet q "median_s" with
        | .num jn => jsonSecToNs jn
        | _ =>
          match jGet q "total_s" with
          | .num jn => jsonSecToNs jn
          | _ => 0
  let launches :=
    let l := jNat q "launches" 0
    if l == 0 then 1 else l
  { kind
    kernel
    durationNs
    launches
    bytes := jNat q "bytes" 0
    writtenBytes := jNat q "written_bytes" 0
    line := jNat x "line" (jNat j "line" 0)
    space := jStr x "space" (jStr j "space" "device")
    access := jStr x "access" (jStr j "access" "load")
    simdAccesses := jNat q "simd_accesses" 0
    segments64B := jNat q "segments_64B" 0
    minSegments64B := jNat q "minimum_segments_64B" 0
    unsharedSegments64B := jNat q "unshared_segments_64B" 0
    sameWordMod32 := jNat q "same_word_mod_32" 0
    mostWordsSameMod32 := jNat q "most_words_same_mod_32" 0 }

def formatPerfDiffText (d : PerfDiffResult) : String :=
  let hdr := [
    "performance diff (facts, not findings: no tier, no effect on the exit status)",
    s!"  total GPU time: {d.oldTotalNs} ns -> {d.newTotalNs} ns (delta {d.deltaTotalNs} ns)",
    s!"  summary: {d.regressions} regression(s), {d.speedups} speedup(s), {d.added} added, {d.removed} removed"
  ]
  let tLines := d.timing.map fun r =>
    s!"  {r.kernel} [{r.classification.toString}/{r.status}]: {r.oldTotalNs} ns -> {r.newTotalNs} ns (delta {r.deltaTotalNs} ns)"
  let dwLines := d.deadWrites.map fun r =>
    s!"  dead write {r.kernel}: {r.oldBytes} B -> {r.newBytes} B (delta {r.deltaBytes} B)"
  let nwLines := d.noopWrites.map fun r =>
    s!"  no-op write {r.kernel}: {r.oldBytes} B -> {r.newBytes} B (delta {r.deltaBytes} B)"
  "\n".intercalate (hdr ++ tLines ++ dwLines ++ nwLines)

end AIRLean.Report.PerfDiff
