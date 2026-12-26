import AIRLean.JsonUtil

/-!
# Pure Lean 4 Performance Rollup & `perf diff OLD NEW` Regression Classifier

Pure-Lean performance summary rollup and `perf diff` logic (`Cmd.ExplainPerfCmd` / `Cmd.ReportCmd`),
using exact integer arithmetic (`Nat`/`Int` nanoseconds and basis points, serialized to exact
decimal seconds via `Lean.JsonNumber`). All definitions are total (zero `sorry`, zero `partial def`).
-/

namespace AIRLean.Report.PerfDiff

open Lean AIRLean.JsonUtil

/-! ## Core Performance Record & Summary Types -/

inductive PerfKind where
  | time | deadWrite | noopWrite | access
  deriving Repr, BEq, DecidableEq

def PerfKind.toString : PerfKind → String
  | .time => "perf-time" | .deadWrite => "perf-dead-write"
  | .noopWrite => "perf-noop-write" | .access => "perf-access"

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
  durationNs : Nat := 0
  launches : Nat := 1
  bytes : Nat := 0
  writtenBytes : Nat := 0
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
  | unchanged | speedup | regression | added | removed
  deriving Repr, BEq, DecidableEq

def DiffClass.toString : DiffClass → String
  | .unchanged => "unchanged" | .speedup => "speedup" | .regression => "regression"
  | .added => "added" | .removed => "removed"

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

private def insertOrd {α : Type} (lt : α → α → Bool) (dedupEq : Option (α → α → Bool)) (x : α) :
    List α → List α
  | [] => [x]
  | y :: ys =>
    if (dedupEq.map (· x y)).getD false then y :: ys
    else if lt x y then x :: y :: ys
    else y :: insertOrd lt dedupEq x ys

def insertNat (x : Nat) : List Nat → List Nat := insertOrd (· ≤ ·) none x
def sortNat (xs : List Nat) : List Nat := xs.foldr insertNat []
def insertStr (x : String) : List String → List String := insertOrd (· < ·) (some (· == ·)) x
def sortUniqueStr (xs : List String) : List String := xs.foldr insertStr []

def computeP50 (sorted : List Nat) : Nat :=
  let n := sorted.length
  if n == 0 then 0
  else if n % 2 == 1 then sorted.getD (n / 2) 0
  else (sorted.getD (n / 2 - 1) 0 + sorted.getD (n / 2) 0) / 2

def computeP95 (sorted : List Nat) : Nat :=
  let n := sorted.length
  if n == 0 then 0 else sorted.getD (min (n - 1) ((95 * (n - 1) + 99) / 100)) 0

private def scaledDiv (scale num denom : Nat) : Nat :=
  if denom == 0 then 0 else (num * scale) / denom

def ratioBps (num denom : Nat) : Nat := scaledDiv 10000 num denom
def segmentsPerAccessMilli (segs accesses : Nat) : Nat := scaledDiv 1000 segs accesses

private def sumBy {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  xs.foldl (fun acc r => acc + f r) 0

/-! ## Performance Rollup (`perfSummary`) -/

def computeKernelTimeStats (kernel : String) (recs : List PerfRecord) : KernelTimeStats :=
  let sorted := sortNat (recs.map (·.durationNs))
  let count := sorted.length
  { kernel, count,
    launches := sumBy recs (·.launches),
    totalNs := sumBy recs fun r => r.durationNs * r.launches,
    meanNs := if count == 0 then 0 else sorted.sum / count,
    minNs := sorted.headD 0, p50Ns := computeP50 sorted,
    p95Ns := computeP95 sorted, maxNs := sorted.getLastD 0 }

def computeWriteWaste (kernel : String) (recs : List PerfRecord) : WriteWasteStats :=
  let deadBytes := sumBy recs fun r => if r.kind == .deadWrite then r.bytes else 0
  let noopBytes := sumBy recs fun r => if r.kind == .noopWrite then r.bytes else 0
  let writtenExplicit := sumBy recs fun r =>
    if r.kind == .deadWrite || r.kind == .noopWrite then r.writtenBytes else 0
  let writtenBytes := max writtenExplicit (max deadBytes noopBytes)
  { kernel, deadBytes, noopBytes, writtenBytes,
    deadRatioBps := ratioBps deadBytes writtenBytes,
    noopRatioBps := ratioBps noopBytes writtenBytes }

def computeSimdAccess (recs : List PerfRecord) : List SimdAccessSummary :=
  (recs.filter (·.kind == .access)).map fun r =>
    { kernel := r.kernel, line := r.line, space := r.space, access := r.access,
      simdAccesses := r.simdAccesses, segments64B := r.segments64B,
      minSegments64B := r.minSegments64B, unsharedSegments64B := r.unsharedSegments64B,
      sameWordMod32 := r.sameWordMod32, mostWordsSameMod32 := r.mostWordsSameMod32,
      segmentsPerAccessMilli := segmentsPerAccessMilli r.segments64B r.simdAccesses }

/-- Aggregate per-kernel GPU time stats, dead/no-op write ratios, and SIMD coalescing summaries. -/
def perfSummary (records : List PerfRecord) : PerfSummary :=
  let timeRecs := records.filter (·.kind == .time)
  let kernels := (sortUniqueStr (timeRecs.map (·.kernel))).map fun k =>
    computeKernelTimeStats k (timeRecs.filter (·.kernel == k))
  let writeRecs := records.filter fun r => r.kind == .deadWrite || r.kind == .noopWrite
  let writeWaste := (sortUniqueStr (writeRecs.map (·.kernel))).map fun k =>
    computeWriteWaste k (writeRecs.filter (·.kernel == k))
  let totalDeadBytes := sumBy writeWaste (·.deadBytes)
  let totalNoopBytes := sumBy writeWaste (·.noopBytes)
  let totalWrittenBytes := sumBy writeWaste (·.writtenBytes)
  { kernelCount := kernels.length,
    totalLaunches := sumBy kernels (·.launches),
    totalTimeNs := sumBy kernels (·.totalNs),
    totalDeadBytes, totalNoopBytes, totalWrittenBytes,
    deadRatioBps := ratioBps totalDeadBytes totalWrittenBytes,
    noopRatioBps := ratioBps totalNoopBytes totalWrittenBytes,
    kernels, writeWaste, simdAccess := computeSimdAccess records }

/-! ## Regression Classifier & `perf diff OLD NEW` -/

/-- Exact regression classifier for a kernel present in both old and new runs. -/
def classifyTimingDelta (oldNs newNs : Nat) : DiffClass :=
  if newNs > oldNs then .regression
  else if newNs < oldNs then .speedup
  else .unchanged

def findKernelStats (ks : List KernelTimeStats) (name : String) : Option KernelTimeStats :=
  ks.find? (·.kernel == name)

def bytesByKernel (records : List PerfRecord) (kind : PerfKind) (kernel : String) : Nat :=
  sumBy records fun r => if r.kind == kind && r.kernel == kernel then r.bytes else 0

def diffBytes (oldRecs newRecs : List PerfRecord) (kind : PerfKind) : List BytesDiffRow :=
  let ks (rs : List PerfRecord) := (rs.filter (·.kind == kind)).map (·.kernel)
  (sortUniqueStr (ks oldRecs ++ ks newRecs)).filterMap fun k =>
    let o := bytesByKernel oldRecs kind k
    let n := bytesByKernel newRecs kind k
    if o == n then none
    else some { kernel := k, oldBytes := o, newBytes := n, deltaBytes := (n : Int) - (o : Int) }

abbrev AccessSiteKey := String × Nat × String × String

def accessKey (r : SimdAccessSummary) : AccessSiteKey := (r.kernel, r.line, r.space, r.access)

private def accessMetricName (space : String) : String :=
  if space == "device" then "segments_64B_per_simd_access_milli" else "same_word_mod_32"

def accessMetricVal (r : SimdAccessSummary) : String × Nat :=
  (accessMetricName r.space, if r.space == "device" then r.segmentsPerAccessMilli else r.sameWordMod32)

def uniqueAccessKeys (xs : List AccessSiteKey) : List AccessSiteKey :=
  xs.foldl (fun acc k => if acc.contains k then acc else acc ++ [k]) []

def diffAccess (oldAcc newAcc : List SimdAccessSummary) : List AccessDiffRow :=
  (uniqueAccessKeys (oldAcc.map accessKey ++ newAcc.map accessKey)).filterMap fun key =>
    let (k, line, space, acc) := key
    let ov := (oldAcc.find? (accessKey · == key)).map (fun r => (accessMetricVal r).2)
    let nv := (newAcc.find? (accessKey · == key)).map (fun r => (accessMetricVal r).2)
    if ov == nv then none
    else
      let delta := match ov, nv with | some o, some n => some ((n : Int) - (o : Int)) | _, _ => none
      some { kernel := k, line, space, access := acc, metric := accessMetricName space,
             oldVal := ov, newVal := nv, delta }

/-- Compare two performance record sets (`perf diff OLD NEW`). -/
def perfDiff (oldRecords newRecords : List PerfRecord) : PerfDiffResult :=
  let oldSum := perfSummary oldRecords
  let newSum := perfSummary newRecords
  let allKernels := sortUniqueStr (oldSum.kernels.map (·.kernel) ++ newSum.kernels.map (·.kernel))
  let mkRow (k status : String) (cls : DiffClass) (ol nl ot nt op np : Nat) : TimingDiffRow :=
    { kernel := k, status, classification := cls,
      oldLaunches := ol, newLaunches := nl,
      oldTotalNs := ot, newTotalNs := nt, deltaTotalNs := (nt : Int) - (ot : Int),
      oldP50Ns := op, newP50Ns := np, deltaP50Ns := (np : Int) - (op : Int) }
  let timing := allKernels.map fun k =>
    match findKernelStats oldSum.kernels k, findKernelStats newSum.kernels k with
    | some a, some b => mkRow k "both" (classifyTimingDelta a.totalNs b.totalNs) a.launches b.launches a.totalNs b.totalNs a.p50Ns b.p50Ns
    | none, some b => mkRow k "added" .added 0 b.launches 0 b.totalNs 0 b.p50Ns
    | some a, none => mkRow k "removed" .removed a.launches 0 a.totalNs 0 a.p50Ns 0
    | none, none => mkRow k "both" .unchanged 0 0 0 0 0 0
  let countCls (c : DiffClass) := (timing.filter (·.classification == c)).length
  { oldTotalNs := oldSum.totalTimeNs, newTotalNs := newSum.totalTimeNs,
    deltaTotalNs := (newSum.totalTimeNs : Int) - (oldSum.totalTimeNs : Int),
    timing,
    deadWrites := diffBytes oldRecords newRecords .deadWrite,
    noopWrites := diffBytes oldRecords newRecords .noopWrite,
    access := diffAccess oldSum.simdAccess newSum.simdAccess,
    regressions := countCls .regression, speedups := countCls .speedup,
    added := countCls .added, removed := countCls .removed }

/-! ## Headline Theorems -/

/-- Headline theorem 1: summarizing an empty list yields all-zero metrics. -/
theorem perfSummary_empty_zero :
    let s := perfSummary []
    s.kernelCount = 0 ∧ s.totalLaunches = 0 ∧ s.totalTimeNs = 0 ∧
    s.totalDeadBytes = 0 ∧ s.totalNoopBytes = 0 ∧ s.totalWrittenBytes = 0 ∧
    s.deadRatioBps = 0 ∧ s.noopRatioBps = 0 ∧ s.kernels = [] := by decide

/-- Headline theorem 2: `classifyTimingDelta` classifies a kernel as `.regression`
if and only if `newNs > oldNs`. -/
theorem perfDiff_regression_iff_slower (oldNs newNs : Nat) :
    classifyTimingDelta oldNs newNs = .regression ↔ newNs > oldNs := by
  unfold classifyTimingDelta; split <;> (try split) <;> simp_all

/-- Companion theorem: `classifyTimingDelta` classifies `.speedup` iff `newNs < oldNs`. -/
theorem perfDiff_speedup_iff_faster (oldNs newNs : Nat) :
    classifyTimingDelta oldNs newNs = .speedup ↔ newNs < oldNs := by
  unfold classifyTimingDelta; split <;> (try split) <;> simp_all <;> omega

theorem classifyTimingDelta_refl (x : Nat) : classifyTimingDelta x x = .unchanged := by
  simp [classifyTimingDelta]

theorem diffBytes_refl (records : List PerfRecord) (kind : PerfKind) :
    diffBytes records records kind = [] := by
  simp [diffBytes, List.filterMap_eq_nil_iff]

theorem diffAccess_refl (acc : List SimdAccessSummary) : diffAccess acc acc = [] := by
  simp [diffAccess, List.filterMap_eq_nil_iff]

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
  rcases List.mem_map.mp hr with ⟨k, _, rfl⟩
  cases findKernelStats (perfSummary records).kernels k <;> simp [classifyTimingDelta_refl]

/-! ## JSON Serialization, Parsing & Plain-Text Formatting -/

/-- Exact seconds JSON number from nanoseconds (`ns * 10^-9`). -/
def nsToSecJson (ns : Int) : Json := .num ⟨ns, 9⟩

private def jArrOf {α : Type} (f : α → Json) (xs : List α) : Json := .arr (xs.map f).toArray

private def perfDocHeader (schema : String) : List (String × Json) :=
  [("schema", .str schema), ("schema_version", .num 1), ("tiered", .bool false)]

private def timingDeltaFields (nsBase secBase : String) (o n : Nat) (delta : Int) : List (String × Json) := [
  (s!"old_{nsBase}_ns", .num o), (s!"new_{nsBase}_ns", .num n), (s!"delta_{nsBase}_ns", .num delta),
  (s!"old_{secBase}_s", nsToSecJson o), (s!"new_{secBase}_s", nsToSecJson n),
  (s!"delta_{secBase}_s", nsToSecJson delta)
]

def KernelTimeStats.toJson (k : KernelTimeStats) : Json :=
  Json.mkObj [
    ("kernel", .str k.kernel), ("count", .num k.count), ("launches", .num k.launches),
    ("total_ns", .num k.totalNs), ("mean_ns", .num k.meanNs), ("min_ns", .num k.minNs),
    ("p50_ns", .num k.p50Ns), ("p95_ns", .num k.p95Ns), ("max_ns", .num k.maxNs),
    ("total_s", nsToSecJson k.totalNs), ("median_s", nsToSecJson k.p50Ns)
  ]

def WriteWasteStats.toJson (w : WriteWasteStats) : Json :=
  Json.mkObj [
    ("kernel", .str w.kernel), ("dead_bytes", .num w.deadBytes), ("noop_bytes", .num w.noopBytes),
    ("written_bytes", .num w.writtenBytes), ("dead_ratio_bps", .num w.deadRatioBps),
    ("noop_ratio_bps", .num w.noopRatioBps)
  ]

def SimdAccessSummary.toJson (a : SimdAccessSummary) : Json :=
  Json.mkObj [
    ("kernel", .str a.kernel), ("line", .num a.line), ("space", .str a.space),
    ("access", .str a.access), ("simd_accesses", .num a.simdAccesses),
    ("segments_64B", .num a.segments64B), ("minimum_segments_64B", .num a.minSegments64B),
    ("unshared_segments_64B", .num a.unsharedSegments64B),
    ("same_word_mod_32", .num a.sameWordMod32), ("most_words_same_mod_32", .num a.mostWordsSameMod32),
    ("segments_per_access", .num ⟨a.segmentsPerAccessMilli, 3⟩)
  ]

def PerfSummary.toJson (s : PerfSummary) : Json :=
  Json.mkObj (perfDocHeader "airlean-perf-summary" ++ [
    ("kernel_count", .num s.kernelCount), ("total_launches", .num s.totalLaunches),
    ("total_time_ns", .num s.totalTimeNs), ("total_time_s", nsToSecJson s.totalTimeNs),
    ("total_dead_bytes", .num s.totalDeadBytes), ("total_noop_bytes", .num s.totalNoopBytes),
    ("total_written_bytes", .num s.totalWrittenBytes),
    ("dead_ratio_bps", .num s.deadRatioBps), ("noop_ratio_bps", .num s.noopRatioBps),
    ("kernels", jArrOf KernelTimeStats.toJson s.kernels),
    ("write_waste", jArrOf WriteWasteStats.toJson s.writeWaste),
    ("simd_access", jArrOf SimdAccessSummary.toJson s.simdAccess)
  ])

def TimingDiffRow.toJson (r : TimingDiffRow) : Json :=
  Json.mkObj ([
    ("kernel", .str r.kernel), ("status", .str r.status),
    ("classification", .str r.classification.toString),
    ("old_launches", .num r.oldLaunches), ("new_launches", .num r.newLaunches)
  ] ++ timingDeltaFields "total" "total" r.oldTotalNs r.newTotalNs r.deltaTotalNs
    ++ timingDeltaFields "p50" "median" r.oldP50Ns r.newP50Ns r.deltaP50Ns)

def BytesDiffRow.toJson (r : BytesDiffRow) : Json :=
  Json.mkObj [("kernel", .str r.kernel), ("old_bytes", .num r.oldBytes),
              ("new_bytes", .num r.newBytes), ("delta_bytes", .num r.deltaBytes)]

def AccessDiffRow.toJson (r : AccessDiffRow) : Json :=
  Json.mkObj [
    ("kernel", .str r.kernel), ("line", .num r.line), ("space", .str r.space),
    ("access", .str r.access), ("metric", .str r.metric),
    ("old", jOptNat r.oldVal), ("new", jOptNat r.newVal), ("delta", jOptInt r.delta)
  ]

def PerfDiffResult.toJson (d : PerfDiffResult) : Json :=
  Json.mkObj (perfDocHeader "airlean-perf-diff" ++
    timingDeltaFields "total" "total" d.oldTotalNs d.newTotalNs d.deltaTotalNs ++ [
    ("regressions", .num d.regressions), ("speedups", .num d.speedups),
    ("added", .num d.added), ("removed", .num d.removed),
    ("timing", jArrOf TimingDiffRow.toJson d.timing),
    ("dead_writes", jArrOf BytesDiffRow.toJson d.deadWrites),
    ("noop_writes", jArrOf BytesDiffRow.toJson d.noopWrites),
    ("access", jArrOf AccessDiffRow.toJson d.access)
  ])

/-- Convert a JSON number representing seconds (`mantissa * 10^(-exponent)`) into exact
non-negative integer nanoseconds. -/
def jsonSecToNs (jn : JsonNumber) : Nat :=
  if jn.mantissa ≤ 0 then 0
  else
    let m := jn.mantissa.toNat
    if jn.exponent ≤ 9 then m * (10 ^ (9 - jn.exponent)) else m / (10 ^ (jn.exponent - 9))

/-- Parse either a flat `PerfRecord` or an `airlean-perf` JSONL row (`{kind, kernel, quantity, extra}`). -/
def PerfRecord.fromJson (j : Json) : PerfRecord :=
  let q := match jGet j "quantity" with | v@(.obj _) => v | _ => j
  let x := match jGet j "extra" with | v@(.obj _) => v | _ => j
  let durationNs :=
    (jNat? q "duration_ns" <|> jNat? q "median_ns").getD <|
      match jGet q "median_s" with
      | .num jn => jsonSecToNs jn
      | _ => match jGet q "total_s" with | .num jn => jsonSecToNs jn | _ => 0
  let l := jNat q "launches"
  { kind := PerfKind.ofString (jStr j "kind" "perf-time"),
    kernel := jStr j "kernel", durationNs, launches := if l == 0 then 1 else l,
    bytes := jNat q "bytes", writtenBytes := jNat q "written_bytes",
    line := jNat x "line" (jNat j "line"),
    space := jStr x "space" (jStr j "space" "device"),
    access := jStr x "access" (jStr j "access" "load"),
    simdAccesses := jNat q "simd_accesses", segments64B := jNat q "segments_64B",
    minSegments64B := jNat q "minimum_segments_64B",
    unsharedSegments64B := jNat q "unshared_segments_64B",
    sameWordMod32 := jNat q "same_word_mod_32",
    mostWordsSameMod32 := jNat q "most_words_same_mod_32" }

def formatPerfDiffText (d : PerfDiffResult) : String :=
  let hdr := [
    "performance diff (facts, not findings: no tier, no effect on the exit status)",
    s!"  total GPU time: {d.oldTotalNs} ns -> {d.newTotalNs} ns (delta {d.deltaTotalNs} ns)",
    s!"  summary: {d.regressions} regression(s), {d.speedups} speedup(s), {d.added} added, {d.removed} removed"
  ]
  let tLines := d.timing.map fun r =>
    s!"  {r.kernel} [{r.classification.toString}/{r.status}]: {r.oldTotalNs} ns -> {r.newTotalNs} ns (delta {r.deltaTotalNs} ns)"
  let fmtBytes (tag : String) (xs : List BytesDiffRow) :=
    xs.map fun r => s!"  {tag} {r.kernel}: {r.oldBytes} B -> {r.newBytes} B (delta {r.deltaBytes} B)"
  "\n".intercalate (hdr ++ tLines ++ fmtBytes "dead write" d.deadWrites ++ fmtBytes "no-op write" d.noopWrites)

end AIRLean.Report.PerfDiff
