import Lean.Data.Json

/-!
# Pure Lean 4 Operational Recording Diagnostics (`AIRLean.Report.Diagnostics`)

Deterministic, kernel-checked Lean 4 operational recording diagnostics (`Cmd.ReportCmd`):
reports non-tiered operational signals (`tiered = false` always):
* `gpu-timeout` — Metal command-buffer timeouts (`MTLCommandBufferErrorTimeout`, code 2),
  uncompleted committed command buffers, and process-level timeout meta notes
* `command-buffer-error` — other non-zero Metal command-buffer error codes
* `resource-growth` — unbounded live Metal buffer count or byte growth across dispatches
* `zero-work-dispatch` — dispatches launched with a zero grid or threadgroup dimension
* `threadgroup-underutilization` — threadgroup sizes not aligned to SIMD width 32 with
  tail SIMD group <= 50% active lanes
* `command-buffer-fragmentation` — many tiny command buffers (<= 1.2 dispatches/CB average)
* `kernel-selection-nondeterminism` — comparing two recordings of the same workload for
  kernel sequence, count, or launch-geometry drift

100% pure Lean 4: zero `sorry`, zero `partial def`, zero FFI, standard axioms only.

## Headline theorems
* `diagnostics_empty_ok` — an empty recording produces zero diagnostics.
* `diagnostics_compare_refl_zero_delta` — comparing any recording against itself produces
  `dispatchDelta = 0`, `sequenceMatch = true`, `geometryDiffs = 0`, and `diagnostics = []`.
* `diagnoseRecording_all_non_tiered` — every diagnostic emitted has `tiered = false`.
-/

namespace AIRLean.Report.Diagnostics
open Lean

/-! ## Constants & Data Model -/

def mtlCommandBufferErrorTimeout : Int := 2

structure Diagnostic where
  channel : String
  tiered : Bool := false
  summary : String
  details : Json := Json.mkObj []
  deriving BEq, Inhabited

def Diagnostic.toJson (d : Diagnostic) : Json :=
  Json.mkObj [
    ("channel", .str d.channel),
    ("tiered", .bool d.tiered),
    ("summary", .str d.summary),
    ("details", d.details)
  ]

structure Dim3 where
  x : Nat := 1
  y : Nat := 1
  z : Nat := 1
  deriving Repr, DecidableEq, Inhabited

def Dim3.prod (d : Dim3) : Nat := d.x * d.y * d.z
def Dim3.hasZero (d : Dim3) : Bool := d.x == 0 || d.y == 0 || d.z == 0
def Dim3.toJson (d : Dim3) : Json := .arr #[.num d.x, .num d.y, .num d.z]

structure DispatchRecord where
  seq : Option Nat := none
  pid : Nat := 0
  epoch : Nat := 0
  kernel : String := ""
  grid : Dim3 := {}
  tptg : Dim3 := {}
  threadsPerGrid : Option Dim3 := none
  commandBuffer : Nat := 0
  deriving Repr, BEq, DecidableEq, Inhabited

def DispatchRecord.effectiveThreads (d : DispatchRecord) : Nat :=
  match d.threadsPerGrid with
  | some tg => tg.prod
  | none => d.grid.prod * d.tptg.prod

structure CbInfo where
  pid : Nat := 0
  cb : Nat := 0
  code : Option Int := none
  error : String := ""
  committed : Bool := false
  completed : Bool := true
  kernels : List String := []
  deriving Repr, BEq, DecidableEq, Inhabited

structure BufferEvent where
  pid : Nat := 0
  ev : String := ""
  uid : Option Nat := none
  length : Nat := 0
  how : String := "free"
  cb : Option Nat := none
  kernel : String := ""
  deriving Repr, BEq, DecidableEq, Inhabited

structure MetaRow where
  phase : String := ""
  timedOut : Bool := false
  raw : Json := Json.mkObj []
  deriving BEq, Inhabited

structure RecordingInput where
  dispatches : List DispatchRecord := []
  cbs : List CbInfo := []
  events : List BufferEvent := []
  metaRows : List MetaRow := []
  deriving BEq, Inhabited

structure CompareResult where
  dispatchesA : Nat := 0
  dispatchesB : Nat := 0
  dispatchDelta : Int := 0
  sequenceMatch : Bool := true
  geometryDiffs : Nat := 0
  diagnostics : List Diagnostic := []
  deriving BEq, Inhabited

/-! ## Pure String & Counter Helpers -/

private def isAsciiUpper (c : Char) : Bool := 'A' ≤ c && c ≤ 'Z'

private def toLowerStr (s : String) : String :=
  String.ofList (s.toList.map fun c => if isAsciiUpper c then Char.ofNat (c.toNat + 32) else c)

private def hasSubstrChars (hay needle : List Char) : Bool :=
  match needle with
  | [] => true
  | _ =>
    match hay with
    | [] => false
    | _ :: rest =>
      if needle.isPrefixOf hay then true
      else hasSubstrChars rest needle

private def containsSubstr (hay needle : String) : Bool :=
  hasSubstrChars hay.toList needle.toList

private def incCounter {α : Type} [BEq α] (k : α) : List (α × Nat) → List (α × Nat)
  | [] => [(k, 1)]
  | (k', n) :: rest =>
    if k' == k then (k', n + 1) :: rest
    else (k', n) :: incCounter k rest

private def lookupCounter {α : Type} [BEq α] (xs : List (α × Nat)) (k : α) : Nat :=
  match xs.find? (fun p => p.1 == k) with
  | some (_, n) => n
  | none => 0

private def countList {α : Type} [BEq α] (xs : List α) : List (α × Nat) :=
  xs.foldl (fun acc x => incCounter x acc) []

private def sortStrings (xs : List String) : List String :=
  xs.mergeSort (fun a b => a ≤ b)

private def dedupSorted : List String → List String
  | [] => []
  | [x] => [x]
  | x :: y :: rest => if x == y then dedupSorted (y :: rest) else x :: dedupSorted (y :: rest)

private def uniqueSorted (xs : List String) : List String :=
  dedupSorted (sortStrings xs)

/-! ## 1. GPU Timeout & Command-Buffer Error Diagnostics -/

def isTimeoutError (code : Option Int) (err : String) : Bool :=
  let low := toLowerStr err
  code == some mtlCommandBufferErrorTimeout ||
  containsSubstr low "timeout" ||
  containsSubstr low "timed out" ||
  containsSubstr low "hung"

def gpuTimeoutDiagnostics (rec : RecordingInput) : List Diagnostic :=
  let cbDiags := rec.cbs.filterMap fun cb =>
    if isTimeoutError cb.code cb.error then
      let codeStr := match cb.code with | some c => toString c | none => "none"
      some {
        channel := "gpu-timeout"
        tiered := false
        summary := s!"command buffer {cb.cb} timed out on GPU (code={codeStr}, {cb.kernels.length} dispatch(es))"
        details := Json.mkObj [
          ("pid", .num cb.pid),
          ("cb", .num cb.cb),
          ("code", match cb.code with | some c => .num c | none => .null),
          ("error", .str cb.error),
          ("kernels", .arr (cb.kernels.map .str).toArray)
        ]
      }
    else if cb.committed && !cb.completed then
      some {
        channel := "gpu-timeout"
        tiered := false
        summary := s!"committed command buffer {cb.cb} never completed before recording ended ({cb.kernels.length} dispatch(es))"
        details := Json.mkObj [
          ("pid", .num cb.pid),
          ("cb", .num cb.cb),
          ("status", .str "uncompleted"),
          ("kernels", .arr (cb.kernels.map .str).toArray)
        ]
      }
    else
      match cb.code with
      | some c =>
        if c != 0 then
          some {
            channel := "command-buffer-error"
            tiered := false
            summary := s!"command buffer {cb.cb} failed with Metal error code {c} ({cb.kernels.length} dispatch(es))"
            details := Json.mkObj [
              ("pid", .num cb.pid),
              ("cb", .num cb.cb),
              ("code", .num c),
              ("error", .str cb.error),
              ("kernels", .arr (cb.kernels.map .str).toArray)
            ]
          }
        else none
      | none => none
  let metaDiags := rec.metaRows.filterMap fun m =>
    if m.timedOut || m.phase == "timeout" || m.phase == "gpu-timeout" then
      let label := if m.phase.isEmpty then "meta" else m.phase
      some {
        channel := "gpu-timeout"
        tiered := false
        summary := s!"recorded program timed out ({label})"
        details := Json.mkObj [("meta", m.raw)]
      }
    else none
  cbDiags ++ metaDiags

/-! ## 2. Resource Growth Diagnostics (pure integer trend check) -/

private structure GrowthState where
  pid : Nat
  live : List (Nat × Nat) := []
  liveBytes : Nat := 0
  created : Nat := 0
  released : Nat := 0
  peakCount : Nat := 0
  peakBytes : Nat := 0
  samplesCountRev : List Nat := []
  samplesBytesRev : List Nat := []
  deriving Repr, Inhabited

private def upsertBuf (uid len : Nat) : List (Nat × Nat) → List (Nat × Nat) × Option Nat
  | [] => ([(uid, len)], none)
  | (u, prev) :: rest =>
    if u == uid then ((u, len) :: rest, some prev)
    else
      let (rest', old?) := upsertBuf uid len rest
      ((u, prev) :: rest', old?)

private def removeBuf (uid : Nat) : List (Nat × Nat) → List (Nat × Nat) × Option Nat
  | [] => ([], none)
  | (u, prev) :: rest =>
    if u == uid then (rest, some prev)
    else
      let (rest', old?) := removeBuf uid rest
      ((u, prev) :: rest', old?)

private def stepGrowthState (st : GrowthState) (e : BufferEvent) : GrowthState :=
  if e.ev == "buffer" then
    match e.uid with
    | none => st
    | some uid =>
      let (live', old?) := upsertBuf uid e.length st.live
      let (created', bytes') := match old? with
        | none => (st.created + 1, st.liveBytes + e.length)
        | some prev => (st.created, st.liveBytes + e.length - prev)
      let cnt := live'.length
      { st with
        live := live'
        liveBytes := bytes'
        created := created'
        peakCount := max st.peakCount cnt
        peakBytes := max st.peakBytes bytes' }
  else if e.ev == "buffer_free" || (e.ev == "release" && e.how == "free") then
    match e.uid with
    | none => st
    | some uid =>
      let (live', old?) := removeBuf uid st.live
      match old? with
      | none => st
      | some prev =>
        { st with
          live := live'
          liveBytes := st.liveBytes - prev
          released := st.released + 1 }
  else if e.ev == "dispatch" then
    { st with
      samplesCountRev := st.live.length :: st.samplesCountRev
      samplesBytesRev := st.liveBytes :: st.samplesBytesRev }
  else st

private def updatePidState (pid : Nat) (e : BufferEvent) : List GrowthState → List GrowthState
  | [] => [stepGrowthState { pid } e]
  | st :: rest =>
    if st.pid == pid then stepGrowthState st e :: rest
    else st :: updatePidState pid e rest

private def sumList (xs : List Nat) : Nat :=
  xs.foldl (· + ·) 0

/-- Detect unbounded Metal buffer growth across dispatches using exact rational cross-multiplication
(`minGrowthNum / minGrowthDen`, defaulting to `15 / 10 = 1.5`). -/
def resourceGrowthDiagnostics (events : List BufferEvent)
    (minDispatches : Nat := 8) (minNetBuffers : Nat := 8)
    (minGrowthNum : Nat := 15) (minGrowthDen : Nat := 10) : List Diagnostic :=
  let states := (events.foldl (fun acc e => updatePidState e.pid e acc) []).mergeSort (fun a b => a.pid ≤ b.pid)
  states.filterMap fun st =>
    let samplesCount := st.samplesCountRev.reverse
    let samplesBytes := st.samplesBytesRev.reverse
    let nDisp := samplesCount.length
    let finalCount := st.live.length
    let finalBytes := st.liveBytes
    if nDisp < minDispatches || finalCount < minNetBuffers then none
    else
      let mid := nDisp / 2
      let n1 := max mid 1
      let n2 := max (nDisp - mid) 1
      let firstSumC := sumList (samplesCount.take mid)
      let secondSumC := sumList (samplesCount.drop mid)
      let firstSumB := sumList (samplesBytes.take mid)
      let secondSumB := sumList (samplesBytes.drop mid)
      -- second_mean / max(first_mean, 1) >= minGrowthNum / minGrowthDen
      -- i.e. secondSum * n1 * minGrowthDen >= max(firstSum, n1) * n2 * minGrowthNum
      let countGrew := secondSumC * n1 * minGrowthDen ≥ max firstSumC n1 * n2 * minGrowthNum
      let bytesGrew := secondSumB * n1 * minGrowthDen ≥ max firstSumB n1 * n2 * minGrowthNum
      -- final_count >= floor(peak_count * 0.8) <=> final_count * 10 >= peak_count * 8
      let nearPeak := finalCount * 10 ≥ st.peakCount * 8
      if nearPeak && (countGrew || bytesGrew) then
        let firstMean10 := (firstSumC * 10) / n1
        let secondMean10 := (secondSumC * 10) / n2
        some {
          channel := "resource-growth"
          tiered := false
          summary :=
            s!"live Metal buffers grew from {firstMean10 / 10}.{firstMean10 % 10} to " ++
            s!"{secondMean10 / 10}.{secondMean10 % 10} across {nDisp} dispatches " ++
            s!"({st.created} created, {st.released} released, {finalCount} live / {finalBytes} bytes at end)"
          details := Json.mkObj [
            ("pid", .num st.pid),
            ("dispatches", .num nDisp),
            ("created_buffers", .num st.created),
            ("released_buffers", .num st.released),
            ("peak_live_buffers", .num st.peakCount),
            ("final_live_buffers", .num finalCount),
            ("peak_live_bytes", .num st.peakBytes),
            ("final_live_bytes", .num finalBytes)
          ]
        }
      else none

/-! ## 3. Zero-Work, Threadgroup Underutilization & CB Fragmentation Diagnostics -/

def zeroWorkDispatchDiagnostics (ds : List DispatchRecord) : List Diagnostic :=
  let zeros := ds.filter fun d => d.grid.hasZero || d.tptg.hasZero
  if zeros.isEmpty then []
  else
    let samples := (zeros.take 20).map fun d =>
      Json.mkObj [
        ("seq", match d.seq with | some s => .num s | none => .null),
        ("kernel", .str d.kernel),
        ("grid", d.grid.toJson),
        ("threads_per_threadgroup", d.tptg.toJson)
      ]
    [{
      channel := "zero-work-dispatch"
      tiered := false
      summary := s!"{zeros.length} dispatch(es) launched with a zero grid or threadgroup dimension"
      details := Json.mkObj [("count", .num zeros.length), ("samples", .arr samples.toArray)]
    }]

def threadgroupUnderutilizationDiagnostics (ds : List DispatchRecord)
    (simdWidth : Nat := 32) (minDispatches : Nat := 4) : List Diagnostic :=
  if simdWidth == 0 then []
  else
    let under := ds.filterMap fun d =>
      let tptg := d.tptg.prod
      let total := d.effectiveThreads
      if tptg == 0 || total < simdWidth * 2 then none
      else
        let rem := tptg % simdWidth
        if rem != 0 && tptg > simdWidth && rem ≤ simdWidth / 2 then
          some (Json.mkObj [
            ("seq", match d.seq with | some s => .num s | none => .null),
            ("kernel", .str d.kernel),
            ("threads_per_threadgroup", d.tptg.toJson),
            ("tptg_size", .num tptg),
            ("simd_rem", .num rem)
          ])
        else none
    if under.length < minDispatches then []
    else
      [{
        channel := "threadgroup-underutilization"
        tiered := false
        summary :=
          s!"{under.length} dispatch(es) use threadgroup sizes not aligned to SIMD width {simdWidth} " ++
          s!"(tail SIMD group <= {simdWidth / 2} active lanes)"
        details := Json.mkObj [
          ("count", .num under.length),
          ("simd_width", .num simdWidth),
          ("samples", .arr (under.take 20).toArray)
        ]
      }]

def commandBufferFragmentationDiagnostics (ds : List DispatchRecord)
    (minCommandBuffers : Nat := 16) (maxAvgNum : Nat := 12) (maxAvgDen : Nat := 10) :
    List Diagnostic :=
  let cbKeys := ds.filterMap fun d =>
    if d.commandBuffer == 0 then none
    else some (d.pid, d.epoch, d.commandBuffer)
  let counts := countList cbKeys
  let nCb := counts.length
  if nCb < minCommandBuffers then []
  else
    let totalD := counts.foldl (fun acc (_, c) => acc + c) 0
    if totalD * maxAvgDen > nCb * maxAvgNum then []
    else
      let singleCb := (counts.filter fun (_, c) => c == 1).length
      let avg100 := (totalD * 100) / nCb
      let frac := avg100 % 100
      let fracStr := if frac < 10 then s!"0{frac}" else toString frac
      [{
        channel := "command-buffer-fragmentation"
        tiered := false
        summary :=
          s!"{nCb} command buffers hold {totalD} dispatches " ++
          s!"(avg {avg100 / 100}.{fracStr}/CB; {singleCb} single-dispatch CBs)"
        details := Json.mkObj [
          ("command_buffers", .num nCb),
          ("dispatches", .num totalD),
          ("single_dispatch_cbs", .num singleCb)
        ]
      }]

/-! ## 4. Compare Two Recordings (`compareRecordings`) -/

private def firstSeqDiffAux (idx : Nat) : List String → List String → Option (Nat × String × String)
  | a :: as, b :: bs =>
    if a != b then some (idx, a, b) else firstSeqDiffAux (idx + 1) as bs
  | _, _ => none

private def geomDiffsAux (idx : Nat) : List DispatchRecord → List DispatchRecord → List Json
  | a :: as, b :: bs =>
    let rest := geomDiffsAux (idx + 1) as bs
    if a.grid != b.grid || a.tptg != b.tptg then
      Json.mkObj [
        ("index", .num idx),
        ("kernel", .str a.kernel),
        ("grid_a", a.grid.toJson),
        ("grid_b", b.grid.toJson),
        ("tptg_a", a.tptg.toJson),
        ("tptg_b", b.tptg.toJson)
      ] :: rest
    else rest
  | _, _ => []

/-- Compare two recordings for dispatch count deltas, kernel selection nondeterminism, and launch geometry drift. -/
def compareRecordings (recA recB : RecordingInput) : CompareResult :=
  let da := recA.dispatches
  let db := recB.dispatches
  let seqA := da.map DispatchRecord.kernel
  let seqB := db.map DispatchRecord.kernel
  let delta : Int := Int.ofNat db.length - Int.ofNat da.length
  if seqA != seqB then
    let cntA := countList seqA
    let cntB := countList seqB
    let keysA := uniqueSorted seqA
    let keysB := uniqueSorted seqB
    let allKeys := uniqueSorted (keysA ++ keysB)
    let onlyInA := keysA.filter fun k => !keysB.contains k
    let onlyInB := keysB.filter fun k => !keysA.contains k
    let countDiffs := allKeys.filterMap fun k =>
      let ca := lookupCounter cntA k
      let cb := lookupCounter cntB k
      if ca != cb then some (k, Json.mkObj [("run_a", .num ca), ("run_b", .num cb)])
      else none
    let firstDiffJson := match firstSeqDiffAux 0 seqA seqB with
      | some (idx, ra, rb) => Json.mkObj [("index", .num idx), ("run_a", .str ra), ("run_b", .str rb)]
      | none => .null
    let diag : Diagnostic := {
      channel := "kernel-selection-nondeterminism"
      tiered := false
      summary :=
        s!"kernel selection differed between runs " ++
        s!"({seqA.length} vs {seqB.length} dispatches, {countDiffs.length} kernel count diff(s))"
      details := Json.mkObj [
        ("dispatches_a", .num seqA.length),
        ("dispatches_b", .num seqB.length),
        ("first_sequence_diff", firstDiffJson),
        ("only_in_a", .arr (onlyInA.map .str).toArray),
        ("only_in_b", .arr (onlyInB.map .str).toArray),
        ("count_diffs", Json.mkObj countDiffs)
      ]
    }
    {
      dispatchesA := da.length
      dispatchesB := db.length
      dispatchDelta := delta
      sequenceMatch := false
      geometryDiffs := 0
      diagnostics := [diag]
    }
  else
    let gDiffs := geomDiffsAux 0 da db
    let diags := if gDiffs.isEmpty then [] else
      [{
        channel := "kernel-selection-nondeterminism"
        tiered := false
        summary := s!"launch geometry differed for {gDiffs.length} dispatch(es) with identical kernel order"
        details := Json.mkObj [
          ("geometry_diffs", .arr (gDiffs.take 20).toArray),
          ("total_geometry_diffs", .num gDiffs.length)
        ]
      }]
    {
      dispatchesA := da.length
      dispatchesB := db.length
      dispatchDelta := delta
      sequenceMatch := true
      geometryDiffs := gDiffs.length
      diagnostics := diags
    }

/-! ## 5. Top-Level Recording Diagnostics & Formatting -/

def diagnoseRecording (rec : RecordingInput) (compareTo : Option RecordingInput := none) :
    List Diagnostic :=
  let d1 := gpuTimeoutDiagnostics rec
  let d2 := resourceGrowthDiagnostics rec.events
  let d3 := if rec.dispatches.isEmpty then [] else
    zeroWorkDispatchDiagnostics rec.dispatches ++
    threadgroupUnderutilizationDiagnostics rec.dispatches ++
    commandBufferFragmentationDiagnostics rec.dispatches
  let d4 := match compareTo with
    | some other => (compareRecordings rec other).diagnostics
    | none => []
  d1 ++ d2 ++ d3 ++ d4

def formatDiagnostics (diags : List Diagnostic) : String :=
  if diags.isEmpty then "diagnostics: none (non-tiered)"
  else
    let head := s!"diagnostics: {diags.length} note(s) (non-tiered, exit status unchanged)"
    String.intercalate "\n" (head :: diags.map fun d => s!"  [{d.channel}] {d.summary}")

/-! ## JSON Codecs for `ReportCmd` -/

private def jStr (j : Json) (k : String) (d : String := "") : String :=
  match j.getObjVal? k with
  | .ok (.str s) => s
  | _ => d

private def jNat (j : Json) (k : String) (d : Nat := 0) : Nat :=
  match j.getObjVal? k with
  | .ok v => match v.getInt? with | .ok i => if i ≥ 0 then i.toNat else d | .error _ => d
  | .error _ => d

private def jOptNat (j : Json) (k : String) : Option Nat :=
  match j.getObjVal? k with
  | .ok v => match v.getInt? with | .ok i => if i ≥ 0 then some i.toNat else none | .error _ => none
  | .error _ => none

private def jOptInt (j : Json) (k : String) : Option Int :=
  match j.getObjVal? k with
  | .ok v => match v.getInt? with | .ok i => some i | .error _ => none
  | .error _ => none

private def jBool (j : Json) (k : String) (d : Bool := false) : Bool :=
  match j.getObjVal? k with
  | .ok (.bool b) => b
  | _ => d

private def jStrList (j : Json) (k : String) : List String :=
  match j.getObjVal? k with
  | .ok (.arr a) => a.toList.filterMap fun v => match v with | .str s => some s | _ => none
  | _ => []

private def parseDim3 (j : Json) (d : Dim3 := {}) : Dim3 :=
  match j with
  | .arr a =>
    let xs := a.toList.map fun v => match v.getInt? with | .ok i => if i ≥ 0 then i.toNat else 0 | .error _ => 0
    match xs with
    | [x, y, z] => { x, y, z }
    | [x, y] => { x, y, z := 1 }
    | [x] => { x, y := 1, z := 1 }
    | _ => d
  | _ => d

def DispatchRecord.ofJson (j : Json) : DispatchRecord :=
  let grid := match j.getObjVal? "grid" with | .ok v => parseDim3 v {} | .error _ => {}
  let tptg := match j.getObjVal? "threads_per_threadgroup" with
    | .ok v => parseDim3 v {}
    | .error _ => match j.getObjVal? "tptg" with | .ok v => parseDim3 v {} | .error _ => {}
  let tpg := match j.getObjVal? "threads_per_grid" with
    | .ok (.arr a) => some (parseDim3 (.arr a) {})
    | _ => none
  {
    seq := jOptNat j "seq"
    pid := jNat j "pid" 0
    epoch := jNat j "epoch" 0
    kernel := jStr j "kernel" ""
    grid
    tptg
    threadsPerGrid := tpg
    commandBuffer := jNat j "command_buffer" (jNat j "cb" 0)
  }

def CbInfo.ofJson (j : Json) : CbInfo :=
  let hasCommit := match j.getObjVal? "commit" with
    | .ok .null => false
    | .ok (.bool b) => b
    | .ok _ => true
    | .error _ => jBool j "committed" false
  let hasComplete := match j.getObjVal? "complete" with
    | .ok .null => false
    | .ok (.bool b) => b
    | .ok _ => true
    | .error _ => jBool j "completed" true
  {
    pid := jNat j "pid" 0
    cb := jNat j "cb" 0
    code := jOptInt j "code"
    error := jStr j "error" ""
    committed := hasCommit
    completed := hasComplete
    kernels := jStrList j "kernels"
  }

def BufferEvent.ofJson (j : Json) : BufferEvent :=
  {
    pid := jNat j "pid" 0
    ev := jStr j "ev" ""
    uid := jOptNat j "uid"
    length := jNat j "len" (jNat j "size" 0)
    how := jStr j "how" "free"
    cb := jOptNat j "cb"
    kernel := jStr j "kernel" ""
  }

def MetaRow.ofJson (j : Json) : MetaRow :=
  {
    phase := jStr j "phase" ""
    timedOut := jBool j "timed_out" false
    raw := j
  }

def RecordingInput.ofJson (j : Json) : RecordingInput :=
  let arr (k : String) : List Json := match j.getObjVal? k with | .ok (.arr a) => a.toList | _ => []
  {
    dispatches := (arr "dispatches").map DispatchRecord.ofJson
    cbs := (arr "cbs").map CbInfo.ofJson
    events := (arr "events").map BufferEvent.ofJson
    metaRows := (arr "meta_rows").map MetaRow.ofJson
  }

def diagnoseRecordingJson (recJson : Json) (compareJson? : Option Json := none) : Json :=
  let recIn := RecordingInput.ofJson recJson
  let cmp? := compareJson?.map RecordingInput.ofJson
  let diags := diagnoseRecording recIn cmp?
  let cmpField := match cmp? with
    | some other =>
      let cr := compareRecordings recIn other
      [("compare", Json.mkObj [
        ("dispatches_a", .num cr.dispatchesA),
        ("dispatches_b", .num cr.dispatchesB),
        ("dispatch_delta", .num cr.dispatchDelta),
        ("sequence_match", .bool cr.sequenceMatch),
        ("geometry_diffs", .num cr.geometryDiffs)
      ])]
    | none => []
  Json.mkObj ([
    ("schema", .str "airlean-diagnostics"),
    ("schema_version", .num 1),
    ("tiered", .bool false),
    ("diagnostics", .arr (diags.map Diagnostic.toJson).toArray),
    ("summary_text", .str (formatDiagnostics diags))
  ] ++ cmpField)

/-! ## Headline Theorems -/

/-- An empty recording produces zero operational diagnostics. -/
theorem diagnostics_empty_ok :
    diagnoseRecording {} none = [] := by
  simp [diagnoseRecording, gpuTimeoutDiagnostics, resourceGrowthDiagnostics]

private theorem geomDiffsAux_refl (idx : Nat) (ds : List DispatchRecord) :
    geomDiffsAux idx ds ds = [] := by
  induction ds generalizing idx with
  | nil => rfl
  | cons d rest ih =>
    simp [geomDiffsAux, ih]

/-- Comparing any recording against itself produces zero dispatch delta, `sequenceMatch = true`,
zero geometry diffs, and no diagnostics. -/
theorem diagnostics_compare_refl_zero_delta (rec : RecordingInput) :
    let cr := compareRecordings rec rec
    cr.dispatchDelta = 0 ∧
    cr.sequenceMatch = true ∧
    cr.geometryDiffs = 0 ∧
    cr.diagnostics = [] := by
  simp [compareRecordings, geomDiffsAux_refl]

private theorem gpuTimeoutDiagnostics_non_tiered (rec : RecordingInput) :
    ∀ d ∈ gpuTimeoutDiagnostics rec, d.tiered = false := by
  intro d hd
  simp only [gpuTimeoutDiagnostics, List.mem_append] at hd
  rcases hd with hCb | hMeta
  · rw [List.mem_filterMap] at hCb
    rcases hCb with ⟨cb, _, hEq⟩
    split at hEq
    · cases hEq; rfl
    · split at hEq
      · cases hEq; rfl
      · cases hCode : cb.code with
        | none => simp [hCode] at hEq
        | some c =>
          simp only [hCode] at hEq
          split at hEq
          · cases hEq; rfl
          · cases hEq
  · rw [List.mem_filterMap] at hMeta
    rcases hMeta with ⟨m, _, hEq⟩
    split at hEq
    · cases hEq; rfl
    · cases hEq

private theorem resourceGrowthDiagnostics_non_tiered (events : List BufferEvent) :
    ∀ d ∈ resourceGrowthDiagnostics events, d.tiered = false := by
  intro d hd
  simp only [resourceGrowthDiagnostics, List.mem_filterMap] at hd
  rcases hd with ⟨st, _, hEq⟩
  change (if _ then none else if _ then some _ else none) = some d at hEq
  split at hEq
  · cases hEq
  · split at hEq
    · cases hEq; rfl
    · cases hEq

private theorem zeroWork_non_tiered (ds : List DispatchRecord) :
    ∀ d ∈ zeroWorkDispatchDiagnostics ds, d.tiered = false := by
  intro d hd
  unfold zeroWorkDispatchDiagnostics at hd
  change d ∈ (if _ then [] else [_]) at hd
  split at hd
  · cases hd
  · simp only [List.mem_singleton] at hd
    subst hd; rfl

private theorem underutil_non_tiered (ds : List DispatchRecord) :
    ∀ d ∈ threadgroupUnderutilizationDiagnostics ds, d.tiered = false := by
  intro d hd
  unfold threadgroupUnderutilizationDiagnostics at hd
  split at hd
  · cases hd
  · change d ∈ (if _ then [] else [_]) at hd
    split at hd
    · cases hd
    · simp only [List.mem_singleton] at hd
      subst hd; rfl

private theorem frag_non_tiered (ds : List DispatchRecord) :
    ∀ d ∈ commandBufferFragmentationDiagnostics ds, d.tiered = false := by
  intro d hd
  unfold commandBufferFragmentationDiagnostics at hd
  change d ∈ (if _ then [] else if _ then [] else [_]) at hd
  split at hd
  · cases hd
  · split at hd
    · cases hd
    · simp only [List.mem_singleton] at hd
      subst hd; rfl

private theorem compare_non_tiered (a b : RecordingInput) :
    ∀ d ∈ (compareRecordings a b).diagnostics, d.tiered = false := by
  intro d hd
  unfold compareRecordings at hd
  dsimp only at hd
  split at hd
  · simp only [List.mem_singleton] at hd
    subst hd; rfl
  · dsimp only at hd
    split at hd
    · cases hd
    · simp only [List.mem_singleton] at hd
      subst hd; rfl

/-- Every diagnostic emitted by `diagnoseRecording` is strictly non-tiered (`tiered = false`). -/
theorem diagnoseRecording_all_non_tiered (rec : RecordingInput) (cmp? : Option RecordingInput) :
    ∀ d ∈ diagnoseRecording rec cmp?, d.tiered = false := by
  intro d hd
  unfold diagnoseRecording at hd
  simp only [List.mem_append] at hd
  rcases hd with ((h1 | h2) | h3) | h4
  · exact gpuTimeoutDiagnostics_non_tiered rec d h1
  · exact resourceGrowthDiagnostics_non_tiered rec.events d h2
  · split at h3
    · cases h3
    · simp only [List.mem_append] at h3
      rcases h3 with (h3a | h3b) | h3c
      · exact zeroWork_non_tiered rec.dispatches d h3a
      · exact underutil_non_tiered rec.dispatches d h3b
      · exact frag_non_tiered rec.dispatches d h3c
  · cases cmp? with
    | none => cases h4
    | some other => exact compare_non_tiered rec other d h4

end AIRLean.Report.Diagnostics
