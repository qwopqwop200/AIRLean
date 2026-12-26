import AIRLean.JsonUtil
import AIRLean.Report.Formats

/-!
# Pure Lean 4 Operational Recording Diagnostics (`AIRLean.Report.Diagnostics`)

Deterministic, kernel-checked Lean 4 operational recording diagnostics (`Cmd.ReportCmd`):
reports non-tiered operational signals (`tiered = false` always):
`gpu-timeout`, `command-buffer-error`, `resource-growth`, `zero-work-dispatch`,
`threadgroup-underutilization`, `command-buffer-fragmentation`, and
`kernel-selection-nondeterminism`.

100% pure Lean 4: zero `sorry`, zero `partial def`, zero FFI, standard axioms only.
-/

namespace AIRLean.Report.Diagnostics
open Lean AIRLean.JsonUtil
open AIRLean.Report.Formats (toLowerStr containsSubstr uniqueSorted)

/-! ## Constants & Data Model -/

def mtlCommandBufferErrorTimeout : Int := 2

structure Diagnostic where
  channel : String
  tiered : Bool := false
  summary : String
  details : Json := Json.mkObj []
  deriving BEq, Inhabited

def Diagnostic.toJson (d : Diagnostic) : Json :=
  Json.mkObj [("channel", .str d.channel), ("tiered", .bool d.tiered),
              ("summary", .str d.summary), ("details", d.details)]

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
  d.threadsPerGrid.elim (d.grid.prod * d.tptg.prod) Dim3.prod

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

/-! ## Pure Counter Helpers -/

private def mkDiag (channel summary : String) (details : Json := Json.mkObj []) : Diagnostic :=
  { channel, tiered := false, summary, details }

private def incCounter {α : Type} [BEq α] (k : α) : List (α × Nat) → List (α × Nat)
  | [] => [(k, 1)]
  | (k', n) :: rest => if k' == k then (k', n + 1) :: rest else (k', n) :: incCounter k rest

private def lookupCounter {α : Type} [BEq α] (xs : List (α × Nat)) (k : α) : Nat :=
  (xs.find? (·.1 == k)).elim 0 Prod.snd

private def countList {α : Type} [BEq α] (xs : List α) : List (α × Nat) :=
  xs.foldl (fun acc x => incCounter x acc) []

/-! ## 1. GPU Timeout & Command-Buffer Error Diagnostics -/

def isTimeoutError (code : Option Int) (err : String) : Bool :=
  let low := toLowerStr err
  code == some mtlCommandBufferErrorTimeout ||
  containsSubstr low "timeout" || containsSubstr low "timed out" || containsSubstr low "hung"

def gpuTimeoutDiagnostics (rec : RecordingInput) : List Diagnostic :=
  let mkCbDiag (cb : CbInfo) (channel summary : String) (extra : List (String × Json)) : Diagnostic :=
    mkDiag channel summary (Json.mkObj ([("pid", .num cb.pid), ("cb", .num cb.cb)] ++ extra ++ [("kernels", jStrArr cb.kernels)]))
  let cbDiags := rec.cbs.filterMap fun cb =>
    if isTimeoutError cb.code cb.error then
      let codeStr := cb.code.elim "none" toString
      some (mkCbDiag cb "gpu-timeout"
        s!"command buffer {cb.cb} timed out on GPU (code={codeStr}, {cb.kernels.length} dispatch(es))"
        [("code", jOptInt cb.code), ("error", .str cb.error)])
    else if cb.committed && !cb.completed then
      some (mkCbDiag cb "gpu-timeout"
        s!"committed command buffer {cb.cb} never completed before recording ended ({cb.kernels.length} dispatch(es))"
        [("status", .str "uncompleted")])
    else match cb.code with
      | some c =>
        if c != 0 then
          some (mkCbDiag cb "command-buffer-error"
            s!"command buffer {cb.cb} failed with Metal error code {c} ({cb.kernels.length} dispatch(es))"
            [("code", .num c), ("error", .str cb.error)])
        else none
      | none => none
  let metaDiags := rec.metaRows.filterMap fun m =>
    if m.timedOut || m.phase == "timeout" || m.phase == "gpu-timeout" then
      some (mkDiag "gpu-timeout" s!"recorded program timed out ({if m.phase.isEmpty then "meta" else m.phase})" (Json.mkObj [("meta", m.raw)]))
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

private def updateBuf (uid : Nat) (newLen? : Option Nat) : List (Nat × Nat) → List (Nat × Nat) × Option Nat
  | [] => (newLen?.elim [] (fun len => [(uid, len)]), none)
  | (u, prev) :: rest =>
    if u == uid then (newLen?.elim rest (fun len => (u, len) :: rest), some prev)
    else let (rest', old?) := updateBuf uid newLen? rest; ((u, prev) :: rest', old?)

private def stepGrowthState (st : GrowthState) (e : BufferEvent) : GrowthState :=
  if e.ev == "buffer" then
    match e.uid with
    | none => st
    | some uid =>
      let (live', old?) := updateBuf uid (some e.length) st.live
      let (created', bytes') := old?.elim (st.created + 1, st.liveBytes + e.length)
        (fun prev => (st.created, st.liveBytes + e.length - prev))
      { st with live := live', liveBytes := bytes', created := created',
                peakCount := max st.peakCount live'.length, peakBytes := max st.peakBytes bytes' }
  else if e.ev == "buffer_free" || (e.ev == "release" && e.how == "free") then
    match e.uid with
    | none => st
    | some uid =>
      let (live', old?) := updateBuf uid none st.live
      old?.elim st fun prev =>
        { st with live := live', liveBytes := st.liveBytes - prev, released := st.released + 1 }
  else if e.ev == "dispatch" then
    { st with samplesCountRev := st.live.length :: st.samplesCountRev,
              samplesBytesRev := st.liveBytes :: st.samplesBytesRev }
  else st

private def updatePidState (pid : Nat) (e : BufferEvent) : List GrowthState → List GrowthState
  | [] => [stepGrowthState { pid } e]
  | st :: rest => if st.pid == pid then stepGrowthState st e :: rest else st :: updatePidState pid e rest

/-- Detect unbounded Metal buffer growth across dispatches using exact rational cross-multiplication
(`minGrowthNum / minGrowthDen`, defaulting to `15 / 10 = 1.5`). -/
def resourceGrowthDiagnostics (events : List BufferEvent)
    (minDispatches : Nat := 8) (minNetBuffers : Nat := 8)
    (minGrowthNum : Nat := 15) (minGrowthDen : Nat := 10) : List Diagnostic :=
  let states := (events.foldl (fun acc e => updatePidState e.pid e acc) []).mergeSort (·.pid ≤ ·.pid)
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
      let firstSumC := (samplesCount.take mid).sum
      let secondSumC := (samplesCount.drop mid).sum
      let grew (s1 s2 : Nat) : Bool := s2 * n1 * minGrowthDen ≥ max s1 n1 * n2 * minGrowthNum
      if finalCount * 10 ≥ st.peakCount * 8 &&
         (grew firstSumC secondSumC || grew (samplesBytes.take mid).sum (samplesBytes.drop mid).sum) then
        let firstMean10 := (firstSumC * 10) / n1
        let secondMean10 := (secondSumC * 10) / n2
        some (mkDiag "resource-growth"
          (s!"live Metal buffers grew from {firstMean10 / 10}.{firstMean10 % 10} to " ++
           s!"{secondMean10 / 10}.{secondMean10 % 10} across {nDisp} dispatches " ++
           s!"({st.created} created, {st.released} released, {finalCount} live / {finalBytes} bytes at end)")
          (Json.mkObj [
            ("pid", .num st.pid), ("dispatches", .num nDisp),
            ("created_buffers", .num st.created), ("released_buffers", .num st.released),
            ("peak_live_buffers", .num st.peakCount), ("final_live_buffers", .num finalCount),
            ("peak_live_bytes", .num st.peakBytes), ("final_live_bytes", .num finalBytes)]))
      else none

/-! ## 3. Zero-Work, Threadgroup Underutilization & CB Fragmentation Diagnostics -/

def zeroWorkDispatchDiagnostics (ds : List DispatchRecord) : List Diagnostic :=
  let zeros := ds.filter fun d => d.grid.hasZero || d.tptg.hasZero
  if zeros.isEmpty then []
  else
    let samples := (zeros.take 20).map fun d =>
      Json.mkObj [("seq", jOptNat d.seq), ("kernel", .str d.kernel),
                  ("grid", d.grid.toJson), ("threads_per_threadgroup", d.tptg.toJson)]
    [mkDiag "zero-work-dispatch"
      s!"{zeros.length} dispatch(es) launched with a zero grid or threadgroup dimension"
      (Json.mkObj [("count", .num zeros.length), ("samples", .arr samples.toArray)])]

def threadgroupUnderutilizationDiagnostics (ds : List DispatchRecord)
    (simdWidth : Nat := 32) (minDispatches : Nat := 4) : List Diagnostic :=
  if simdWidth == 0 then []
  else
    let under := ds.filterMap fun d =>
      let tptg := d.tptg.prod
      if tptg == 0 || d.effectiveThreads < simdWidth * 2 then none
      else
        let rem := tptg % simdWidth
        if rem != 0 && tptg > simdWidth && rem ≤ simdWidth / 2 then
          some (Json.mkObj [("seq", jOptNat d.seq), ("kernel", .str d.kernel),
            ("threads_per_threadgroup", d.tptg.toJson), ("tptg_size", .num tptg), ("simd_rem", .num rem)])
        else none
    if under.length < minDispatches then []
    else
      [mkDiag "threadgroup-underutilization"
        (s!"{under.length} dispatch(es) use threadgroup sizes not aligned to SIMD width {simdWidth} " ++
         s!"(tail SIMD group <= {simdWidth / 2} active lanes)")
        (Json.mkObj [("count", .num under.length), ("simd_width", .num simdWidth),
                     ("samples", .arr (under.take 20).toArray)])]

def commandBufferFragmentationDiagnostics (ds : List DispatchRecord)
    (minCommandBuffers : Nat := 16) (maxAvgNum : Nat := 12) (maxAvgDen : Nat := 10) :
    List Diagnostic :=
  let counts := countList <| ds.filterMap fun d =>
    if d.commandBuffer == 0 then none else some (d.pid, d.epoch, d.commandBuffer)
  let nCb := counts.length
  if nCb < minCommandBuffers then []
  else
    let totalD := (counts.map Prod.snd).sum
    if totalD * maxAvgDen > nCb * maxAvgNum then []
    else
      let singleCb := (counts.filter (·.2 == 1)).length
      let avg100 := (totalD * 100) / nCb
      let frac := avg100 % 100
      let fracStr := if frac < 10 then s!"0{frac}" else toString frac
      [mkDiag "command-buffer-fragmentation"
        (s!"{nCb} command buffers hold {totalD} dispatches " ++
         s!"(avg {avg100 / 100}.{fracStr}/CB; {singleCb} single-dispatch CBs)")
        (Json.mkObj [("command_buffers", .num nCb), ("dispatches", .num totalD),
                     ("single_dispatch_cbs", .num singleCb)])]

/-! ## 4. Compare Two Recordings (`compareRecordings`) -/

private def firstSeqDiffAux (idx : Nat) : List String → List String → Option (Nat × String × String)
  | a :: as, b :: bs => if a != b then some (idx, a, b) else firstSeqDiffAux (idx + 1) as bs
  | _, _ => none

private def geomDiffsAux (idx : Nat) : List DispatchRecord → List DispatchRecord → List Json
  | a :: as, b :: bs =>
    let rest := geomDiffsAux (idx + 1) as bs
    if a.grid != b.grid || a.tptg != b.tptg then
      Json.mkObj [("index", .num idx), ("kernel", .str a.kernel),
        ("grid_a", a.grid.toJson), ("grid_b", b.grid.toJson),
        ("tptg_a", a.tptg.toJson), ("tptg_b", b.tptg.toJson)] :: rest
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
    let countDiffs := (uniqueSorted (keysA ++ keysB)).filterMap fun k =>
      let ca := lookupCounter cntA k; let cb := lookupCounter cntB k
      if ca != cb then some (k, Json.mkObj [("run_a", .num ca), ("run_b", .num cb)]) else none
    let firstDiffJson := (firstSeqDiffAux 0 seqA seqB).elim .null fun (idx, ra, rb) =>
      Json.mkObj [("index", .num idx), ("run_a", .str ra), ("run_b", .str rb)]
    let diag := mkDiag "kernel-selection-nondeterminism"
      (s!"kernel selection differed between runs " ++
       s!"({seqA.length} vs {seqB.length} dispatches, {countDiffs.length} kernel count diff(s))")
      (Json.mkObj [
        ("dispatches_a", .num seqA.length), ("dispatches_b", .num seqB.length),
        ("first_sequence_diff", firstDiffJson),
        ("only_in_a", jStrArr (keysA.filter (!keysB.contains ·))),
        ("only_in_b", jStrArr (keysB.filter (!keysA.contains ·))),
        ("count_diffs", Json.mkObj countDiffs)])
    { dispatchesA := da.length, dispatchesB := db.length, dispatchDelta := delta,
      sequenceMatch := false, geometryDiffs := 0, diagnostics := [diag] }
  else
    let gDiffs := geomDiffsAux 0 da db
    let diags := if gDiffs.isEmpty then [] else
      [mkDiag "kernel-selection-nondeterminism"
        s!"launch geometry differed for {gDiffs.length} dispatch(es) with identical kernel order"
        (Json.mkObj [("geometry_diffs", .arr (gDiffs.take 20).toArray),
                     ("total_geometry_diffs", .num gDiffs.length)])]
    { dispatchesA := da.length, dispatchesB := db.length, dispatchDelta := delta,
      sequenceMatch := true, geometryDiffs := gDiffs.length, diagnostics := diags }

/-! ## 5. Top-Level Recording Diagnostics & Formatting -/

def diagnoseRecording (rec : RecordingInput) (compareTo : Option RecordingInput := none) :
    List Diagnostic :=
  gpuTimeoutDiagnostics rec ++
  resourceGrowthDiagnostics rec.events ++
  (if rec.dispatches.isEmpty then [] else
    zeroWorkDispatchDiagnostics rec.dispatches ++
    threadgroupUnderutilizationDiagnostics rec.dispatches ++
    commandBufferFragmentationDiagnostics rec.dispatches) ++
  compareTo.elim [] (fun other => (compareRecordings rec other).diagnostics)

def formatDiagnostics (diags : List Diagnostic) : String :=
  if diags.isEmpty then "diagnostics: none (non-tiered)"
  else String.intercalate "\n"
    (s!"diagnostics: {diags.length} note(s) (non-tiered, exit status unchanged)" ::
      diags.map fun d => s!"  [{d.channel}] {d.summary}")

/-! ## JSON Codecs for `ReportCmd` -/

private def parseDim3 (j : Json) (d : Dim3 := {}) : Dim3 :=
  match (asArr? j).map (·.map fun v => (asNat? v).getD 0) with
  | some [x, y, z] => { x, y, z }
  | some [x, y] => { x, y, z := 1 }
  | some [x] => { x, y := 1, z := 1 }
  | _ => d

def DispatchRecord.ofJson (j : Json) : DispatchRecord :=
  let tptg := parseDim3 ((jGet? j "threads_per_threadgroup").orElse (fun _ => jGet? j "tptg") |>.getD .null)
  let tpg := match jGet? j "threads_per_grid" with | some v@(.arr _) => some (parseDim3 v) | _ => none
  { seq := jNat? j "seq", pid := jNat j "pid", epoch := jNat j "epoch",
    kernel := jStr j "kernel", grid := parseDim3 (jGet j "grid"), tptg,
    threadsPerGrid := tpg, commandBuffer := jNat j "command_buffer" (jNat j "cb") }

def CbInfo.ofJson (j : Json) : CbInfo :=
  let flag (k fallback : String) (d : Bool) : Bool :=
    match jGet? j k with
    | some .null => false | some (.bool b) => b | some _ => true | none => jBool j fallback d
  { pid := jNat j "pid", cb := jNat j "cb", code := jInt? j "code", error := jStr j "error",
    committed := flag "commit" "committed" false, completed := flag "complete" "completed" true,
    kernels := jStrList j "kernels" }

def BufferEvent.ofJson (j : Json) : BufferEvent :=
  { pid := jNat j "pid", ev := jStr j "ev", uid := jNat? j "uid",
    length := jNat j "len" (jNat j "size"), how := jStr j "how" "free",
    cb := jNat? j "cb", kernel := jStr j "kernel" }

def MetaRow.ofJson (j : Json) : MetaRow :=
  { phase := jStr j "phase", timedOut := jBool j "timed_out", raw := j }

def RecordingInput.ofJson (j : Json) : RecordingInput :=
  { dispatches := (jArr j "dispatches").map DispatchRecord.ofJson,
    cbs := (jArr j "cbs").map CbInfo.ofJson,
    events := (jArr j "events").map BufferEvent.ofJson,
    metaRows := (jArr j "meta_rows").map MetaRow.ofJson }

def diagnoseRecordingJson (recJson : Json) (compareJson? : Option Json := none) : Json :=
  let recIn := RecordingInput.ofJson recJson
  let cmp? := compareJson?.map RecordingInput.ofJson
  let diags := diagnoseRecording recIn cmp?
  let cmpField := cmp?.elim [] fun other =>
    let cr := compareRecordings recIn other
    [("compare", Json.mkObj [
      ("dispatches_a", .num cr.dispatchesA), ("dispatches_b", .num cr.dispatchesB),
      ("dispatch_delta", .num cr.dispatchDelta), ("sequence_match", .bool cr.sequenceMatch),
      ("geometry_diffs", .num cr.geometryDiffs)])]
  Json.mkObj ([
    ("schema", .str "airlean-diagnostics"), ("schema_version", .num 1), ("tiered", .bool false),
    ("diagnostics", .arr (diags.map Diagnostic.toJson).toArray),
    ("summary_text", .str (formatDiagnostics diags))
  ] ++ cmpField)

/-! ## Headline Theorems -/

/-- An empty recording produces zero operational diagnostics. -/
theorem diagnostics_empty_ok : diagnoseRecording {} none = [] := by
  simp [diagnoseRecording, gpuTimeoutDiagnostics, resourceGrowthDiagnostics]

private theorem geomDiffsAux_refl (idx : Nat) (ds : List DispatchRecord) :
    geomDiffsAux idx ds ds = [] := by
  induction ds generalizing idx with
  | nil => rfl
  | cons d rest ih => simp [geomDiffsAux, ih]

/-- Comparing any recording against itself produces zero dispatch delta, `sequenceMatch = true`,
zero geometry diffs, and no diagnostics. -/
theorem diagnostics_compare_refl_zero_delta (rec : RecordingInput) :
    let cr := compareRecordings rec rec
    cr.dispatchDelta = 0 ∧ cr.sequenceMatch = true ∧ cr.geometryDiffs = 0 ∧ cr.diagnostics = [] := by
  simp [compareRecordings, geomDiffsAux_refl]

local macro "close_non_tiered" h:ident : tactic =>
  `(tactic| (
    (repeat' split at $h:ident) <;>
      first | (cases $h:ident; done) | (cases $h:ident; rfl; done) | (simp only [List.mem_singleton] at $h:ident; subst $h:ident; rfl)))

/-- Every diagnostic emitted by `diagnoseRecording` is strictly non-tiered (`tiered = false`). -/
theorem diagnoseRecording_all_non_tiered (rec : RecordingInput) (cmp? : Option RecordingInput) :
    ∀ d ∈ diagnoseRecording rec cmp?, d.tiered = false := by
  intro d hd
  unfold diagnoseRecording at hd
  simp only [List.mem_append] at hd
  rcases hd with ((h1 | h2) | h3) | h4
  · simp only [gpuTimeoutDiagnostics, List.mem_append, List.mem_filterMap] at h1
    rcases h1 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> close_non_tiered h
  · simp only [resourceGrowthDiagnostics, List.mem_filterMap] at h2
    rcases h2 with ⟨_, _, h⟩; close_non_tiered h
  · split at h3
    · cases h3
    · simp only [List.mem_append] at h3
      rcases h3 with (h | h) | h
      · unfold zeroWorkDispatchDiagnostics at h; dsimp only at h; close_non_tiered h
      · unfold threadgroupUnderutilizationDiagnostics at h; dsimp only at h; close_non_tiered h
      · unfold commandBufferFragmentationDiagnostics at h; dsimp only at h; close_non_tiered h
  · cases cmp? with
    | none => simp at h4
    | some other => simp only [Option.elim] at h4; unfold compareRecordings at h4; dsimp only at h4; close_non_tiered h4

end AIRLean.Report.Diagnostics
