import Lean.Data.Json
import AIRLean.JsonUtil
import AIRLean.Rec.Codec
import AIRLean.Hazard.TraceExtract
import AIRLean.Verdict.ClangAbiParse
import AIRLean.Verdict.AutoHarness
import Cmd.JsonRpc

/-!
# Persistent Compiled JSON-RPC Dispatcher for Hazard Trace Extraction, Clang ABI & Auto-Harness

Dispatches 12 pure-Lean operations over a persistent newline-delimited JSON-RPC loop
(`handleRequest : Json → IO Json` + `main : IO UInt32`):
* `ping`
* `extract_remanence` / `extract_remanence_file`
* `extract_frame_ring` / `extract_frame_ring_file`
* `classify_gpu_errors`
* `check_launch_limits`
* `hazard_assumptions`
* `parse_clang_abi`
* `check_clang_vs_air_abi`
* `auto_harness`
* `fc_matrix`

All definitions are total (zero `partial def`, zero `sorry`).
-/

namespace AIRLean.Cmd.HazardExtCmd

open Lean
open AIRLean.JsonUtil
open AIRLean.Cmd.JsonRpc (errJson notJsonErr okJson runJsonLoopIO)
open AIRLean.Hazard.Ivs
open AIRLean.Hazard.FrameRing
open AIRLean.Hazard.TraceExtract
open AIRLean.Verdict.AbiLayout
open AIRLean.Verdict.ClangAbiParse
open AIRLean.Verdict.AutoHarness

/-! ## Supported Ops List -/

def supportedOps : List String := [
  "ping",
  "extract_remanence",
  "extract_remanence_file",
  "extract_frame_ring",
  "extract_frame_ring_file",
  "classify_gpu_errors",
  "check_launch_limits",
  "hazard_assumptions",
  "parse_clang_abi",
  "check_clang_vs_air_abi",
  "auto_harness",
  "fc_matrix"
]

/-! ## JSON Parsing Helpers -/

private def expect {α : Type} (p : Json → Option α) (ty : String) (v : Json) : Except String α :=
  match p v with | some x => pure x | none => throw s!"expected {ty}, got {v.compress}"

private def optField {α : Type} (p : Json → Option α) (ty : String) (j : Json) (k : String) :
    Except String (Option α) :=
  match jGet j k with | .null => pure none | v => some <$> expect p ty v

private def fieldD {α : Type} (p : Json → Option α) (ty : String) (j : Json) (k : String) (d : α) :
    Except String α :=
  (·.getD d) <$> optField p ty j k

private def parseNat := expect asNat? "non-negative integer"
private def parseStr := expect asStr? "string"
private def natD := fieldD asNat? "non-negative integer"
private def optNatField := optField asNat? "non-negative integer"
private def boolD := fieldD asBool? "bool"
private def strD := fieldD asStr? "string"
private def arrField (j : Json) (k : String) : Except String (List Json) :=
  fieldD asArr? "array" j k []

private def liftEx (r : Except String Json) : IO Json :=
  pure (match r with | .ok ans => ans | .error e => errJson e)

private def parseIvList (j : Json) : Except String (List Iv) :=
  match j with
  | .null => pure []
  | .arr a => a.toList.mapM fun item =>
    match item with
    | .arr #[aJ, bJ] => do pure (← parseNat aJ, ← parseNat bJ)
    | .obj _ => do pure (← parseNat (jGet item "lo"), ← parseNat (jGet item "hi"))
    | v => throw s!"expected interval [lo, hi], got {v.compress}"
  | v => throw s!"expected interval list, got {v.compress}"

private def parseOpUidIvsMap (j : Json) : Except String (List (Nat × List (Nat × List Iv))) :=
  match j with
  | .null => pure []
  | .obj o => o.toList.mapM fun (opK, uidMapJ) => do
    let some opN := opK.toNat? | throw s!"expected numeric op key, got '{opK}'"
    match uidMapJ with
    | .obj uo =>
      let pairs ← uo.toList.mapM fun (uidK, ivsJ) => do
        let some uid := uidK.toNat? | throw s!"expected numeric uid key, got '{uidK}'"
        pure (uid, ← parseIvList ivsJ)
      pure (opN, pairs)
    | v => throw s!"expected object mapping uid -> intervals, got {v.compress}"
  | v => throw s!"expected object mapping op_n -> uid -> intervals, got {v.compress}"

private def parseStrMapNatKey (j : Json) : Except String (List (Nat × String)) :=
  match j with
  | .null => pure []
  | .obj o => o.toList.mapM fun (k, v) => do
    let some n := k.toNat? | throw s!"expected numeric key, got '{k}'"
    pure (n, ← parseStr v)
  | v => throw s!"expected object, got {v.compress}"

private def parseDim3Field (j : Json) (k : String) (d : Nat × Nat × Nat) : Except String (Nat × Nat × Nat) :=
  match jGet j k with
  | .null => pure d
  | .arr a => do
    let xs ← a.toList.mapM parseNat
    match xs with
    | [x] => pure (x, 1, 1)
    | [x, y] => pure (x, y, 1)
    | [x, y, z] => pure (x, y, z)
    | _ => throw s!"{k}: expected 1..3 non-negative integers"
  | v => throw s!"{k}: expected array, got {v.compress}"

private def loadTraceFromReq (j : Json) : Except String ParsedTrace := do
  match jGet j "jsonl" with
  | .str s => parseTraceJsonl s
  | .null =>
    match jGet j "events" with
    | .arr a => pure (parseTraceEvents a.toList)
    | .null => pure ParsedTrace.empty
    | v => throw s!"events: expected array, got {v.compress}"
  | v => throw s!"jsonl: expected string, got {v.compress}"

private def loadTraceFromFileOrReq (j : Json) (requirePath : Bool) : IO (Except String ParsedTrace) := do
  match jGet j "path" with
  | .str p =>
    try pure (parseTraceJsonl (← IO.FS.readFile p))
    catch e => pure (.error s!"cannot read '{p}': {e}")
  | .null =>
    if requirePath then pure (.error "missing required string 'path'")
    else pure (loadTraceFromReq j)
  | v => pure (.error s!"path: expected string, got {v.compress}")

/-! ## Handler 1 & 2: `extract_remanence` / `extract_remanence_file` -/

private def runExtractRemanence (trace : ParsedTrace) (j : Json) : Except String Json := do
  let writtenByOp ← parseOpUidIvsMap (jGet j "written_by_op")
  let readByOp ← parseOpUidIvsMap (jGet j "read_by_op")
  let uninitUids ← (← arrField j "uninit_uids").mapM parseNat
  let exactOps : Option (List Nat) ← match jGet j "exact_ops" with
    | .null => pure none
    | .arr a => some <$> a.toList.mapM parseNat
    | v => throw s!"exact_ops: expected array or null, got {v.compress}"
  let kernelByOp ← parseStrMapNatKey (jGet j "kernel_by_op")
  let obs := extractRemanence trace writtenByOp readByOp uninitUids exactOps
  let findings := obs.filter (fun ob => !ob.remainingDirty.isEmpty) |>.map fun ob =>
    let kern := (kernelByOp.lookup ob.consumerOpN).getD s!"<op {ob.consumerOpN}>"
    let ivStr := String.intercalate ", " ((ob.remainingDirty.take 8).map fun (a, b) => s!"[{a}, {b})")
    Json.mkObj [
      ("kind", .str ob.kind),
      ("tier", .str (tierStr ob.tier)),
      ("kernel", .str kern),
      ("address", .str s!"uid:{ob.consumerUid} {ivStr}"),
      ("message", .str s!"{ob.kind} at op {ob.consumerOpN}: {ivsByteCount ob.remainingDirty} unwritten/remanent byte(s) in uid {ob.consumerUid}"),
      ("details", Json.mkObj [
        ("source", .str "hazard-remanence"),
        ("consumer_op_n", .num ob.consumerOpN),
        ("consumer_uid", .num ob.consumerUid),
        ("dirty_bytes", .num (ivsByteCount ob.remainingDirty)),
        ("indirect_size", jOptNat ob.indirectSize),
        ("exact_chain", .bool ob.exactChain),
        ("proven_origin", .bool ob.provenOrigin)
      ]),
      ("obs", Json.mkObj [("remanence", remanenceObligationToJson ob)])
    ]
  pure <| okJson [
    ("count", .num obs.length),
    ("obligations", .arr (obs.map remanenceObligationToJson).toArray),
    ("findings", .arr findings.toArray)
  ]

/-! ## Handler 3 & 4: `extract_frame_ring` / `extract_frame_ring_file` -/

private def parseSyncEdgeJson (j : Json) : Except String SyncEdge := do
  let srcCb ← parseNat (jGet j "src_cb")
  let dstCb ← parseNat (jGet j "dst_cb")
  let kind : SyncEdgeKind ← match ← strD j "kind" "waitUntilCompleted" with
    | "completion_handler" | "completionHandler" => pure .completionHandler
    | "wait_until_completed" | "waitUntilCompleted" => pure .waitUntilCompleted
    | "semaphore_signal_wait" | "semaphoreSignalWait" => pure .semaphoreSignalWait
    | "shared_event" | "sharedEvent" => pure .sharedEvent
    | other => throw s!"unknown sync edge kind '{other}'"
  let verified ← boolD j "verified" true
  pure { srcCb, dstCb, kind, verified }

private def parseFrameSlotJson (j : Json) : Except String FrameSlotUse := do
  pure {
    frameIdx := ← parseNat (jGet j "frame_idx")
    ringSize := ← parseNat (jGet j "ring_size")
    cbId := ← parseNat (jGet j "cb_id")
    bufUid := ← parseNat (jGet j "buf_uid")
    presentEpoch := ← natD j "present_epoch" 0
    gpuReadIvs := ← parseIvList (jGet j "gpu_read_ivs")
    cpuWriteIvs := ← parseIvList (jGet j "cpu_write_ivs")
    isCpuWrite := ← boolD j "is_cpu_write" true
  }

private def parseCpuByteDiffJson (j : Json) : Except String CpuByteDiff := do
  pure {
    byteOff := ← parseNat (jGet j "byte_off")
    cpuPreVal := UInt8.ofNat (← parseNat (jGet j "cpu_pre_val"))
    cpuPostVal := UInt8.ofNat (← parseNat (jGet j "cpu_post_val"))
    exactGpuRead := ← boolD j "exact_gpu_read" true
  }

private def parseDiffsByKey (j : Json) (slots : List FrameSlotUse) :
    Except String (List ((Nat × Nat) × List CpuByteDiff)) := do
  let direct ← (← arrField j "diffs_by_key").mapM fun item => do
    let cbId ← parseNat (jGet item "cb_id")
    let bufUid ← parseNat (jGet item "buf_uid")
    let diffs ← (← arrField item "diffs").mapM parseCpuByteDiffJson
    pure ((cbId, bufUid), diffs)
  let fromSnaps ← (← arrField j "pre_post_bytes").mapM fun item => do
    let cbId ← parseNat (jGet item "cb_id")
    let bufUid ← parseNat (jGet item "buf_uid")
    let pre ← AIRLean.Rec.Codec.base64 (← parseStr (jGet item "pre_b64"))
    let post ← AIRLean.Rec.Codec.base64 (← parseStr (jGet item "post_b64"))
    let exactGpu ← boolD item "exact_gpu_read" true
    let maxD ← natD item "max_diffs" 64
    let matching := slots.filter (fun s => s.cbId == cbId && s.bufUid == bufUid)
    let gpuRuns := matching.flatMap (·.gpuReadIvs)
    let cpuRuns := matching.flatMap (·.cpuWriteIvs)
    let diffs :=
      if gpuRuns.isEmpty && cpuRuns.isEmpty then
        computeCpuByteDiffs pre post [(0, min pre.size post.size)] none exactGpu maxD
      else
        computeCpuByteDiffs pre post (if gpuRuns.isEmpty then cpuRuns else gpuRuns)
          (if cpuRuns.isEmpty then none else some cpuRuns) exactGpu maxD
    pure ((cbId, bufUid), diffs)
  pure (direct ++ fromSnaps)

private def runExtractFrameRing (trace : ParsedTrace) (j : Json) : Except String Json := do
  let reqSlots ← (← arrField j "slots").mapM parseFrameSlotJson
  let slots := trace.frameSlots ++ reqSlots
  let extraEdges ← (← arrField j "extra_edges").mapM parseSyncEdgeJson
  let diffsByKey ← parseDiffsByKey j slots
  let kern ← strD j "kernel" "<frame-ring>"
  let syncEdges := extractSyncEdges trace extraEdges
  let obs := extractFrameRing trace slots extraEdges diffsByKey
  let findings := obs.filter (fun ob => !ob.overlapRanges.isEmpty) |>.map fun ob =>
    let slot := if ob.oldUse.ringSize > 0 then ringSlot ob.oldUse.frameIdx ob.oldUse.ringSize else 0
    let ivStr := String.intercalate ", " ((ob.overlapRanges.take 8).map fun (a, b) => s!"[{a}, {b})")
    let hasDiff := ob.byteDiffs.any fun d => d.exactGpuRead && d.cpuPreVal != d.cpuPostVal
    Json.mkObj [
      ("kind", .str "frame-ring-reuse"),
      ("tier", .str (tierStr ob.tier)),
      ("kernel", .str kern),
      ("address", .str s!"uid:{ob.oldUse.bufUid} slot:{slot} {ivStr}"),
      ("message", .str s!"frame-ring slot {slot}/{ob.oldUse.ringSize} uid {ob.oldUse.bufUid} reused cb {ob.oldUse.cbId} -> {ob.newUse.cbId}"),
      ("details", Json.mkObj [
        ("source", .str "hazard-frame-ring"),
        ("buf_uid", .num ob.oldUse.bufUid),
        ("ring_size", .num ob.oldUse.ringSize),
        ("slot", .num slot),
        ("has_differing_byte", .bool hasDiff)
      ]),
      ("obs", Json.mkObj [("frame_ring", frameRingObligationToJson ob)])
    ]
  pure <| okJson [
    ("count", .num obs.length),
    ("sync_edges", .arr (syncEdges.map syncEdgeToJson).toArray),
    ("obligations", .arr (obs.map frameRingObligationToJson).toArray),
    ("findings", .arr findings.toArray)
  ]

/-! ## Handler 5: `classify_gpu_errors` -/

private def handleClassifyGpuErrors (j : Json) : IO Json := do
  -- Support direct single classification ({cb, code, domain, later_ops}) or trace mode
  if jGet j "jsonl" == .null && jGet j "events" == .null && jGet j "path" == .null && jGet j "cb" != .null then
    liftEx do
      let cb ← natD j "cb" 0
      let code ← optNatField j "code"
      let domain ← strD j "domain" "MTLCommandBufferErrorDomain"
      let laterOps ← natD j "later_ops" 0
      let cls := classifyGpuError cb code domain laterOps
      pure <| okJson [
        ("classification", gpuErrorClassToJson cls),
        ("tier", .str (tierStr cls.tier)),
        ("error_class", .str cls.errorClass),
        ("program_caused", .bool cls.programCaused),
        ("domain_ok", .bool cls.domainOk)
      ]
  else
    match ← loadTraceFromFileOrReq j false with
    | .error e => pure (errJson e)
    | .ok trace =>
      liftEx do
        let kmap ← parseStrMapNatKey (jGet j "kernel_by_seq")
        let errs := extractGpuErrors trace kmap
        pure <| okJson [
          ("count", .num errs.length),
          ("errors", .arr (errs.map gpuErrorRecordToJson).toArray)
        ]

/-! ## Handler 6: `check_launch_limits` -/

private def parseLaunchInputJson (j : Json) (defaultTgLimit : Nat) : Except String LaunchCheckInput := do
  let tpt ← match jGet j "tpt" with
    | .null => parseDim3Field j "threadgroup" (1, 1, 1)
    | _ => parseDim3Field j "tpt" (1, 1, 1)
  pure {
    kernel := ← strD j "kernel" ""
    seq := ← natD j "seq" 0
    opN := ← natD j "op_n" 0
    tpt
    maxThreads := ← natD j "max_threads" 0
    grid := ← parseDim3Field j "grid" (1, 1, 1)
    dispatchKind := ← strD j "dispatch_kind" "threads"
    staticTg := ← natD j "static_tg" 0
    dynamicTg := ← optNatField j "dynamic_tg"
    tgLimit := ← natD j "tg_limit" defaultTgLimit
  }

private def violationsResp (vs : List LaunchViolation) : Json :=
  Json.mkObj [
    ("ok", .bool vs.isEmpty),
    ("count", .num vs.length),
    ("violations", .arr (vs.map launchViolationToJson).toArray)
  ]

private def handleCheckLaunchLimits (j : Json) : IO Json := do
  let tgWorks := jNat j "tg_works" AIRLean.HazardRules.tgWorks
  if jGet j "launches" != .null then
    liftEx do
      let items ← (← arrField j "launches").mapM (parseLaunchInputJson · tgWorks)
      pure (violationsResp (items.flatMap checkLaunchLimits))
  else if jGet j "jsonl" != .null || jGet j "events" != .null || jGet j "path" != .null then
    match ← loadTraceFromFileOrReq j false with
    | .error e => pure (errJson e)
    | .ok trace => pure (violationsResp (extractLaunchViolations trace tgWorks))
  else
    liftEx do pure (violationsResp (checkLaunchLimits (← parseLaunchInputJson j tgWorks)))

/-! ## Handler 7: `hazard_assumptions` -/

private def handleHazardAssumptions (j : Json) : IO Json := do
  match ← loadTraceFromFileOrReq j false with
  | .error e => pure (errJson e)
  | .ok trace =>
    liftEx do
      let summary := buildHazardAssumptions trace
        (← strD j "gpu_family" "") (← strD j "macos" "")
        (← strD j "macos_build" "") (← strD j "gpu" "")
      pure <| okJson [
        ("summary", hazardAssumptionsToJson summary),
        ("constants", hardwareAssumptionConstantsJson)
      ]

/-! ## Handler 8 & 9: `parse_clang_abi` & `check_clang_vs_air_abi` -/

private def handleParseClangAbi (j : Json) : Except String Json := do
  let structs := parseClangLayout (← parseStr (jGet j "dump_text")) (← boolD j "in_bits" true)
  let mapObj := Json.mkObj (structs.map fun hs => (hs.name, hostStructToJson hs))
  pure <| okJson [
    ("count", .num structs.length),
    ("structs", mapObj),
    ("struct_list", .arr (structs.map hostStructToJson).toArray)
  ]

private def parseAirFieldJson (j : Json) : Except String AirFieldLayout := do
  let size ← parseNat (jGet j "size")
  pure {
    index := ← natD j "index" 0
    offset := ← parseNat (jGet j "offset")
    size
    align := ← natD j "align" 1
    alloc := ← natD j "alloc" size
  }

private def parseAirStructJson (j : Json) : Except String AirStructLayout := do
  let size ← parseNat (jGet j "size")
  pure {
    name := ← strD j "name" ""
    fields := ← (← arrField j "fields").mapM parseAirFieldJson
    size
    align := ← natD j "align" 1
    alloc := ← natD j "alloc" size
    packed := ← boolD j "packed" false
  }

private def parseMslFieldsJson (j : Json) : Except String (List (String × String)) := do
  (← arrField j "msl_fields").mapM fun item =>
    match item with
    | .arr #[fnJ, ftJ] => do pure (← parseStr fnJ, ← parseStr ftJ)
    | .obj _ => do pure (← strD item "name" "", ← parseStr (jGet item "type"))
    | v => throw s!"msl_fields entry must be [name, type] or object, got {v.compress}"

private def handleCheckClangVsAirAbi (j : Json) : Except String Json := do
  let inBits ← boolD j "in_bits" true
  let tierOverride ← optField asStr? "string" j "tier_override"
  let air : AirStructLayout ←
    if jGet j "air" != .null then
      parseAirStructJson (jGet j "air")
    else if jGet j "msl_fields" != .null then
      computeMslStructLayout (← strD j "struct_name" "") (← parseMslFieldsJson j) (← boolD j "packed" false)
    else
      throw "check_clang_vs_air_abi requires either 'air' or 'msl_fields'"
  let (host, mismatches) ←
    if jGet j "dump_text" != .null then
      checkClangVsAirAbi (← parseStr (jGet j "dump_text")) air inBits
    else if jGet j "host_schema" != .null then
      let hs ← extractHostFromSchema (jGet j "host_schema")
      pure (hs, checkStructAbi hs air)
    else
      throw "check_clang_vs_air_abi requires either 'dump_text' or 'host_schema'"
  let mTier := tierOverride.getD "definite"
  let tier := if mismatches.isEmpty then "none" else mTier
  pure <| Json.mkObj [
    ("ok", .bool mismatches.isEmpty),
    ("tier", .str tier),
    ("host", hostStructToJson host),
    ("air", airStructToJson air),
    ("mismatches", .arr (mismatches.map (abiMismatchToJson host.name mTier)).toArray)
  ]

/-! ## Handler 10 & 11: `auto_harness` & `fc_matrix` -/

private def parseCustomFcMap (j : Json) : Except String (List (Nat × List FcVal)) :=
  match j with
  | .null => pure []
  | .obj o => o.toList.mapM fun (k, v) => do
    let some idx := k.toNat? | throw s!"custom_values key must be non-negative int, got '{k}'"
    match v with
    | .arr a =>
      let vals ← a.toList.mapM fun x =>
        match parseFcValJson? x with
        | some fv => pure fv
        | none => throw s!"unsupported custom FC value: {x.compress}"
      if vals.isEmpty then throw s!"empty value domain for function_constant({idx})"
      pure (idx, vals)
    | other => throw s!"custom_values[{k}]: expected array, got {other.compress}"
  | v => throw s!"custom_values: expected object, got {v.compress}"

private def parseHarnessConfig (j : Json) : Except String HarnessConfig := do
  pure {
    file := ← strD j "file" ""
    kernel := ← strD j "kernel" ""
    grid := ← parseDim3Field j "grid" (64, 1, 1)
    threadgroup := ← parseDim3Field j "threadgroup" (32, 1, 1)
    dispatchKind := ← strD j "dispatch_kind" "threads"
    defaultElems := ← natD j "default_elems" 256
    fill := ← strD j "fill" "arange"
    fastMath := ← boolD j "fast_math" true
    std := ← optField asStr? "string" j "std"
  }

private def handleAutoHarness (j : Json) : Except String Json := do
  let cfg ← parseHarnessConfig j
  let kmeta := parseAirKernelMetaJson (match jGet j "kernel_info" with | .null => j | ki => ki)
  pure <| okJson [("spec", synthLaunchSpecToJson (synthesizeAutoSpec cfg kmeta none))]

private def handleFcMatrix (j : Json) : Except String Json := do
  let maxComb ← natD j "max_combinations" 64
  if maxComb < 1 then
    throw s!"max_combinations must be >= 1, got {maxComb}"
  let kmeta := parseAirKernelMetaJson (match jGet j "kernel_info" with | .null => j | ki => ki)
  let custom ← parseCustomFcMap (jGet j "custom_values")
  let matrix := buildFcMatrix kmeta.functionConstants custom maxComb
  let base : List (String × Json) := [
    ("count", .num matrix.length),
    ("matrix", .arr (matrix.map fcAssignToJson).toArray)
  ]
  if jGet j "kernel" != .null then
    let cfg ← parseHarnessConfig j
    let specs := matrix.map fun assign =>
      synthLaunchSpecToJson (synthesizeAutoSpec cfg kmeta (some assign))
    pure <| okJson (base ++ [("specs", .arr specs.toArray)])
  else
    pure <| okJson base

/-! ## Top-Level Dispatcher & Persistent JSON-RPC Loop -/

/-- Handle one JSON-RPC request object and return the JSON response. -/
def handleRequest (j : Json) : IO Json := do
  match jGet j "op" with
  | .str "ping" =>
    pure <| okJson [("op", .str "ping"), ("version", .num 1), ("ops", jStrArr supportedOps)]
  | .str "extract_remanence" =>
    liftEx (loadTraceFromReq j >>= fun tr => runExtractRemanence tr j)
  | .str "extract_remanence_file" =>
    match ← loadTraceFromFileOrReq j true with
    | .error e => pure (errJson e)
    | .ok tr => liftEx (runExtractRemanence tr j)
  | .str "extract_frame_ring" =>
    liftEx (loadTraceFromReq j >>= fun tr => runExtractFrameRing tr j)
  | .str "extract_frame_ring_file" =>
    match ← loadTraceFromFileOrReq j true with
    | .error e => pure (errJson e)
    | .ok tr => liftEx (runExtractFrameRing tr j)
  | .str "classify_gpu_errors" => handleClassifyGpuErrors j
  | .str "check_launch_limits" => handleCheckLaunchLimits j
  | .str "hazard_assumptions" => handleHazardAssumptions j
  | .str "parse_clang_abi" => liftEx (handleParseClangAbi j)
  | .str "check_clang_vs_air_abi" => liftEx (handleCheckClangVsAirAbi j)
  | .str "auto_harness" => liftEx (handleAutoHarness j)
  | .str "fc_matrix" => liftEx (handleFcMatrix j)
  | .str op => pure (errJson s!"hazardext: unknown op '{op}'")
  | other => pure (errJson s!"hazardext: op must be a string, got {other.compress}")

/-- Persistent newline-delimited JSON-RPC loop (zero `partial def`). -/
def main : IO UInt32 :=
  runJsonLoopIO handleRequest (onParseErr := notJsonErr)

end AIRLean.Cmd.HazardExtCmd
