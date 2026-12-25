import Lean.Data.Json
import AIRLean.Verdict.JsonLax
import AIRLean.Verdict.Py
import AIRLean.Rec.Codec
import AIRLean.Hazard.TraceExtract
import AIRLean.Verdict.ClangAbiParse
import AIRLean.Verdict.AutoHarness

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
open AIRLean.Verdict (get get? int? truthy)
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

private def errJson (msg : String) : Json :=
  Json.mkObj [("ok", .bool false), ("error", .str msg)]

private def parseNat (j : Json) : Except String Nat :=
  match int? j with
  | some i => if i ≥ 0 then pure i.toNat else throw s!"expected non-negative integer, got {i}"
  | none => throw s!"expected integer, got {j.compress}"

private def parseBool (j : Json) : Except String Bool :=
  match j with
  | .bool b => pure b
  | v => throw s!"expected bool, got {v.compress}"

private def parseStr (j : Json) : Except String String :=
  match j with
  | .str s => pure s
  | v => throw s!"expected string, got {v.compress}"

private def natD (j : Json) (k : String) (d : Nat) : Except String Nat :=
  match get j k with
  | .null => pure d
  | v => parseNat v

private def optNatField (j : Json) (k : String) : Except String (Option Nat) :=
  match get j k with
  | .null => pure none
  | v => some <$> parseNat v

private def boolD (j : Json) (k : String) (d : Bool) : Except String Bool :=
  match get j k with
  | .null => pure d
  | v => parseBool v

private def strD (j : Json) (k : String) (d : String) : Except String String :=
  match get j k with
  | .null => pure d
  | v => parseStr v

private def arrField (j : Json) (k : String) : Except String (List Json) :=
  match get j k with
  | .arr a => pure a.toList
  | .null => pure []
  | v => throw s!"{k}: expected array, got {v.compress}"

private def parseIvList (j : Json) : Except String (List Iv) :=
  match j with
  | .null => pure []
  | .arr a => a.toList.mapM fun item =>
    match item with
    | .arr #[aJ, bJ] => do pure (← parseNat aJ, ← parseNat bJ)
    | .obj _ => do pure (← parseNat (get item "lo"), ← parseNat (get item "hi"))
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
  match get j k with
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
  match get j "jsonl" with
  | .str s => parseTraceJsonl s
  | .null =>
    match get j "events" with
    | .arr a => pure (parseTraceEvents a.toList)
    | .null => pure ParsedTrace.empty
    | v => throw s!"events: expected array, got {v.compress}"
  | v => throw s!"jsonl: expected string, got {v.compress}"

private def loadTraceFromFileOrReq (j : Json) (requirePath : Bool) : IO (Except String ParsedTrace) := do
  match get j "path" with
  | .str p =>
    try
      let txt ← IO.FS.readFile p
      pure (parseTraceJsonl txt)
    catch e =>
      pure (.error s!"cannot read '{p}': {e}")
  | .null =>
    if requirePath then pure (.error "missing required string 'path'")
    else pure (loadTraceFromReq j)
  | v => pure (.error s!"path: expected string, got {v.compress}")

/-! ## Handler 1 & 2: `extract_remanence` / `extract_remanence_file` -/

private def runExtractRemanence (trace : ParsedTrace) (j : Json) : Except String Json := do
  let writtenByOp ← parseOpUidIvsMap (get j "written_by_op")
  let readByOp ← parseOpUidIvsMap (get j "read_by_op")
  let uninitUids ← (← arrField j "uninit_uids").mapM parseNat
  let exactOps : Option (List Nat) ← match get j "exact_ops" with
    | .null => pure none
    | .arr a => some <$> a.toList.mapM parseNat
    | v => throw s!"exact_ops: expected array or null, got {v.compress}"
  let kernelByOp ← parseStrMapNatKey (get j "kernel_by_op")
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
        ("indirect_size", match ob.indirectSize with | some sz => .num sz | none => .null),
        ("exact_chain", .bool ob.exactChain),
        ("proven_origin", .bool ob.provenOrigin)
      ]),
      ("obs", Json.mkObj [("remanence", remanenceObligationToJson ob)])
    ]
  pure <| Json.mkObj [
    ("ok", .bool true),
    ("count", .num obs.length),
    ("obligations", .arr (obs.map remanenceObligationToJson).toArray),
    ("findings", .arr findings.toArray)
  ]

/-! ## Handler 3 & 4: `extract_frame_ring` / `extract_frame_ring_file` -/

private def parseSyncEdgeJson (j : Json) : Except String SyncEdge := do
  let srcCb ← parseNat (get j "src_cb")
  let dstCb ← parseNat (get j "dst_cb")
  let kind : SyncEdgeKind ← match ← strD j "kind" "waitUntilCompleted" with
    | "completion_handler" | "completionHandler" => pure .completionHandler
    | "wait_until_completed" | "waitUntilCompleted" => pure .waitUntilCompleted
    | "semaphore_signal_wait" | "semaphoreSignalWait" => pure .semaphoreSignalWait
    | "shared_event" | "sharedEvent" => pure .sharedEvent
    | other => throw s!"unknown sync edge kind '{other}'"
  let verified ← boolD j "verified" true
  pure { srcCb, dstCb, kind, verified }

private def parseFrameSlotJson (j : Json) : Except String FrameSlotUse := do
  let frameIdx ← parseNat (get j "frame_idx")
  let ringSize ← parseNat (get j "ring_size")
  let cbId ← parseNat (get j "cb_id")
  let bufUid ← parseNat (get j "buf_uid")
  let presentEpoch ← natD j "present_epoch" 0
  let gpuReadIvs ← parseIvList (get j "gpu_read_ivs")
  let cpuWriteIvs ← parseIvList (get j "cpu_write_ivs")
  let isCpuWrite ← boolD j "is_cpu_write" true
  pure { frameIdx, ringSize, cbId, bufUid, presentEpoch, gpuReadIvs, cpuWriteIvs, isCpuWrite }

private def parseCpuByteDiffJson (j : Json) : Except String CpuByteDiff := do
  pure {
    byteOff := ← parseNat (get j "byte_off")
    cpuPreVal := UInt8.ofNat (← parseNat (get j "cpu_pre_val"))
    cpuPostVal := UInt8.ofNat (← parseNat (get j "cpu_post_val"))
    exactGpuRead := ← boolD j "exact_gpu_read" true
  }

private def parseDiffsByKey (j : Json) (slots : List FrameSlotUse) :
    Except String (List ((Nat × Nat) × List CpuByteDiff)) := do
  let direct ← (← arrField j "diffs_by_key").mapM fun item => do
    let cbId ← parseNat (get item "cb_id")
    let bufUid ← parseNat (get item "buf_uid")
    let diffs ← (← arrField item "diffs").mapM parseCpuByteDiffJson
    pure ((cbId, bufUid), diffs)
  let fromSnaps ← (← arrField j "pre_post_bytes").mapM fun item => do
    let cbId ← parseNat (get item "cb_id")
    let bufUid ← parseNat (get item "buf_uid")
    let preB64 ← parseStr (get item "pre_b64")
    let postB64 ← parseStr (get item "post_b64")
    let pre ← AIRLean.Rec.Codec.base64 preB64
    let post ← AIRLean.Rec.Codec.base64 postB64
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
  pure <| Json.mkObj [
    ("ok", .bool true),
    ("count", .num obs.length),
    ("sync_edges", .arr (syncEdges.map syncEdgeToJson).toArray),
    ("obligations", .arr (obs.map frameRingObligationToJson).toArray),
    ("findings", .arr findings.toArray)
  ]

/-! ## Handler 5: `classify_gpu_errors` -/

private def handleClassifyGpuErrors (j : Json) : IO Json := do
  -- Support direct single classification ({cb, code, domain, later_ops}) or trace mode
  if get j "jsonl" == .null && get j "events" == .null && get j "path" == .null && get j "cb" != .null then
    let r : Except String Json := do
      let cb ← natD j "cb" 0
      let code ← optNatField j "code"
      let domain ← strD j "domain" "MTLCommandBufferErrorDomain"
      let laterOps ← natD j "later_ops" 0
      let cls := classifyGpuError cb code domain laterOps
      pure <| Json.mkObj [
        ("ok", .bool true),
        ("classification", gpuErrorClassToJson cls),
        ("tier", .str (tierStr cls.tier)),
        ("error_class", .str cls.errorClass),
        ("program_caused", .bool cls.programCaused),
        ("domain_ok", .bool cls.domainOk)
      ]
    pure (match r with | .ok ans => ans | .error e => errJson e)
  else
    match ← loadTraceFromFileOrReq j false with
    | .error e => pure (errJson e)
    | .ok trace =>
      let r : Except String Json := do
        let kmap ← parseStrMapNatKey (get j "kernel_by_seq")
        let errs := extractGpuErrors trace kmap
        pure <| Json.mkObj [
          ("ok", .bool true),
          ("count", .num errs.length),
          ("errors", .arr (errs.map gpuErrorRecordToJson).toArray)
        ]
      pure (match r with | .ok ans => ans | .error e => errJson e)

/-! ## Handler 6: `check_launch_limits` -/

private def parseLaunchInputJson (j : Json) (defaultTgLimit : Nat) : Except String LaunchCheckInput := do
  let kernel ← strD j "kernel" ""
  let seq ← natD j "seq" 0
  let opN ← natD j "op_n" 0
  let tpt ← match get j "tpt" with
    | .null => parseDim3Field j "threadgroup" (1, 1, 1)
    | _ => parseDim3Field j "tpt" (1, 1, 1)
  let maxThreads ← natD j "max_threads" 0
  let grid ← parseDim3Field j "grid" (1, 1, 1)
  let dispatchKind ← strD j "dispatch_kind" "threads"
  let staticTg ← natD j "static_tg" 0
  let dynamicTg ← optNatField j "dynamic_tg"
  let tgLimit ← natD j "tg_limit" defaultTgLimit
  pure { kernel, seq, opN, tpt, maxThreads, grid, dispatchKind, staticTg, dynamicTg, tgLimit }

private def handleCheckLaunchLimits (j : Json) : IO Json := do
  let tgWorks := match jNatField? (get j "tg_works") with
    | some n => n
    | none => AIRLean.HazardRules.tgWorks
  if get j "launches" != .null then
    let r : Except String Json := do
      let items ← (← arrField j "launches").mapM (parseLaunchInputJson · tgWorks)
      let vs := items.flatMap checkLaunchLimits
      pure <| Json.mkObj [
        ("ok", .bool vs.isEmpty),
        ("count", .num vs.length),
        ("violations", .arr (vs.map launchViolationToJson).toArray)
      ]
    pure (match r with | .ok ans => ans | .error e => errJson e)
  else if get j "jsonl" != .null || get j "events" != .null || get j "path" != .null then
    match ← loadTraceFromFileOrReq j false with
    | .error e => pure (errJson e)
    | .ok trace =>
      let vs := extractLaunchViolations trace tgWorks
      pure <| Json.mkObj [
        ("ok", .bool vs.isEmpty),
        ("count", .num vs.length),
        ("violations", .arr (vs.map launchViolationToJson).toArray)
      ]
  else
    let r : Except String Json := do
      let inp ← parseLaunchInputJson j tgWorks
      let vs := checkLaunchLimits inp
      pure <| Json.mkObj [
        ("ok", .bool vs.isEmpty),
        ("count", .num vs.length),
        ("violations", .arr (vs.map launchViolationToJson).toArray)
      ]
    pure (match r with | .ok ans => ans | .error e => errJson e)
where
  jNatField? (v : Json) : Option Nat :=
    match int? v with
    | some i => if i ≥ 0 then some i.toNat else none
    | none => none

/-! ## Handler 7: `hazard_assumptions` -/

private def handleHazardAssumptions (j : Json) : IO Json := do
  match ← loadTraceFromFileOrReq j false with
  | .error e => pure (errJson e)
  | .ok trace =>
    let r : Except String Json := do
      let fam ← strD j "gpu_family" ""
      let os ← strD j "macos" ""
      let bld ← strD j "macos_build" ""
      let gpu ← strD j "gpu" ""
      let summary := buildHazardAssumptions trace fam os bld gpu
      pure <| Json.mkObj [
        ("ok", .bool true),
        ("summary", hazardAssumptionsToJson summary),
        ("constants", hardwareAssumptionConstantsJson)
      ]
    pure (match r with | .ok ans => ans | .error e => errJson e)

/-! ## Handler 8 & 9: `parse_clang_abi` & `check_clang_vs_air_abi` -/

private def handleParseClangAbi (j : Json) : Except String Json := do
  let dumpText ← parseStr (get j "dump_text")
  let inBits ← boolD j "in_bits" true
  let structs := parseClangLayout dumpText inBits
  let mapObj := Json.mkObj (structs.map fun hs => (hs.name, hostStructToJson hs))
  pure <| Json.mkObj [
    ("ok", .bool true),
    ("count", .num structs.length),
    ("structs", mapObj),
    ("struct_list", .arr (structs.map hostStructToJson).toArray)
  ]

private def parseAirFieldJson (j : Json) : Except String AirFieldLayout := do
  let index ← natD j "index" 0
  let offset ← parseNat (get j "offset")
  let size ← parseNat (get j "size")
  let align ← natD j "align" 1
  let alloc ← natD j "alloc" size
  pure { index, offset, size, align, alloc }

private def parseAirStructJson (j : Json) : Except String AirStructLayout := do
  let name ← strD j "name" ""
  let fields ← (← arrField j "fields").mapM parseAirFieldJson
  let size ← parseNat (get j "size")
  let align ← natD j "align" 1
  let alloc ← natD j "alloc" size
  let packed ← boolD j "packed" false
  pure { name, fields, size, align, alloc, packed }

private def parseMslFieldsJson (j : Json) : Except String (List (String × String)) := do
  (← arrField j "msl_fields").mapM fun item =>
    match item with
    | .arr #[fnJ, ftJ] => do pure (← parseStr fnJ, ← parseStr ftJ)
    | .obj _ => do pure (← strD item "name" "", ← parseStr (get item "type"))
    | v => throw s!"msl_fields entry must be [name, type] or object, got {v.compress}"

private def handleCheckClangVsAirAbi (j : Json) : Except String Json := do
  let inBits ← boolD j "in_bits" true
  let tierOverride ← match get j "tier_override" with
    | .str s => pure (some s)
    | .null => pure none
    | v => throw s!"tier_override: expected string or null, got {v.compress}"
  let air : AirStructLayout ←
    if get j "air" != .null then
      parseAirStructJson (get j "air")
    else if get j "msl_fields" != .null then
      let sname ← strD j "struct_name" ""
      let packed ← boolD j "packed" false
      let flds ← parseMslFieldsJson j
      computeMslStructLayout sname flds packed
    else
      throw "check_clang_vs_air_abi requires either 'air' or 'msl_fields'"
  let (host, mismatches) ←
    if get j "dump_text" != .null then
      let dumpText ← parseStr (get j "dump_text")
      checkClangVsAirAbi dumpText air inBits
    else if get j "host_schema" != .null then
      let hs ← extractHostFromSchema (get j "host_schema")
      pure (hs, checkStructAbi hs air)
    else
      throw "check_clang_vs_air_abi requires either 'dump_text' or 'host_schema'"
  let tier := match tierOverride with
    | some t => if mismatches.isEmpty then "none" else t
    | none => if mismatches.isEmpty then "none" else "definite"
  let mTier := tierOverride.getD "definite"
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
  let file ← strD j "file" ""
  let kernel ← strD j "kernel" ""
  let grid ← parseDim3Field j "grid" (64, 1, 1)
  let threadgroup ← parseDim3Field j "threadgroup" (32, 1, 1)
  let dispatchKind ← strD j "dispatch_kind" "threads"
  let defaultElems ← natD j "default_elems" 256
  let fill ← strD j "fill" "arange"
  let fastMath ← boolD j "fast_math" true
  let std ← match get j "std" with
    | .str s => pure (some s)
    | .null => pure none
    | v => throw s!"std: expected string or null, got {v.compress}"
  pure { file, kernel, grid, threadgroup, dispatchKind, defaultElems, fill, fastMath, std }

private def handleAutoHarness (j : Json) : Except String Json := do
  let cfg ← parseHarnessConfig j
  let kmeta := match get j "kernel_info" with
    | .null => parseAirKernelMetaJson j
    | ki => parseAirKernelMetaJson ki
  let spec := synthesizeAutoSpec cfg kmeta none
  pure <| Json.mkObj [
    ("ok", .bool true),
    ("spec", synthLaunchSpecToJson spec)
  ]

private def handleFcMatrix (j : Json) : Except String Json := do
  let maxComb ← natD j "max_combinations" 64
  if maxComb < 1 then
    throw s!"max_combinations must be >= 1, got {maxComb}"
  let kmeta := match get j "kernel_info" with
    | .null => parseAirKernelMetaJson j
    | ki => parseAirKernelMetaJson ki
  let custom ← parseCustomFcMap (get j "custom_values")
  let matrix := buildFcMatrix kmeta.functionConstants custom maxComb
  let matJson := matrix.map fcAssignToJson
  let base : List (String × Json) := [
    ("ok", .bool true),
    ("count", .num matrix.length),
    ("matrix", .arr matJson.toArray)
  ]
  if get j "kernel" != .null then
    let cfg ← parseHarnessConfig j
    let specs := matrix.map fun assign =>
      synthLaunchSpecToJson (synthesizeAutoSpec cfg kmeta (some assign))
    pure <| Json.mkObj (base ++ [("specs", .arr specs.toArray)])
  else
    pure <| Json.mkObj base

/-! ## Top-Level Dispatcher & Persistent JSON-RPC Loop -/

/-- Handle one JSON-RPC request object and return the JSON response. -/
def handleRequest (j : Json) : IO Json := do
  match get j "op" with
  | .str "ping" =>
    pure <| Json.mkObj [
      ("ok", .bool true),
      ("op", .str "ping"),
      ("version", .num 1),
      ("ops", .arr (supportedOps.map Json.str).toArray)
    ]
  | .str "extract_remanence" =>
    match loadTraceFromReq j >>= fun tr => runExtractRemanence tr j with
    | .ok ans => pure ans
    | .error e => pure (errJson e)
  | .str "extract_remanence_file" =>
    match ← loadTraceFromFileOrReq j true with
    | .error e => pure (errJson e)
    | .ok tr =>
      match runExtractRemanence tr j with
      | .ok ans => pure ans
      | .error e => pure (errJson e)
  | .str "extract_frame_ring" =>
    match loadTraceFromReq j >>= fun tr => runExtractFrameRing tr j with
    | .ok ans => pure ans
    | .error e => pure (errJson e)
  | .str "extract_frame_ring_file" =>
    match ← loadTraceFromFileOrReq j true with
    | .error e => pure (errJson e)
    | .ok tr =>
      match runExtractFrameRing tr j with
      | .ok ans => pure ans
      | .error e => pure (errJson e)
  | .str "classify_gpu_errors" =>
    handleClassifyGpuErrors j
  | .str "check_launch_limits" =>
    handleCheckLaunchLimits j
  | .str "hazard_assumptions" =>
    handleHazardAssumptions j
  | .str "parse_clang_abi" =>
    match handleParseClangAbi j with
    | .ok ans => pure ans
    | .error e => pure (errJson e)
  | .str "check_clang_vs_air_abi" =>
    match handleCheckClangVsAirAbi j with
    | .ok ans => pure ans
    | .error e => pure (errJson e)
  | .str "auto_harness" =>
    match handleAutoHarness j with
    | .ok ans => pure ans
    | .error e => pure (errJson e)
  | .str "fc_matrix" =>
    match handleFcMatrix j with
    | .ok ans => pure ans
    | .error e => pure (errJson e)
  | .str op =>
    pure (errJson s!"hazardext: unknown op '{op}'")
  | other =>
    pure (errJson s!"hazardext: op must be a string, got {other.compress}")

/-- Persistent newline-delimited JSON-RPC loop (zero `partial def`). -/
def main : IO UInt32 := do
  let inp ← IO.getStdin
  let out ← IO.getStdout
  while true do
    let line ← inp.getLine
    if line.isEmpty then
      break
    let t := line.trimAscii.toString
    unless t.isEmpty do
      let res ← match AIRLean.Verdict.JsonLax.parse t with
        | .ok j => handleRequest j
        | .error e => pure (errJson s!"not JSON: {e}")
      out.putStrLn res.compress
      out.flush
  return 0

end AIRLean.Cmd.HazardExtCmd
