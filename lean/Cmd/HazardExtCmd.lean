import Lean.Data.Json
import AIRLean.JsonUtil
import AIRLean.Rec.Codec
import AIRLean.Hazard.TraceExtract
import AIRLean.Verdict.ClangAbiParse
import AIRLean.Verdict.AutoHarness
import Cmd.JsonRpc

/-! Persistent compiled JSON-RPC dispatcher for hazard trace extraction, Clang ABI, and auto-harness. Total. -/

namespace AIRLean.Cmd.HazardExtCmd

open Lean AIRLean.JsonUtil
open AIRLean.Cmd.JsonRpc (errJson jArrMap liftEx notJsonErr okJson optOf runJsonLoopIO)
open AIRLean.Hazard.Ivs AIRLean.Hazard.FrameRing AIRLean.Hazard.TraceExtract
open AIRLean.Verdict.AbiLayout AIRLean.Verdict.ClangAbiParse AIRLean.Verdict.AutoHarness

private def expect {α : Type} (p : Json → Option α) (ty : String) (v : Json) : Except String α :=
  match p v with | some x => pure x | none => throw s!"expected {ty}, got {v.compress}"
private def optField {α : Type} (p : Json → Option α) (ty : String) (j : Json) (k : String) : Except String (Option α) :=
  optOf (jGet j k) (expect p ty)
private def fieldD {α : Type} (p : Json → Option α) (ty : String) (j : Json) (k : String) (d : α) : Except String α :=
  (·.getD d) <$> optField p ty j k

private def parseNat := expect asNat? "non-negative integer"
private def parseStr := expect asStr? "string"
private def natD := fieldD asNat? "non-negative integer"
private def optNatField := optField asNat? "non-negative integer"
private def boolD := fieldD asBool? "bool"
private def strD := fieldD asStr? "string"
private def arrField (j : Json) (k : String) : Except String (List Json) := fieldD asArr? "array" j k []

private def parseNatKeyMap {α : Type} (keyErr objErr : String)
    (parseVal : String → Nat → Json → Except String α) : Json → Except String (List (Nat × α))
  | .null => pure []
  | .obj o => o.toList.mapM fun (k, v) => do
      let some n := k.toNat? | throw s!"{keyErr}, got '{k}'"
      pure (n, ← parseVal k n v)
  | v => throw s!"{objErr}, got {v.compress}"

private def parseIvList : Json → Except String (List Iv)
  | .null => pure []
  | .arr a => a.toList.mapM fun
      | .arr #[aJ, bJ] => do pure (← parseNat aJ, ← parseNat bJ)
      | item@(.obj _) => do pure (← parseNat (jGet item "lo"), ← parseNat (jGet item "hi"))
      | v => throw s!"expected interval [lo, hi], got {v.compress}"
  | v => throw s!"expected interval list, got {v.compress}"

private def parseOpUidIvsMap : Json → Except String (List (Nat × List (Nat × List Iv))) :=
  parseNatKeyMap "expected numeric op key" "expected object mapping op_n -> uid -> intervals" fun _ _ uidMapJ =>
    match uidMapJ with
    | .obj _ => parseNatKeyMap "expected numeric uid key" "expected object mapping uid -> intervals" (fun _ _ => parseIvList) uidMapJ
    | v => throw s!"expected object mapping uid -> intervals, got {v.compress}"

private def parseStrMapNatKey : Json → Except String (List (Nat × String)) :=
  parseNatKeyMap "expected numeric key" "expected object" fun _ _ => parseStr

private def parseDim3Field (j : Json) (k : String) (d : Nat × Nat × Nat) : Except String (Nat × Nat × Nat) :=
  match jGet j k with
  | .null => pure d
  | .arr a => do match ← a.toList.mapM parseNat with
      | [x] => pure (x, 1, 1) | [x, y] => pure (x, y, 1) | [x, y, z] => pure (x, y, z)
      | _ => throw s!"{k}: expected 1..3 non-negative integers"
  | v => throw s!"{k}: expected array, got {v.compress}"

private def loadTraceFromReq (j : Json) : Except String ParsedTrace :=
  match jGet j "jsonl" with
  | .str s => parseTraceJsonl s
  | .null => match jGet j "events" with
      | .arr a => pure (parseTraceEvents a.toList)
      | .null => pure ParsedTrace.empty
      | v => throw s!"events: expected array, got {v.compress}"
  | v => throw s!"jsonl: expected string, got {v.compress}"

private def loadTraceFromFileOrReq (j : Json) (requirePath : Bool) : IO (Except String ParsedTrace) := do
  match jGet j "path" with
  | .str p => try pure (parseTraceJsonl (← IO.FS.readFile p)) catch e => pure (.error s!"cannot read '{p}': {e}")
  | .null => pure (if requirePath then .error "missing required string 'path'" else loadTraceFromReq j)
  | v => pure (.error s!"path: expected string, got {v.compress}")

private def withTrace (mode : Option Bool) (run : ParsedTrace → Json → Except String Json) (j : Json) : IO Json :=
  match mode with
  | none => liftEx (loadTraceFromReq j >>= fun tr => run tr j)
  | some reqPath => do match ← loadTraceFromFileOrReq j reqPath with | .error e => pure (errJson e) | .ok tr => liftEx (run tr j)

private def fmtIvs (ivs : List Iv) : String :=
  String.intercalate ", " ((ivs.take 8).map fun (a, b) => s!"[{a}, {b})")

private def mkFinding (kind tier kernel address message : String) (details : List (String × Json))
    (obsKey : String) (obsVal : Json) : Json :=
  Json.mkObj [("kind", .str kind), ("tier", .str tier), ("kernel", .str kernel), ("address", .str address),
    ("message", .str message), ("details", Json.mkObj details), ("obs", Json.mkObj [(obsKey, obsVal)])]

private def runExtractRemanence (trace : ParsedTrace) (j : Json) : Except String Json := do
  let writtenByOp ← parseOpUidIvsMap (jGet j "written_by_op")
  let readByOp ← parseOpUidIvsMap (jGet j "read_by_op")
  let uninitUids ← (← arrField j "uninit_uids").mapM parseNat
  let exactOps : Option (List Nat) ← match jGet j "exact_ops" with
    | .null => pure none | .arr a => some <$> a.toList.mapM parseNat
    | v => throw s!"exact_ops: expected array or null, got {v.compress}"
  let kernelByOp ← parseStrMapNatKey (jGet j "kernel_by_op")
  let obs := extractRemanence trace writtenByOp readByOp uninitUids exactOps
  let findings := obs.filter (!·.remainingDirty.isEmpty) |>.map fun ob =>
    mkFinding ob.kind (tierStr ob.tier) ((kernelByOp.lookup ob.consumerOpN).getD s!"<op {ob.consumerOpN}>")
      s!"uid:{ob.consumerUid} {fmtIvs ob.remainingDirty}"
      s!"{ob.kind} at op {ob.consumerOpN}: {ivsByteCount ob.remainingDirty} unwritten/remanent byte(s) in uid {ob.consumerUid}"
      [("source", .str "hazard-remanence"), ("consumer_op_n", .num ob.consumerOpN), ("consumer_uid", .num ob.consumerUid),
       ("dirty_bytes", .num (ivsByteCount ob.remainingDirty)), ("indirect_size", jOptNat ob.indirectSize),
       ("exact_chain", .bool ob.exactChain), ("proven_origin", .bool ob.provenOrigin)]
      "remanence" (remanenceObligationToJson ob)
  pure <| okJson [("count", .num obs.length), ("obligations", jArrMap obs remanenceObligationToJson), ("findings", .arr findings.toArray)]

private def syncEdgeKinds : List (String × SyncEdgeKind) := [
  ("completion_handler", .completionHandler), ("completionHandler", .completionHandler),
  ("wait_until_completed", .waitUntilCompleted), ("waitUntilCompleted", .waitUntilCompleted),
  ("semaphore_signal_wait", .semaphoreSignalWait), ("semaphoreSignalWait", .semaphoreSignalWait),
  ("shared_event", .sharedEvent), ("sharedEvent", .sharedEvent)]

private def parseSyncEdgeJson (j : Json) : Except String SyncEdge := do
  let ks ← strD j "kind" "waitUntilCompleted"
  let some kind := syncEdgeKinds.lookup ks | throw s!"unknown sync edge kind '{ks}'"
  pure { srcCb := ← parseNat (jGet j "src_cb"), dstCb := ← parseNat (jGet j "dst_cb"), kind, verified := ← boolD j "verified" true }

private def parseFrameSlotJson (j : Json) : Except String FrameSlotUse := do
  pure { frameIdx := ← parseNat (jGet j "frame_idx"), ringSize := ← parseNat (jGet j "ring_size"),
         cbId := ← parseNat (jGet j "cb_id"), bufUid := ← parseNat (jGet j "buf_uid"),
         presentEpoch := ← natD j "present_epoch" 0, gpuReadIvs := ← parseIvList (jGet j "gpu_read_ivs"),
         cpuWriteIvs := ← parseIvList (jGet j "cpu_write_ivs"), isCpuWrite := ← boolD j "is_cpu_write" true }

private def parseCpuByteDiffJson (j : Json) : Except String CpuByteDiff := do
  pure { byteOff := ← parseNat (jGet j "byte_off"), cpuPreVal := UInt8.ofNat (← parseNat (jGet j "cpu_pre_val")),
         cpuPostVal := UInt8.ofNat (← parseNat (jGet j "cpu_post_val")), exactGpuRead := ← boolD j "exact_gpu_read" true }

private def parseDiffsByKey (j : Json) (slots : List FrameSlotUse) : Except String (List ((Nat × Nat) × List CpuByteDiff)) := do
  let direct ← (← arrField j "diffs_by_key").mapM fun item => do
    pure ((← parseNat (jGet item "cb_id"), ← parseNat (jGet item "buf_uid")), ← (← arrField item "diffs").mapM parseCpuByteDiffJson)
  let fromSnaps ← (← arrField j "pre_post_bytes").mapM fun item => do
    let (cbId, bufUid) := (← parseNat (jGet item "cb_id"), ← parseNat (jGet item "buf_uid"))
    let (pre, post) := (← AIRLean.Rec.Codec.base64 (← parseStr (jGet item "pre_b64")), ← AIRLean.Rec.Codec.base64 (← parseStr (jGet item "post_b64")))
    let (exactGpu, maxD) := (← boolD item "exact_gpu_read" true, ← natD item "max_diffs" 64)
    let matching := slots.filter fun s => s.cbId == cbId && s.bufUid == bufUid
    let (gpuRuns, cpuRuns) := (matching.flatMap (·.gpuReadIvs), matching.flatMap (·.cpuWriteIvs))
    let diffs := if gpuRuns.isEmpty && cpuRuns.isEmpty
      then computeCpuByteDiffs pre post [(0, min pre.size post.size)] none exactGpu maxD
      else computeCpuByteDiffs pre post (if gpuRuns.isEmpty then cpuRuns else gpuRuns) (if cpuRuns.isEmpty then none else some cpuRuns) exactGpu maxD
    pure ((cbId, bufUid), diffs)
  pure (direct ++ fromSnaps)

private def runExtractFrameRing (trace : ParsedTrace) (j : Json) : Except String Json := do
  let slots := trace.frameSlots ++ (← (← arrField j "slots").mapM parseFrameSlotJson)
  let extraEdges ← (← arrField j "extra_edges").mapM parseSyncEdgeJson
  let diffsByKey ← parseDiffsByKey j slots
  let kern ← strD j "kernel" "<frame-ring>"
  let (syncEdges, obs) := (extractSyncEdges trace extraEdges, extractFrameRing trace slots extraEdges diffsByKey)
  let findings := obs.filter (!·.overlapRanges.isEmpty) |>.map fun ob =>
    let slot := if ob.oldUse.ringSize > 0 then ringSlot ob.oldUse.frameIdx ob.oldUse.ringSize else 0
    let hasDiff := ob.byteDiffs.any fun d => d.exactGpuRead && d.cpuPreVal != d.cpuPostVal
    mkFinding "frame-ring-reuse" (tierStr ob.tier) kern s!"uid:{ob.oldUse.bufUid} slot:{slot} {fmtIvs ob.overlapRanges}"
      s!"frame-ring slot {slot}/{ob.oldUse.ringSize} uid {ob.oldUse.bufUid} reused cb {ob.oldUse.cbId} -> {ob.newUse.cbId}"
      [("source", .str "hazard-frame-ring"), ("buf_uid", .num ob.oldUse.bufUid), ("ring_size", .num ob.oldUse.ringSize),
       ("slot", .num slot), ("has_differing_byte", .bool hasDiff)]
      "frame_ring" (frameRingObligationToJson ob)
  pure <| okJson [("count", .num obs.length), ("sync_edges", jArrMap syncEdges syncEdgeToJson),
    ("obligations", jArrMap obs frameRingObligationToJson), ("findings", .arr findings.toArray)]

private def handleClassifyGpuErrors (j : Json) : IO Json :=
  if jGet j "jsonl" == .null && jGet j "events" == .null && jGet j "path" == .null && jGet j "cb" != .null then
    liftEx do
      let cls := classifyGpuError (← natD j "cb" 0) (← optNatField j "code") (← strD j "domain" "MTLCommandBufferErrorDomain") (← natD j "later_ops" 0)
      pure <| okJson [("classification", gpuErrorClassToJson cls), ("tier", .str (tierStr cls.tier)),
        ("error_class", .str cls.errorClass), ("program_caused", .bool cls.programCaused), ("domain_ok", .bool cls.domainOk)]
  else withTrace (some false) (fun trace j => do
    let errs := extractGpuErrors trace (← parseStrMapNatKey (jGet j "kernel_by_seq"))
    pure <| okJson [("count", .num errs.length), ("errors", jArrMap errs gpuErrorRecordToJson)]) j

private def parseLaunchInputJson (j : Json) (defaultTgLimit : Nat) : Except String LaunchCheckInput := do
  let tpt ← parseDim3Field j (if jGet j "tpt" == .null then "threadgroup" else "tpt") (1, 1, 1)
  pure { kernel := ← strD j "kernel" "", seq := ← natD j "seq" 0, opN := ← natD j "op_n" 0, tpt,
         maxThreads := ← natD j "max_threads" 0, grid := ← parseDim3Field j "grid" (1, 1, 1),
         dispatchKind := ← strD j "dispatch_kind" "threads", staticTg := ← natD j "static_tg" 0,
         dynamicTg := ← optNatField j "dynamic_tg", tgLimit := ← natD j "tg_limit" defaultTgLimit }

private def violationsResp (vs : List LaunchViolation) : Json :=
  Json.mkObj [("ok", .bool vs.isEmpty), ("count", .num vs.length), ("violations", jArrMap vs launchViolationToJson)]

private def handleCheckLaunchLimits (j : Json) : IO Json := do
  let tgWorks := jNat j "tg_works" AIRLean.HazardRules.tgWorks
  if jGet j "launches" != .null then
    liftEx do pure (violationsResp ((← (← arrField j "launches").mapM (parseLaunchInputJson · tgWorks)).flatMap checkLaunchLimits))
  else if jGet j "jsonl" != .null || jGet j "events" != .null || jGet j "path" != .null then
    withTrace (some false) (fun trace _ => pure (violationsResp (extractLaunchViolations trace tgWorks))) j
  else liftEx do pure (violationsResp (checkLaunchLimits (← parseLaunchInputJson j tgWorks)))

private def handleHazardAssumptions : Json → IO Json :=
  withTrace (some false) fun trace j => do
    let summary := buildHazardAssumptions trace (← strD j "gpu_family" "") (← strD j "macos" "") (← strD j "macos_build" "") (← strD j "gpu" "")
    pure <| okJson [("summary", hazardAssumptionsToJson summary), ("constants", hardwareAssumptionConstantsJson)]

private def handleParseClangAbi (j : Json) : Except String Json := do
  let structs := parseClangLayout (← parseStr (jGet j "dump_text")) (← boolD j "in_bits" true)
  pure <| okJson [("count", .num structs.length), ("structs", Json.mkObj (structs.map fun hs => (hs.name, hostStructToJson hs))),
    ("struct_list", jArrMap structs hostStructToJson)]

private def parseAirFieldJson (j : Json) : Except String AirFieldLayout := do
  let size ← parseNat (jGet j "size")
  pure { index := ← natD j "index" 0, offset := ← parseNat (jGet j "offset"), size, align := ← natD j "align" 1, alloc := ← natD j "alloc" size }

private def parseAirStructJson (j : Json) : Except String AirStructLayout := do
  let size ← parseNat (jGet j "size")
  pure { name := ← strD j "name" "", fields := ← (← arrField j "fields").mapM parseAirFieldJson,
         size, align := ← natD j "align" 1, alloc := ← natD j "alloc" size, packed := ← boolD j "packed" false }

private def parseMslFieldsJson (j : Json) : Except String (List (String × String)) := do
  (← arrField j "msl_fields").mapM fun
    | .arr #[fnJ, ftJ] => do pure (← parseStr fnJ, ← parseStr ftJ)
    | item@(.obj _) => do pure (← strD item "name" "", ← parseStr (jGet item "type"))
    | v => throw s!"msl_fields entry must be [name, type] or object, got {v.compress}"

private def handleCheckClangVsAirAbi (j : Json) : Except String Json := do
  let (inBits, tierOverride) := (← boolD j "in_bits" true, ← optField asStr? "string" j "tier_override")
  let air : AirStructLayout ←
    if jGet j "air" != .null then parseAirStructJson (jGet j "air")
    else if jGet j "msl_fields" != .null then computeMslStructLayout (← strD j "struct_name" "") (← parseMslFieldsJson j) (← boolD j "packed" false)
    else throw "check_clang_vs_air_abi requires either 'air' or 'msl_fields'"
  let (host, mismatches) ←
    if jGet j "dump_text" != .null then checkClangVsAirAbi (← parseStr (jGet j "dump_text")) air inBits
    else if jGet j "host_schema" != .null then let hs ← extractHostFromSchema (jGet j "host_schema"); pure (hs, checkStructAbi hs air)
    else throw "check_clang_vs_air_abi requires either 'dump_text' or 'host_schema'"
  let mTier := tierOverride.getD "definite"
  pure <| Json.mkObj [("ok", .bool mismatches.isEmpty), ("tier", .str (if mismatches.isEmpty then "none" else mTier)),
    ("host", hostStructToJson host), ("air", airStructToJson air), ("mismatches", jArrMap mismatches (abiMismatchToJson host.name mTier))]

private def parseCustomFcMap : Json → Except String (List (Nat × List FcVal)) :=
  parseNatKeyMap "custom_values key must be non-negative int" "custom_values: expected object" fun k idx v =>
    match v with
    | .arr a => do
        let vals ← a.toList.mapM fun x => match parseFcValJson? x with | some fv => pure fv | none => throw s!"unsupported custom FC value: {x.compress}"
        if vals.isEmpty then throw s!"empty value domain for function_constant({idx})"
        pure vals
    | other => throw s!"custom_values[{k}]: expected array, got {other.compress}"

private def parseHarnessConfig (j : Json) : Except String HarnessConfig := do
  pure { file := ← strD j "file" "", kernel := ← strD j "kernel" "", grid := ← parseDim3Field j "grid" (64, 1, 1),
         threadgroup := ← parseDim3Field j "threadgroup" (32, 1, 1), dispatchKind := ← strD j "dispatch_kind" "threads",
         defaultElems := ← natD j "default_elems" 256, fill := ← strD j "fill" "arange",
         fastMath := ← boolD j "fast_math" true, std := ← optField asStr? "string" j "std" }

private def kmetaOf (j : Json) : AirKernelMeta :=
  parseAirKernelMetaJson (match jGet j "kernel_info" with | .null => j | ki => ki)

private def handleAutoHarness (j : Json) : Except String Json := do
  pure <| okJson [("spec", synthLaunchSpecToJson (synthesizeAutoSpec (← parseHarnessConfig j) (kmetaOf j) none))]

private def handleFcMatrix (j : Json) : Except String Json := do
  let maxComb ← natD j "max_combinations" 64
  if maxComb < 1 then throw s!"max_combinations must be >= 1, got {maxComb}"
  let kmeta := kmetaOf j
  let matrix := buildFcMatrix kmeta.functionConstants (← parseCustomFcMap (jGet j "custom_values")) maxComb
  let base : List (String × Json) := [("count", .num matrix.length), ("matrix", jArrMap matrix fcAssignToJson)]
  if jGet j "kernel" != .null then
    let cfg ← parseHarnessConfig j
    pure <| okJson (base ++ [("specs", jArrMap matrix fun assign => synthLaunchSpecToJson (synthesizeAutoSpec cfg kmeta (some assign)))])
  else pure <| okJson base

private def opTable : List (String × (Json → IO Json)) := [
  ("extract_remanence", withTrace none runExtractRemanence),
  ("extract_remanence_file", withTrace (some true) runExtractRemanence),
  ("extract_frame_ring", withTrace none runExtractFrameRing),
  ("extract_frame_ring_file", withTrace (some true) runExtractFrameRing),
  ("classify_gpu_errors", handleClassifyGpuErrors),
  ("check_launch_limits", handleCheckLaunchLimits),
  ("hazard_assumptions", handleHazardAssumptions),
  ("parse_clang_abi", fun j => liftEx (handleParseClangAbi j)),
  ("check_clang_vs_air_abi", fun j => liftEx (handleCheckClangVsAirAbi j)),
  ("auto_harness", fun j => liftEx (handleAutoHarness j)),
  ("fc_matrix", fun j => liftEx (handleFcMatrix j))]

def supportedOps : List String := "ping" :: opTable.map Prod.fst

def handleRequest (j : Json) : IO Json :=
  match jGet j "op" with
  | .str "ping" => pure <| okJson [("op", .str "ping"), ("version", .num 1), ("ops", jStrArr supportedOps)]
  | .str op => match opTable.lookup op with | some h => h j | none => pure (errJson s!"hazardext: unknown op '{op}'")
  | other => pure (errJson s!"hazardext: op must be a string, got {other.compress}")

def main : IO UInt32 := runJsonLoopIO handleRequest (onParseErr := notJsonErr)

end AIRLean.Cmd.HazardExtCmd
