import Lean.Data.Json
import AIRLean.JsonUtil
import Cmd.ReportCmd
import Cmd.EngineCmd
import Cmd.RecCmd
import Cmd.HazardExtCmd
import Cmd.ExplainPerfCmd
import Cmd.UtilCmd
import AIRLean.IR.Metallib
import AIRLean.Sem.Float
import AIRLean.Sem.PackedFloat
import AIRLean.Verdict.Assumptions
import AIRLean.Verdict.DiffCheck
import AIRLean.Verdict.Guards
import AIRLean.Verdict.HwProfiles
import AIRLean.Verdict.RuleIds
import AIRLean.Verdict.Seal
import AIRLean.Verdict.StopReasons
import AIRLean.Engine.ShardMerge
import AIRLean.Hazard.TraceExtract
import AIRLean.Native.CliArgs
import AIRLean.Native.RecReader
import AIRLean.Native.MetalHost
import AIRLean.Native.MetalToolchain
import AIRLean.Native.Pipeline
import AIRLean.Native.FuzzRunner
import AIRLean.Rec.Blobs
import AIRLean.Rec.Redact
import AIRLean.Report.ExplainCore
import AIRLean.Engine.InitGen
import Cmd.NativeChecks

/-! # Compiled Native Lean 4 Test Suites for Core 1–6, Metallib/HW, Verdict Contracts, and Native CLI -/

namespace AIRLean.Cmd.NativeSuiteWaves

open Lean AIRLean.JsonUtil

private abbrev jo := Json.mkObj
private def ja (xs : List Json) : Json := .arr xs.toArray
private def jIv (lo hi : Nat) : Json := jNatArr [lo, hi]
private def mkReq (op : String) (fs : List (String × Json) := []) : Json := jo (("op", .str op) :: fs)

private def jBoolEq (j : Json) (k : String) (v : Bool) : Bool := jBool? j k == some v
private def jNatEq (j : Json) (k : String) (v : Nat) : Bool := jNat? j k == some v
private def jArrLen (j : Json) (k : String) : Nat := (jArr j k).length
private def jArrHasStr (j : Json) (k : String) (s : String) : Bool := (jArr j k).contains (.str s)
private def hasSubstr (hay needle : String) : Bool := needle.isEmpty || (hay.splitOn needle).length > 1
private def isOk (r : Json) : Bool := jBoolEq r "ok" true
private def isFail (r : Json) : Bool := jBoolEq r "ok" false
private def tierIs (r : Json) (t : String) : Bool := jStr r "tier" == t

private abbrev RpcCase := String × List (String × Json) × (Json → Bool)

private def callPure (h : Json → Except String Json) (op : String) (fs : List (String × Json)) (p : Json → Bool) : Bool :=
  match h (mkReq op fs) with | .ok j => p j | .error _ => false

private def checkRpcSuite (h : Json → Except String Json) (cs : List RpcCase)
    (badReqs : List (String × List (String × Json)) := []) : Bool :=
  cs.all (fun (op, fs, p) => callPure h op fs p) &&
  badReqs.all fun (op, fs) => match h (mkReq op fs) with | .error _ => true | .ok _ => false

private def checkIOs (h : Json → IO Json) (cs : List RpcCase) : IO Bool := do
  let mut ok := true
  for (op, fs, p) in cs do
    if !p (← h (mkReq op fs)) then ok := false
  pure ok

-- 1. metallib-packed-hw
open AIRLean.Sem AIRLean.Verdict in
private def checkMetallibPackedHw (_ : Unit) : Bool :=
  let badBytes : ByteArray := ⟨#[0x00, 0x01, 0x02, 0x03]⟩
  let magicBytes : ByteArray := ⟨#[0x4d, 0x54, 0x4c, 0x42]⟩
  let mlibOk := !AIRLean.IR.Metallib.hasMagic badBytes && AIRLean.IR.Metallib.hasMagic magicBytes &&
    (AIRLean.IR.Metallib.parse badBytes).toOption.isNone && (AIRLean.IR.Metallib.parse magicBytes).toOption.isNone
  let packedChecks : List (UInt64 × UInt64) := [
    (PackedFloat.fp8E4M3ToF32 0x7F, PackedFloat.qnan32), (PackedFloat.fp8E4M3ToF32 0x38, 0x3F800000),
    (PackedFloat.fp8E5M2ToF32 0x7C, 0x7F800000), (PackedFloat.fp8E5M2ToF32 0x7D, PackedFloat.qnan32),
    (PackedFloat.fp4E2M1ToF32 0x02, 0x3F800000), (PackedFloat.fp4E2M1ToF32 0x0A, 0xBF800000),
    (PackedFloat.fp8UE8M0ToF32 0x7F, 0x3F800000), (PackedFloat.fp8UE8M0ToF32 0xFF, PackedFloat.qnan32)
  ]
  let ps := testedProfiles; let ids := ps.map (·.id)
  let hwOk := !ps.isEmpty && ids.eraseDups.length == ids.length &&
    [("Apple7", "M1"), ("Apple8", "M2"), ("Apple9", "M4"), ("Apple10", "M5"), ("Apple11", "M6")].all (fun (f, c) => ps.any fun p => p.family == f && hasSubstr p.chip c) &&
    ps.all (fun p => !p.id.isEmpty && p.simdWidth == 32 && p.maxThreads ≥ 1024 && p.tgMemoryWorks ≥ p.tgMemoryApiLimit &&
      p.verifiedRules.all (measuredRules.contains ·) && p.verifiedSources.all (measuredSources.contains ·) &&
      (!(p.naxCoopTensorLayoutVerified || p.naxConv2dLayoutVerified) || p.tensorNax)) &&
    buildTested "apple10" "27.3.1" "26c91" "Apple M5 Pro" &&
    buildTested "APPLE9" "27.2" "26b123" "Apple M4 Pro" &&
    !buildTested "Apple99" "99.0" "99Z99" "Apple M99"
  mlibOk && packedChecks.all (fun (a, b) => a == b) && hwOk

-- 2. core1-report
private def checkCore1 (_ : Unit) : Bool :=
  let sampleDoc := jo [("schema", .str "airlean-findings"), ("schema_version", .num 1), ("airlean_version", .str "2.0.0"), ("exit_code", .num 1),
    ("findings", ja [jo [("kind", .str "oob-write"), ("tier", .str "definite"), ("kernel", .str "vec_add"), ("line", .num 42),
      ("src", .str "kernels/vec.metal:17"), ("fingerprint", .str "deadbeef01234567"), ("message", .str "OOB write <slot> & byte 1024"),
      ("details", jo [("rule", .str "out-of-bounds"), ("source", .str "sem")])]]),
    ("coverage", jo [("launches", .num 1), ("full", .num 1)])]
  let baseAssump := jo [("k", jo [("A-MEM", .str "not_triggered")])]
  let curAssump := jo [("k", jo [("A-MEM", .str "violated")])]
  let docFs (extra : List (String × Json) := []) := ("doc", sampleDoc) :: extra
  checkRpcSuite AIRLean.Cmd.ReportCmd.handleRequestPure [
    ("ping", [], fun r => isOk r && jStr r "engine" == "airlean-report" && jArrLen r "ops" == 12),
    ("render_sarif", docFs, fun r => isOk r && jStr (jGet r "sarif") "version" == "2.1.0" && hasSubstr (jStr r "output") "oob-write"),
    ("render_junit", docFs, fun r => isOk r && hasSubstr (jStr r "output") "<testsuites" && hasSubstr (jStr r "output") "&lt;slot&gt;" && hasSubstr (jStr r "output") "&amp;"),
    ("render_github", docFs, fun r => isOk r && hasSubstr (jStr r "output") "::error"),
    ("render_markdown", docFs, fun r => isOk r && hasSubstr (jStr r "output") "vec_add"),
    ("render_xcode", docFs, fun r => isOk r && hasSubstr (jStr r "output") "error:"),
    ("render_html", docFs, fun r => isOk r && hasSubstr (jStr r "output") "<!DOCTYPE html>" && hasSubstr (jStr r "output") "&lt;slot&gt;"),
    ("render_suppress_toml", docFs [("reason", .str "known")], fun r => isOk r && hasSubstr (jStr r "output") "[[suppress]]" && hasSubstr (jStr r "output") "deadbeef01234567"),
    ("assumptions_diff", [("baseline", baseAssump), ("current", baseAssump)], fun r => isOk r && jBoolEq (jGet r "result") "regressed" false),
    ("assumptions_diff", [("baseline", baseAssump), ("current", curAssump)], fun r => isOk r && jBoolEq (jGet r "result") "regressed" true && jArrLen (jGet r "result") "violated" == 1),
    ("diagnostics", [("recording", jo [])], isOk),
    ("diagnostics", [("recording", jo [("dispatches", ja [jo [("seq", .num 0), ("kernel", .str "z"), ("grid", jNatArr [0, 1, 1]), ("tptg", jNatArr [32, 1, 1])]])])], fun r => isOk r && jArrLen (jGet r "result") "diagnostics" ≥ 1),
    ("report_lint", docFs [("report", .str "Found 0 CONFIRMED and 1 DEFINITE finding in vec_add.")], fun r => isOk r && jNatEq r "error_count" 0),
    ("report_lint", docFs [("report", .str "Found 5 CONFIRMED findings.")], fun r => isFail r && jArrLen r "errors" ≥ 1)
  ] [("render_sarif", []), ("no_such_report_op", [])]

-- 3. core2-engine
private def checkCore2 (_ : Unit) : Bool :=
  let mkShard (idx launches : Nat) (tier : String) := jo [
    ("shard", jo [("index", .num idx), ("total", .num 2)]),
    ("findings", ja [jo [("kind", .str "oob-read"), ("tier", .str tier), ("kernel", .str "k1"), ("line", .num 10), ("rule", .str "out-of-bounds")]]),
    ("coverage", jo [("launches", .num launches), ("full", .num launches)])]
  let tomlOk := "strict = true\nmax-steps = 50\n"
  let mkSamp (st : Bool) := [("grid", jNatArr [256, 64, 1]), ("tg", jNatArr [32, 16, 1]), ("budget", .num 8), ("structural", .bool st)]
  let ef1 := jo [("tier", .str "definite"), ("kind", .str "oob-write"), ("kernel", .str "k"), ("rule", .str "out-of-bounds"), ("line", .num 12), ("src", .str ("/" ++ "Users/dev/proj/k.metal:12"))]
  let ef2 := jo [("tier", .str "suspect"), ("kind", .str "race"), ("kernel", .str "k2"), ("rule", .str "race-threadgroup"), ("line", .num 20)]
  let fpOk := match AIRLean.Cmd.EngineCmd.handleRequestPure (mkReq "fingerprint_finding" [("finding", ef1)]),
      AIRLean.Cmd.EngineCmd.handleRequestPure (mkReq "fingerprint_finding" [("finding", jo [("tier", .str "definite"), ("kind", .str "oob-write"), ("kernel", .str "k"), ("line", .num 12), ("src", .str "/other/dir/k.metal:12")])]) with
    | .ok a, .ok b => isOk a && (jStr a "fingerprint").length == 16 && jStr a "fingerprint" == jStr b "fingerprint" && jStr a "place" == "k.metal:12"
    | _, _ => false
  checkRpcSuite AIRLean.Cmd.EngineCmd.handleRequestPure [
    ("ping", [], fun r => isOk r && jStr r "engine" == "airlean-engine-core"),
    ("shard_merge", [("reports", ja [mkShard 0 3 "definite", mkShard 1 2 "confirmed"])], fun r =>
      let rep := jGet r "report"; let sum := jGet rep "summary"
      isOk r && jNatEq rep "exit_code" 1 && jNatEq sum "total" 1 && jNatEq sum "confirmed" 1 && jBoolEq (jGet rep "shards") "complete" true),
    ("config_parse", [("text", .str tomlOk), ("defaults", jo [("strict", .bool false), ("timeout", .num 30)]), ("cli", jo [("max-steps", .num 10)])], fun r =>
      let m := jGet r "merged"; isOk r && jBoolEq m "strict" true && jNatEq m "max-steps" 10 && jNatEq m "timeout" 30),
    ("config_validate", [("text", .str tomlOk)], fun r => isOk r && jBoolEq r "valid" true),
    ("config_validate", [("text", .str "broken = [unterminated")], fun r => isOk r && jBoolEq r "valid" false && jArrLen r "errors" ≥ 1),
    ("sample_tgs", mkSamp false, fun r => isOk r && jArrLen r "tgs" ≤ 8 && jArrLen r "tgs" ≥ 1),
    ("sample_tgs", mkSamp true, fun r => isOk r && jArrLen r "tgs" ≤ 8 && jArrLen r "tgs" ≥ 1),
    ("group_findings", [("findings", ja [ef2, ef1])], fun r => isOk r && jNatEq r "total" 2 && jNatEq r "group_count" 2),
    ("apply_suppressions", [("findings", ja [ef1, ef2]), ("rules", ja [
      jo [("reason", .str "accepted"), ("kind", .str "oob-write"), ("kernel", .str "k"), ("expired", .bool false)],
      jo [("reason", .str "expired rule"), ("kind", .str "race"), ("expired", .bool true)]])], fun r => isOk r && jNatEq r "total" 2 && jNatEq r "suppressed_count" 1),
    ("telemetry_summary", [("records", ja [
      jo [("stage", .str "stage_b"), ("duration_us", .num 100), ("calls", .num 1), ("rss_bytes", .num 4096), ("stop_reason", .str "ok")],
      jo [("stage", .str "stage_b"), ("duration_us", .num 300), ("calls", .num 2), ("rss_bytes", .num 8192), ("stop_reason", .str "step limit")]])], fun r => isOk r && jNatEq (jGet r "summary") "total_calls" 3 && jNatEq (jGet r "summary") "peak_rss_bytes" 8192)
  ] [("bad_engine_op", [])] && fpOk

-- 4. core3-rec
private def checkCore3IO : IO Bool := do
  let mkRecLine (seq : Nat) (k := "vec_add") (g := "[64,1,1]") (t := "[32,1,1]") (dk := false) :=
    s!"\{\"seq\":{seq},\"pid\":101,\"epoch\":0,\"kernel\":\"{k}\",\"grid\":{g},\"threads_per_threadgroup\":{t}" ++ (if dk then ",\"dispatch_kind\":\"threads\"}\n" else "}\n")
  let jsonlClean := mkRecLine 0 (dk := true) ++ mkRecLine 1 "matmul" "[16,16,1]" "[8,8,1]" true ++ mkRecLine 2 (dk := true)
  let mkSeg (nm : String) (meta_ : Bool) (mt : Nat) (lat : Bool) := jo [("name", .str nm), ("has_exit_or_crash_meta", .bool meta_), ("mtime_ms", .num mt), ("is_latest", .bool lat)]
  let rpcOk ← checkIOs AIRLean.Cmd.RecCmd.handleRequest [
    ("ping", [], isOk),
    ("rec_validate", [("jsonl", .str jsonlClean)], fun r => jBoolEq r "valid" true && jBoolEq r "clean" true && jNatEq r "record_count" 3),
    ("rec_validate", [("jsonl", .str (mkRecLine 0 ++ mkRecLine 5))], fun r => jBoolEq r "valid" true && jBoolEq r "clean" false && jNatEq r "gap_count" 1),
    ("rec_validate", [("jsonl", .str (mkRecLine 0 ++ mkRecLine 0))], fun r => jBoolEq r "valid" false && jNatEq r "error_count" 1),
    ("rec_info", [("jsonl", .str jsonlClean), ("filter", jo [("kernel_pattern", .str "vec_add")])], fun r => isOk r && jNatEq r "filtered_count" 2),
    ("rec_kernels", [("jsonl", .str jsonlClean), ("top_n", .num 1)], fun r => isOk r && jNatEq r "launch_count" 3 && jNatEq r "unique_kernels" 2 && jArrLen r "kernels" == 1),
    ("stream_plan", [("now_ms", .num 1000), ("settle_ms", .num 250), ("max_pending", .num 1), ("segments", ja [mkSeg "seg0.jsonl" true 100 false, mkSeg "seg1.jsonl" true 200 false, mkSeg "seg2.jsonl" false 950 true])], fun r => isOk r && jArrLen r "to_process" == 1 && jArrLen r "to_drop" == 1 && jArrLen r "still_open" == 1),
    ("rec_redact", [("text", .str ("compiled /" ++ "Users/alice/secret/kernel.metal alongside /System/Library/Metal"))], fun r => let t := jStr r "redacted_text"; !hasSubstr t "alice" && hasSubstr t "/System/Library/Metal"),
    ("rec_redact", [("env", jo [("OPENAI_API_KEY", .str "sk-secret-123"), ("AUTH_TOKEN", .str "tok-999"), ("AIRLEAN_MODE", .str "strict")])], fun r => let e := jGet r "redacted_env"; jGet e "OPENAI_API_KEY" == .null && jGet e "AUTH_TOKEN" == .null),
    ("rec_redact", [("json", jo [("hostname", .str "alice-macbook.local"), ("path", .str ("/" ++ "Users/alice/proj/model.metallib")), ("gpu_family", .str "Apple10")])], fun r => let o := jGet r "redacted"; !hasSubstr (jStr o "hostname") "alice" && !hasSubstr (jStr o "path") "alice" && jStr o "gpu_family" == "Apple10"),
    ("unknown_rec_op", [], isFail)
  ]
  let fp16Sample : ByteArray := ⟨#[0x00, 0x3c, 0x01, 0x3c, 0x02, 0x3c, 0x7f]⟩
  let shuf2 := AIRLean.Rec.shuffle2 fp16Sample
  let codecOk := shuf2.data == #[0x00, 0x01, 0x02, 0x3c, 0x3c, 0x3c, 0x7f] &&
    (AIRLean.Rec.unshuffle2 shuf2).data == fp16Sample.data && (AIRLean.Rec.unshuffle2 (AIRLean.Rec.shuffle2 ByteArray.empty)).size == 0 &&
    (AIRLean.Rec.decodeUniform ⟨#[0x00]⟩ 65536).map (·.size) == some 65536 && (AIRLean.Rec.decodeUniform ⟨#[0x42]⟩ 4).map (·.data) == some #[0x42, 0x42, 0x42, 0x42] &&
    (AIRLean.Rec.decodeUniform ⟨#[0x00, 0x01]⟩ 4).isNone && (AIRLean.Rec.decodeUniform ByteArray.empty 4).isNone &&
    AIRLean.Rec.blobHeaderOk 0 4 && AIRLean.Rec.blobHeaderOk 0 5 && !AIRLean.Rec.blobHeaderOk 0 6 && !AIRLean.Rec.blobHeaderOk 2 0 &&
    (AIRLean.Rec.checkBlobRec "u" "t.blobs" { ofs := 28, n := 65536, sn := 1, kind := 0, codec := 5 }).isOk &&
    !(AIRLean.Rec.checkBlobRec "u" "t.blobs" { ofs := 28, n := 65536, sn := 2, kind := 0, codec := 5 }).isOk
  let tmpDir ← IO.FS.createTempDir
  let sealCorruptOk ← try
      let badSeal := (tmpDir / "bad_seal.jsonl").toString
      IO.FS.writeFile badSeal "{not valid json\n"
      pure !(← AIRLean.Verdict.Seal.readLogChecked badSeal).isOk
    finally
      try IO.FS.removeDirAll tmpDir catch _ => pure ()
  pure (rpcOk && codecOk && sealCorruptOk)

-- 5. core4-hazard-abi
private def checkCore4IO : IO Bool := do
  let mkSlot (frame cb : Nat) (ivKey : String) (isCpu? : Option Bool := none) :=
    jo ([("frame_idx", .num frame), ("ring_size", .num 2), ("cb_id", .num cb), ("buf_uid", .num 7), (ivKey, ja [jIv 0 16])] ++ jOptField "is_cpu_write" .bool isCpu?)
  let mkAbi (mslTy : String) := [("struct_name", .str "P"), ("msl_fields", ja [jStrArr ["v", mslTy]]), ("host_schema", jo [("name", .str "P"), ("fields", ja [jo [("name", .str "v"), ("type", .str "c_float3")]])])]
  let kInfo := jo [("max_work_group_size", .num 256), ("args", ja [jo [("kind", .str "buffer"), ("location", .num 0), ("address_space", .num 1), ("type_name", .str "device float*")]]),
    ("function_constants", ja [jo [("index", .num 0), ("type", .str "bool")], jo [("index", .num 1), ("type", .str "int")]])]
  checkIOs AIRLean.Cmd.HazardExtCmd.handleRequest [
    ("ping", [], isOk),
    ("check_launch_limits", [("kernel", .str "k"), ("tpt", jNatArr [256, 1, 1]), ("max_threads", .num 1024), ("grid", jNatArr [1024, 1, 1]), ("static_tg", .num 4096)], fun r => isOk r && jNatEq r "count" 0),
    ("check_launch_limits", [("kernel", .str "k"), ("tpt", jNatArr [2048, 1, 1]), ("max_threads", .num 1024), ("grid", jNatArr [1024, 1, 1]), ("static_tg", .num 80000), ("dynamic_tg", .num 0), ("tg_limit", .num 65536)], fun r => isFail r && jArrLen r "violations" ≥ 2),
    ("extract_remanence", [("events", ja [])], fun r => isOk r && jNatEq r "count" 0),
    ("extract_remanence", [("events", ja [jo [("ev", .str "buffer"), ("n", .num 1), ("uid", .num 10), ("len", .num 128)], jo [("ev", .str "dispatch"), ("n", .num 2), ("kernel", .str "read_k"), ("bufs", jNatArr [10])]]), ("uninit_uids", jNatArr [10]), ("read_by_op", jo [("2", jo [("10", ja [jIv 0 64])])]), ("kernel_by_op", jo [("2", .str "read_k")])], fun r => isOk r && jArrLen r "findings" ≥ 1),
    ("extract_frame_ring", [("slots", ja [mkSlot 0 1 "gpu_read_ivs"])], fun r => isOk r && jNatEq r "count" 0),
    ("extract_frame_ring", [("slots", ja [mkSlot 0 1 "gpu_read_ivs" (some false), mkSlot 2 2 "cpu_write_ivs" (some true)]), ("diffs_by_key", ja [jo [("cb_id", .num 2), ("buf_uid", .num 7), ("diffs", ja [jo [("byte_off", .num 0), ("cpu_pre_val", .num 1), ("cpu_post_val", .num 2)]])]])], fun r => isOk r && jArrLen r "findings" ≥ 1),
    ("classify_gpu_errors", [("cb", .num 1), ("code", .num 2), ("later_ops", .num 1)], fun r => isOk r && !tierIs r "definite"),
    ("classify_gpu_errors", [("cb", .num 2), ("code", .num 10), ("later_ops", .num 1)], fun r => isOk r && jBoolEq r "domain_ok" true),
    ("parse_clang_abi", [("dump_text", .str "Layout(struct Vec3Buf, size=128, align=32, fieldOffsets=[0, 32])"), ("in_bits", .bool true)], fun r => isOk r && jNatEq r "count" 1),
    ("check_clang_vs_air_abi", mkAbi "float3", fun r => isFail r && tierIs r "definite"),
    ("check_clang_vs_air_abi", mkAbi "packed_float3", fun r => isOk r && tierIs r "none"),
    ("auto_harness", [("file", .str "k.metal"), ("kernel", .str "saxpy"), ("grid", jNatArr [64, 1, 1]), ("threadgroup", jNatArr [512, 1, 1]), ("kernel_info", kInfo)], fun r => isOk r && jGet r "spec" != .null),
    ("fc_matrix", [("max_combinations", .num 4), ("kernel_info", kInfo)], fun r => isOk r && jArrLen r "matrix" ≥ 1 && jArrLen r "matrix" ≤ 4),
    ("bad_hazard_op", [], isFail)
  ]

-- 6. core5-explain-perf
private def checkCore5 (_ : Unit) : Bool :=
  let cpuIr := "target triple = \"arm64-apple-macosx15.0.0\"\ndefine dso_local void @add_k(ptr noundef %a, i32 noundef %idx) {\nentry:\n  %p = getelementptr inbounds float, ptr %a, i32 %idx\n  %v = load float, ptr %p, align 4\n  store float %v, ptr %p, align 4\n  ret void\n}\n"
  let mkTr (pc ln : Nat) (op ins : String) := jo [("pc", .num pc), ("line", .num ln), ("op", .str op), ("instruction", .str ins)]
  let irLines := jStrArr ["define void @k() {", "entry:", "  %v = load float, float* %p, align 4", "  ret void", "}"]
  let mkPerf (ns : Nat) := jo [("kind", .str "perf-time"), ("kernel", .str "gemm"), ("duration_ns", .num ns), ("launches", .num 1)]
  let recOld := mkPerf 1000
  checkRpcSuite AIRLean.Cmd.ExplainPerfCmd.handleRequestPure [
    ("ping", [], fun r => isOk r && jStr r "service" == "explain_perf"),
    ("normalize_cpu_ir", [("ir_text", .str cpuIr)], fun r => isOk r && jBoolEq r "valid" true && hasSubstr (jStr r "ir_text") "float"),
    ("explain_slice", [("kernel", .str "add_k"), ("trace", ja [mkTr 1 2 "add" "%unrelated = add i32 1, 2", mkTr 2 3 "gep" "%p = getelementptr float, float* %a, i32 %idx", mkTr 3 4 "barrier" "call void @air.wg.barrier(i32 2, i32 1)"]), ("target", mkTr 4 5 "load" "%v = load float, float* %p, align 4")], fun r => isOk r && jArrLen r "causal_slice" == 3 && hasSubstr (jStr r "plain_text") "add_k" && jGet r "explain_v1" != .null),
    ("patch_gen", [("lines", irLines), ("site", jo [("line", .num 3), ("kind", .str "barrier"), ("barrier_scope", .str "threadgroup")])], fun r => isOk r && hasSubstr (jStr r "unified_diff") "@air.wg.barrier"),
    ("patch_gen", [("lines", irLines), ("site", jo [("line", .num 3), ("kind", .str "guard"), ("index_reg", .str "%idx"), ("limit_val", .num 64), ("is_load", .bool true), ("res_reg", .str "%v")])], fun r => isOk r && hasSubstr (jStr r "unified_diff") "icmp ult"),
    ("patch_gen", [("lines", irLines), ("site", jo [("line", .num 99), ("kind", .str "barrier")])], isFail),
    ("perf_summary", [("records", ja [recOld])], fun r => isOk r && jNatEq (jGet r "summary") "total_launches" 1),
    ("perf_diff", [("old", ja [recOld]), ("new", ja [recOld])], fun r => isOk r && jNatEq (jGet r "diff") "regressions" 0 && jNatEq (jGet r "diff") "speedups" 0),
    ("perf_diff", [("old", ja [recOld]), ("new", ja [mkPerf 2000])], fun r => isOk r && jNatEq (jGet r "diff") "regressions" 1),
    ("perf_diff", [("old", ja [recOld]), ("new", ja [mkPerf 500])], fun r => isOk r && jNatEq (jGet r "diff") "speedups" 1)
  ] [("bad_ep_op", [])]

-- 7. core6-util
private def checkCore6 (_ : Unit) : Bool :=
  let srcIr := "define void @k(i32 %a, i32 %b) {\n  call void @air.wg.barrier(i32 2, i32 1)\n  %c = icmp ult i32 %a, %b\n  %d = add nuw i32 %a, 1\n  ret void\n}\n"
  let mkCk (lp fl : List (String × Json)) := AIRLean.Cmd.UtilCmd.handleRequestPure (mkReq "cache_key" [("kernel_name", .str "gemm"), ("air_sha256", .str "abc123"), ("launch_params", jo lp), ("flags", jo fl)])
  let ckA := mkCk [("grid", .str "64"), ("tg", .str "32")] [("a", .str "1"), ("b", .str "2")]
  let ckB := mkCk [("tg", .str "32"), ("grid", .str "64")] [("b", .str "2"), ("a", .str "1")]
  let cases : List RpcCase := [
    ("ping", [], fun r => isOk r && jBoolEq r "pong" true),
    ("init_detect", [("files", jStrArr ["pyproject.toml", "train.py"]), ("dependencies", jStrArr ["mlx"]), ("has_pytest", .bool true)], fun r => isOk r && jStr r "project_type" == "mlx"),
    ("init_detect", [("files", jStrArr ["kernels/gemm.metal"])], fun r => isOk r && jStr r "project_type" == "metal_standalone"),
    ("init_toml", [("project_type", .str "mlx")], fun r => isOk r && !(jStr r "toml").isEmpty),
    ("init_ci", [("project_type", .str "pytorch")], fun r => isOk r && hasSubstr (jStr r "yaml") "airlean"),
    ("mutate_gen", [("source", .str srcIr), ("max_mutants", .num 4)], fun r => isOk r && jArrLen r "mutants" ≥ 1 && jArrLen r "mutants" ≤ 4),
    ("mutate_classify", [("status", .str "refuted"), ("has_proof_refutation", .bool true)], fun r => jStr r "classification" == "killed_proof" && jBoolEq r "killed" true),
    ("mutate_classify", [("status", .str "build_error"), ("has_build_error", .bool true)], fun r => jStr r "classification" == "invalid_mutant" && jBoolEq r "killed" false),
    ("mutate_classify", [("status", .str "proved")], fun r => jStr r "classification" == "survived" && jBoolEq r "killed" false),
    ("cache_evict_plan", [("max_bytes", .num 100), ("entries", ja [jo [("key", .str "pinned_old"), ("size_bytes", .num 80), ("last_access_sec", .num 1), ("pinned", .bool true)], jo [("key", .str "evict_me"), ("size_bytes", .num 50), ("last_access_sec", .num 2), ("pinned", .bool false)]])], fun r => isOk r && jArrHasStr r "evict_keys" "evict_me" && jArrHasStr r "keep_keys" "pinned_old"),
    ("format_summary", [("full_launches", .num 4), ("total_launches", .num 5), ("size_bytes", .num 2048), ("build_findings_v1", .bool true)], fun r => isOk r && !(jStr r "summary").isEmpty && !(jStr r "size_text").isEmpty && jGet r "findings_v1" != .null),
    ("sanitize_text", [("text", .str "hi\u001b[31mred\u001b[0m"), ("markdown", .bool true)], fun r => isOk r && !hasSubstr (jStr r "sanitized") "\u001b"),
    ("unknown_util_op", [], isFail)
  ]
  cases.all (fun (op, fs, p) => p (AIRLean.Cmd.UtilCmd.handleRequestPure (mkReq op fs))) &&
    isOk ckA && jStr ckA "cache_key" == jStr ckB "cache_key" && !(jStr ckA "cache_key").isEmpty

-- 8. verdict-ruleids-seal
open AIRLean.Verdict AIRLean.Verdict.Seal AIRLean.Verdict.Assumptions AIRLean.Verdict.StopReasons in
private def checkVerdictContracts (_ : Unit) : Bool :=
  let claimDef : Claim := { source := "sem", kind := "oob-write", tier := Seal.DEFINITE, kernel := "vec_add", line := some 12, rule := "out-of-bounds", observed := "", hasThread := true, nonce := some "n1", dispatchKey := some "dk1" }
  let claimConf : Claim := { claimDef with tier := Seal.CONFIRMED, observed := "gpu-validation" }
  let recDef : Record := { decider := "airlean-check", source := "sem", kind := "oob-write", tier := Seal.DEFINITE, kernel := "vec_add", line := some 12, rule := "out-of-bounds", nonce := some "n1", dispatchKey := some "dk1" }
  let recConf : Record := { recDef with decider := "verdictcheck", source := "triage", tier := Seal.CONFIRMED, observed := "gpu-validation" }
  let sealCases : List (List Record × List Claim × Nat) := [
    ([], [claimDef], 1), ([recDef], [claimDef], 0), ([recConf], [claimConf], 0),
    ([{ recDef with line := none }], [claimDef], 1),
    ([{ recDef with rule := "" }], [claimDef], 1),
    ([{ recConf with tier := Seal.DEFINITE }], [claimConf], 1),
    ([{ recDef with nonce := some "wrong" }], [claimDef], 1),
    ([{ recDef with dispatchKey := some "wrong" }], [claimDef], 1),
    ([recDef], [claimDef, claimDef], 1), ([], [{ claimDef with tier := "suspect" }], 0)
  ]
  let sealOk := (allowed { claimDef with source := "forged-python-source" }).isEmpty &&
    sealCases.all (fun (rs, cs, n) => (verifySeals rs cs).length == n) &&
    Record.ofJson? recConf.toJson == some recConf &&
    !({ recDef with line := none }).matches claimDef &&
    !({ recDef with rule := "" }).matches claimDef
  let ids := ruleIdList
  let ruleOk := !ruleIds.isEmpty && ids.eraseDups.length == ids.length && ruleIds.all (fun (id, b) => !id.isEmpty && !b.isEmpty) &&
    measuredRules.all (ids.contains ·) && replayedRules.all (ids.contains ·)
  let assumpOk := registry.length == 22 && validIds.eraseDups.length == 22 &&
    ["A-MEM", "A-SIMD", "A-LLVM14"].all isKnown && !isKnown "A-NONEXISTENT" &&
    (lookup "A-MEM").isSome && (lookup "A-NONEXISTENT").isNone &&
    [(TriggerState.triggered, Json.bool true), (.notTriggered, .bool false), (.unknown, .null), (.violated, .str "violated")].all (fun (s, j) => s.toJson == j)
  let stopOk := StopReason.all.length == 20 && StopReason.all.all (fun r => StopReason.fromCode? r.code == some r) &&
    (StopReason.all.map StopReason.code).eraseDups.length == 20 &&
    !StopReason.ok.isResourceLimit && StopReason.timeLimit.isResourceLimit && StopReason.oom.isResourceLimit &&
    [("solver timeout", StopReason.solverTimeout), ("out of memory", .oom), ("step limit reached", .stepLimit),
     ("no AIR", .noAir), ("totally unrecognized crash", .interpreterError)].all (fun (s, e) => StopReason.fromLegacy s == e) &&
    CheckStatus.all.length == 5 && (CheckStatus.all.map CheckStatus.toString).eraseDups.length == 5 &&
    jStr (({ stageA := .passed, stageB := .failed } : ChecksMatrix).toJson) "stage_a" == "passed"
  ruleOk && sealOk && assumpOk && stopOk

-- 9. native-cli-pipeline
open AIRLean.Native.CliArgs AIRLean.Native.RecReader AIRLean.Native.MetalHost AIRLean.Native.MetalToolchain AIRLean.Native.Pipeline AIRLean.Cmd.NativeChecks in
private def checkNativeCli (_ : Unit) : Bool :=
  let cliOk (args : List String) (p : ParsedCmd → Bool) := match parseCliArgs args with | .ok c => p c | .error _ => false
  let cliPass := cliOk ["--help"] (·.showHelp) && cliOk ["--version"] (·.showVersion) &&
    cliOk ["analyze", "rec.jsonl", "--no-gpu", "--format=sarif", "--max-per-kernel", "5"] (fun c => c.cmdPath == ["analyze"] && c.hasFlag "no-gpu" && c.getFlag? "format" == some "sarif" && c.getFlagNat "max-per-kernel" == 5) &&
    cliOk ["rec", "validate", "r.jsonl"] (fun c => c.cmdPath == ["rec", "validate"] && c.positionals == ["r.jsonl"]) &&
    cliOk ["check", "--no-gpu", "--", "python", "app.py"] (fun c => c.cmdPath == ["check"] && c.hasFlag "no-gpu" && c.passthrough == ["python", "app.py"]) &&
    allContractCommands.all fun sc => (renderHelp sc.cmdPath).startsWith "usage: "
  let mkDisp (k : String) (seq : Nat) := s!"\{\"kernel\":\"{k}\",\"seq\":{seq},\"pid\":1,\"epoch\":0,\"grid\":[64,1,1],\"threads_per_threadgroup\":[64,1,1],\"buffers\":[]}"
  let (ds, metas, marks, warns) := parseRecordingText (String.intercalate "\n" [
    "{\"record\":\"meta\",\"phase\":\"start\",\"pid\":1,\"epoch\":0}",
    "{\"phase\":\"mark\",\"label\":\"m1\",\"seq\":1,\"pid\":1,\"epoch\":0}", mkDisp "k_keep" 2, mkDisp "k_skip" 3])
  let kept := filterDispatches ds marks { skipKernels := ["k_skip"] }
  let fDef : PipelineFinding := { tier := .definite, kind := "oob-write", kernel := "k", message := "oob" }
  let fInBounds : PipelineFinding := {
    tier := .definite, kind := "oob-write", kernel := "k", rule := "out-of-bounds", line := 10,
    message := "fake in-bounds oob", source := "sem",
    thread := some (Lean.Json.arr #[Lean.Json.arr #[0, 0, 0], Lean.Json.arr #[0, 0, 0]]),
    details := Lean.Json.mkObj [("source", .str "sem"), ("rule", .str "out-of-bounds"),
      ("offset", .num 0), ("bytes", .num 4), ("size", .num 16)] }
  let (fGated, gNote?) := applyVerdictGate false none "" fInBounds
  let (unsealedOut, unsealedNotes) := enforceSeals [] [fDef]
  let goodSeal : AIRLean.Verdict.Seal.Record := {
    decider := "airlean-check", source := "sem", kind := "oob-write", tier := "definite",
    kernel := "k", line := some 10, rule := "out-of-bounds" }
  let fRealOob : PipelineFinding := {
    tier := .definite, kind := "oob-write", kernel := "k", rule := "out-of-bounds", line := 10,
    message := "oob", source := "sem",
    thread := some (Lean.Json.arr #[Lean.Json.arr #[0, 0, 0], Lean.Json.arr #[0, 0, 0]]),
    details := Lean.Json.mkObj [("source", .str "sem"), ("rule", .str "out-of-bounds"),
      ("offset", .num 20), ("bytes", .num 4), ("size", .num 16)] }
  let (sealedOut, sealedNotes) := enforceSeals [goodSeal] [fRealOob]
  let fSusp : PipelineFinding := { tier := .suspect, kind := "oob-read", kernel := "k", message := "maybe" }
  let fakeRes : PipelineResult := { recording := "r.jsonl", status := .clean, exitCode := 0, findings := [fSusp] }
  let txtHidden := renderPipelineText fakeRes false
  let txtShown := renderPipelineText fakeRes true
  let gateSealOk :=
    fGated.tier == .suspect && gNote?.isSome &&
    (unsealedOut.head?.map (·.tier)) == some .suspect && !unsealedNotes.isEmpty &&
    (sealedOut.head?.map (·.tier)) == some .definite && sealedNotes.isEmpty &&
    decideReplayStageStatus true false 0 1 0 == .notRun &&
    decideReplayStageStatus true false 1 2 0 == .incomplete &&
    decideReplayStageStatus true false 1 1 1 == .incomplete &&
    decideReplayStageStatus true false 1 1 0 == .passed &&
    decideReplayStageStatus true true 1 1 0 == .failed &&
    decideEvalStageStatus false false false false == .notRequested &&
    decideEvalStageStatus true false false false == .notRun &&
    decideEvalStageStatus true false true true == .incomplete &&
    decideEvalStageStatus true false true false == .passed &&
    decideEvalStageStatus true true true false == .failed &&
    decideInterDispatchStatus false false false false false == .notRequested &&
    decideInterDispatchStatus true false false true true == .notRun &&
    decideInterDispatchStatus true false true false true == .incomplete &&
    decideInterDispatchStatus true false true true false == .incomplete &&
    decideInterDispatchStatus true false true true true == .passed &&
    decideInterDispatchStatus true true false false false == .failed &&
    (txtHidden.splitOn "[SUSPECT]").length == 1 && (txtHidden.splitOn "suspect finding(s) hidden").length >= 2 &&
    (txtShown.splitOn "[SUSPECT]").length >= 2
  let hostJsonOk :=
    (parseHostJsonStdout "{\"ok\":true}").isOk &&
    (parseHostJsonStdout "target stdout noise\n{\"ok\":true,\"exit_code\":0}\n").isOk &&
    !(parseHostJsonStdout "{\"ok\":true}\ntrailing garbage").isOk &&
    !(parseHostJsonStdout "not json at all").isOk
  let fuzzReqBad := "id=1 op=torch.grad_hardtanh dt=float32 x=3ff0000000000000 g=3ff0000000000000 lo=bff0000000000000 hi=3ff0000000000000 gpu=3ff0000000000000 ref=0000000000000000"
  let fuzzReqGood := "id=1 op=torch.grad_hardtanh dt=float32 x=3ff0000000000000 g=3ff0000000000000 lo=bff0000000000000 hi=3ff0000000000000 gpu=0000000000000000 ref=0000000000000000"
  let fuzzEvFull := Lean.Json.mkObj [("kind", .str "exact"), ("dtype", .str "float32"), ("reps", .num 3), ("cpu", .str "pass"), ("fresh", .str "REPRODUCED")]
  let fuzzEvNoFresh := Lean.Json.mkObj [("kind", .str "exact"), ("dtype", .str "float32"), ("reps", .num 3), ("cpu", .str "pass"), ("fresh", .str "NOT_REPRODUCED")]
  let fuzzOk :=
    (AIRLean.Native.FuzzRunner.judgeFuzzCandidate fuzzReqBad fuzzReqGood fuzzEvFull).1 == .confirmed &&
    (AIRLean.Native.FuzzRunner.judgeFuzzCandidate fuzzReqBad fuzzReqGood fuzzEvNoFresh).1 == .suspect &&
    (AIRLean.Native.FuzzRunner.judgeFuzzCandidate fuzzReqGood fuzzReqGood fuzzEvFull).1 == .suspect &&
    (AIRLean.Native.FuzzRunner.generateFuzzBuffer 0 0 64 1 false).size == 64 &&
    (AIRLean.Native.FuzzRunner.generateFuzzBuffer 0 0 64 1 false == AIRLean.Native.FuzzRunner.generateFuzzBuffer 0 0 64 1 false)
  let mkTestDisp (bufs : Array AIRLean.Rec.Binding) (fxs : Array (Option AIRLean.Rec.Fixup) := #[]) : AIRLean.Rec.Dispatch := {
    pid := 1, epoch := 0, seq := 0, kernel := "k", libraryKind := "source", libraryPath := none,
    source := none, dispatchKind := "threads", grid := #[1, 1, 1], tpt := #[1, 1, 1],
    commandBuffer := 0, origin := "direct", buffers := bufs, resources := #[],
    bytesArgs := #[], fixupTargets := #[], fixups := fxs, indirectArgs := none
  }
  let bGood : AIRLean.Rec.Binding := {
    index := 0, length := 16, offset := 0, bufferId := "b0", valid := true,
    data := some (.bytes (ByteArray.mk (Array.replicate 16 0))) }
  let bStale : AIRLean.Rec.Binding := { bGood with valid := false }
  let bOffNoBefore : AIRLean.Rec.Binding := { bGood with offset := 16, before := none }
  let bOffWithBefore : AIRLean.Rec.Binding := {
    bGood with offset := 16, before := some (.bytes (ByteArray.mk (Array.replicate 16 0))) }
  let fxResolved : AIRLean.Rec.Fixup := { inBytes := false, index := 0, offset := 0, target := "b0", targetOffset := 0 }
  let fxMissing : AIRLean.Rec.Fixup := { inBytes := false, index := 0, offset := 0, target := "missing", targetOffset := 0 }
  let replayExactOk :=
    recordedReplayInputsExact (mkTestDisp #[bGood]) &&
    !recordedReplayInputsExact (mkTestDisp #[bStale]) &&
    !recordedReplayInputsExact (mkTestDisp #[bOffNoBefore]) &&
    recordedReplayInputsExact (mkTestDisp #[bOffWithBefore]) &&
    recordedReplayInputsExact (mkTestDisp #[bGood] #[some fxResolved]) &&
    !recordedReplayInputsExact (mkTestDisp #[bGood] #[some fxMissing]) &&
    !recordedReplayInputsExact (mkTestDisp #[bGood] #[none])
  let specRt : AIRLean.Native.MetalHost.ReplaySpec := {
    kernel := "k_fix",
    buffers := [{ index := 0, length := 16, allocLength := some 32, offset := 16, beforeFile := some "/tmp/b.bin" }],
    pointerFixups := [{ holderKind := "buffer", index := 0, offset := 0, targetIndex := 1, targetOffset := 8 }]
  }
  let specRoundtripOk := match AIRLean.Native.MetalHost.ReplaySpec.fromJson specRt.toJson with
    | .ok parsed =>
      parsed.pointerFixups == specRt.pointerFixups &&
      (parsed.buffers.head?.map (fun b => (b.offset, b.allocLength, b.beforeFile))) ==
        some (16, some 32, some "/tmp/b.bin")
    | .error _ => false
  let bogusReplayRejected :=
    !(replayStageBWitness default (mkTestDisp #[bGood]) (Lean.Json.mkObj []) (fun _ => { data := none, before := none })
      (Lean.Json.mkObj [("kind", .str "oob-write"), ("line", .num 1),
        ("thread", Lean.Json.arr #[Lean.Json.arr #[0, 0, 0], Lean.Json.arr #[0, 0, 0]]),
        ("fact", Lean.Json.mkObj [("rule", .str "out-of-bounds"), ("offset", .num 64),
          ("bytes", .num 4), ("size", .num 16), ("alloc", .str "buffer(0)")])])).1
  let fuzzGenuine : AIRLean.Verdict.Finding := {
    kind := "numeric", tier := "confirmed", kernel := "torch.grad_hardtanh", message := "m",
    origin := "", address := .null, thread := .null, otherThread := .null,
    details := jo [("source", .str "fuzz"), ("kind", .str "value"), ("reps", .num 3), ("cpu", .str "pass"),
      ("fresh", .str "REPRODUCED"), ("lean", ja [ja [.str "confirmed", .str "within"]]),
      ("missing", ja [])] }
  let fuzzNoFresh := { fuzzGenuine with details := fuzzGenuine.details.setObjVal! "fresh" (.str "NOT_REPRODUCED") }
  let fuzzNoReps := { fuzzGenuine with details := fuzzGenuine.details.setObjVal! "reps" (.num 1) }
  let fuzzReps4 := { fuzzGenuine with details := fuzzGenuine.details.setObjVal! "reps" (.num 4) }
  let fuzzNoMissing := { fuzzGenuine with details := jo [("source", .str "fuzz"), ("kind", .str "value"), ("reps", .num 3), ("cpu", .str "pass"), ("fresh", .str "REPRODUCED"), ("lean", ja [ja [.str "confirmed", .str "within"]])] }
  let fuzzBadKind := { fuzzGenuine with details := fuzzGenuine.details.setObjVal! "kind" (.str "tie") }
  let fuzzBadLean := { fuzzGenuine with details := fuzzGenuine.details.setObjVal! "fuzzcheck" (.str "confirmed") |>.setObjVal! "lean" (.arr #[]) }
  let fuzzGuardOk :=
    (AIRLean.Verdict.fuzzRule fuzzGenuine).isNone &&
    (AIRLean.Verdict.fuzzRule fuzzNoFresh).isSome &&
    (AIRLean.Verdict.fuzzRule fuzzNoReps).isSome &&
    (AIRLean.Verdict.fuzzRule fuzzReps4).isSome &&
    (AIRLean.Verdict.fuzzRule fuzzNoMissing).isSome &&
    (AIRLean.Verdict.fuzzRule fuzzBadKind).isSome &&
    (AIRLean.Verdict.fuzzRule fuzzBadLean).isSome
  let cliNoStealOk :=
    cliOk ["analyze", "--json", "rec.jsonl", "--kernel", "foo"] (fun c =>
      c.cmdPath == ["analyze"] && c.positionals == ["rec.jsonl"] &&
        c.getFlag? "json" == some "-" && c.getMultiFlag "kernel" == ["foo"]) &&
    cliOk ["verify", "--json", "cert1.json", "cert2.json"] (fun c =>
      c.cmdPath == ["verify"] && c.positionals == ["cert1.json", "cert2.json"] &&
        c.getFlag? "json" == some "-") &&
    cliOk ["verify", "--json=out.json", "cert1.json"] (fun c =>
      c.cmdPath == ["verify"] && c.positionals == ["cert1.json"] &&
        c.getFlag? "json" == some "out.json")
  let deepJson : Lean.Json := (List.range 140).foldl (fun acc _ => Lean.Json.arr #[acc]) (.str "secret")
  let redactDepthOk := AIRLean.Rec.Redact.redactJson {} deepJson ==
    ((List.range 128).foldl (fun acc _ => Lean.Json.arr #[acc]) (.str "<redacted:depth>"))
  let redactSecretsOk :=
    !hasSubstr (AIRLean.Rec.Redact.redactSecrets "Authorization: Bearer tok_secret_123") "tok_secret_123" &&
    !hasSubstr (AIRLean.Rec.Redact.redactSecrets "Authorization: Bearer\ttok_tab_456") "tok_tab_456" &&
    !hasSubstr (AIRLean.Rec.Redact.redactSecrets "Authorization: Bearer   tok_sp_789") "tok_sp_789" &&
    !hasSubstr (AIRLean.Rec.Redact.redactSecrets "Bearer Bearer tok_rep_000") "tok_rep_000" &&
    AIRLean.Rec.Redact.redactSecrets "<Bearer tok_ang_111>" == "<Bearer <redacted>>" &&
    AIRLean.Rec.Redact.redactSecrets "\"Bearer tok_bs_222\\\"" == "\"Bearer <redacted>\\\"" &&
    !hasSubstr (AIRLean.Rec.Redact.redactSecrets "https://alice:hunter2@example.com/path") "hunter2" &&
    !hasSubstr (AIRLean.Rec.Redact.redactSecrets "https://ghp_secret@github.com/org/repo") "ghp_secret" &&
    !hasSubstr (AIRLean.Rec.Redact.redactJson {} (jo [("Bearer tok_key", .str "v"), ("path", .str "https://tok_p@h.io/x"), ("env", jo [("NOTE", .str "Bearer tok_env")])])).compress "tok_"
  let strictTierOk :=
    AIRLean.Engine.ShardMerge.Tier.parseStrict? "confirmed" == some .confirmed &&
    AIRLean.Engine.ShardMerge.Tier.parseStrict? "confimed" == none &&
    AIRLean.Verdict.DiffCheck.Tier.parseStrict? "definite" == some .definite &&
    AIRLean.Verdict.DiffCheck.Tier.parseStrict? "definit" == none
  let pipeRes : PipelineResult := {
    recording := "r.jsonl", status := .clean, exitCode := 0, findings := [fSusp],
    toolFailures := ["tf1"], untrusted := ["u1"], shard? := some (2, 4) }
  let pipeJson := pipeRes.toJson
  let shardParsed := AIRLean.Engine.ShardMerge.ShardReport.fromJson pipeJson
  let schemaCompatOk :=
    (match pipeJson.getObjVal? "schema_version" with | .ok (.num 1) => true | _ => false) &&
    (match pipeJson.getObjVal? "shard" with
     | .ok s => jNat? s "index" == some 2 && jNat? s "total" == some 4
     | .error _ => false) &&
    (AIRLean.Verdict.DiffCheck.FindingsDoc.ofJson pipeJson).isOk &&
    shardParsed.shardIndex == 1 && shardParsed.shardTotal == 4 &&
    shardParsed.toolFailures == ["tf1"] && shardParsed.untrusted == ["u1"] &&
    !(AIRLean.Engine.ShardMerge.ShardReport.fromJsonChecked (jo [])).isOk &&
    !(AIRLean.Engine.ShardMerge.ShardReport.fromJsonChecked (jo [("schema", .str "airlean-findings"), ("findings", .arr #[]), ("coverage", jo []), ("shard", jo [("index", .num 0), ("total", .num 2)])])).isOk
  let camelOptsJson := jo [
    ("fastMathEnabled", .bool false), ("languageVersion", .num 0x30001),
    ("languageVersionStr", .str "3.1"), ("preserveInvariance", .bool true),
    ("preprocessorMacros", jo [("MY_FLAG", .num 1)])]
  let (camelSpec?, camelExact) := compileOptionsOfJsonMap camelOptsJson
  let (camelFlags, camelFlagsOk) := compileOptionsToFlagsChecked camelSpec?
  let badMacroJson := jo [("preprocessorMacros", jo [("1BAD", .num 1)])]
  let badMacroValJson := jo [("preprocessorMacros", jo [("OK_KEY", .str "a\nb")])]
  let compileOptsOk :=
    camelExact && camelFlagsOk &&
    camelFlags.contains "-fno-fast-math" &&
    camelFlags.contains "-std=metal3.1" &&
    camelFlags.contains "-fpreserve-invariance" &&
    camelFlags.contains "-DMY_FLAG=1" &&
    !(compileOptionsOfJsonMap badMacroJson).2 &&
    !(compileOptionsOfJsonMap badMacroValJson).2 &&
    normalizeLanguageVersion? "3.1" == some "metal3.1" &&
    normalizeLanguageVersion? "macos-metal3.2" == some "metal3.2" &&
    normalizeLanguageVersion? "bogus" == none
  let initSwiftInfo := AIRLean.Engine.InitGen.detectProjectInfo { files := ["Package.swift", "k.metal"] }
  let initToml := AIRLean.Engine.InitGen.renderAirleanToml initSwiftInfo
  let initCi := AIRLean.Engine.InitGen.renderCiYaml initSwiftInfo
  let initGenOk :=
    hasSubstr initCi "runs-on: macos-15" && !hasSubstr initCi "macos-26" &&
    hasSubstr initCi "qwopqwop200/AIRLean@v2" && !hasSubstr initCi "@v1" &&
    !hasSubstr initCi "docs/xcode.md" && hasSubstr initCi "docs/usage.md" &&
    !hasSubstr initToml "threadgroups = \"all\"" && !hasSubstr initToml "watch-interval"
  let mkTarHdr (name : String) (tf : UInt8) (sz : Nat) : ByteArray := Id.run do
    let mut blk := ByteArray.mk (Array.replicate 512 0)
    let nb := name.toUTF8
    for i in [0:min 100 nb.size] do blk := blk.set! i (nb.get! i)
    let szOct := String.ofList (Nat.toDigits 8 sz)
    let szPad := String.ofList (List.replicate (11 - min 11 szOct.length) '0') ++ szOct
    let sb := szPad.toUTF8
    for i in [0:min 11 sb.size] do blk := blk.set! (124 + i) (sb.get! i)
    blk := blk.set! 156 tf
    for i in [0:8] do blk := blk.set! (148 + i) 0x20
    let csum := (List.range 512).foldl (fun acc i => acc + (blk.get! i).toNat) 0
    let csOct := String.ofList (Nat.toDigits 8 csum)
    let csPad := String.ofList (List.replicate (6 - min 6 csOct.length) '0') ++ csOct
    let cb := csPad.toUTF8
    for i in [0:min 6 cb.size] do blk := blk.set! (148 + i) (cb.get! i)
    blk := blk.set! 154 0
    blk := blk.set! 155 0x20
    return blk
  let sparseTar := mkTarHdr "bomb.bin" 0x53 0 ++ ByteArray.mk (Array.replicate 1024 0)
  let paxBody := "22 GNU.sparse.major=1\n".toUTF8
  let paxPad := ByteArray.mk (Array.replicate (512 - paxBody.size) 0)
  let paxTar := mkTarHdr "PaxHeaders/f" 0x78 paxBody.size ++ paxBody ++ paxPad ++ ByteArray.mk (Array.replicate 1024 0)
  -- PAX size= forward desync: header claims 0 bytes, PAX overrides to 512 bytes of zeros followed by a hidden symlink header
  let mkPaxRec (kv : String) : ByteArray := Id.run do
    let line := kv ++ "\n"
    let mut ln := line.length + 2
    while (s!"{ln} {line}").toUTF8.size != ln do ln := (s!"{ln} {line}").toUTF8.size
    return (s!"{ln} {line}").toUTF8
  let paxFwdBody := mkPaxRec "size=512"
  let paxFwdPad := ByteArray.mk (Array.replicate (512 - paxFwdBody.size) 0)
  let fakeLinkHdr := mkTarHdr "evil_link" 0x32 0
  let paxFwdTar := mkTarHdr "PaxHeaders/fwd" 0x78 paxFwdBody.size ++ paxFwdBody ++ paxFwdPad ++
    mkTarHdr "real.bin" 0x30 0 ++ ByteArray.mk (Array.replicate 512 0) ++ fakeLinkHdr ++
    ByteArray.mk (Array.replicate 1024 0)
  -- PAX size= inverse desync: header claims 512 bytes, PAX overrides to 0 bytes so the next 512-byte block is a disallowed link header
  let paxInvBody := mkPaxRec "size=0"
  let paxInvPad := ByteArray.mk (Array.replicate (512 - paxInvBody.size) 0)
  let paxInvTar := mkTarHdr "PaxHeaders/inv" 0x78 paxInvBody.size ++ paxInvBody ++ paxInvPad ++
    mkTarHdr "real.bin" 0x30 512 ++ fakeLinkHdr ++ ByteArray.mk (Array.replicate 1024 0)
  -- Trailing non-zero block hidden after an EOF zero block
  let trailingNonZeroTar := mkTarHdr "ok.bin" 0x30 0 ++ ByteArray.mk (Array.replicate 512 0) ++
    mkTarHdr "hidden.bin" 0x32 0 ++ ByteArray.mk (Array.replicate 1024 0)
  let tarValidateOk :=
    !(validateTarHeaders sparseTar (256 * 1024 * 1024) 100).isOk &&
    !(validateTarHeaders paxTar (256 * 1024 * 1024) 100).isOk &&
    !(validateTarHeaders paxFwdTar (256 * 1024 * 1024) 100).isOk &&
    !(validateTarHeaders paxInvTar (256 * 1024 * 1024) 100).isOk &&
    !(validateTarHeaders trailingNonZeroTar (256 * 1024 * 1024) 100).isOk
  -- Round 5 tar checks: SCHILY.realsize, SCHILY.sparse.*, backslash/control PAX path, leading-NUL octal, global 'g' size=, non-zero dir sizes
  let mkPaxTar (tf : UInt8) (kv : String) (tail : ByteArray := ByteArray.mk (Array.replicate 1024 0)) : ByteArray :=
    let body := mkPaxRec kv
    let pad := ByteArray.mk (Array.replicate ((512 - body.size % 512) % 512) 0)
    mkTarHdr "PaxHeaders/r5" tf body.size ++ body ++ pad ++ tail
  let leadingNulHdr : ByteArray := Id.run do
    let mut blk := ByteArray.mk (Array.replicate 512 0)
    let nb := "nul.bin".toUTF8
    for i in [0:nb.size] do blk := blk.set! i (nb.get! i)
    -- Leading NUL byte followed by ASCII octal digits '1' '0'
    blk := blk.set! 124 0
    blk := blk.set! 125 0x31
    blk := blk.set! 126 0x30
    blk := blk.set! 156 0x30
    for i in [0:8] do blk := blk.set! (148 + i) 0x20
    let csum := (List.range 512).foldl (fun acc i => acc + (blk.get! i).toNat) 0
    let csOct := String.ofList (Nat.toDigits 8 csum)
    let csPad := String.ofList (List.replicate (6 - min 6 csOct.length) '0') ++ csOct
    let cb := csPad.toUTF8
    for i in [0:min 6 cb.size] do blk := blk.set! (148 + i) (cb.get! i)
    blk := blk.set! 154 0; blk := blk.set! 155 0x20
    return blk
  let leadingNulTar := leadingNulHdr ++ ByteArray.mk (Array.replicate 1536 0)
  let dirNonZeroTar := mkTarHdr "d/" 0x35 512 ++ ByteArray.mk (Array.replicate 1536 0)
  let regSlashNonZeroTar := mkTarHdr "fake_dir/" 0x30 512 ++ ByteArray.mk (Array.replicate 1536 0)
  let tarRound5Ok :=
    !(validateTarHeaders (mkPaxTar 0x78 "SCHILY.realsize=999999999") (256 * 1024 * 1024) 100).isOk &&
    !(validateTarHeaders (mkPaxTar 0x78 "SCHILY.sparse.realsize=1024") (256 * 1024 * 1024) 100).isOk &&
    !(validateTarHeaders (mkPaxTar 0x78 "foo.realsize=1024") (256 * 1024 * 1024) 100).isOk &&
    !(validateTarHeaders (mkPaxTar 0x78 "path=a\\b") (256 * 1024 * 1024) 100).isOk &&
    !(validateTarHeaders (mkPaxTar 0x78 "path=a\tb") (256 * 1024 * 1024) 100).isOk &&
    !(validateTarHeaders (mkPaxTar 0x67 "size=0" (mkTarHdr "f" 0x30 0 ++ ByteArray.mk (Array.replicate 1024 0))) (256 * 1024 * 1024) 100).isOk &&
    !(validateTarHeaders leadingNulTar (256 * 1024 * 1024) 100).isOk &&
    !(validateTarHeaders dirNonZeroTar (256 * 1024 * 1024) 100).isOk &&
    !(validateTarHeaders regSlashNonZeroTar (256 * 1024 * 1024) 100).isOk
  -- Round 4 Metal 2.4 vs 3.1 + macOS 15 interpose.m compile_options tests
  let (m24Spec?, m24Exact) := compileOptionsOfJsonMap (jo [
    ("languageVersion", .num 0x20004), ("mathMode", .num 0), ("fastMathEnabled", .bool true),
    ("libraryType", .num 0), ("enableLogging", .bool false)])
  let (m24Flags, m24FlagsOk) := compileOptionsToFlagsChecked m24Spec?
  let round4CompileOptsOk :=
    m24Exact && m24FlagsOk &&
    normalizeLanguageVersion? "2.4" == some "macos-metal2.4" &&
    normalizeLanguageVersion? "3.1" == some "metal3.1" &&
    languageVersionOfNat? 0x20004 == some "macos-metal2.4" &&
    languageVersionOfNat? 0x30001 == some "metal3.1" &&
    m24Flags.contains "-std=macos-metal2.4" &&
    m24Flags.contains "-fno-fast-math" &&
    (m24Spec?.map (fun s => jNat? s.toJson "mathMode") == some (some 0))
  -- Round 4 Redact tests: Basic, sk-, ghp_, AKIA, JWT, PEM, bytes_args, data_b64, nested obj under "data", traversal, file:///, escaped URL
  let pemTxt := "-----BEGIN " ++ "PRIVATE KEY-----\nMIIEvQIBADANBgkqhkiG9w0\n-----END " ++ "PRIVATE KEY-----"
  let bigB64 := String.ofList (List.replicate 90000 'A')
  let redactR4Cfg : AIRLean.Rec.Redact.RedactConfig := { redactPayloads := true, payloadMinBytes := 65536 }
  let r4Json := jo [
    ("bytes_args", ja [jo [("data_b64", .str bigB64), ("data_valid", .bool true)]]),
    ("data", jo [("note", .str ("/" ++ "Users/alice/secret.txt")), ("token", .str "sk-proj1234567890")])
  ]
  let r4Out := (AIRLean.Rec.Redact.redactJson redactR4Cfg r4Json).compress
  let fakeAwsKey := "AKIA" ++ "IOSFODNN7EXAMPLE"
  let redactRound4Ok :=
    !hasSubstr (AIRLean.Rec.Redact.redactSecrets "Authorization: Basic dXNlcjpwYXNz") "dXNlcjpwYXNz" &&
    !hasSubstr (AIRLean.Rec.Redact.redactSecrets "key=sk-ant-abcdef123456") "abcdef123456" &&
    !hasSubstr (AIRLean.Rec.Redact.redactSecrets "tok ghp_1234567890abcdef") "1234567890abcdef" &&
    !hasSubstr (AIRLean.Rec.Redact.redactSecrets s!"aws {fakeAwsKey}") fakeAwsKey &&
    !hasSubstr (AIRLean.Rec.Redact.redactSecrets "jwt eyJhbGciOiJIUzI1NiJ9.eyJzdWIiOiIxMjMifQ.SflKxwRJSMeKKF2QT4fwpMeJf36POk6yJV_adQssw5c") "eyJhbGciOiJIUzI1NiJ9" &&
    !hasSubstr (AIRLean.Rec.Redact.redactSecrets pemTxt) "MIIEvQIBADANBgkqhkiG9w0" &&
    !hasSubstr (AIRLean.Rec.Redact.redactSecrets "https:\\/\\/u:p@example.com\\/x") "u:p@" &&
    !hasSubstr (AIRLean.Rec.Redact.redactPath ("/" ++ "System/../../" ++ "Users/alice/foo")) "alice" &&
    !hasSubstr (AIRLean.Rec.Redact.redactEmbeddedPaths ("file://" ++ "/" ++ "Users/alice/foo")) "alice" &&
    !hasSubstr r4Out bigB64 &&
    !hasSubstr r4Out "alice" &&
    !hasSubstr r4Out "proj1234567890"
  -- Round 4 ShardMerge tests: "shard": null, empty merge exit != 0, suppressed_bool
  let shardNullOk :=
    (AIRLean.Engine.ShardMerge.ShardReport.fromJsonChecked (jo [
      ("schema", .str "airlean-findings"), ("shard", .null),
      ("findings", ja []), ("coverage", jo [])])).isOk
  let emptyMergeRes := AIRLean.Engine.ShardMerge.mergeShards []
  let supBoolFinding := AIRLean.Engine.ShardMerge.ShardFinding.fromJson (jo [
    ("kind", .str "oob-read"), ("tier", .str "definite"), ("kernel", .str "k"),
    ("suppressed_bool", .bool true)])
  let supMergeRes := AIRLean.Engine.ShardMerge.mergeShards [{
    shardIndex := 0, shardTotal := 1, findings := [supBoolFinding] }]
  let shardRound4Ok :=
    shardNullOk && emptyMergeRes.exitCode == 2 && !emptyMergeRes.untrusted.isEmpty &&
    supBoolFinding.suppressed && supMergeRes.definiteCount == 0 && supMergeRes.exitCode == 0
  -- Round 4 segNameLt transitivity on z.seg1.jsonl, m.jsonl, a.seg2.jsonl
  let segTransOk :=
    segNameLt "z.seg1.jsonl" "a.seg2.jsonl" &&
    segNameLt "a.seg2.jsonl" "m.jsonl" &&
    segNameLt "z.seg1.jsonl" "m.jsonl" &&
    !segNameLt "m.jsonl" "z.seg1.jsonl"
  -- Round 4 CLI --json=false and --json= rejected
  let jsonEqRejectOk :=
    !(parseCliArgs ["analyze", "rec.jsonl", "--json=false"]).isOk &&
    !(parseCliArgs ["analyze", "rec.jsonl", "--json=TRUE"]).isOk &&
    !(parseCliArgs ["analyze", "rec.jsonl", "--json", "false"]).isOk &&
    !(parseCliArgs ["verify", "c.json", "--json", "false"]).isOk &&
    !(parseCliArgs ["analyze", "rec.jsonl", "--json="]).isOk &&
    !(parseCliArgs ["perf", "rec.jsonl", "--json=false"]).isOk &&
    !(parseCliArgs ["verify", "c.json", "--json="]).isOk &&
    !(parseCliArgs ["--version", "--bogus"]).isOk &&
    !(parseCliArgs ["--version", "--", "./foo"]).isOk
  -- Round 5 Redact, ShardMerge, ExplainCore, TrustedDevDir, CompileOptions, elemBytes, ApplePath checks
  let r5Json := AIRLean.Rec.Redact.redactJson { redactPayloads := true, payloadMinBytes := 1 } (jo [
    ("HOST", .str "alice-box.local"),
    ("BUFFERS", ja [jo [("data", .str "AAAA"), ("data_valid", .bool true)]]),
    ("PATH", .str "/foo/bar?api_key=MY_REAL_KEY")
  ])
  let r5JsonStr := r5Json.compress
  let redactRound5Ok :=
    !hasSubstr (AIRLean.Rec.Redact.redactSecrets "api_key=\"my-raw-secret-123\"") "my-raw-secret-123" &&
    !hasSubstr (AIRLean.Rec.Redact.redactSecrets "password='hunter2'") "hunter2" &&
    !hasSubstr (AIRLean.Rec.Redact.redactSecrets "token=\"tok_xyz\"") "tok_xyz" &&
    !hasSubstr (AIRLean.Rec.Redact.redactSecrets "secret=\"topsecret\"") "topsecret" &&
    !hasSubstr (AIRLean.Rec.Redact.redactSecrets "Authorization: Bearer \"my-raw-bearer\"") "my-raw-bearer" &&
    !hasSubstr (AIRLean.Rec.Redact.redactSecrets "Authorization: Basic \"dXNlcjpwYXNz\"") "dXNlcjpwYXNz" &&
    !hasSubstr (AIRLean.Rec.Redact.redactSecrets "Authorization: Token tok_hdr_99") "tok_hdr_99" &&
    !hasSubstr (AIRLean.Rec.Redact.redactSecrets "OPENAI_API_KEY=sk_live_abc") "sk_live_abc" &&
    !hasSubstr (AIRLean.Rec.Redact.redactSecrets "GH_TOKEN=gh_raw_xyz") "gh_raw_xyz" &&
    !hasSubstr (AIRLean.Rec.Redact.redactSecrets "DB_PASSWORD=dbpass_raw") "dbpass_raw" &&
    !hasSubstr (AIRLean.Rec.Redact.redactSecrets "X-API-Key: hdrkey_raw") "hdrkey_raw" &&
    !hasSubstr (AIRLean.Rec.Redact.redactSecrets "api_key: colkey_raw") "colkey_raw" &&
    !hasSubstr (AIRLean.Rec.Redact.redactSecrets "Cookie: a=1; auth_token=SECRET") "SECRET" &&
    !hasSubstr r5JsonStr "alice-box" &&
    !hasSubstr r5JsonStr "AAAA" &&
    !hasSubstr r5JsonStr "MY_REAL_KEY"
  let supConf : AIRLean.Engine.ShardMerge.ShardFinding :=
    { kind := "oob-write", tier := .confirmed, kernel := "k", line := 5, suppressed := true }
  let unsupDef : AIRLean.Engine.ShardMerge.ShardFinding :=
    { kind := "oob-write", tier := .definite, kernel := "k", line := 5, suppressed := false }
  let prefRes := AIRLean.Engine.ShardMerge.preferFinding supConf unsupDef
  let merge137 := AIRLean.Engine.ShardMerge.mergeShards [{ shardIndex := 0, shardTotal := 1, exitCode := 137 }]
  let shardRound5Ok :=
    prefRes == unsupDef && !prefRes.suppressed &&
    merge137.exitCode == 137 &&
    !(AIRLean.Engine.ShardMerge.ShardReport.fromJsonChecked (jo [
      ("findings", ja []), ("coverage", jo []), ("shard", jo [("index", .num 0), ("total", .str "bad")])])).isOk &&
    !(AIRLean.Engine.ShardMerge.ShardReport.fromJsonChecked (jo [
      ("findings", ja []), ("coverage", jo []), ("exit_code", .str "1")])).isOk &&
    !(AIRLean.Engine.ShardMerge.ShardReport.fromJsonChecked (jo [
      ("findings", ja [.str "not-an-obj"]), ("coverage", jo [])])).isOk
  let expInfo : AIRLean.Report.ExplainCore.FindingInfo :=
    { fingerprint := "fp", kind := "oob-write", tier := "definite", line := 7, src := "a.metal:7", message := "m" }
  let expInfoJson := expInfo.toJson
  let expInfoSome := ({ expInfo with thread := some (ja [ja [.num 0, .num 0, .num 0]]) }).toJson
  let explainRound5Ok :=
    (match expInfoJson.getObjVal? "thread" with | .ok .null => true | _ => false) &&
    (match expInfoJson.getObjVal? "other_thread" with | .ok .null => true | _ => false) &&
    (match expInfoSome.getObjVal? "thread" with | .ok (.arr _) => true | _ => false) &&
    (match expInfoSome.getObjVal? "other_thread" with | .ok .null => true | _ => false)
  let devDirRound5Ok :=
    !isTrustedDeveloperDir "/Applications/XcodeEvil" &&
    !isTrustedDeveloperDir "/Applications/XcodeEvil/Contents/Developer" &&
    !isTrustedDeveloperDir "/Library/DeveloperEvil" &&
    isTrustedDeveloperDir "/Applications/Xcode.app" &&
    isTrustedDeveloperDir "/Applications/Xcode-16.2.app/Contents/Developer" &&
    isTrustedDeveloperDir "/Library/Developer/CommandLineTools" &&
    isTrustedDeveloperDir "/System/Library/Developer"
  let compileOptsRound5Ok :=
    normalizeLanguageVersion? "02.04" == none &&
    normalizeLanguageVersion? "ios-metal3.0" == none &&
    !(compileOptionsOfJsonMap (jo [("mathMode", .num 0), ("fast_math", .bool true)])).2 &&
    !(compileOptionsOfJsonMap (jo [("mathMode", .num 2), ("fast_math", .bool false)])).2 &&
    !(compileOptionsOfJsonMap (jo [("mathMode", .num 2), ("fastMathEnabled", .bool false)])).2 &&
    !(compileOptionsOfJsonMap (jo [("mathMode", .num 0), ("mathFast", .bool true), ("mathSafe", .bool true)])).2 &&
    (compileOptionsOfJsonMap (jo [("mathMode", .null), ("math_mode", .num 2)])).1.map (·.mathMode) == some (some 2) &&
    !(compileOptionsOfJsonMap (jo [("preprocessor_macros", jo [("A", .num 1)]), ("preprocessorMacros", jo [("A", .num 2)])])).2
  let elemBytesRound5Ok :=
    elemBytesForArg { index := 0, kind := .buffer, typeName := "device half4x3*" } == 32 &&
    elemBytesForArg { index := 0, kind := .buffer, typeName := "device bfloat4x3*" } == 32 &&
    elemBytesForArg { index := 0, kind := .buffer, typeName := "device double4x3*" } == 128 &&
    elemBytesForArg { index := 0, kind := .buffer, typeName := "device vec<double, 4>*" } == 32 &&
    elemBytesForArg { index := 0, kind := .buffer, typeName := "device vec<float, 3>*" } == 16 &&
    elemBytesForArg { index := 0, kind := .buffer, typeName := "device point_t*" } == 8
  let applePathRound5Ok :=
    !isAppleCodePath ("/" ++ "System/../../" ++ "Users/alice/app.metallib") &&
    !isAppleCodeTag ("lib:/" ++ "System/../../" ++ "Users/alice/app.metallib") &&
    isAppleCodePath "/System/Library/foo.metallib" &&
    isAppleCodePath "/usr/lib/foo.metallib"
  let round5Ok :=
    tarRound5Ok && redactRound5Ok && shardRound5Ok && explainRound5Ok &&
    devDirRound5Ok && compileOptsRound5Ok && elemBytesRound5Ok && applePathRound5Ok
  let envScriptInj := renderEnvScript "/tmp/lib.dylib" "/tmp/a.jsonl\nrm -rf /"
  let envLines := envScriptInj.splitOn "\n"
  let envInjectOk := !(envLines.any (·.startsWith "rm -rf"))
  let tgWrapOk :=
    (AIRLean.Hazard.TraceExtract.checkLaunchLimits {
      kernel := "k_wrap", dispatchKind := "threadgroups",
      grid := (134217728, 1, 1), tpt := (32, 1, 1) }).any (·.rule == "grid-axis-wrap")
  cliPass && cliNoStealOk && redactDepthOk && redactSecretsOk && redactRound4Ok && strictTierOk && gateSealOk && fuzzOk && fuzzGuardOk && schemaCompatOk && compileOptsOk && round4CompileOptsOk && initGenOk && tarValidateOk && shardRound4Ok && segTransOk && jsonEqRejectOk && round5Ok && envInjectOk && tgWrapOk && hostJsonOk && replayExactOk && specRoundtripOk && bogusReplayRejected &&
    ds.length == 2 && metas.length == 1 && marks.length == 1 && warns.isEmpty &&
    kept.length == 1 && (kept.head?.map (·.kernel)) == some "k_keep" &&
    !(parseShaderValidationDiagnostics "line1\nMTLShaderValidation: Out of bounds store\nline3").isEmpty &&
    (parseShaderValidationDiagnostics "").isEmpty && (buildMetalArgs "a.metal" "a.ll" {}).contains "-emit-llvm" &&
    isMissingToolchainError "xcrun: error: unable to find utility \"metal\"" &&
    [([fDef], ["boom"], [], 1), ([], ["boom"], [], 4), ([fDef], [], [], 1), ([], [], ["untrusted"], 3), ([], [], [], 0)].all
      (fun (fs, errs, gaps, ec) => decidePipelineExit fs [.definite] errs gaps == ec) &&
    ((renderEnvScript "/tmp/lib.dylib" "/tmp/out.jsonl").splitOn "DYLD_INSERT_LIBRARIES").length >= 2 &&
    (generateCompletionScript "zsh").isSome

private def pureS (name : String) (f : Unit → Bool) : String × (Unit → IO Bool) := (name, fun () => pure (f ()))

def waveAndCoreSuites : List (String × (Unit → IO Bool)) :=
  [ pureS "metallib-packed-hw" checkMetallibPackedHw
  , pureS "core1-report" checkCore1, pureS "core2-engine" checkCore2
  , ("core3-rec", fun () => checkCore3IO), ("core4-hazard-abi", fun () => checkCore4IO)
  , pureS "core5-explain-perf" checkCore5, pureS "core6-util" checkCore6
  , pureS "verdict-ruleids-seal" checkVerdictContracts, pureS "native-cli-pipeline" checkNativeCli ]

end AIRLean.Cmd.NativeSuiteWaves
