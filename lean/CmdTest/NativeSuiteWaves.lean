import Lean.Data.Json
import AIRLean.JsonUtil
import Cmd.WaveCheck
import Cmd.ReportCmd
import Cmd.EngineCmd
import Cmd.RecCmd
import Cmd.HazardExtCmd
import Cmd.ExplainPerfCmd
import Cmd.UtilCmd
import AIRLean.IR.BitcodeLift
import AIRLean.IR.Metallib
import AIRLean.Model.Litmus
import AIRLean.Prove.DagSem
import AIRLean.Prove.FloatBV
import AIRLean.Prove.ScalarEvol
import AIRLean.Prove.SliceMap
import AIRLean.Sem.Float
import AIRLean.Sem.PackedFloat
import AIRLean.Sem.QuantFormat
import AIRLean.Symb.CubeTree
import AIRLean.Verdict.Assumptions
import AIRLean.Verdict.HwProfiles
import AIRLean.Verdict.RuleIds
import AIRLean.Verdict.Seal
import AIRLean.Verdict.StopReasons
import AIRLean.Native.CliArgs
import AIRLean.Native.RecReader
import AIRLean.Native.MetalHost
import AIRLean.Native.MetalToolchain
import AIRLean.Native.Pipeline
import AIRLean.Native.FuzzRunner
import AIRLean.Rec.Blobs
import Cmd.NativeChecks

/-! # Compiled Native Lean 4 Test Suites for Waves 1–9, Core 1–6, Verdict Contracts, and Native CLI -/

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

private def checkWaves (cs : List RpcCase) (badReqs : List (String × List (String × Json)) := []) : Bool :=
  checkRpcSuite AIRLean.Cmd.WaveCheck.answerPure cs badReqs

private def checkIOs (h : Json → IO Json) (cs : List RpcCase) : IO Bool := do
  let mut ok := true
  for (op, fs, p) in cs do
    if !p (← h (mkReq op fs)) then ok := false
  pure ok

-- 1. wave1-universal
private def checkWave1IO : IO Bool := do
  let mkStruct (sz al : Nat) (extra : String × Json) (fs : List Json) :=
    jo [("name", .str "S"), ("size", .num sz), ("align", .num al), extra, ("fields", ja fs)]
  let mkField (k : String) (v : Json) (off sz al : Nat) :=
    jo [(k, v), ("offset", .num off), ("size", .num sz), ("align", .num al)]
  let mkSite (folded : String) (extra : List (String × Json) := []) :=
    jo ([("fn_name", .str "k_nan"), ("line", .num 12), ("pred", .str "uno"), ("guard_kind", .str "isnan"), ("folded", .str folded)] ++ extra)
  let hostClean := mkStruct 16 4 ("stride", .num 16) [mkField "name" (.str "a") 0 4 4, mkField "name" (.str "b") 4 12 4]
  let airClean := mkStruct 16 4 ("alloc", .num 16) [mkField "index" (.num 0) 0 4 4, mkField "index" (.num 1) 4 12 4]
  let airSkew := mkStruct 32 16 ("alloc", .num 32) [mkField "index" (.num 0) 0 4 4, mkField "index" (.num 1) 16 16 16]
  let strictSite := mkSite "preserved"
  let mkFm (fastSite : Json) := [("strict", jo [("mode", .str "strict"), ("sites", ja [strictSite])]), ("fast", jo [("mode", .str "fast"), ("sites", ja [fastSite])])]
  let mkTri (k2 k3 h3 : String) (extra : List (String × Json) := []) := extra ++ [("lean_hash", .str "aaa"), (k2, .str "aaa"), (k3, .str h3)]
  let mkPtg (g : Bool) := [("grid", .num 4), ("tpt", .num 32), ("buf_elems", .num 100), ("has_guard", .bool g), ("is_threadgroups", .bool true)]
  let mkRed (z : Bool) := [("kernel", .str "sum_k"), ("scope", .str "thread"), ("dispatch_tg_size", .num 64), ("actual_tg_size", .num 40), ("read_slots", .num 64), ("zero_init_tail", .bool z)]
  let pureOk := checkWaves [
    ("abi_layout", [("host", hostClean), ("air", airClean)], fun r => isOk r && tierIs r "none" && jArrLen r "mismatches" == 0),
    ("abi_layout", [("host", hostClean), ("air", airSkew)], fun r => isFail r && tierIs r "definite" && jArrLen r "mismatches" ≥ 1),
    ("alloc_mismatch", [("buffer", .str "out"), ("alloc_bytes", .num 1024), ("offset", .num 0), ("elem_size", .num 4), ("count", .num 256)], fun r => isOk r && tierIs r "none"),
    ("alloc_mismatch", [("buffer", .str "out"), ("alloc_bytes", .num 512), ("offset", .num 0), ("elem_size", .num 4), ("count", .num 256)], fun r => isFail r && tierIs r "definite" && jArrLen r "findings" ≥ 1),
    ("alloc_mismatch", [("buffer", .str "big"), ("mode", .str "wrap32"), ("alloc_bytes", .num 16), ("elem_size", .num 4), ("count", .num 1073741828)], fun r => isFail r && tierIs r "definite"),
    ("fast_math_elision", mkFm (mkSite "folded_false" [("flags", jStrArr ["nnan"])]), fun r => isFail r && jArrLen r "findings" == 1),
    ("fast_math_elision", mkFm strictSite, fun r => isOk r && jArrLen r "findings" == 0),
    ("compiler_triangulate", mkTri "unopt_gpu_hash" "opt_gpu_hash" "bbb", fun r => jBoolEq r "is_miscompile" true && jBoolEq r "precond_ok" true),
    ("compiler_triangulate", mkTri "unopt_gpu_hash" "opt_gpu_hash" "aaa", fun r => jBoolEq r "is_miscompile" false),
    ("compiler_triangulate", mkTri "unopt_gpu_hash" "opt_gpu_hash" "bbb" [("taint_free", .bool false)], fun r => jBoolEq r "is_miscompile" false && jBoolEq r "precond_ok" false),
    ("fc_triangulate", mkTri "const_gpu_hash" "fc_gpu_hash" "ccc", fun r => jBoolEq r "is_miscompile" true),
    ("fc_triangulate", mkTri "const_gpu_hash" "fc_gpu_hash" "aaa", fun r => jBoolEq r "is_miscompile" false),
    ("partial_tg", mkPtg false, fun r => isFail r && jGet r "witness" != .null),
    ("partial_tg", mkPtg true, fun r => isOk r && jGet r "witness" == .null),
    ("partial_tg_reduction", mkRed false, fun r => isFail r && jGet r "witness" != .null),
    ("partial_tg_reduction", mkRed true, fun r => isOk r && jGet r "witness" == .null),
    ("msl_ub_lint", [("check", .str "clamp"), ("function", .str "k"), ("line", .num 5), ("lo", .num 10), ("hi", .num 2)], fun r => isFail r && jArrLen r "findings" == 1),
    ("msl_ub_lint", [("check", .str "clamp"), ("function", .str "k"), ("line", .num 5), ("lo", .num 2), ("hi", .num 10)], isOk),
    ("msl_ub_lint", [("check", .str "vector_lane"), ("function", .str "k"), ("line", .num 8), ("width", .num 4), ("lane_idx", .num 4)], fun r => isFail r && jArrLen r "findings" == 1),
    ("msl_ub_lint", [("check", .str "const64k"), ("symbol", .str "lut"), ("addr_space", .num 2), ("byte_size", .num 70000)], isFail),
    ("msl_ub_lint", [("check", .str "call_cycle"), ("call_graph", ja [jo [("caller", .str "a"), ("callees", jStrArr ["b"])], jo [("caller", .str "b"), ("callees", jStrArr ["a"])]])], fun r => isFail r && jArrLen r "findings" ≥ 1)
  ] [("nonexistent_wave_op", [])]
  let badBytes : ByteArray := ⟨#[0x00, 0x01, 0x02, 0x03]⟩
  let magicBytes : ByteArray := ⟨#[0x4d, 0x54, 0x4c, 0x42]⟩
  let directOk := !AIRLean.IR.Metallib.hasMagic badBytes && AIRLean.IR.Metallib.hasMagic magicBytes &&
    (AIRLean.IR.Metallib.parse badBytes).toOption.isNone && (AIRLean.IR.Metallib.parse magicBytes).toOption.isNone
  let ioOk ← checkIOs AIRLean.Cmd.WaveCheck.answerIO [
    ("metallib_audit", [("path", .str "/nonexistent/airlean_native_suite_missing.metallib")], fun r => isFail r && !(jStr r "error").isEmpty),
    ("ping", [], fun r => isOk r && jArrLen r "ops" ≥ 50)
  ]
  pure (pureOk && directOk && ioOk)

-- 2. wave2-float-quant
open AIRLean.IR AIRLean.Sem AIRLean.Prove AIRLean.Symb in
private def checkWave2 (_ : Unit) : Bool :=
  let evalDag (w : Nat) (build : Dag → Dag × Arg) : UInt64 :=
    let (d, out) := build {}; UInt64.ofNat (out.val (d.evalV (fun _ => 0) (fun _ => 0)) w).toNat
  let h1 : UInt64 := 0x3C00; let hm1 : UInt64 := 0xBC00; let hInf : UInt64 := 0x7C00
  let hNan : UInt64 := 0x7E00; let hSub : UInt64 := 0x0001
  let bf1 : UInt64 := 0x3F80; let f32One : UInt64 := 0x3F800000
  let dagChecks : List (Nat × (Dag → Dag × Arg) × UInt64) := [
    (16, (FloatBV.fneg · .half (.imm h1.toNat)), Sem.Float.fneg .half h1),
    (16, (FloatBV.fabs · .half (.imm hm1.toNat)), Sem.Float.fabs .half hm1),
    (16, (FloatBV.fflush · .half (.imm hSub.toNat)), Sem.Float.flush .half hSub),
    (16, (FloatBV.fminmax · true .half false (.imm hNan.toNat) (.imm h1.toNat)), Sem.Float.minmax true false .half false hNan h1),
    (16, (FloatBV.fminmax · true .half false (.imm hInf.toNat) (.imm h1.toNat)), hInf),
    (1,  (FloatBV.fcmp · .uno .half false (.imm hNan.toNat) (.imm h1.toNat)), 1),
    (1,  (FloatBV.fcmp · .olt .half false (.imm h1.toNat) (.imm hInf.toNat)), 1),
    (32, (FloatBV.bf16ToF32 · false (.imm bf1.toNat)), f32One),
    (32, (FloatBV.bf16ToF32 · false (.imm 0x7FC1)), Sem.Float.qnan .float),
    (16, (FloatBV.f32ToBf16 · false (.imm f32One.toNat)), bf1),
    (16, (FloatBV.f32ToBf16 · false (.imm 0x00000001)), 0),
    (16, (FloatBV.f32ToBf16 · false (.imm 0x7FC00005)), Sem.Float.qnan .bfloat)
  ]
  let packedChecks : List (UInt64 × UInt64) := [
    (PackedFloat.fp8E4M3ToF32 0x7F, PackedFloat.qnan32), (PackedFloat.fp8E4M3ToF32 0x38, 0x3F800000),
    (PackedFloat.fp8E5M2ToF32 0x7C, 0x7F800000), (PackedFloat.fp8E5M2ToF32 0x7D, PackedFloat.qnan32),
    (PackedFloat.fp4E2M1ToF32 0x02, 0x3F800000), (PackedFloat.fp4E2M1ToF32 0x0A, 0xBF800000),
    (PackedFloat.fp8UE8M0ToF32 0x7F, 0x3F800000), (PackedFloat.fp8UE8M0ToF32 0xFF, PackedFloat.qnan32)
  ]
  let simpleIr := "define void @f(float %a, float %b) {\nentry:\n  %sum = fadd float %a, %b\n  ret void\n}\n"
  let fin1 := jo [("cls", .str "fin"), ("val", .num 1)]
  let mkCf (own : String) (extra : List (String × Json) := []) :=
    [("blamed", .str "mlx"), ("kind", .str "special"), ("reps", .num 3), ("fresh", .str "REPRODUCED"),
     ("blamed_status", .str "confirmed"), ("own_cpu_status", .str own)] ++ extra
  dagChecks.all (fun (w, b, e) => evalDag w b == e) &&
  packedChecks.all (fun (a, b) => a == b) &&
  (["linear", "quadratic", "rmsnorm", "swiglu", "softmax"].all fun p =>
    callPure AIRLean.Cmd.WaveCheck.answerPure "dual_ad" [("preset", .str p)] fun r => isOk r && jBoolEq r "adjoint_equiv" true) &&
  checkWaves [
    ("quant_format", [("action", .str "ue4m3_to_f32"), ("bits", .num 0x7F)], fun r => jNatEq r "f32_bits" 0x43F00000),
    ("quant_format", [("action", .str "f32_to_ue4m3"), ("f32_bits", .num 0x3F800000)], fun r => jNatEq r "bits" 0x38),
    ("quant_format", [("action", .str "fp6_e2m3_to_f32"), ("bits", .num 0x08)], fun r => jNatEq r "f32_bits" 0x3F800000),
    ("quant_format", [("action", .str "fp6_e3m2_to_f32"), ("bits", .num 0x0C)], fun r => jNatEq r "f32_bits" 0x3F800000),
    ("quant_format", [("action", .str "dequant"), ("spec", .str "nvfp4"), ("q_bits", .num 0x3F800000), ("block_scale_bits", .num 0), ("global_scale_bits", .num 0x3F800000)], fun r => jStr r "spec" == "NVFP4" && jNatEq r "f32_bits" 0),
    ("quant_format", [("action", .str "dequant"), ("spec", .str "mxfp6_e2m3"), ("q_bits", .num 0x3F800000), ("block_scale_bits", .num 0x40000000), ("zp_or_min_bits", .num 0)], fun r => jStr r "spec" == "MXFP6_E2M3" && jNatEq r "f32_bits" 0x40000000),
    ("dual_ad", [("preset", .str "rmsnorm_buggy")], fun r => isFail r && jBoolEq r "adjoint_equiv" false),
    ("fp_extract", [("text", .str simpleIr), ("function", .str "f"), ("target", .str "sum"), ("format", .str "float"), ("box", ja [jo [("name", .str "a"), ("lo", .num 1), ("hi", .num 2)], jo [("name", .str "b"), ("lo", .num 1), ("hi", .num 2)]])], fun r => isOk r && jBoolEq r "acyclic" true && jGet r "bound" != .null),
    ("cancel_cert", [("kind", .str "variance"), ("xs", jNatArr [1000000, 1000001, 1000002]), ("computed_var", .num 0), ("tol", jNatArr [1, 100])], fun r => jBoolEq r "refuted" true),
    ("fastmath_div", [("format", .str "float"), ("safe_lane", fin1), ("fast_lane", jo [("cls", .str "nan")])], fun r => tierIs r "definite" && jStr r "kind" == "finite_vs_nan"),
    ("fastmath_div", [("format", .str "float"), ("safe_lane", fin1), ("fast_lane", fin1)], fun r => tierIs r "clean"),
    ("blame_cert", [("tol", jNatArr [1, 100]), ("base_err", .num 1), ("blame_set", jNatArr [1]), ("promoted_err", .num 0), ("drop_evals", ja [jNatArr [1, 1]])], fun r => jBoolEq r "valid" true),
    ("cross_framework", mkCf "within", fun r => jBoolEq r "confirmed" true),
    ("cross_framework", mkCf "unchecked" [("peers", ja [])], fun r => jBoolEq r "confirmed" false && jBoolEq r "has_arbiter" false)
  ]

-- 3. wave3-memory-residency
private def checkWave3 (_ : Unit) : Bool :=
  let mkHeapBuf (uid : Nat) := jo [("uid", .num uid), ("heap_uid", .num 1), ("heap_type", .num 1), ("heap_off", .num 0), ("len", .num 256)]
  let mkCb (id : Nat) := jo [("kind", .str "cb"), ("id", .num id)]
  let mkPlane (idx w h bpr bpe alloc : Nat) := jo [("plane_idx", .num idx), ("width", .num w), ("height", .num h), ("bytes_per_row", .num bpr), ("bytes_per_element", .num bpe), ("alloc_bytes", .num alloc)]
  let mkMtl4Op (n : Nat) := jo [("n", .num n), ("enc", .num 0), ("cb", .num 0), ("stage", .num 1), ("buf_uid", .num 9)]
  let aliasEv := jo [("kind", .str "heap_alias"), ("op_n", .num 1), ("prior", mkHeapBuf 10), ("new", mkHeapBuf 20)]
  let mkRem (chain : List Json) := [("init", ja [jo [("uid", .num 10), ("ivs", ja [jIv 0 256])]]), ("chain", ja chain), ("consumer_uid", .num 20), ("consumed", ja [jIv 0 64])]
  let allocEv := jo [("kind", .str "alloc_uninit"), ("op_n", .num 1), ("uid", .num 5), ("len", .num 64)]
  let mkInd (chain : List Json) := [("chain", ja chain), ("args_uid", .num 5), ("args_off", .num 0), ("args_size", .num 12)]
  let mkArg (res : Bool) (sEx rEx : List (String × Json)) := [
    ("slot", jo ([("slot_idx", .num 0), ("kind", .str "buffer"), ("resident", .bool res)] ++ sEx)),
    ("reflected", jo ([("slot_idx", .num 0), ("expected_kind", .str "buffer")] ++ rEx))]
  let mkIos (p0 p1 : Json) := [("format", .str "nv12"), ("luma_width", .num 64), ("luma_height", .num 64), ("planes", ja [p0, p1])]
  let mkMtl4 (bars : List Json) := [("mode", .str "order"), ("barriers", ja bars), ("op_a", mkMtl4Op 1), ("op_b", mkMtl4Op 3)]
  let mkAllocEv (k : String) (cb? : Option Nat := none) := jo (("kind", .str k) :: jOptField "cb_id" (fun n => .num n) cb?)
  checkWaves [
    ("remanence", mkRem [aliasEv], fun r => tierIs r "definite"),
    ("remanence", mkRem [aliasEv, jo [("kind", .str "blit_fill"), ("op_n", .num 2), ("uid", .num 20), ("lo", .num 0), ("hi", .num 256)]], fun r => tierIs r "none"),
    ("indirect_unwritten", mkInd [allocEv], fun r => tierIs r "definite"),
    ("indirect_unwritten", mkInd [allocEv, jo [("kind", .str "dispatch_write"), ("op_n", .num 2), ("uid", .num 5), ("written", ja [jIv 0 16])]], fun r => tierIs r "none"),
    ("host_lifecycle", [("check", .str "purge"), ("events", jStrArr ["set_volatile", "os_evict"]), ("access_proven", .bool true)], fun r => tierIs r "definite" && jStr r "state" == "evicted"),
    ("host_lifecycle", [("check", .str "purge"), ("events", jStrArr ["set_volatile", "set_non_volatile"]), ("access_proven", .bool true)], fun r => tierIs r "none"),
    ("host_lifecycle", [("check", .str "wait_cycle"), ("edges", ja [jo [("src", mkCb 1), ("dst", mkCb 2)], jo [("src", mkCb 2), ("dst", mkCb 1)]]), ("witness", ja [mkCb 1, mkCb 2, mkCb 1])], fun r => jBoolEq r "is_cycle" true && tierIs r "definite"),
    ("arg_buf", mkArg false [] [("arg_access_proven", .bool true)], fun r => jStr r "residency_tier" == "definite" && tierIs r "definite"),
    ("arg_buf", mkArg true [("usage_mask", .num 3)] [("required_usage", .num 1)], fun r => tierIs r "none"),
    ("iosurface_check", mkIos (mkPlane 0 64 64 64 1 4096) (mkPlane 1 32 32 64 2 2048), isOk),
    ("iosurface_check", mkIos (mkPlane 0 64 64 65 1 4096) (mkPlane 1 16 32 64 2 2048), fun r => isFail r && jArrLen r "findings" ≥ 2),
    ("mtl4_order", mkMtl4 [], fun r => jBoolEq r "ordered" false && !tierIs r "none"),
    ("mtl4_order", mkMtl4 [jo [("n", .num 2), ("enc", .num 0), ("cb", .num 0), ("after_stages", .num 1), ("before_stages", .num 1), ("vis", .num 1)]], fun r => jBoolEq r "ordered" true && tierIs r "none"),
    ("mtl4_order", [("mode", .str "alloc"), ("events", ja [mkAllocEv "begin_cb" (some 1), mkAllocEv "end_cb" (some 1), mkAllocEv "commit_cb" (some 1), mkAllocEv "reset"])], fun r => jBoolEq r "is_fault" true && tierIs r "definite"),
    ("width_guard", [("mode", .str "synthesize"), ("elem_bytes", .num 2), ("offset_limit", .str "i32")], fun r => jBoolEq r "bypass" true && jGet r "witness" != .null),
    ("fence_rules", [("check", .str "self_wait"), ("ops", ja [jo [("n", .num 1), ("enc", .num 5), ("fence", .num 7), ("is_update", .bool true)], jo [("n", .num 2), ("enc", .num 5), ("fence", .num 7), ("is_update", .bool false)]])], fun r => tierIs r "definite")
  ]

-- 4. wave4-concurrency
private def checkWave4 (_ : Unit) : Bool :=
  let mkEdge (w r : Nat) := jo [("waiter_tg", .num w), ("flag_loc", .num 1), ("releaser_tg", .num r)]
  let loopTree := jo [("kind", .str "loop"), ("cert", jo [("loop_name", .str "L"), ("dir", .str "ascending"), ("init_bound", .num 0), ("step_delta", .num 1), ("exit_bound", .num 10)]),
    ("exit_slice", jo [("ops", ja [jo [("kind", .str "pure_arith")]])]), ("body", jo [("kind", .str "leaf"), ("body_ops", .num 5)])]
  let stLoop := jo [("pc", .num 10), ("live_regs", ja [jNatArr [0, 42]])]
  let mkNt (cs : List Json) := [("kernel", .str "spin_k"), ("entry", stLoop), ("prefix_steps", ja []), ("cycle_steps", ja cs)]
  let mkSlice (nm : String) (b sz : Nat) (acc : String) := jo [("name", .str nm), ("base", .num b), ("size", .num sz), ("access", .str acc)]
  let mkOp (k : String) (tid : Nat) (extra : List (String × Json) := []) := jo ([("kind", .str k), ("tid", .num tid)] ++ extra)
  let litmusModelOk :=
    AIRLean.Model.Litmus.allowedUnderMslSpec .MP .device .relaxed .none (AIRLean.Model.Litmus.canonicalWeakOutcome .MP) &&
    !AIRLean.Model.Litmus.allowedUnderMslSpec .CoRR .device .relaxed .none (AIRLean.Model.Litmus.canonicalWeakOutcome .CoRR) &&
    !AIRLean.Model.Litmus.allowedUnderMslSpec .MP .device .seqCst .deviceBarrier (AIRLean.Model.Litmus.canonicalWeakOutcome .MP)
  checkWaves [
    ("spin_deadlock", [("num_tgs", .num 8), ("co_residency", .num 2), ("edges", ja [mkEdge 0 4, mkEdge 1 4])], fun r => jBoolEq r "deadlock" true && tierIs r "definite"),
    ("spin_deadlock", [("num_tgs", .num 8), ("co_residency", .num 4), ("edges", ja [mkEdge 4 0])], fun r => jBoolEq r "deadlock" false && tierIs r "none"),
    ("exec_budget", [("tree", loopTree), ("max_budget", .num 1000)], fun r => isOk r && jBoolEq r "pure_exits" true),
    ("exec_budget", [("tree", loopTree), ("max_budget", .num 5)], isFail),
    ("non_term", mkNt [jo [("pre", stLoop), ("post", stLoop)]], fun r => jBoolEq r "valid" true && tierIs r "definite"),
    ("non_term", mkNt [], fun r => jBoolEq r "valid" false && tierIs r "none"),
    ("bar_uniform", [("static_cert_ok", .bool false), ("witness", jo [("scope", .str "threadgroup"), ("thread_a", .num 0), ("thread_b", .num 1), ("sites_a", jNatArr [1]), ("sites_b", ja [])])], fun r => tierIs r "definite" && jGet r "divergence" != .null),
    ("bar_uniform", [("static_cert_ok", .bool true)], fun r => jBoolEq r "static_cert_ok" true),
    ("coll_contract", [("events", ja [jo [("kind", .str "sum"), ("active_mask", .num 0xFFFFFFFF)]])], isOk),
    ("coll_contract", [("events", ja [jo [("kind", .str "mma"), ("active_mask", .num 0x0000FFFF)]])], fun r => isFail r && jArrLen r "violations" ≥ 1),
    ("tg_slice_alias", [("tg_len", .num 256), ("slices", ja [mkSlice "a" 0 64 "read_write", mkSlice "b" 64 64 "read_write"])], isOk),
    ("tg_slice_alias", [("tg_len", .num 256), ("slices", ja [mkSlice "a" 0 80 "read_write", mkSlice "b" 64 64 "write_only"])], fun r => isFail r && jGet r "overlap" != .null),
    ("alloc_ring", [("mode", .str "slab"), ("ops", ja [mkOp "alloc" 0 [("slot", .num 3)], mkOp "alloc" 1 [("slot", .num 3)]])], isFail),
    ("alloc_ring", [("mode", .str "ring"), ("cap", .num 4), ("ops", ja [mkOp "consume" 0])], isFail),
    ("alloc_ring", [("mode", .str "ring"), ("cap", .num 4), ("ops", ja [mkOp "produce" 0, mkOp "consume" 1])], isOk)
  ] && litmusModelOk

-- 5. wave5-differential
private def checkWave5 (_ : Unit) : Bool :=
  let mkTrace (awaited : Bool) (waitEnd : Nat) (kName sha : String) (bytesOver : Nat)
      (cbExtra : List (String × Json) := []) (recId := "r") (nonce := "n") : List (String × Json) := [
    ("expected_kernel_name", .str "k_opt"), ("expected_air_sha256", .str "sha_expected"), ("timing_start_ns", .num 100), ("timing_end_ns", .num 500),
    ("command_buffers", ja [jo ([("cb_id", .num 1), ("committed", .bool true), ("awaited_before_timing_end", .bool awaited), ("status_ok", .bool true), ("wait_end_ns", .num waitEnd)] ++ cbExtra)]),
    ("dispatches", ja [jo [("cb_id", .num 1), ("kernel_name", .str kName), ("executed_air_sha256", .str sha)]]),
    ("sentinels", ja [jo [("buffer_slot", .num 0), ("prefill_sha256", .str "pre"), ("post_run_sha256", .str "post"), ("bytes_overwritten", .num bytesOver), ("expected_min_bytes", .num 256)]]),
    ("receipt", jo [("expected_receipt_sha256", .str recId), ("observed_receipt_sha256", .str recId), ("seal_nonce", .str nonce), ("observed_seal_nonce", .str nonce), ("seal_records_valid", .bool true)])]
  let mkCpuRef (row : List Nat) (extra : List (String × Json) := []) :=
    [("dtype", .str "bytes"), ("gpu_runs", ja [jNatArr row, jNatArr row, jNatArr row]), ("cpu_out", jNatArr [1, 2, 3])] ++ extra
  let mkRh (idx off cand : Nat) := [("dtype", .str "f32"), ("valid_count", .num 4), ("elements", ja [jo [("index", .num idx), ("byte_offset", .num off), ("base_bits", .num 0x3F800000), ("cand_bits", .num cand)]])]
  let mkStep (nm : String) (r w : Nat) (ok : Bool) := jo [("name", .str nm), ("read_bufs", jNatArr [r]), ("write_bufs", jNatArr [w]), ("safety_ok", .bool ok)]
  let mkChain (base : List Json) := [("obs_out_bufs", jNatArr [2]), ("scratch_bufs", jNatArr [1]), ("base_steps", ja base), ("fused_steps", ja [mkStep "fused" 0 2 true]), ("equiv_verified", .bool true)]
  let mkSort (inp out : List (Nat × Nat)) := [("order", .str "u32"), ("require_stable", .bool true),
    ("input", ja (inp.map fun (k, i) => jo [("key_bits", .num k), ("orig_idx", .num i)])),
    ("output", ja (out.map fun (k, i) => jo [("key_bits", .num k), ("orig_idx", .num i)]))]
  let mkScan (out : List Nat) := [("algo", .str "scan"), ("kind", .str "inclusive"), ("input", jNatArr [1, 2, 3]), ("output", jNatArr out)]
  checkWaves [
    ("opt_trace_gate", mkTrace true 450 "k_opt" "sha_expected" 1024 [("commit_ns", .num 120)] "rec1" "n1", fun r => jBoolEq r "accepted" true && jStr r "verdict" == "accept"),
    ("opt_trace_gate", mkTrace false 900 "k_opt" "sha_expected" 256, fun r => jBoolEq r "accepted" false && jArrHasStr r "reasons" "unawaited_command_buffer"),
    ("opt_trace_gate", mkTrace true 200 "k_fake" "sha_wrong" 256, fun r => jBoolEq r "accepted" false && jArrHasStr r "reasons" "phantom_kernel_substitution"),
    ("cpu_ref_gate", mkCpuRef [1, 2, 3], fun r => jStr r "verdict" == "pass"),
    ("cpu_ref_gate", mkCpuRef [1, 9, 3], fun r => jStr r "verdict" == "confirmed"),
    ("cpu_ref_gate", mkCpuRef [1, 9, 3] [("has_kernel_ub", .bool true)], fun r => jStr r "verdict" == "suspect"),
    ("portability_check", [("static_tg_bytes", .num 57344), ("max_threads_per_tg", .num 256)], fun r => jBoolEq r "all_compatible" false && jArrLen r "incompatible_profiles" ≥ 1),
    ("portability_check", [("static_tg_bytes", .num 16384), ("max_threads_per_tg", .num 256)], fun r => jBoolEq r "all_compatible" true),
    ("repair_hint", mkRh 0 0 0xBF800000, fun r => jStr r "dominant_hint" == "sign_flip"),
    ("repair_hint", mkRh 1 4 0x7FC00000, fun r => jStr r "dominant_hint" == "nan_mismatch"),
    ("chain_equiv", mkChain [mkStep "s1" 0 1 true, mkStep "s2" 1 2 true], fun r => isOk r && jStr r "status" == "proved"),
    ("chain_equiv", mkChain [mkStep "s1" 0 1 false], fun r => isFail r && jStr r "status" == "rejected"),
    ("sort_check", mkSort [(5, 0), (2, 1), (5, 2)] [(2, 1), (5, 0), (5, 2)], isOk),
    ("sort_check", mkSort [(5, 0), (5, 1)] [(5, 1), (5, 0)], isFail),
    ("algo_oracle", mkScan [1, 3, 6], isOk),
    ("algo_oracle", mkScan [1, 3, 7], isFail),
    ("algo_oracle", [("algo", .str "histogram"), ("num_bins", .num 3), ("input", jNatArr [0, 2, 0, 1]), ("bins", jNatArr [2, 1, 1])], isOk)
  ]

-- 6. wave6-graphics-raytrace
private def checkWave6 (_ : Unit) : Bool :=
  let mkMesh (ops : List Json) := [("mode", .str "mesh"), ("topology", .str "triangle"), ("max_vertices", .num 3), ("max_primitives", .num 1), ("ops", ja ops)]
  let mkBlk (id : Nat) (ins : List Json) (term : Json) := jo [("id", .num id), ("instrs", ja ins), ("term", term)]
  let deriv (ln : Nat) := jo [("kind", .str "deriv"), ("op", .str "dfdx"), ("line", .num ln)]
  let loc0 := jo [("tex_id", .num 1), ("x", .num 4), ("y", .num 5)]
  let texEvs := ja [jo [("pos", .num 1), ("thread_id", .num 0), ("loc", loc0), ("kind", .str "write")], jo [("pos", .num 3), ("thread_id", .num 1), ("loc", loc0), ("kind", .str "read")]]
  let mkAccel (usedSlot : Nat) (ordered : List Json) := [
    ("events", ja [jo [("id", .num 1), ("pos", .num 1), ("enc_id", .num 1), ("kind", .str "build"), ("accel_id", .num 10)],
      jo [("id", .num 2), ("pos", .num 2), ("enc_id", .num 2), ("kind", .str "trace_ray"), ("accel_id", .num 10),
          ("ift", jo [("ift_id", .num 7), ("table_size", .num 4), ("bound_slots", jNatArr [0]), ("used_slots", jNatArr [usedSlot])])]]),
    ("ordered_encs", ja ordered)]
  let mkRf (sampled : Nat) (storage : String) := [("pass", jo [("pass_id", .num 1), ("sampled_tex_ids", jNatArr [sampled]),
    ("attachments", ja [jo [("tex_id", .num 5), ("kind", .str "color"), ("storage_mode", .str storage), ("store_action", .str "store")]])])]
  checkWaves [
    ("mesh_state", mkMesh [jo [("kind", .str "set_primitive_count"), ("tid", .num 0), ("count", .num 2)], jo [("kind", .str "set_vertex"), ("tid", .num 0), ("vertex", .num 5)]], fun r => isFail r && jArrLen r "findings" == 2),
    ("mesh_state", mkMesh [jo [("kind", .str "set_primitive_count"), ("tid", .num 0), ("count", .num 1)], jo [("kind", .str "set_vertex"), ("tid", .num 0), ("vertex", .num 0)], jo [("kind", .str "set_index"), ("tid", .num 0), ("slot", .num 0), ("target_vertex", .num 0)]], isOk),
    ("mesh_state", [("mode", .str "object_grid")], fun r => isFail r && jArrLen r "findings" == 1),
    ("quad_uniform", [("entry", .num 0), ("blocks", ja [
      mkBlk 0 [] (jo [("kind", .str "cond_br"), ("cond_uniform", .bool false), ("provably_non_uniform", .bool true), ("t_blk", .num 1), ("f_blk", .num 2), ("ipdom", .num 2)]),
      mkBlk 1 [deriv 14] (jo [("kind", .str "br"), ("target", .num 2)]),
      mkBlk 2 [] (jo [("kind", .str "ret")])])], fun r => isFail r && jArrLen r "findings" == 1),
    ("quad_uniform", [("entry", .num 0), ("blocks", ja [mkBlk 0 [deriv 4] (jo [("kind", .str "ret")])])], isOk),
    ("texel_race", [("events", texEvs), ("barriers", ja [])], fun r => isFail r && jArrLen r "findings" == 1),
    ("texel_race", [("events", texEvs), ("barriers", ja [jo [("pos", .num 2), ("scope", .str "textures"), ("tex_ids", jNatArr [1])]])], isOk),
    ("accel_order", mkAccel 2 [], fun r => isFail r && jArrLen r "findings" ≥ 2),
    ("accel_order", mkAccel 0 [jNatArr [1, 2]], isOk),
    ("render_feedback", mkRf 5 "memoryless", fun r => isFail r && jArrLen r "findings" ≥ 2),
    ("render_feedback", mkRf 6 "private", isOk)
  ]

-- 7. wave7-security-det
private def checkWave7 (_ : Unit) : Bool :=
  let mkGuard (g : String) (maxLen bufBytes : Nat) : List (String × Json) := [
    ("access_name", .str "buf0"), ("guard", .str g), ("allow_zero_len", .bool true),
    ("stride", .num 4), ("elem_bytes", .num 4), ("max_len", .num maxLen), ("buf_bytes", .num bufBytes)]
  let mkRob (nm g : String) := [("kernel_name", .str nm), ("guards", ja [jo (mkGuard g 64 256)]), ("loop_tree", jo [("kind", .str "leaf"), ("body_ops", .num 10)]),
    ("max_step_budget", .num 100), ("spin_graph", jo [("num_tgs", .num 4), ("co_residency", .num 4), ("edges", ja [])])]
  let mkObs (b : Bool) := jo [("branch_trace", ja [ja [.num 10, .bool b]]), ("addr_trace", ja [])]
  let mkCt (k : String) (b2 : Bool) := [("witness", jo [("kernel", .str k), ("secret_bufs", jNatArr [0]), ("regs1", ja [jNatArr [1, 0]]), ("regs2", ja [jNatArr [1, 0]]),
    ("mem1", ja [jNatArr [0, 0, 1]]), ("mem2", ja [jNatArr [0, 0, 2]]), ("obs1", mkObs true), ("obs2", mkObs b2)])]
  let deadIr := "define void @k(i32 %x) {\nentry:\n  %d1 = add i32 %x, 1\n  %d2 = mul i32 %d1, 2\n  ret void\n}\n"
  let mkLeaf (b idx : Nat) := jo [("kind", .str "leaf"), ("batch_idx", .num b), ("inner_idx", .num idx), ("dtype", .str "f32")]
  let mkAdd (l r : Json) := jo [("kind", .str "bin"), ("op", .str "fadd"), ("dtype", .str "f32"), ("fast_math", .str "strict"), ("lhs", l), ("rhs", r)]
  let b1Tree := mkAdd (mkAdd (mkLeaf 0 0) (mkLeaf 0 1)) (mkLeaf 0 2)
  let mkBatch (item1 : Json) := [("single_launch", ja [b1Tree]), ("batched_launch", ja [ja [b1Tree], ja [item1]])]
  checkWaves [
    ("determinism_cert", [("kernel_name", .str "det_k"), ("mode", .str "strict"), ("grid_dim", .num 64), ("writes", ja [jo [("alloc", .num 0), ("stride_tid", .num 4), ("span_bytes", .num 4)]]), ("rmws", ja [jo [("kind", .str "int_red"), ("op", .str "add"), ("width", .num 32), ("ret_used", .bool false)]])], isOk),
    ("determinism_cert", [("kernel_name", .str "nondet_k"), ("mode", .str "strict"), ("grid_dim", .num 64), ("writes", ja []), ("rmws", ja [jo [("kind", .str "non_commuting"), ("name", .str "atomic_exchange")]])], isFail),
    ("determinism_cert", [("witness", jo [("run_a_hash", .str "a"), ("run_b_hash", .str "b"), ("byte_a", .num 1), ("byte_b", .num 2), ("inputs_identical", .bool true)])], fun r => jBoolEq r "refuted" true),
    ("guard_audit", mkGuard "if_ult_len" 256 1024, fun r => isOk r && jGet r "defect" == .null),
    ("guard_audit", mkGuard "min_len_minus_one" 256 1024, fun r => isFail r && jGet r "defect" != .null),
    ("robustness_cert", mkRob "wgsl_k" "if_ult_len", fun r => isOk r && jArrLen r "failures" == 0),
    ("robustness_cert", mkRob "wgsl_bad" "none", fun r => isFail r && jArrLen r "failures" ≥ 1),
    ("const_time", mkCt "aes_k" false, fun r => isFail r && jStr r "kind" == "ct-branch-leak"),
    ("const_time", mkCt "aes_ct" true, fun r => isOk r && tierIs r "none"),
    ("air_reduce", [("text", .str deadIr), ("mode", .str "elim_dead"), ("keep_vars", ja [])], fun r => isOk r && match jNat? r "before_instrs", jNat? r "after_instrs" with | some b, some a => a < b | _, _ => false),
    ("batch_inv", mkBatch (mkAdd (mkAdd (mkLeaf 1 0) (mkLeaf 1 1)) (mkLeaf 1 2)), fun r => isOk r && jStr r "status" == "proved_bit_exact"),
    ("batch_inv", mkBatch (mkAdd (mkLeaf 1 0) (mkAdd (mkLeaf 1 1) (mkLeaf 1 2))), fun r => isFail r && jStr r "status" == "not_congruent")
  ]

-- 8. wave8-symbolic-lifting
open AIRLean.IR.BitcodeLift AIRLean.Prove.ScalarEvol AIRLean.Prove.SliceMap AIRLean.Symb.CubeTree Std.Sat Std.Tactic.BVDecide in
private def checkWave8 (_ : Unit) : Bool :=
  let cfg := ja [jNatArr [1], jNatArr [2, 3], jNatArr [1], ja []]
  let dims := ja [jo [("dim", .num 16), ("stride_bound", .num 64)], jo [("dim", .num 16), ("stride_bound", .num 4)]]
  let rpcOk := checkWaves [
    ("wto_check", [("entry", .num 0), ("graph", cfg)], fun r => jBoolEq r "valid" true),
    ("wto_check", [("entry", .num 0), ("graph", cfg), ("wto", ja [jo [("kind", .str "vertex"), ("block", .num 0)]])], fun r => jBoolEq r "valid" false),
    ("multi_dim_bounds", [("elem_bytes", .num 4), ("buf_bytes", .num 1024), ("dims", dims)], fun r => jBoolEq r "in_bounds" true && jBoolEq r "no_wrap_32" true),
    ("multi_dim_bounds", [("elem_bytes", .num 4), ("buf_bytes", .num 1020), ("dims", dims)], fun r => jBoolEq r "in_bounds" false)
  ]
  let liftOk := decodeSignedVBR 0 == 0 && decodeSignedVBR 10 == 5 && decodeSignedVBR 11 == (-5) &&
    (decodeBinOp false 0).toOption == some .add && (decodeBinOp true 2).toOption == some .fmul && (decodeBinOp false 99).toOption.isNone &&
    (decodeCastOp 8).toOption == some .fpext && (decodeFCmpPred 1).toOption == some .oeq && (decodeICmpPred 36).toOption == some .ult &&
    (liftBitcode ⟨#[0x00, 0x01, 0x02, 0x03]⟩).toOption.isNone
  let env : SymEnv := fun i => if i == 0 then 7 else if i == 1 then 64 else 0
  let recExpr : ScevExpr := .addRec 0 (.symVar 0) (.symVar 1)
  let scevOk := evalRec env recExpr 10 == evalAt env recExpr 10 && evalAt env recExpr 10 == 647 &&
    checkGridStrideNoWrapB 1000000 65536 32 && !checkGridStrideNoWrapB 4294967290 64 32
  let initMem : Nat → Nat := (· + 100)
  let s2 : SliceNode := .copyRange 30 10 5 (.writeRange 10 5 777 .base)
  let sliceOk := readAt initMem s2 12 == 777 && readAt initMem s2 32 == 777 && readAt initMem s2 5 == 105 &&
    writesDisjointFromB s2 50 10 && !writesDisjointFromB s2 28 5
  let cnf : CNF Nat := ⟨#[[(0, true), (1, true)], [(0, true), (1, false)], [(0, false), (1, true)], [(0, false), (1, false)]]⟩
  let tree : CubeTree := .branch 0 (.leaf 0) (.leaf 1)
  let p0 : Array LRAT.IntAction := #[.addRup 6 #[2] #[5, 3], .addEmpty 7 #[5, 6, 4]]
  let p1 : Array LRAT.IntAction := #[.addRup 6 #[2] #[5, 1], .addEmpty 7 #[5, 6, 2]]
  rpcOk && liftOk && scevOk && sliceOk && tree.numLeaves == 2 && tree.cubes.length == 2 &&
    checkCubeTreeLratB cnf tree [(0, p0), (1, p1)] && !checkCubeTreeLratB cnf tree [(0, p0)]

-- 9. wave9-litmus-hw
open AIRLean.Verdict in
private def checkWave9 (_ : Unit) : Bool :=
  let mkGate (kind order fence : String) (weak : Nat) (extra : List (String × Json) := []) :=
    [("kind", .str kind), ("scope", .str "device"), ("order", .str order), ("fence", .str fence), ("profile_id", .str "apple-m4-pro-macos-27.2-26b123"), ("weak_count", .num weak)] ++ extra
  let hwRuns (n : Nat) := [("total_iterations", .num 1000), ("hardware_confirmed", .bool true), ("reproducible_runs", .num n)]
  let litmusOk :=
    (["MP", "SB", "LB", "IRIW", "CoRR", "WRC", "RWC"].all fun k =>
      callPure AIRLean.Cmd.WaveCheck.answerPure "litmus_kernel" [("kind", .str k), ("scope", .str "device"), ("order", .str "relaxed"), ("fence", .str "none")]
        fun r => isOk r && hasSubstr (jStr r "source") "kernel void litmus_") &&
    checkWaves [
      ("litmus_kernel", [("kind", .str "MP"), ("scope", .str "threadgroup"), ("order", .str "acq_rel"), ("fence", .str "tg_barrier")], fun r => isOk r && hasSubstr (jStr r "source") "threadgroup_barrier"),
      ("litmus_gate", mkGate "MP" "seq_cst" "device_barrier" 0, fun r => jStr r "classification" == "consistent" && jBoolEq r "flagged" false),
      ("litmus_gate", mkGate "CoRR" "relaxed" "none" 5 (hwRuns 2), fun r => jStr r "classification" == "msl-spec-violation" && tierIs r "confirmed" && jBoolEq r "flagged" true),
      ("litmus_gate", mkGate "CoRR" "relaxed" "none" 5 (hwRuns 1), fun r => tierIs r "suspect"),
      ("litmus_gate", mkGate "MP" "relaxed" "none" 3 (hwRuns 3), fun r => jStr r "classification" == "expected-weak" && tierIs r "none" && jBoolEq r "flagged" false)
    ] [("litmus_gate", [("kind", .str "MP"), ("profile_id", .str "no-such-mac")])]
  let ps := testedProfiles; let ids := ps.map (·.id)
  litmusOk && !ps.isEmpty && ids.eraseDups.length == ids.length &&
  [("Apple7", "M1"), ("Apple8", "M2"), ("Apple9", "M4"), ("Apple10", "M5"), ("Apple11", "M6")].all (fun (f, c) => ps.any fun p => p.family == f && hasSubstr p.chip c) &&
  ps.all (fun p => !p.id.isEmpty && p.simdWidth == 32 && p.maxThreads ≥ 1024 && p.tgMemoryWorks ≥ p.tgMemoryApiLimit &&
    p.verifiedRules.all (measuredRules.contains ·) && p.verifiedSources.all (measuredSources.contains ·) &&
    (!(p.naxCoopTensorLayoutVerified || p.naxConv2dLayoutVerified) || p.tensorNax)) &&
  buildTested "apple10" "27.3.1" "26c91" "Apple M5 Pro" &&
  buildTested "APPLE9" "27.2" "26b123" "Apple M4 Pro" &&
  !buildTested "Apple99" "99.0" "99Z99" "Apple M99"

-- 10. core1-report
private def checkCore1 (_ : Unit) : Bool :=
  let sampleDoc := jo [("schema", .str "airlean-findings"), ("schema_version", .num 1), ("airlean_version", .str "1.2.1"), ("exit_code", .num 1),
    ("findings", ja [jo [("kind", .str "oob-write"), ("tier", .str "definite"), ("kernel", .str "vec_add"), ("line", .num 42),
      ("src", .str "kernels/vec.metal:17"), ("fingerprint", .str "deadbeef01234567"), ("message", .str "OOB write <slot> & byte 1024"),
      ("details", jo [("rule", .str "out-of-bounds"), ("source", .str "sem")])]]),
    ("coverage", jo [("launches", .num 1), ("full", .num 1)])]
  let bugRow := jo [("id", .str "mlx-001"), ("lib", .str "mlx"), ("title", .str "OOB in softmax"), ("fixed", jStrArr ["0.25.0"]), ("kernels", jStrArr ["softmax"]), ("kinds", jStrArr ["oob-write"])]
  let baseAssump := jo [("k", jo [("A-MEM", .str "not_triggered")])]
  let curAssump := jo [("k", jo [("A-MEM", .str "violated")])]
  let docFs (extra : List (String × Json) := []) := ("doc", sampleDoc) :: extra
  checkRpcSuite AIRLean.Cmd.ReportCmd.handleRequestPure [
    ("ping", [], fun r => isOk r && jStr r "engine" == "airlean-report" && jArrLen r "ops" == 15),
    ("render_sarif", docFs, fun r => isOk r && jStr (jGet r "sarif") "version" == "2.1.0" && hasSubstr (jStr r "output") "oob-write"),
    ("render_junit", docFs, fun r => isOk r && hasSubstr (jStr r "output") "<testsuites" && hasSubstr (jStr r "output") "&lt;slot&gt;" && hasSubstr (jStr r "output") "&amp;"),
    ("render_github", docFs, fun r => isOk r && hasSubstr (jStr r "output") "::error"),
    ("render_markdown", docFs, fun r => isOk r && hasSubstr (jStr r "output") "vec_add"),
    ("render_xcode", docFs, fun r => isOk r && hasSubstr (jStr r "output") "error:"),
    ("render_html", docFs, fun r => isOk r && hasSubstr (jStr r "output") "<!DOCTYPE html>" && hasSubstr (jStr r "output") "&lt;slot&gt;"),
    ("render_suppress_toml", docFs [("reason", .str "known")], fun r => isOk r && hasSubstr (jStr r "output") "[[suppress]]" && hasSubstr (jStr r "output") "deadbeef01234567"),
    ("osv_export", [("bugs", ja [bugRow])], fun r => isOk r && jStr r "schema_version" == "1.6.0" && jNatEq r "count" 1),
    ("osv_check", [("bugs", ja [bugRow]), ("installed", jo [("mlx", .str "0.24.1")])], fun r => isOk r && jArrLen (jGet r "result") "matches" == 1),
    ("osv_check", [("bugs", ja [bugRow]), ("installed", jo [("mlx", .str "0.25.0")])], fun r => isOk r && jArrLen (jGet r "result") "matches" == 0),
    ("assumptions_diff", [("baseline", baseAssump), ("current", baseAssump)], fun r => isOk r && jBoolEq (jGet r "result") "regressed" false),
    ("assumptions_diff", [("baseline", baseAssump), ("current", curAssump)], fun r => isOk r && jBoolEq (jGet r "result") "regressed" true && jArrLen (jGet r "result") "violated" == 1),
    ("diagnostics", [("recording", jo [])], isOk),
    ("diagnostics", [("recording", jo [("dispatches", ja [jo [("seq", .num 0), ("kernel", .str "z"), ("grid", jNatArr [0, 1, 1]), ("tptg", jNatArr [32, 1, 1])]])])], fun r => isOk r && jArrLen (jGet r "result") "diagnostics" ≥ 1),
    ("report_lint", docFs [("report", .str "Found 0 CONFIRMED and 1 DEFINITE finding in vec_add.")], fun r => isOk r && jNatEq r "error_count" 0),
    ("report_lint", docFs [("report", .str "Found 5 CONFIRMED findings.")], fun r => isFail r && jArrLen r "errors" ≥ 1)
  ] [("render_sarif", []), ("no_such_report_op", [])]

-- 11. core2-engine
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

-- 12. core3-rec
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
  pure (rpcOk && codecOk)

-- 13. core4-hazard-abi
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

-- 14. core5-explain-perf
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

-- 15. core6-util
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

-- 16. verdict-ruleids-seal
open AIRLean.Verdict AIRLean.Verdict.Seal AIRLean.Verdict.Assumptions AIRLean.Verdict.StopReasons in
private def checkVerdictContracts (_ : Unit) : Bool :=
  let claimDef : Claim := { source := "sem", kind := "oob-write", tier := Seal.DEFINITE, kernel := "vec_add", line := some 12, rule := "out-of-bounds", observed := "", hasThread := true, nonce := some "n1", dispatchKey := some "dk1" }
  let claimConf : Claim := { claimDef with tier := Seal.CONFIRMED, observed := "gpu-validation" }
  let recDef : Record := { decider := "airlean-check", source := "sem", kind := "oob-write", tier := Seal.DEFINITE, kernel := "vec_add", line := some 12, rule := "out-of-bounds", nonce := some "n1", dispatchKey := some "dk1" }
  let recConf : Record := { recDef with decider := "verdictcheck", source := "triage", tier := Seal.CONFIRMED, observed := "gpu-validation" }
  let sealCases : List (List Record × List Claim × Nat) := [
    ([], [claimDef], 1), ([recDef], [claimDef], 0), ([recConf], [claimConf], 0),
    ([{ recConf with tier := Seal.DEFINITE }], [claimConf], 1),
    ([{ recDef with nonce := some "wrong" }], [claimDef], 1),
    ([{ recDef with dispatchKey := some "wrong" }], [claimDef], 1),
    ([recDef], [claimDef, claimDef], 1), ([], [{ claimDef with tier := "suspect" }], 0)
  ]
  let sealOk := (allowed { claimDef with source := "forged-python-source" }).isEmpty &&
    allowed { claimDef with source := "prove" } == [("proveCheck", "prove")] &&
    allowed { claimDef with source := "wavecheck" } == [("wavecheck", "wavecheck")] &&
    sealCases.all (fun (rs, cs, n) => (verifySeals rs cs).length == n) &&
    Record.ofJson? recConf.toJson == some recConf
  let ids := ruleIdList
  let ruleOk := !ruleIds.isEmpty && ids.eraseDups.length == ids.length && ruleIds.all (fun (id, b) => !id.isEmpty && !b.isEmpty) &&
    measuredRules.all (ids.contains ·) && replayedRules.all (ids.contains ·)
  let assumpOk := registry.length == 25 && validIds.eraseDups.length == 25 &&
    ["A-MEM", "A-SIMD", "A-LLVM14", "A-PROVE-DISJOINT-BUFS"].all isKnown && !isKnown "A-NONEXISTENT" &&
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

-- 17. native-cli-pipeline
open AIRLean.Native.CliArgs AIRLean.Native.RecReader AIRLean.Native.MetalHost AIRLean.Native.MetalToolchain AIRLean.Native.Pipeline AIRLean.Cmd.NativeChecks in
private def checkNativeCli (_ : Unit) : Bool :=
  let cliOk (args : List String) (p : ParsedCmd → Bool) := match parseCliArgs args with | .ok c => p c | .error _ => false
  let cliPass := cliOk ["--help"] (·.showHelp) && cliOk ["--version"] (·.showVersion) &&
    cliOk ["analyze", "rec.jsonl", "--no-gpu", "--format=sarif", "--max-per-kernel", "5"] (fun c => c.cmdPath == ["analyze"] && c.hasFlag "no-gpu" && c.getFlag? "format" == some "sarif" && c.getFlagNat "max-per-kernel" == 5) &&
    cliOk ["rec", "validate", "r.jsonl"] (fun c => c.cmdPath == ["rec", "validate"] && c.positionals == ["r.jsonl"]) &&
    cliOk ["osv", "check", "--version", "0.32.4"] (fun c => c.cmdPath == ["osv", "check"] && !c.showVersion && c.getFlag? "version" == some "0.32.4") &&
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
  cliPass && gateSealOk && fuzzOk && hostJsonOk && replayExactOk && specRoundtripOk && bogusReplayRejected &&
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
  [ ("wave1-universal", fun () => checkWave1IO)
  , pureS "wave2-float-quant" checkWave2, pureS "wave3-memory-residency" checkWave3
  , pureS "wave4-concurrency" checkWave4, pureS "wave5-differential" checkWave5
  , pureS "wave6-graphics-raytrace" checkWave6, pureS "wave7-security-det" checkWave7
  , pureS "wave8-symbolic-lifting" checkWave8, pureS "wave9-litmus-hw" checkWave9
  , pureS "core1-report" checkCore1, pureS "core2-engine" checkCore2
  , ("core3-rec", fun () => checkCore3IO), ("core4-hazard-abi", fun () => checkCore4IO)
  , pureS "core5-explain-perf" checkCore5, pureS "core6-util" checkCore6
  , pureS "verdict-ruleids-seal" checkVerdictContracts, pureS "native-cli-pipeline" checkNativeCli ]

end AIRLean.Cmd.NativeSuiteWaves
