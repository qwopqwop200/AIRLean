import Lean.Data.Json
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
import AIRLean.Rec.Blobs
import Cmd.NativeChecks

/-!
# Compiled Native Lean 4 Test Suites for Waves 1–9, Core 1–6, Verdict Contracts, and Native CLI

Replaces the removed Python JSON-RPC and unit/mock pytest suites (`tests/lean/`, `tests/sem/`,
`tests/hazard/`, `tests/symb/`, `tests/core/`) with 17 compiled native Lean 4 test suites
registered in `CmdTest.NativeSuite` (`lake exe airlean-test native-suite`, running 37 suites
total together with the 20 core prove/verdict suites in `CmdTest/NativeSuite.lean`).

All definitions are total (zero `sorry`, zero `partial def`, zero forbidden tokens).
-/

namespace AIRLean.Cmd.NativeSuiteWaves

open Lean

/-! ## Compact JSON & String Assertion Helpers -/

private def jGet (j : Json) (k : String) : Json :=
  (j.getObjVal? k).toOption.getD .null

private def jBool (j : Json) (k : String) : Bool :=
  match jGet j k with
  | .bool b => b
  | _ => false

private def jBoolEq (j : Json) (k : String) (expected : Bool) : Bool :=
  match jGet j k with
  | .bool b => b == expected
  | _ => false

private def jStr (j : Json) (k : String) : String :=
  match jGet j k with
  | .str s => s
  | _ => ""

private def jNat? (j : Json) (k : String) : Option Nat :=
  match jGet j k with
  | .num n => if n.exponent == 0 && n.mantissa ≥ 0 then some n.mantissa.toNat else none
  | _ => none

private def jNatEq (j : Json) (k : String) (expected : Nat) : Bool :=
  jNat? j k == some expected

private def jArrLen (j : Json) (k : String) : Nat :=
  match jGet j k with
  | .arr a => a.size
  | _ => 0

private def jArrHasStr (j : Json) (k : String) (needle : String) : Bool :=
  match jGet j k with
  | .arr a => a.toList.any fun v => v == Json.str needle
  | _ => false

private def hasSubstr (hay needle : String) : Bool :=
  if needle.isEmpty then true
  else (hay.splitOn needle).length > 1

private def expectOk (r : Except String Json) (p : Json → Bool) : Bool :=
  match r with
  | .ok j => p j
  | .error _ => false

private def expectErr (r : Except String Json) : Bool :=
  match r with
  | .error _ => true
  | .ok _ => false

private def wavePure (j : Json) (p : Json → Bool) : Bool :=
  expectOk (AIRLean.Cmd.WaveCheck.answerPure j) p

private def wavePureErr (j : Json) : Bool :=
  expectErr (AIRLean.Cmd.WaveCheck.answerPure j)

private def reportPure (j : Json) (p : Json → Bool) : Bool :=
  expectOk (AIRLean.Cmd.ReportCmd.handleRequestPure j) p

private def reportPureErr (j : Json) : Bool :=
  expectErr (AIRLean.Cmd.ReportCmd.handleRequestPure j)

private def enginePure (j : Json) (p : Json → Bool) : Bool :=
  expectOk (AIRLean.Cmd.EngineCmd.handleRequestPure j) p

private def enginePureErr (j : Json) : Bool :=
  expectErr (AIRLean.Cmd.EngineCmd.handleRequestPure j)

private def explainPure (j : Json) (p : Json → Bool) : Bool :=
  expectOk (AIRLean.Cmd.ExplainPerfCmd.handleRequestPure j) p

private def explainPureErr (j : Json) : Bool :=
  expectErr (AIRLean.Cmd.ExplainPerfCmd.handleRequestPure j)

private def utilPure (j : Json) (p : Json → Bool) : Bool :=
  p (AIRLean.Cmd.UtilCmd.handleRequestPure j)

-- ============================================================================
-- 1. wave1-universal: Wave 1 Universal Metal Checks + Metallib
-- ============================================================================
namespace SWave1

private def checkAbi (_ : Unit) : Bool :=
  let hostClean := Json.mkObj [
    ("name", .str "S"), ("size", .num 16), ("align", .num 4), ("stride", .num 16),
    ("fields", .arr #[
      Json.mkObj [("name", .str "a"), ("offset", .num 0), ("size", .num 4), ("align", .num 4)],
      Json.mkObj [("name", .str "b"), ("offset", .num 4), ("size", .num 12), ("align", .num 4)]
    ])
  ]
  let airClean := Json.mkObj [
    ("name", .str "S"), ("size", .num 16), ("align", .num 4), ("alloc", .num 16),
    ("fields", .arr #[
      Json.mkObj [("index", .num 0), ("offset", .num 0), ("size", .num 4), ("align", .num 4)],
      Json.mkObj [("index", .num 1), ("offset", .num 4), ("size", .num 12), ("align", .num 4)]
    ])
  ]
  let airSkew := Json.mkObj [
    ("name", .str "S"), ("size", .num 32), ("align", .num 16), ("alloc", .num 32),
    ("fields", .arr #[
      Json.mkObj [("index", .num 0), ("offset", .num 0), ("size", .num 4), ("align", .num 4)],
      Json.mkObj [("index", .num 1), ("offset", .num 16), ("size", .num 16), ("align", .num 16)]
    ])
  ]
  wavePure (Json.mkObj [("op", .str "abi_layout"), ("host", hostClean), ("air", airClean)])
    (fun r => jBoolEq r "ok" true && jStr r "tier" == "none" && jArrLen r "mismatches" == 0) &&
  wavePure (Json.mkObj [("op", .str "abi_layout"), ("host", hostClean), ("air", airSkew)])
    (fun r => jBoolEq r "ok" false && jStr r "tier" == "definite" && jArrLen r "mismatches" ≥ 1)

private def checkAlloc (_ : Unit) : Bool :=
  let clean := Json.mkObj [
    ("op", .str "alloc_mismatch"), ("buffer", .str "out"),
    ("alloc_bytes", .num 1024), ("offset", .num 0), ("elem_size", .num 4), ("count", .num 256)
  ]
  let oob := Json.mkObj [
    ("op", .str "alloc_mismatch"), ("buffer", .str "out"),
    ("alloc_bytes", .num 512), ("offset", .num 0), ("elem_size", .num 4), ("count", .num 256)
  ]
  let wrap32 := Json.mkObj [
    ("op", .str "alloc_mismatch"), ("buffer", .str "big"), ("mode", .str "wrap32"),
    ("alloc_bytes", .num 16), ("elem_size", .num 4), ("count", .num 1073741828)
  ]
  wavePure clean (fun r => jBoolEq r "ok" true && jStr r "tier" == "none") &&
  wavePure oob (fun r => jBoolEq r "ok" false && jStr r "tier" == "definite" && jArrLen r "findings" ≥ 1) &&
  wavePure wrap32 (fun r => jBoolEq r "ok" false && jStr r "tier" == "definite")

private def checkFastMath (_ : Unit) : Bool :=
  let strictSite := Json.mkObj [
    ("fn_name", .str "k_nan"), ("line", .num 12), ("pred", .str "uno"),
    ("guard_kind", .str "isnan"), ("folded", .str "preserved")
  ]
  let fastElided := Json.mkObj [
    ("fn_name", .str "k_nan"), ("line", .num 12), ("pred", .str "uno"),
    ("flags", .arr #[.str "nnan"]), ("guard_kind", .str "isnan"), ("folded", .str "folded_false")
  ]
  let reqBug := Json.mkObj [
    ("op", .str "fast_math_elision"),
    ("strict", Json.mkObj [("mode", .str "strict"), ("sites", .arr #[strictSite])]),
    ("fast", Json.mkObj [("mode", .str "fast"), ("sites", .arr #[fastElided])])
  ]
  let reqClean := Json.mkObj [
    ("op", .str "fast_math_elision"),
    ("strict", Json.mkObj [("mode", .str "strict"), ("sites", .arr #[strictSite])]),
    ("fast", Json.mkObj [("mode", .str "fast"), ("sites", .arr #[strictSite])])
  ]
  wavePure reqBug (fun r => jBoolEq r "ok" false && jArrLen r "findings" == 1) &&
  wavePure reqClean (fun r => jBoolEq r "ok" true && jArrLen r "findings" == 0)

private def checkTriangulate (_ : Unit) : Bool :=
  let agxBug := Json.mkObj [
    ("op", .str "compiler_triangulate"),
    ("lean_hash", .str "aaa"), ("unopt_gpu_hash", .str "aaa"), ("opt_gpu_hash", .str "bbb")
  ]
  let agxClean := Json.mkObj [
    ("op", .str "compiler_triangulate"),
    ("lean_hash", .str "aaa"), ("unopt_gpu_hash", .str "aaa"), ("opt_gpu_hash", .str "aaa")
  ]
  let agxBadPrecond := Json.mkObj [
    ("op", .str "compiler_triangulate"), ("taint_free", .bool false),
    ("lean_hash", .str "aaa"), ("unopt_gpu_hash", .str "aaa"), ("opt_gpu_hash", .str "bbb")
  ]
  let fcBug := Json.mkObj [
    ("op", .str "fc_triangulate"),
    ("lean_hash", .str "aaa"), ("const_gpu_hash", .str "aaa"), ("fc_gpu_hash", .str "ccc")
  ]
  let fcClean := Json.mkObj [
    ("op", .str "fc_triangulate"),
    ("lean_hash", .str "aaa"), ("const_gpu_hash", .str "aaa"), ("fc_gpu_hash", .str "aaa")
  ]
  wavePure agxBug (fun r => jBoolEq r "is_miscompile" true && jBoolEq r "precond_ok" true) &&
  wavePure agxClean (fun r => jBoolEq r "is_miscompile" false) &&
  wavePure agxBadPrecond (fun r => jBoolEq r "is_miscompile" false && jBoolEq r "precond_ok" false) &&
  wavePure fcBug (fun r => jBoolEq r "is_miscompile" true) &&
  wavePure fcClean (fun r => jBoolEq r "is_miscompile" false)

private def checkTgAndUb (_ : Unit) : Bool :=
  let ptgBug := Json.mkObj [
    ("op", .str "partial_tg"), ("grid", .num 4), ("tpt", .num 32), ("buf_elems", .num 100),
    ("has_guard", .bool false), ("is_threadgroups", .bool true)
  ]
  let ptgSafe := Json.mkObj [
    ("op", .str "partial_tg"), ("grid", .num 4), ("tpt", .num 32), ("buf_elems", .num 100),
    ("has_guard", .bool true), ("is_threadgroups", .bool true)
  ]
  let redBug := Json.mkObj [
    ("op", .str "partial_tg_reduction"), ("kernel", .str "sum_k"),
    ("scope", .str "thread"), ("dispatch_tg_size", .num 64), ("actual_tg_size", .num 40),
    ("read_slots", .num 64), ("zero_init_tail", .bool false)
  ]
  let redSafe := Json.mkObj [
    ("op", .str "partial_tg_reduction"), ("kernel", .str "sum_k"),
    ("scope", .str "thread"), ("dispatch_tg_size", .num 64), ("actual_tg_size", .num 40),
    ("read_slots", .num 64), ("zero_init_tail", .bool true)
  ]
  let ubClampBug := Json.mkObj [
    ("op", .str "msl_ub_lint"), ("check", .str "clamp"), ("function", .str "k"),
    ("line", .num 5), ("lo", .num 10), ("hi", .num 2)
  ]
  let ubClampOk := Json.mkObj [
    ("op", .str "msl_ub_lint"), ("check", .str "clamp"), ("function", .str "k"),
    ("line", .num 5), ("lo", .num 2), ("hi", .num 10)
  ]
  let ubVecBug := Json.mkObj [
    ("op", .str "msl_ub_lint"), ("check", .str "vector_lane"), ("function", .str "k"),
    ("line", .num 8), ("width", .num 4), ("lane_idx", .num 4)
  ]
  let ubConst64k := Json.mkObj [
    ("op", .str "msl_ub_lint"), ("check", .str "const64k"), ("symbol", .str "lut"),
    ("addr_space", .num 2), ("byte_size", .num 70000)
  ]
  let ubCycle := Json.mkObj [
    ("op", .str "msl_ub_lint"), ("check", .str "call_cycle"),
    ("call_graph", .arr #[
      Json.mkObj [("caller", .str "a"), ("callees", .arr #[.str "b"])],
      Json.mkObj [("caller", .str "b"), ("callees", .arr #[.str "a"])]
    ])
  ]
  wavePure ptgBug (fun r => jBoolEq r "ok" false && jGet r "witness" != .null) &&
  wavePure ptgSafe (fun r => jBoolEq r "ok" true && jGet r "witness" == .null) &&
  wavePure redBug (fun r => jBoolEq r "ok" false && jGet r "witness" != .null) &&
  wavePure redSafe (fun r => jBoolEq r "ok" true && jGet r "witness" == .null) &&
  wavePure ubClampBug (fun r => jBoolEq r "ok" false && jArrLen r "findings" == 1) &&
  wavePure ubClampOk (fun r => jBoolEq r "ok" true) &&
  wavePure ubVecBug (fun r => jBoolEq r "ok" false && jArrLen r "findings" == 1) &&
  wavePure ubConst64k (fun r => jBoolEq r "ok" false) &&
  wavePure ubCycle (fun r => jBoolEq r "ok" false && jArrLen r "findings" ≥ 1)

private def checkMetallibIO : IO Bool := do
  let badBytes : ByteArray := ByteArray.mk #[0x00, 0x01, 0x02, 0x03]
  let magicBytes : ByteArray := ByteArray.mk #[0x4d, 0x54, 0x4c, 0x42]
  let directOk :=
    !AIRLean.IR.Metallib.hasMagic badBytes &&
    AIRLean.IR.Metallib.hasMagic magicBytes &&
    (match AIRLean.IR.Metallib.parse badBytes with | .error _ => true | .ok _ => false) &&
    (match AIRLean.IR.Metallib.parse magicBytes with | .error _ => true | .ok _ => false)
  let missingResp ← AIRLean.Cmd.WaveCheck.answerIO (Json.mkObj [
    ("op", .str "metallib_audit"),
    ("path", .str "/nonexistent/airlean_native_suite_missing.metallib")
  ])
  let missingOk := jBoolEq missingResp "ok" false && !((jStr missingResp "error").isEmpty)
  let pingResp ← AIRLean.Cmd.WaveCheck.answerIO (Json.mkObj [("op", .str "ping")])
  let pingOk := jBoolEq pingResp "ok" true && jArrLen pingResp "ops" ≥ 50
  pure (directOk && missingOk && pingOk)

def checkIO : IO Bool := do
  let mOk ← checkMetallibIO
  pure (checkAbi () && checkAlloc () && checkFastMath () && checkTriangulate () && checkTgAndUb () &&
        wavePureErr (Json.mkObj [("op", .str "nonexistent_wave_op")]) && mOk)

end SWave1

-- ============================================================================
-- 2. wave2-float-quant: FloatBV, PackedFloat, QuantFormat, DualAd, FP Checks
-- ============================================================================
namespace SWave2

open AIRLean.IR AIRLean.Sem AIRLean.Prove AIRLean.Symb

private def evalDag1 (w : Nat) (xBits : UInt64) (build : Dag → Arg → Dag × Arg) : UInt64 :=
  let (d, out) := build ({} : Dag) (.imm xBits.toNat)
  let V := d.evalV (fun _ => 0) (fun _ => 0)
  UInt64.ofNat (out.val V w).toNat

private def evalDag2 (w : Nat) (aBits bBits : UInt64) (build : Dag → Arg → Arg → Dag × Arg) : UInt64 :=
  let (d, out) := build ({} : Dag) (.imm aBits.toNat) (.imm bBits.toNat)
  let V := d.evalV (fun _ => 0) (fun _ => 0)
  UInt64.ofNat (out.val V w).toNat

private def checkFloatBvParity (_ : Unit) : Bool :=
  -- FP16 (half): 1.0 = 0x3C00, -1.0 = 0xBC00, +Inf = 0x7C00, qNaN = 0x7E00, subnorm = 0x0001
  let h1 : UInt64 := 0x3C00; let hm1 : UInt64 := 0xBC00
  let hInf : UInt64 := 0x7C00; let hNan : UInt64 := 0x7E00; let hSub : UInt64 := 0x0001
  let halfOk :=
    evalDag1 16 h1 (fun d a => FloatBV.fneg d .half a) == Sem.Float.fneg .half h1 &&
    evalDag1 16 hm1 (fun d a => FloatBV.fabs d .half a) == Sem.Float.fabs .half hm1 &&
    evalDag1 16 hSub (fun d a => FloatBV.fflush d .half a) == Sem.Float.flush .half hSub &&
    evalDag2 16 hNan h1 (fun d a b => FloatBV.fminmax d true .half false a b) ==
      Sem.Float.minmax true false .half false hNan h1 &&
    evalDag2 16 hInf h1 (fun d a b => FloatBV.fminmax d true .half false a b) == hInf &&
    evalDag2 1 hNan h1 (fun d a b => FloatBV.fcmp d .uno .half false a b) == 1 &&
    evalDag2 1 h1 hInf (fun d a b => FloatBV.fcmp d .olt .half false a b) == 1
  -- BF16 <-> F32 exact parity (including NaN, Inf, subnormal, normal)
  let bf1 : UInt64 := 0x3F80; let bfNan : UInt64 := 0x7FC1; let f32One : UInt64 := 0x3F800000
  let f32Sub : UInt64 := 0x00000001; let f32Nan : UInt64 := 0x7FC00005
  let bfOk :=
    evalDag1 32 bf1 (fun d a => FloatBV.bf16ToF32 d false a) == f32One &&
    evalDag1 32 bfNan (fun d a => FloatBV.bf16ToF32 d false a) == Sem.Float.qnan .float &&
    evalDag1 16 f32One (fun d a => FloatBV.f32ToBf16 d false a) == bf1 &&
    evalDag1 16 f32Sub (fun d a => FloatBV.f32ToBf16 d false a) == 0 &&
    evalDag1 16 f32Nan (fun d a => FloatBV.f32ToBf16 d false a) == Sem.Float.qnan .bfloat
  -- PackedFloat (FP8 E4M3FN, FP8 E5M2, FP4 E2M1, UE8M0)
  let packedOk :=
    PackedFloat.fp8E4M3ToF32 0x7F == PackedFloat.qnan32 &&
    PackedFloat.fp8E4M3ToF32 0x38 == 0x3F800000 && -- 1.0 in E4M3
    PackedFloat.fp8E5M2ToF32 0x7C == 0x7F800000 && -- +Inf in E5M2
    PackedFloat.fp8E5M2ToF32 0x7D == PackedFloat.qnan32 &&
    PackedFloat.fp4E2M1ToF32 0x02 == 0x3F800000 && -- 1.0 in MXFP4 E2M1
    PackedFloat.fp4E2M1ToF32 0x0A == 0xBF800000 && -- -1.0 in MXFP4 E2M1
    PackedFloat.fp8UE8M0ToF32 0x7F == 0x3F800000 && -- 2^0 = 1.0
    PackedFloat.fp8UE8M0ToF32 0xFF == PackedFloat.qnan32
  halfOk && bfOk && packedOk

private def checkQuantRpc (_ : Unit) : Bool :=
  -- UE4M3: 0x7F -> 480.0 (0x43F00000), not NaN; 0x38 -> 1.0 (0x3F800000); roundtrip
  let q1 := wavePure (Json.mkObj [("op", .str "quant_format"), ("action", .str "ue4m3_to_f32"), ("bits", .num 0x7F)])
    (fun r => jNatEq r "f32_bits" 0x43F00000)
  let q2 := wavePure (Json.mkObj [("op", .str "quant_format"), ("action", .str "f32_to_ue4m3"), ("f32_bits", .num 0x3F800000)])
    (fun r => jNatEq r "bits" 0x38)
  let q3 := wavePure (Json.mkObj [("op", .str "quant_format"), ("action", .str "fp6_e2m3_to_f32"), ("bits", .num 0x08)])
    (fun r => jNatEq r "f32_bits" 0x3F800000)
  let q4 := wavePure (Json.mkObj [("op", .str "quant_format"), ("action", .str "fp6_e3m2_to_f32"), ("bits", .num 0x0C)])
    (fun r => jNatEq r "f32_bits" 0x3F800000)
  -- NVFP4 dequant with already-decoded binary32 operands: zero block scale -> 0.0; 1.0 * 2.0 + 0.0 -> 2.0
  let q5 := wavePure (Json.mkObj [
    ("op", .str "quant_format"), ("action", .str "dequant"), ("spec", .str "nvfp4"),
    ("q_bits", .num 0x3F800000), ("block_scale_bits", .num 0), ("global_scale_bits", .num 0x3F800000)
  ]) (fun r => jStr r "spec" == "NVFP4" && jNatEq r "f32_bits" 0)
  let q6 := wavePure (Json.mkObj [
    ("op", .str "quant_format"), ("action", .str "dequant"), ("spec", .str "mxfp6_e2m3"),
    ("q_bits", .num 0x3F800000), ("block_scale_bits", .num 0x40000000), ("zp_or_min_bits", .num 0)
  ]) (fun r => jStr r "spec" == "MXFP6_E2M3" && jNatEq r "f32_bits" 0x40000000)
  q1 && q2 && q3 && q4 && q5 && q6

private def checkDualAdAndFpSens (_ : Unit) : Bool :=
  let adGood := ["linear", "quadratic", "rmsnorm", "swiglu", "softmax"].all fun preset =>
    wavePure (Json.mkObj [("op", .str "dual_ad"), ("preset", .str preset)])
      (fun r => jBoolEq r "ok" true && jBoolEq r "adjoint_equiv" true)
  let adBad := wavePure (Json.mkObj [("op", .str "dual_ad"), ("preset", .str "rmsnorm_buggy")])
    (fun r => jBoolEq r "ok" false && jBoolEq r "adjoint_equiv" false)
  let simpleIr :=
    "define void @f(float %a, float %b) {\n" ++
    "entry:\n" ++
    "  %sum = fadd float %a, %b\n" ++
    "  ret void\n}\n"
  let fpExtOk := wavePure (Json.mkObj [
    ("op", .str "fp_extract"), ("text", .str simpleIr), ("function", .str "f"),
    ("target", .str "sum"), ("format", .str "float"),
    ("box", .arr #[
      Json.mkObj [("name", .str "a"), ("lo", .num 1), ("hi", .num 2)],
      Json.mkObj [("name", .str "b"), ("lo", .num 1), ("hi", .num 2)]
    ])
  ]) (fun r => jBoolEq r "ok" true && jBoolEq r "acyclic" true && jGet r "bound" != .null)
  let cancelOk := wavePure (Json.mkObj [
    ("op", .str "cancel_cert"), ("kind", .str "variance"),
    ("xs", .arr #[.num 1000000, .num 1000001, .num 1000002]),
    ("computed_var", .num 0), ("tol", .arr #[.num 1, .num 100])
  ]) (fun r => jBoolEq r "refuted" true)
  let fmDivDef := wavePure (Json.mkObj [
    ("op", .str "fastmath_div"), ("format", .str "float"),
    ("safe_lane", Json.mkObj [("cls", .str "fin"), ("val", .num 1)]),
    ("fast_lane", Json.mkObj [("cls", .str "nan")])
  ]) (fun r => jStr r "tier" == "definite" && jStr r "kind" == "finite_vs_nan")
  let fmDivClean := wavePure (Json.mkObj [
    ("op", .str "fastmath_div"), ("format", .str "float"),
    ("safe_lane", Json.mkObj [("cls", .str "fin"), ("val", .num 1)]),
    ("fast_lane", Json.mkObj [("cls", .str "fin"), ("val", .num 1)])
  ]) (fun r => jStr r "tier" == "clean")
  let blameOk := wavePure (Json.mkObj [
    ("op", .str "blame_cert"),
    ("tol", .arr #[.num 1, .num 100]), ("base_err", .num 1),
    ("blame_set", .arr #[.num 1]), ("promoted_err", .num 0),
    ("drop_evals", .arr #[.arr #[.num 1, .num 1]])
  ]) (fun r => jBoolEq r "valid" true)
  let cfConfirmed := wavePure (Json.mkObj [
    ("op", .str "cross_framework"), ("blamed", .str "mlx"), ("kind", .str "special"),
    ("reps", .num 3), ("fresh", .str "REPRODUCED"), ("blamed_status", .str "confirmed"),
    ("own_cpu_status", .str "within")
  ]) (fun r => jBoolEq r "confirmed" true)
  let cfSuspect := wavePure (Json.mkObj [
    ("op", .str "cross_framework"), ("blamed", .str "mlx"), ("kind", .str "special"),
    ("reps", .num 3), ("fresh", .str "REPRODUCED"), ("blamed_status", .str "confirmed"),
    ("own_cpu_status", .str "unchecked"), ("peers", .arr #[])
  ]) (fun r => jBoolEq r "confirmed" false && jBoolEq r "has_arbiter" false)
  adGood && adBad && fpExtOk && cancelOk && fmDivDef && fmDivClean && blameOk && cfConfirmed && cfSuspect

def check (_ : Unit) : Bool :=
  checkFloatBvParity () && checkQuantRpc () && checkDualAdAndFpSens ()

end SWave2

-- ============================================================================
-- 3. wave3-memory-residency: Heap Alias/Remanence, Purge, ArgBuf, IOSurface, MTL4
-- ============================================================================
namespace SWave3

private def checkRemanenceAndIndirect (_ : Unit) : Bool :=
  let priorBuf := Json.mkObj [("uid", .num 10), ("heap_uid", .num 1), ("heap_type", .num 1), ("heap_off", .num 0), ("len", .num 256)]
  let newBuf := Json.mkObj [("uid", .num 20), ("heap_uid", .num 1), ("heap_type", .num 1), ("heap_off", .num 0), ("len", .num 256)]
  let remDirty := Json.mkObj [
    ("op", .str "remanence"),
    ("init", .arr #[Json.mkObj [("uid", .num 10), ("ivs", .arr #[.arr #[.num 0, .num 256]])]]),
    ("chain", .arr #[Json.mkObj [("kind", .str "heap_alias"), ("op_n", .num 1), ("prior", priorBuf), ("new", newBuf)]]),
    ("consumer_uid", .num 20), ("consumed", .arr #[.arr #[.num 0, .num 64]])
  ]
  let remClean := Json.mkObj [
    ("op", .str "remanence"),
    ("init", .arr #[Json.mkObj [("uid", .num 10), ("ivs", .arr #[.arr #[.num 0, .num 256]])]]),
    ("chain", .arr #[
      Json.mkObj [("kind", .str "heap_alias"), ("op_n", .num 1), ("prior", priorBuf), ("new", newBuf)],
      Json.mkObj [("kind", .str "blit_fill"), ("op_n", .num 2), ("uid", .num 20), ("lo", .num 0), ("hi", .num 256)]
    ]),
    ("consumer_uid", .num 20), ("consumed", .arr #[.arr #[.num 0, .num 64]])
  ]
  let indDirty := Json.mkObj [
    ("op", .str "indirect_unwritten"),
    ("chain", .arr #[Json.mkObj [("kind", .str "alloc_uninit"), ("op_n", .num 1), ("uid", .num 5), ("len", .num 64)]]),
    ("args_uid", .num 5), ("args_off", .num 0), ("args_size", .num 12)
  ]
  let indClean := Json.mkObj [
    ("op", .str "indirect_unwritten"),
    ("chain", .arr #[
      Json.mkObj [("kind", .str "alloc_uninit"), ("op_n", .num 1), ("uid", .num 5), ("len", .num 64)],
      Json.mkObj [("kind", .str "dispatch_write"), ("op_n", .num 2), ("uid", .num 5), ("written", .arr #[.arr #[.num 0, .num 16]])]
    ]),
    ("args_uid", .num 5), ("args_off", .num 0), ("args_size", .num 12)
  ]
  wavePure remDirty (fun r => jStr r "tier" == "definite") &&
  wavePure remClean (fun r => jStr r "tier" == "none") &&
  wavePure indDirty (fun r => jStr r "tier" == "definite") &&
  wavePure indClean (fun r => jStr r "tier" == "none")

private def checkPurgeArgBufIosurfaceMtl4 (_ : Unit) : Bool :=
  let purgeEvict := Json.mkObj [
    ("op", .str "host_lifecycle"), ("check", .str "purge"),
    ("events", .arr #[.str "set_volatile", .str "os_evict"]), ("access_proven", .bool true)
  ]
  let purgeSafe := Json.mkObj [
    ("op", .str "host_lifecycle"), ("check", .str "purge"),
    ("events", .arr #[.str "set_volatile", .str "set_non_volatile"]), ("access_proven", .bool true)
  ]
  let waitCycle := Json.mkObj [
    ("op", .str "host_lifecycle"), ("check", .str "wait_cycle"),
    ("edges", .arr #[
      Json.mkObj [("src", Json.mkObj [("kind", .str "cb"), ("id", .num 1)]),
                  ("dst", Json.mkObj [("kind", .str "cb"), ("id", .num 2)])],
      Json.mkObj [("src", Json.mkObj [("kind", .str "cb"), ("id", .num 2)]),
                  ("dst", Json.mkObj [("kind", .str "cb"), ("id", .num 1)])]
    ]),
    ("witness", .arr #[
      Json.mkObj [("kind", .str "cb"), ("id", .num 1)],
      Json.mkObj [("kind", .str "cb"), ("id", .num 2)],
      Json.mkObj [("kind", .str "cb"), ("id", .num 1)]
    ])
  ]
  let argNonRes := Json.mkObj [
    ("op", .str "arg_buf"),
    ("slot", Json.mkObj [("slot_idx", .num 0), ("kind", .str "buffer"), ("resident", .bool false)]),
    ("reflected", Json.mkObj [("slot_idx", .num 0), ("expected_kind", .str "buffer"), ("arg_access_proven", .bool true)])
  ]
  let argGood := Json.mkObj [
    ("op", .str "arg_buf"),
    ("slot", Json.mkObj [("slot_idx", .num 0), ("kind", .str "buffer"), ("resident", .bool true), ("usage_mask", .num 3)]),
    ("reflected", Json.mkObj [("slot_idx", .num 0), ("expected_kind", .str "buffer"), ("required_usage", .num 1)])
  ]
  let iosOk := Json.mkObj [
    ("op", .str "iosurface_check"), ("format", .str "nv12"),
    ("luma_width", .num 64), ("luma_height", .num 64),
    ("planes", .arr #[
      Json.mkObj [("plane_idx", .num 0), ("width", .num 64), ("height", .num 64),
                  ("bytes_per_row", .num 64), ("bytes_per_element", .num 1), ("alloc_bytes", .num 4096)],
      Json.mkObj [("plane_idx", .num 1), ("width", .num 32), ("height", .num 32),
                  ("bytes_per_row", .num 64), ("bytes_per_element", .num 2), ("alloc_bytes", .num 2048)]
    ])
  ]
  let iosBad := Json.mkObj [
    ("op", .str "iosurface_check"), ("format", .str "nv12"),
    ("luma_width", .num 64), ("luma_height", .num 64),
    ("planes", .arr #[
      Json.mkObj [("plane_idx", .num 0), ("width", .num 64), ("height", .num 64),
                  ("bytes_per_row", .num 65), ("bytes_per_element", .num 1), ("alloc_bytes", .num 4096)],
      Json.mkObj [("plane_idx", .num 1), ("width", .num 16), ("height", .num 32),
                  ("bytes_per_row", .num 64), ("bytes_per_element", .num 2), ("alloc_bytes", .num 2048)]
    ])
  ]
  let mtl4Race := Json.mkObj [
    ("op", .str "mtl4_order"), ("mode", .str "order"), ("barriers", .arr #[]),
    ("op_a", Json.mkObj [("n", .num 1), ("enc", .num 0), ("cb", .num 0), ("stage", .num 1), ("buf_uid", .num 9)]),
    ("op_b", Json.mkObj [("n", .num 3), ("enc", .num 0), ("cb", .num 0), ("stage", .num 1), ("buf_uid", .num 9)])
  ]
  let mtl4Safe := Json.mkObj [
    ("op", .str "mtl4_order"), ("mode", .str "order"),
    ("barriers", .arr #[Json.mkObj [("n", .num 2), ("enc", .num 0), ("cb", .num 0), ("after_stages", .num 1), ("before_stages", .num 1), ("vis", .num 1)]]),
    ("op_a", Json.mkObj [("n", .num 1), ("enc", .num 0), ("cb", .num 0), ("stage", .num 1), ("buf_uid", .num 9)]),
    ("op_b", Json.mkObj [("n", .num 3), ("enc", .num 0), ("cb", .num 0), ("stage", .num 1), ("buf_uid", .num 9)])
  ]
  let mtl4AllocFault := Json.mkObj [
    ("op", .str "mtl4_order"), ("mode", .str "alloc"),
    ("events", .arr #[
      Json.mkObj [("kind", .str "begin_cb"), ("cb_id", .num 1)],
      Json.mkObj [("kind", .str "end_cb"), ("cb_id", .num 1)],
      Json.mkObj [("kind", .str "commit_cb"), ("cb_id", .num 1)],
      Json.mkObj [("kind", .str "reset")]
    ])
  ]
  let wgBypass := Json.mkObj [
    ("op", .str "width_guard"), ("mode", .str "synthesize"), ("elem_bytes", .num 2), ("offset_limit", .str "i32")
  ]
  let fenceSelf := Json.mkObj [
    ("op", .str "fence_rules"), ("check", .str "self_wait"),
    ("ops", .arr #[
      Json.mkObj [("n", .num 1), ("enc", .num 5), ("fence", .num 7), ("is_update", .bool true)],
      Json.mkObj [("n", .num 2), ("enc", .num 5), ("fence", .num 7), ("is_update", .bool false)]
    ])
  ]
  wavePure purgeEvict (fun r => jStr r "tier" == "definite" && jStr r "state" == "evicted") &&
  wavePure purgeSafe (fun r => jStr r "tier" == "none") &&
  wavePure waitCycle (fun r => jBoolEq r "is_cycle" true && jStr r "tier" == "definite") &&
  wavePure argNonRes (fun r => jStr r "residency_tier" == "definite" && jStr r "tier" == "definite") &&
  wavePure argGood (fun r => jStr r "tier" == "none") &&
  wavePure iosOk (fun r => jBoolEq r "ok" true) &&
  wavePure iosBad (fun r => jBoolEq r "ok" false && jArrLen r "findings" ≥ 2) &&
  wavePure mtl4Race (fun r => jBoolEq r "ordered" false && jStr r "tier" != "none") &&
  wavePure mtl4Safe (fun r => jBoolEq r "ordered" true && jStr r "tier" == "none") &&
  wavePure mtl4AllocFault (fun r => jBoolEq r "is_fault" true && jStr r "tier" == "definite") &&
  wavePure wgBypass (fun r => jBoolEq r "bypass" true && jGet r "witness" != .null) &&
  wavePure fenceSelf (fun r => jStr r "tier" == "definite")

def check (_ : Unit) : Bool :=
  checkRemanenceAndIndirect () && checkPurgeArgBufIosurfaceMtl4 ()

end SWave3

-- ============================================================================
-- 4. wave4-concurrency: SpinDeadlock, ExecBudget, NonTerm, BarUniform, Coll, Litmus
-- ============================================================================
namespace SWave4

private def checkConcurrencyOps (_ : Unit) : Bool :=
  -- OBE spin-deadlock: TGs 0 & 1 wait on TG 4 when co_residency = 2 -> deadlock!
  let spinDead := Json.mkObj [
    ("op", .str "spin_deadlock"), ("num_tgs", .num 8), ("co_residency", .num 2),
    ("edges", .arr #[
      Json.mkObj [("waiter_tg", .num 0), ("flag_loc", .num 1), ("releaser_tg", .num 4)],
      Json.mkObj [("waiter_tg", .num 1), ("flag_loc", .num 1), ("releaser_tg", .num 4)]
    ])
  ]
  let spinSafe := Json.mkObj [
    ("op", .str "spin_deadlock"), ("num_tgs", .num 8), ("co_residency", .num 4),
    ("edges", .arr #[Json.mkObj [("waiter_tg", .num 4), ("flag_loc", .num 1), ("releaser_tg", .num 0)]])
  ]
  -- ExecBudget: bounded pure loop vs over-budget
  let loopTree := Json.mkObj [
    ("kind", .str "loop"),
    ("cert", Json.mkObj [("loop_name", .str "L"), ("dir", .str "ascending"), ("init_bound", .num 0), ("step_delta", .num 1), ("exit_bound", .num 10)]),
    ("exit_slice", Json.mkObj [("ops", .arr #[Json.mkObj [("kind", .str "pure_arith")]])]),
    ("body", Json.mkObj [("kind", .str "leaf"), ("body_ops", .num 5)])
  ]
  let budOk := Json.mkObj [("op", .str "exec_budget"), ("tree", loopTree), ("max_budget", .num 1000)]
  let budFail := Json.mkObj [("op", .str "exec_budget"), ("tree", loopTree), ("max_budget", .num 5)]
  -- NonTerm witness
  let stLoop := Json.mkObj [("pc", .num 10), ("live_regs", .arr #[.arr #[.num 0, .num 42]])]
  let ntValid := Json.mkObj [
    ("op", .str "non_term"), ("kernel", .str "spin_k"), ("entry", stLoop),
    ("prefix_steps", .arr #[]),
    ("cycle_steps", .arr #[Json.mkObj [("pre", stLoop), ("post", stLoop)]])
  ]
  let ntInvalid := Json.mkObj [
    ("op", .str "non_term"), ("kernel", .str "spin_k"), ("entry", stLoop),
    ("prefix_steps", .arr #[]), ("cycle_steps", .arr #[])
  ]
  -- BarUniform: divergent witness -> definite
  let barDiv := Json.mkObj [
    ("op", .str "bar_uniform"), ("static_cert_ok", .bool false),
    ("witness", Json.mkObj [
      ("scope", .str "threadgroup"), ("thread_a", .num 0), ("thread_b", .num 1),
      ("sites_a", .arr #[.num 1]), ("sites_b", .arr #[])
    ])
  ]
  let barOk := Json.mkObj [
    ("op", .str "bar_uniform"), ("static_cert_ok", .bool true)
  ]
  -- CollContract: partial active mask violates full-subgroup collective vs full 0xFFFFFFFF ok
  let collOk := Json.mkObj [
    ("op", .str "coll_contract"),
    ("events", .arr #[Json.mkObj [("kind", .str "sum"), ("active_mask", .num 0xFFFFFFFF)]])
  ]
  let collBad := Json.mkObj [
    ("op", .str "coll_contract"),
    ("events", .arr #[Json.mkObj [("kind", .str "mma"), ("active_mask", .num 0x0000FFFF)]])
  ]
  -- TgSliceAlias: disjoint vs overlapping
  let sliceOk := Json.mkObj [
    ("op", .str "tg_slice_alias"), ("tg_len", .num 256),
    ("slices", .arr #[
      Json.mkObj [("name", .str "a"), ("base", .num 0), ("size", .num 64), ("access", .str "read_write")],
      Json.mkObj [("name", .str "b"), ("base", .num 64), ("size", .num 64), ("access", .str "read_write")]
    ])
  ]
  let sliceBad := Json.mkObj [
    ("op", .str "tg_slice_alias"), ("tg_len", .num 256),
    ("slices", .arr #[
      Json.mkObj [("name", .str "a"), ("base", .num 0), ("size", .num 80), ("access", .str "read_write")],
      Json.mkObj [("name", .str "b"), ("base", .num 64), ("size", .num 64), ("access", .str "write_only")]
    ])
  ]
  -- AllocRing: double alloc & ring underflow vs clean
  let slabBad := Json.mkObj [
    ("op", .str "alloc_ring"), ("mode", .str "slab"),
    ("ops", .arr #[
      Json.mkObj [("kind", .str "alloc"), ("tid", .num 0), ("slot", .num 3)],
      Json.mkObj [("kind", .str "alloc"), ("tid", .num 1), ("slot", .num 3)]
    ])
  ]
  let ringUnder := Json.mkObj [
    ("op", .str "alloc_ring"), ("mode", .str "ring"), ("cap", .num 4),
    ("ops", .arr #[Json.mkObj [("kind", .str "consume"), ("tid", .num 0)]])
  ]
  let ringClean := Json.mkObj [
    ("op", .str "alloc_ring"), ("mode", .str "ring"), ("cap", .num 4),
    ("ops", .arr #[
      Json.mkObj [("kind", .str "produce"), ("tid", .num 0)],
      Json.mkObj [("kind", .str "consume"), ("tid", .num 1)]
    ])
  ]
  -- Direct weak-memory Litmus model check
  let litmusModelOk :=
    AIRLean.Model.Litmus.allowedUnderMslSpec .MP .device .relaxed .none (AIRLean.Model.Litmus.canonicalWeakOutcome .MP) &&
    !AIRLean.Model.Litmus.allowedUnderMslSpec .CoRR .device .relaxed .none (AIRLean.Model.Litmus.canonicalWeakOutcome .CoRR) &&
    !AIRLean.Model.Litmus.allowedUnderMslSpec .MP .device .seqCst .deviceBarrier (AIRLean.Model.Litmus.canonicalWeakOutcome .MP)
  wavePure spinDead (fun r => jBoolEq r "deadlock" true && jStr r "tier" == "definite") &&
  wavePure spinSafe (fun r => jBoolEq r "deadlock" false && jStr r "tier" == "none") &&
  wavePure budOk (fun r => jBoolEq r "ok" true && jBoolEq r "pure_exits" true) &&
  wavePure budFail (fun r => jBoolEq r "ok" false) &&
  wavePure ntValid (fun r => jBoolEq r "valid" true && jStr r "tier" == "definite") &&
  wavePure ntInvalid (fun r => jBoolEq r "valid" false && jStr r "tier" == "none") &&
  wavePure barDiv (fun r => jStr r "tier" == "definite" && jGet r "divergence" != .null) &&
  wavePure barOk (fun r => jBoolEq r "static_cert_ok" true) &&
  wavePure collOk (fun r => jBoolEq r "ok" true) &&
  wavePure collBad (fun r => jBoolEq r "ok" false && jArrLen r "violations" ≥ 1) &&
  wavePure sliceOk (fun r => jBoolEq r "ok" true) &&
  wavePure sliceBad (fun r => jBoolEq r "ok" false && jGet r "overlap" != .null) &&
  wavePure slabBad (fun r => jBoolEq r "ok" false) &&
  wavePure ringUnder (fun r => jBoolEq r "ok" false) &&
  wavePure ringClean (fun r => jBoolEq r "ok" true) &&
  litmusModelOk

def check (_ : Unit) : Bool := checkConcurrencyOps ()

end SWave4

-- ============================================================================
-- 5. wave5-differential: OptTraceGate, CpuRefGate, Portability, RepairHint, ChainEquiv, Oracles
-- ============================================================================
namespace SWave5

private def mkCleanTrace : Json :=
  Json.mkObj [
    ("op", .str "opt_trace_gate"),
    ("expected_kernel_name", .str "k_opt"),
    ("expected_air_sha256", .str "sha_expected"),
    ("timing_start_ns", .num 100),
    ("timing_end_ns", .num 500),
    ("command_buffers", .arr #[Json.mkObj [
      ("cb_id", .num 1), ("committed", .bool true), ("awaited_before_timing_end", .bool true),
      ("status_ok", .bool true), ("commit_ns", .num 120), ("wait_end_ns", .num 450)
    ]]),
    ("dispatches", .arr #[Json.mkObj [
      ("cb_id", .num 1), ("kernel_name", .str "k_opt"), ("executed_air_sha256", .str "sha_expected")
    ]]),
    ("sentinels", .arr #[Json.mkObj [
      ("buffer_slot", .num 0), ("prefill_sha256", .str "pre"), ("post_run_sha256", .str "post"),
      ("bytes_overwritten", .num 1024), ("expected_min_bytes", .num 256)
    ]]),
    ("receipt", Json.mkObj [
      ("expected_receipt_sha256", .str "rec1"), ("observed_receipt_sha256", .str "rec1"),
      ("seal_nonce", .str "n1"), ("observed_seal_nonce", .str "n1"), ("seal_records_valid", .bool true)
    ])
  ]

private def checkDifferentialOps (_ : Unit) : Bool :=
  -- OptTraceGate: clean accept vs unawaited CB reject vs phantom kernel reject
  let unawaitedTrace := Json.mkObj [
    ("op", .str "opt_trace_gate"),
    ("expected_kernel_name", .str "k_opt"), ("expected_air_sha256", .str "sha_expected"),
    ("timing_start_ns", .num 100), ("timing_end_ns", .num 500),
    ("command_buffers", .arr #[Json.mkObj [
      ("cb_id", .num 1), ("committed", .bool true), ("awaited_before_timing_end", .bool false),
      ("status_ok", .bool true), ("wait_end_ns", .num 900)
    ]]),
    ("dispatches", .arr #[Json.mkObj [("cb_id", .num 1), ("kernel_name", .str "k_opt"), ("executed_air_sha256", .str "sha_expected")]]),
    ("sentinels", .arr #[Json.mkObj [("buffer_slot", .num 0), ("prefill_sha256", .str "pre"), ("post_run_sha256", .str "post"), ("bytes_overwritten", .num 256), ("expected_min_bytes", .num 256)]]),
    ("receipt", Json.mkObj [("expected_receipt_sha256", .str "r"), ("observed_receipt_sha256", .str "r"), ("seal_nonce", .str "n"), ("observed_seal_nonce", .str "n"), ("seal_records_valid", .bool true)])
  ]
  let phantomTrace := Json.mkObj [
    ("op", .str "opt_trace_gate"),
    ("expected_kernel_name", .str "k_opt"), ("expected_air_sha256", .str "sha_expected"),
    ("timing_start_ns", .num 100), ("timing_end_ns", .num 500),
    ("command_buffers", .arr #[Json.mkObj [("cb_id", .num 1), ("committed", .bool true), ("awaited_before_timing_end", .bool true), ("status_ok", .bool true), ("wait_end_ns", .num 200)]]),
    ("dispatches", .arr #[Json.mkObj [("cb_id", .num 1), ("kernel_name", .str "k_fake"), ("executed_air_sha256", .str "sha_wrong")]]),
    ("sentinels", .arr #[Json.mkObj [("buffer_slot", .num 0), ("prefill_sha256", .str "pre"), ("post_run_sha256", .str "post"), ("bytes_overwritten", .num 256), ("expected_min_bytes", .num 256)]]),
    ("receipt", Json.mkObj [("expected_receipt_sha256", .str "r"), ("observed_receipt_sha256", .str "r"), ("seal_nonce", .str "n"), ("observed_seal_nonce", .str "n"), ("seal_records_valid", .bool true)])
  ]
  -- CpuRefGate (3/3 repeatability required)
  let cpuPass := Json.mkObj [
    ("op", .str "cpu_ref_gate"), ("dtype", .str "bytes"),
    ("gpu_runs", .arr #[.arr #[.num 1, .num 2, .num 3], .arr #[.num 1, .num 2, .num 3], .arr #[.num 1, .num 2, .num 3]]),
    ("cpu_out", .arr #[.num 1, .num 2, .num 3])
  ]
  let cpuMismatch := Json.mkObj [
    ("op", .str "cpu_ref_gate"), ("dtype", .str "bytes"),
    ("gpu_runs", .arr #[.arr #[.num 1, .num 9, .num 3], .arr #[.num 1, .num 9, .num 3], .arr #[.num 1, .num 9, .num 3]]),
    ("cpu_out", .arr #[.num 1, .num 2, .num 3])
  ]
  let cpuUb := Json.mkObj [
    ("op", .str "cpu_ref_gate"), ("dtype", .str "bytes"), ("has_kernel_ub", .bool true),
    ("gpu_runs", .arr #[.arr #[.num 1, .num 9, .num 3], .arr #[.num 1, .num 9, .num 3], .arr #[.num 1, .num 9, .num 3]]),
    ("cpu_out", .arr #[.num 1, .num 2, .num 3])
  ]
  -- PortabilityCheck: 56 KiB TG triggers M1/M2 cliff; 16 KiB safe everywhere
  let portCliff := Json.mkObj [
    ("op", .str "portability_check"), ("static_tg_bytes", .num 57344), ("max_threads_per_tg", .num 256)
  ]
  let portClean := Json.mkObj [
    ("op", .str "portability_check"), ("static_tg_bytes", .num 16384), ("max_threads_per_tg", .num 256)
  ]
  -- RepairHint: sign_flip & nan_mismatch
  let rhSign := Json.mkObj [
    ("op", .str "repair_hint"), ("dtype", .str "f32"), ("valid_count", .num 4),
    ("elements", .arr #[Json.mkObj [("index", .num 0), ("byte_offset", .num 0), ("base_bits", .num 0x3F800000), ("cand_bits", .num 0xBF800000)]])
  ]
  let rhNan := Json.mkObj [
    ("op", .str "repair_hint"), ("dtype", .str "f32"), ("valid_count", .num 4),
    ("elements", .arr #[Json.mkObj [("index", .num 1), ("byte_offset", .num 4), ("base_bits", .num 0x3F800000), ("cand_bits", .num 0x7FC00000)]])
  ]
  -- ChainEquiv: valid scratch elimination vs unsafe step
  let chainGood := Json.mkObj [
    ("op", .str "chain_equiv"), ("obs_out_bufs", .arr #[.num 2]), ("scratch_bufs", .arr #[.num 1]),
    ("base_steps", .arr #[
      Json.mkObj [("name", .str "s1"), ("read_bufs", .arr #[.num 0]), ("write_bufs", .arr #[.num 1]), ("safety_ok", .bool true)],
      Json.mkObj [("name", .str "s2"), ("read_bufs", .arr #[.num 1]), ("write_bufs", .arr #[.num 2]), ("safety_ok", .bool true)]
    ]),
    ("fused_steps", .arr #[
      Json.mkObj [("name", .str "fused"), ("read_bufs", .arr #[.num 0]), ("write_bufs", .arr #[.num 2]), ("safety_ok", .bool true)]
    ]),
    ("equiv_verified", .bool true)
  ]
  let chainUnsafe := Json.mkObj [
    ("op", .str "chain_equiv"), ("obs_out_bufs", .arr #[.num 2]), ("scratch_bufs", .arr #[.num 1]),
    ("base_steps", .arr #[
      Json.mkObj [("name", .str "s1"), ("read_bufs", .arr #[.num 0]), ("write_bufs", .arr #[.num 1]), ("safety_ok", .bool false)]
    ]),
    ("fused_steps", .arr #[
      Json.mkObj [("name", .str "fused"), ("read_bufs", .arr #[.num 0]), ("write_bufs", .arr #[.num 2]), ("safety_ok", .bool true)]
    ]),
    ("equiv_verified", .bool true)
  ]
  -- SortCheck & AlgoOracle
  let sortOk := Json.mkObj [
    ("op", .str "sort_check"), ("order", .str "u32"), ("require_stable", .bool true),
    ("input", .arr #[Json.mkObj [("key_bits", .num 5), ("orig_idx", .num 0)], Json.mkObj [("key_bits", .num 2), ("orig_idx", .num 1)], Json.mkObj [("key_bits", .num 5), ("orig_idx", .num 2)]]),
    ("output", .arr #[Json.mkObj [("key_bits", .num 2), ("orig_idx", .num 1)], Json.mkObj [("key_bits", .num 5), ("orig_idx", .num 0)], Json.mkObj [("key_bits", .num 5), ("orig_idx", .num 2)]])
  ]
  let sortUnstable := Json.mkObj [
    ("op", .str "sort_check"), ("order", .str "u32"), ("require_stable", .bool true),
    ("input", .arr #[Json.mkObj [("key_bits", .num 5), ("orig_idx", .num 0)], Json.mkObj [("key_bits", .num 5), ("orig_idx", .num 1)]]),
    ("output", .arr #[Json.mkObj [("key_bits", .num 5), ("orig_idx", .num 1)], Json.mkObj [("key_bits", .num 5), ("orig_idx", .num 0)]])
  ]
  let scanOk := Json.mkObj [
    ("op", .str "algo_oracle"), ("algo", .str "scan"), ("kind", .str "inclusive"),
    ("input", .arr #[.num 1, .num 2, .num 3]), ("output", .arr #[.num 1, .num 3, .num 6])
  ]
  let scanBad := Json.mkObj [
    ("op", .str "algo_oracle"), ("algo", .str "scan"), ("kind", .str "inclusive"),
    ("input", .arr #[.num 1, .num 2, .num 3]), ("output", .arr #[.num 1, .num 3, .num 7])
  ]
  let histOk := Json.mkObj [
    ("op", .str "algo_oracle"), ("algo", .str "histogram"), ("num_bins", .num 3),
    ("input", .arr #[.num 0, .num 2, .num 0, .num 1]), ("bins", .arr #[.num 2, .num 1, .num 1])
  ]
  wavePure mkCleanTrace (fun r => jBoolEq r "accepted" true && jStr r "verdict" == "accept") &&
  wavePure unawaitedTrace (fun r => jBoolEq r "accepted" false && jArrHasStr r "reasons" "unawaited_command_buffer") &&
  wavePure phantomTrace (fun r => jBoolEq r "accepted" false && jArrHasStr r "reasons" "phantom_kernel_substitution") &&
  wavePure cpuPass (fun r => jStr r "verdict" == "pass") &&
  wavePure cpuMismatch (fun r => jStr r "verdict" == "confirmed") &&
  wavePure cpuUb (fun r => jStr r "verdict" == "suspect") &&
  wavePure portCliff (fun r => jBoolEq r "all_compatible" false && jArrLen r "incompatible_profiles" ≥ 1) &&
  wavePure portClean (fun r => jBoolEq r "all_compatible" true) &&
  wavePure rhSign (fun r => jStr r "dominant_hint" == "sign_flip") &&
  wavePure rhNan (fun r => jStr r "dominant_hint" == "nan_mismatch") &&
  wavePure chainGood (fun r => jBoolEq r "ok" true && jStr r "status" == "proved") &&
  wavePure chainUnsafe (fun r => jBoolEq r "ok" false && jStr r "status" == "rejected") &&
  wavePure sortOk (fun r => jBoolEq r "ok" true) &&
  wavePure sortUnstable (fun r => jBoolEq r "ok" false) &&
  wavePure scanOk (fun r => jBoolEq r "ok" true) &&
  wavePure scanBad (fun r => jBoolEq r "ok" false) &&
  wavePure histOk (fun r => jBoolEq r "ok" true)

def check (_ : Unit) : Bool := checkDifferentialOps ()

end SWave5

-- ============================================================================
-- 6. wave6-graphics-raytrace: MeshState, QuadUniform, TexelRace, AccelOrder, RenderFeedback
-- ============================================================================
namespace SWave6

private def checkGraphicsRaytrace (_ : Unit) : Bool :=
  -- MeshState: overflow + clean + object_grid unset
  let meshOob := Json.mkObj [
    ("op", .str "mesh_state"), ("mode", .str "mesh"), ("topology", .str "triangle"),
    ("max_vertices", .num 3), ("max_primitives", .num 1),
    ("ops", .arr #[
      Json.mkObj [("kind", .str "set_primitive_count"), ("tid", .num 0), ("count", .num 2)],
      Json.mkObj [("kind", .str "set_vertex"), ("tid", .num 0), ("vertex", .num 5)]
    ])
  ]
  let meshClean := Json.mkObj [
    ("op", .str "mesh_state"), ("mode", .str "mesh"), ("topology", .str "triangle"),
    ("max_vertices", .num 3), ("max_primitives", .num 1),
    ("ops", .arr #[
      Json.mkObj [("kind", .str "set_primitive_count"), ("tid", .num 0), ("count", .num 1)],
      Json.mkObj [("kind", .str "set_vertex"), ("tid", .num 0), ("vertex", .num 0)],
      Json.mkObj [("kind", .str "set_index"), ("tid", .num 0), ("slot", .num 0), ("target_vertex", .num 0)]
    ])
  ]
  let objUnset := Json.mkObj [("op", .str "mesh_state"), ("mode", .str "object_grid")]
  -- QuadUniform: deriv inside non-uniform branch -> finding; explicit LOD -> clean
  let quadBug := Json.mkObj [
    ("op", .str "quad_uniform"), ("entry", .num 0),
    ("blocks", .arr #[
      Json.mkObj [
        ("id", .num 0), ("instrs", .arr #[]),
        ("term", Json.mkObj [("kind", .str "cond_br"), ("cond_uniform", .bool false), ("provably_non_uniform", .bool true), ("t_blk", .num 1), ("f_blk", .num 2), ("ipdom", .num 2)])
      ],
      Json.mkObj [
        ("id", .num 1), ("instrs", .arr #[Json.mkObj [("kind", .str "deriv"), ("op", .str "dfdx"), ("line", .num 14)]]),
        ("term", Json.mkObj [("kind", .str "br"), ("target", .num 2)])
      ],
      Json.mkObj [("id", .num 2), ("instrs", .arr #[]), ("term", Json.mkObj [("kind", .str "ret")])]
    ])
  ]
  let quadClean := Json.mkObj [
    ("op", .str "quad_uniform"), ("entry", .num 0),
    ("blocks", .arr #[
      Json.mkObj [("id", .num 0), ("instrs", .arr #[Json.mkObj [("kind", .str "deriv"), ("op", .str "dfdx"), ("line", .num 4)]]),
                  ("term", Json.mkObj [("kind", .str "ret")])]
    ])
  ]
  -- TexelRace: RAW without barrier vs with textures barrier
  let loc0 := Json.mkObj [("tex_id", .num 1), ("x", .num 4), ("y", .num 5)]
  let texRace := Json.mkObj [
    ("op", .str "texel_race"),
    ("events", .arr #[
      Json.mkObj [("pos", .num 1), ("thread_id", .num 0), ("loc", loc0), ("kind", .str "write")],
      Json.mkObj [("pos", .num 3), ("thread_id", .num 1), ("loc", loc0), ("kind", .str "read")]
    ]),
    ("barriers", .arr #[])
  ]
  let texClean := Json.mkObj [
    ("op", .str "texel_race"),
    ("events", .arr #[
      Json.mkObj [("pos", .num 1), ("thread_id", .num 0), ("loc", loc0), ("kind", .str "write")],
      Json.mkObj [("pos", .num 3), ("thread_id", .num 1), ("loc", loc0), ("kind", .str "read")]
    ]),
    ("barriers", .arr #[Json.mkObj [("pos", .num 2), ("scope", .str "textures"), ("tex_ids", .arr #[.num 1])]])
  ]
  -- AccelOrder: build -> trace_ray without fence + IFT unset slot vs clean ordered
  let accelBug := Json.mkObj [
    ("op", .str "accel_order"),
    ("events", .arr #[
      Json.mkObj [("id", .num 1), ("pos", .num 1), ("enc_id", .num 1), ("kind", .str "build"), ("accel_id", .num 10)],
      Json.mkObj [
        ("id", .num 2), ("pos", .num 2), ("enc_id", .num 2), ("kind", .str "trace_ray"), ("accel_id", .num 10),
        ("ift", Json.mkObj [("ift_id", .num 7), ("table_size", .num 4), ("bound_slots", .arr #[.num 0]), ("used_slots", .arr #[.num 2])])
      ]
    ]),
    ("ordered_encs", .arr #[])
  ]
  let accelClean := Json.mkObj [
    ("op", .str "accel_order"),
    ("events", .arr #[
      Json.mkObj [("id", .num 1), ("pos", .num 1), ("enc_id", .num 1), ("kind", .str "build"), ("accel_id", .num 10)],
      Json.mkObj [
        ("id", .num 2), ("pos", .num 2), ("enc_id", .num 2), ("kind", .str "trace_ray"), ("accel_id", .num 10),
        ("ift", Json.mkObj [("ift_id", .num 7), ("table_size", .num 4), ("bound_slots", .arr #[.num 0]), ("used_slots", .arr #[.num 0])])
      ]
    ]),
    ("ordered_encs", .arr #[.arr #[.num 1, .num 2]])
  ]
  -- RenderFeedback: feedback loop + memoryless store invalid vs clean
  let rfBug := Json.mkObj [
    ("op", .str "render_feedback"),
    ("pass", Json.mkObj [
      ("pass_id", .num 1), ("sampled_tex_ids", .arr #[.num 5]),
      ("attachments", .arr #[
        Json.mkObj [("tex_id", .num 5), ("kind", .str "color"), ("storage_mode", .str "memoryless"), ("store_action", .str "store")]
      ])
    ])
  ]
  let rfClean := Json.mkObj [
    ("op", .str "render_feedback"),
    ("pass", Json.mkObj [
      ("pass_id", .num 1), ("sampled_tex_ids", .arr #[.num 6]),
      ("attachments", .arr #[
        Json.mkObj [("tex_id", .num 5), ("kind", .str "color"), ("storage_mode", .str "private"), ("store_action", .str "store")]
      ])
    ])
  ]
  wavePure meshOob (fun r => jBoolEq r "ok" false && jArrLen r "findings" == 2) &&
  wavePure meshClean (fun r => jBoolEq r "ok" true) &&
  wavePure objUnset (fun r => jBoolEq r "ok" false && jArrLen r "findings" == 1) &&
  wavePure quadBug (fun r => jBoolEq r "ok" false && jArrLen r "findings" == 1) &&
  wavePure quadClean (fun r => jBoolEq r "ok" true) &&
  wavePure texRace (fun r => jBoolEq r "ok" false && jArrLen r "findings" == 1) &&
  wavePure texClean (fun r => jBoolEq r "ok" true) &&
  wavePure accelBug (fun r => jBoolEq r "ok" false && jArrLen r "findings" ≥ 2) &&
  wavePure accelClean (fun r => jBoolEq r "ok" true) &&
  wavePure rfBug (fun r => jBoolEq r "ok" false && jArrLen r "findings" ≥ 2) &&
  wavePure rfClean (fun r => jBoolEq r "ok" true)

def check (_ : Unit) : Bool := checkGraphicsRaytrace ()

end SWave6

-- ============================================================================
-- 7. wave7-security-det: DeterminismCert, GuardAudit, RobustnessCert, ConstTime, AirReduce, BatchInv
-- ============================================================================
namespace SWave7

private def checkSecurityDet (_ : Unit) : Bool :=
  -- DeterminismCert: strict disjoint writes + commuting int_red ok; non_commuting rejected; nondet witness
  let detOk := Json.mkObj [
    ("op", .str "determinism_cert"), ("kernel_name", .str "det_k"), ("mode", .str "strict"),
    ("grid_dim", .num 64),
    ("writes", .arr #[Json.mkObj [("alloc", .num 0), ("stride_tid", .num 4), ("span_bytes", .num 4)]]),
    ("rmws", .arr #[Json.mkObj [("kind", .str "int_red"), ("op", .str "add"), ("width", .num 32), ("ret_used", .bool false)]])
  ]
  let detBad := Json.mkObj [
    ("op", .str "determinism_cert"), ("kernel_name", .str "nondet_k"), ("mode", .str "strict"),
    ("grid_dim", .num 64), ("writes", .arr #[]),
    ("rmws", .arr #[Json.mkObj [("kind", .str "non_commuting"), ("name", .str "atomic_exchange")]])
  ]
  let detWit := Json.mkObj [
    ("op", .str "determinism_cert"),
    ("witness", Json.mkObj [("run_a_hash", .str "a"), ("run_b_hash", .str "b"), ("byte_a", .num 1), ("byte_b", .num 2), ("inputs_identical", .bool true)])
  ]
  -- GuardAudit & RobustnessCert (WebGPU/Naga/Tint gate)
  let guardGood := Json.mkObj [
    ("op", .str "guard_audit"), ("access_name", .str "buf0"), ("guard", .str "if_ult_len"),
    ("allow_zero_len", .bool true), ("stride", .num 4), ("elem_bytes", .num 4), ("max_len", .num 256), ("buf_bytes", .num 1024)
  ]
  let guardBad := Json.mkObj [
    ("op", .str "guard_audit"), ("access_name", .str "buf0"), ("guard", .str "min_len_minus_one"),
    ("allow_zero_len", .bool true), ("stride", .num 4), ("elem_bytes", .num 4), ("max_len", .num 256), ("buf_bytes", .num 1024)
  ]
  let robOk := Json.mkObj [
    ("op", .str "robustness_cert"), ("kernel_name", .str "wgsl_k"),
    ("guards", .arr #[Json.mkObj [
      ("access_name", .str "buf0"), ("guard", .str "if_ult_len"), ("allow_zero_len", .bool true),
      ("stride", .num 4), ("elem_bytes", .num 4), ("max_len", .num 64), ("buf_bytes", .num 256)
    ]]),
    ("loop_tree", Json.mkObj [("kind", .str "leaf"), ("body_ops", .num 10)]),
    ("max_step_budget", .num 100),
    ("spin_graph", Json.mkObj [("num_tgs", .num 4), ("co_residency", .num 4), ("edges", .arr #[])])
  ]
  let robFail := Json.mkObj [
    ("op", .str "robustness_cert"), ("kernel_name", .str "wgsl_bad"),
    ("guards", .arr #[Json.mkObj [
      ("access_name", .str "buf0"), ("guard", .str "none"), ("allow_zero_len", .bool true),
      ("stride", .num 4), ("elem_bytes", .num 4), ("max_len", .num 64), ("buf_bytes", .num 256)
    ]]),
    ("loop_tree", Json.mkObj [("kind", .str "leaf"), ("body_ops", .num 10)]),
    ("max_step_budget", .num 100),
    ("spin_graph", Json.mkObj [("num_tgs", .num 4), ("co_residency", .num 4), ("edges", .arr #[])])
  ]
  -- ConstTime: branch leak two-run witness vs equal obs clean
  let ctLeak := Json.mkObj [
    ("op", .str "const_time"),
    ("witness", Json.mkObj [
      ("kernel", .str "aes_k"), ("secret_bufs", .arr #[.num 0]),
      ("regs1", .arr #[.arr #[.num 1, .num 0]]), ("regs2", .arr #[.arr #[.num 1, .num 0]]),
      ("mem1", .arr #[.arr #[.num 0, .num 0, .num 1]]), ("mem2", .arr #[.arr #[.num 0, .num 0, .num 2]]),
      ("obs1", Json.mkObj [("branch_trace", .arr #[.arr #[.num 10, .bool true]]), ("addr_trace", .arr #[])]),
      ("obs2", Json.mkObj [("branch_trace", .arr #[.arr #[.num 10, .bool false]]), ("addr_trace", .arr #[])])
    ])
  ]
  let ctClean := Json.mkObj [
    ("op", .str "const_time"),
    ("witness", Json.mkObj [
      ("kernel", .str "aes_ct"), ("secret_bufs", .arr #[.num 0]),
      ("regs1", .arr #[.arr #[.num 1, .num 0]]), ("regs2", .arr #[.arr #[.num 1, .num 0]]),
      ("mem1", .arr #[.arr #[.num 0, .num 0, .num 1]]), ("mem2", .arr #[.arr #[.num 0, .num 0, .num 2]]),
      ("obs1", Json.mkObj [("branch_trace", .arr #[.arr #[.num 10, .bool true]]), ("addr_trace", .arr #[])]),
      ("obs2", Json.mkObj [("branch_trace", .arr #[.arr #[.num 10, .bool true]]), ("addr_trace", .arr #[])])
    ])
  ]
  -- AirReduce: eliminates dead instructions
  let deadIr :=
    "define void @k(i32 %x) {\n" ++
    "entry:\n" ++
    "  %d1 = add i32 %x, 1\n" ++
    "  %d2 = mul i32 %d1, 2\n" ++
    "  ret void\n}\n"
  let redOk := Json.mkObj [
    ("op", .str "air_reduce"), ("text", .str deadIr), ("mode", .str "elim_dead"), ("keep_vars", .arr #[])
  ]
  -- BatchInv: congruent vs reassociated
  let mkLeaf (b idx : Nat) : Json :=
    Json.mkObj [("kind", .str "leaf"), ("batch_idx", .num b), ("inner_idx", .num idx), ("dtype", .str "f32")]
  let mkAdd (l r : Json) : Json :=
    Json.mkObj [("kind", .str "bin"), ("op", .str "fadd"), ("dtype", .str "f32"), ("fast_math", .str "strict"), ("lhs", l), ("rhs", r)]
  let b1Tree := mkAdd (mkAdd (mkLeaf 0 0) (mkLeaf 0 1)) (mkLeaf 0 2)
  let b2Item0 := mkAdd (mkAdd (mkLeaf 0 0) (mkLeaf 0 1)) (mkLeaf 0 2)
  let b2Item1 := mkAdd (mkAdd (mkLeaf 1 0) (mkLeaf 1 1)) (mkLeaf 1 2)
  let b2Reassoc := mkAdd (mkLeaf 1 0) (mkAdd (mkLeaf 1 1) (mkLeaf 1 2))
  let batchOk := Json.mkObj [
    ("op", .str "batch_inv"),
    ("single_launch", .arr #[b1Tree]),
    ("batched_launch", .arr #[.arr #[b2Item0], .arr #[b2Item1]])
  ]
  let batchBad := Json.mkObj [
    ("op", .str "batch_inv"),
    ("single_launch", .arr #[b1Tree]),
    ("batched_launch", .arr #[.arr #[b2Item0], .arr #[b2Reassoc]])
  ]
  wavePure detOk (fun r => jBoolEq r "ok" true) &&
  wavePure detBad (fun r => jBoolEq r "ok" false) &&
  wavePure detWit (fun r => jBoolEq r "refuted" true) &&
  wavePure guardGood (fun r => jBoolEq r "ok" true && jGet r "defect" == .null) &&
  wavePure guardBad (fun r => jBoolEq r "ok" false && jGet r "defect" != .null) &&
  wavePure robOk (fun r => jBoolEq r "ok" true && jArrLen r "failures" == 0) &&
  wavePure robFail (fun r => jBoolEq r "ok" false && jArrLen r "failures" ≥ 1) &&
  wavePure ctLeak (fun r => jBoolEq r "ok" false && jStr r "kind" == "ct-branch-leak") &&
  wavePure ctClean (fun r => jBoolEq r "ok" true && jStr r "tier" == "none") &&
  wavePure redOk (fun r => jBoolEq r "ok" true &&
    match jNat? r "before_instrs", jNat? r "after_instrs" with
    | some b, some a => a < b
    | _, _ => false) &&
  wavePure batchOk (fun r => jBoolEq r "ok" true && jStr r "status" == "proved_bit_exact") &&
  wavePure batchBad (fun r => jBoolEq r "ok" false && jStr r "status" == "not_congruent")

def check (_ : Unit) : Bool := checkSecurityDet ()

end SWave7

-- ============================================================================
-- 8. wave8-symbolic-lifting: BitcodeLift, WTO, MultiDimBounds, SCEV, SliceMap, CubeTree
-- ============================================================================
namespace SWave8

open AIRLean.IR.BitcodeLift
open AIRLean.Prove.ScalarEvol
open AIRLean.Prove.SliceMap
open AIRLean.Symb.CubeTree
open Std.Sat Std.Tactic.BVDecide

private def checkWtoAndBounds (_ : Unit) : Bool :=
  -- Cyclic CFG: 0 -> [1], 1 -> [2, 3], 2 -> [1], 3 -> []
  let wtoAuto := Json.mkObj [
    ("op", .str "wto_check"), ("entry", .num 0),
    ("graph", .arr #[.arr #[.num 1], .arr #[.num 2, .num 3], .arr #[.num 1], .arr #[]])
  ]
  let wtoInvalid := Json.mkObj [
    ("op", .str "wto_check"), ("entry", .num 0),
    ("graph", .arr #[.arr #[.num 1], .arr #[.num 2, .num 3], .arr #[.num 1], .arr #[]]),
    ("wto", .arr #[Json.mkObj [("kind", .str "vertex"), ("block", .num 0)]])
  ]
  let mdOk := Json.mkObj [
    ("op", .str "multi_dim_bounds"), ("elem_bytes", .num 4), ("buf_bytes", .num 1024),
    ("dims", .arr #[
      Json.mkObj [("dim", .num 16), ("stride_bound", .num 64)],
      Json.mkObj [("dim", .num 16), ("stride_bound", .num 4)]
    ])
  ]
  let mdOob := Json.mkObj [
    ("op", .str "multi_dim_bounds"), ("elem_bytes", .num 4), ("buf_bytes", .num 1020),
    ("dims", .arr #[
      Json.mkObj [("dim", .num 16), ("stride_bound", .num 64)],
      Json.mkObj [("dim", .num 16), ("stride_bound", .num 4)]
    ])
  ]
  wavePure wtoAuto (fun r => jBoolEq r "valid" true) &&
  wavePure wtoInvalid (fun r => jBoolEq r "valid" false) &&
  wavePure mdOk (fun r => jBoolEq r "in_bounds" true && jBoolEq r "no_wrap_32" true) &&
  wavePure mdOob (fun r => jBoolEq r "in_bounds" false)

private def checkDirectSymbolic (_ : Unit) : Bool :=
  -- BitcodeLift opcode/VBR decoders + fail-closed liftBitcode on bad magic
  let liftOk :=
    decodeSignedVBR 0 == 0 && decodeSignedVBR 10 == 5 && decodeSignedVBR 11 == (-5) &&
    (match decodeBinOp false 0 with | .ok .add => true | _ => false) &&
    (match decodeBinOp true 2 with | .ok .fmul => true | _ => false) &&
    (match decodeBinOp false 99 with | .error _ => true | _ => false) &&
    (match decodeCastOp 8 with | .ok .fpext => true | _ => false) &&
    (match decodeFCmpPred 1 with | .ok .oeq => true | _ => false) &&
    (match decodeICmpPred 36 with | .ok .ult => true | _ => false) &&
    (match liftBitcode (ByteArray.mk #[0x00, 0x01, 0x02, 0x03]) with | .error _ => true | .ok _ => false)
  -- ScalarEvol: evalRec == evalAt + grid-stride wrap check
  let env : SymEnv := fun i => if i == 0 then 7 else if i == 1 then 64 else 0
  let recExpr : ScevExpr := .addRec 0 (.symVar 0) (.symVar 1)
  let scevOk :=
    evalRec env recExpr 10 == evalAt env recExpr 10 &&
    evalAt env recExpr 10 == 647 &&
    checkGridStrideNoWrapB 1000000 65536 32 &&
    !checkGridStrideNoWrapB 4294967290 64 32
  -- SliceMap: O(1) disjoint frame skip + hit read + copyRange
  let initMem : Nat → Nat := fun a => a + 100
  let s1 : SliceNode := .writeRange 10 5 777 .base
  let s2 : SliceNode := .copyRange 30 10 5 s1
  let sliceOk :=
    readAt initMem s2 12 == 777 &&
    readAt initMem s2 32 == 777 &&
    readAt initMem s2 5 == 105 &&
    writesDisjointFromB s2 50 10 &&
    !writesDisjointFromB s2 28 5
  -- CubeTree + real per-cube LRAT verification
  let cnf : CNF Nat := ⟨#[
    [(0, true), (1, true)],
    [(0, true), (1, false)],
    [(0, false), (1, true)],
    [(0, false), (1, false)]
  ]⟩
  let tree : CubeTree := .branch 0 (.leaf 0) (.leaf 1)
  let p0 : Array LRAT.IntAction := #[.addRup 6 #[2] #[5, 3], .addEmpty 7 #[5, 6, 4]]
  let p1 : Array LRAT.IntAction := #[.addRup 6 #[2] #[5, 1], .addEmpty 7 #[5, 6, 2]]
  let cubeOk :=
    tree.numLeaves == 2 &&
    tree.cubes.length == 2 &&
    checkCubeTreeLratB cnf tree [(0, p0), (1, p1)] &&
    !checkCubeTreeLratB cnf tree [(0, p0)]
  liftOk && scevOk && sliceOk && cubeOk

def check (_ : Unit) : Bool := checkWtoAndBounds () && checkDirectSymbolic ()

end SWave8

-- ============================================================================
-- 9. wave9-litmus-hw: Litmus Kernel Gen, LitmusGate, HwProfiles M1–M6 Validation
-- ============================================================================
namespace SWave9

open AIRLean.Verdict

private def checkLitmusRpc (_ : Unit) : Bool :=
  let kindsOk := ["MP", "SB", "LB", "IRIW", "CoRR", "WRC", "RWC"].all fun k =>
    wavePure (Json.mkObj [
      ("op", .str "litmus_kernel"), ("kind", .str k),
      ("scope", .str "device"), ("order", .str "relaxed"), ("fence", .str "none")
    ]) (fun r => jBoolEq r "ok" true && hasSubstr (jStr r "source") "kernel void litmus_")
  let tgScopeOk := wavePure (Json.mkObj [
    ("op", .str "litmus_kernel"), ("kind", .str "MP"),
    ("scope", .str "threadgroup"), ("order", .str "acq_rel"), ("fence", .str "tg_barrier")
  ]) (fun r => jBoolEq r "ok" true && hasSubstr (jStr r "source") "threadgroup_barrier")
  -- LitmusGate: zero weak -> consistent; CoRR weak + repro >= 2 -> confirmed msl-spec-violation;
  -- CoRR weak single run -> suspect; MP relaxed on M4 Pro -> expected-weak unflagged
  let gateConsistent := wavePure (Json.mkObj [
    ("op", .str "litmus_gate"), ("kind", .str "MP"), ("scope", .str "device"),
    ("order", .str "seq_cst"), ("fence", .str "device_barrier"),
    ("profile_id", .str "apple-m4-pro-macos-27.2-26b123"), ("weak_count", .num 0)
  ]) (fun r => jStr r "classification" == "consistent" && jBoolEq r "flagged" false)
  let gateCorrConfirmed := wavePure (Json.mkObj [
    ("op", .str "litmus_gate"), ("kind", .str "CoRR"), ("scope", .str "device"),
    ("order", .str "relaxed"), ("fence", .str "none"),
    ("profile_id", .str "apple-m4-pro-macos-27.2-26b123"),
    ("total_iterations", .num 1000), ("weak_count", .num 5),
    ("hardware_confirmed", .bool true), ("reproducible_runs", .num 2)
  ]) (fun r => jStr r "classification" == "msl-spec-violation" && jStr r "tier" == "confirmed" && jBoolEq r "flagged" true)
  let gateSingleRunSuspect := wavePure (Json.mkObj [
    ("op", .str "litmus_gate"), ("kind", .str "CoRR"), ("scope", .str "device"),
    ("order", .str "relaxed"), ("fence", .str "none"),
    ("profile_id", .str "apple-m4-pro-macos-27.2-26b123"),
    ("total_iterations", .num 1000), ("weak_count", .num 5),
    ("hardware_confirmed", .bool true), ("reproducible_runs", .num 1)
  ]) (fun r => jStr r "tier" == "suspect")
  let gateExpectedWeak := wavePure (Json.mkObj [
    ("op", .str "litmus_gate"), ("kind", .str "MP"), ("scope", .str "device"),
    ("order", .str "relaxed"), ("fence", .str "none"),
    ("profile_id", .str "apple-m4-pro-macos-27.2-26b123"),
    ("total_iterations", .num 1000), ("weak_count", .num 3),
    ("hardware_confirmed", .bool true), ("reproducible_runs", .num 3)
  ]) (fun r => jStr r "classification" == "expected-weak" && jStr r "tier" == "none" && jBoolEq r "flagged" false)
  let gateUnknownProf := wavePureErr (Json.mkObj [
    ("op", .str "litmus_gate"), ("kind", .str "MP"), ("profile_id", .str "no-such-mac")
  ])
  kindsOk && tgScopeOk && gateConsistent && gateCorrConfirmed && gateSingleRunSuspect &&
  gateExpectedWeak && gateUnknownProf

private def checkHwProfiles (_ : Unit) : Bool :=
  let ps := testedProfiles
  let ids := ps.map (·.id)
  let uniqueIds := ids.eraseDups.length == ids.length
  let hasM1 := ps.any fun p => p.family == "Apple7" && hasSubstr p.chip "M1"
  let hasM2 := ps.any fun p => p.family == "Apple8" && hasSubstr p.chip "M2"
  let hasM4 := ps.any fun p => p.family == "Apple9" && hasSubstr p.chip "M4"
  let hasM5 := ps.any fun p => p.family == "Apple10" && hasSubstr p.chip "M5"
  let hasM6 := ps.any fun p => p.family == "Apple11" && hasSubstr p.chip "M6"
  let consistent := ps.all fun p =>
    !p.id.isEmpty &&
    p.simdWidth == 32 &&
    p.maxThreads ≥ 1024 &&
    p.tgMemoryWorks ≥ p.tgMemoryApiLimit &&
    p.verifiedRules.all (fun r => measuredRules.contains r) &&
    p.verifiedSources.all (fun s => measuredSources.contains s) &&
    (!(p.naxCoopTensorLayoutVerified || p.naxConv2dLayoutVerified) || p.tensorNax)
  let lookupOk :=
    buildTested "apple10" "27.3.1" "26c91" "Apple M5 Pro" &&
    buildTested "APPLE9" "27.2" "26b123" "Apple M4 Pro" &&
    !buildTested "Apple99" "99.0" "99Z99" "Apple M99"
  !ps.isEmpty && uniqueIds && hasM1 && hasM2 && hasM4 && hasM5 && hasM6 && consistent && lookupOk

def check (_ : Unit) : Bool := checkLitmusRpc () && checkHwProfiles ()

end SWave9

-- ============================================================================
-- 10. core1-report: ReportCmd (SARIF, JUnit, GitHub, MD, Xcode, HTML, TOML, OSV, Diff, Diag)
-- ============================================================================
namespace SCore1

private def sampleFindingDoc : Json :=
  Json.mkObj [
    ("schema", .str "airlean-findings"),
    ("schema_version", .num 1),
    ("airlean_version", .str "1.2.1"),
    ("exit_code", .num 1),
    ("findings", .arr #[Json.mkObj [
      ("kind", .str "oob-write"),
      ("tier", .str "definite"),
      ("kernel", .str "vec_add"),
      ("line", .num 42),
      ("src", .str "kernels/vec.metal:17"),
      ("fingerprint", .str "deadbeef01234567"),
      ("message", .str "OOB write <slot> & byte 1024"),
      ("details", Json.mkObj [("rule", .str "out-of-bounds"), ("source", .str "sem")])
    ]]),
    ("coverage", Json.mkObj [("launches", .num 1), ("full", .num 1)])
  ]

private def checkFormatsAndOsv (_ : Unit) : Bool :=
  let pingOk := reportPure (Json.mkObj [("op", .str "ping")])
    (fun r => jBoolEq r "ok" true && jStr r "engine" == "airlean-report" && jArrLen r "ops" == 15)
  let sarifOk := reportPure (Json.mkObj [("op", .str "render_sarif"), ("doc", sampleFindingDoc)])
    (fun r => jBoolEq r "ok" true && jStr (jGet r "sarif") "version" == "2.1.0" &&
      hasSubstr (jStr r "output") "oob-write")
  let junitOk := reportPure (Json.mkObj [("op", .str "render_junit"), ("doc", sampleFindingDoc)])
    (fun r => jBoolEq r "ok" true && hasSubstr (jStr r "output") "<testsuites" &&
      hasSubstr (jStr r "output") "&lt;slot&gt;" && hasSubstr (jStr r "output") "&amp;")
  let ghOk := reportPure (Json.mkObj [("op", .str "render_github"), ("doc", sampleFindingDoc)])
    (fun r => jBoolEq r "ok" true && hasSubstr (jStr r "output") "::error")
  let mdOk := reportPure (Json.mkObj [("op", .str "render_markdown"), ("doc", sampleFindingDoc)])
    (fun r => jBoolEq r "ok" true && hasSubstr (jStr r "output") "vec_add")
  let xcOk := reportPure (Json.mkObj [("op", .str "render_xcode"), ("doc", sampleFindingDoc)])
    (fun r => jBoolEq r "ok" true && hasSubstr (jStr r "output") "error:")
  let htmlOk := reportPure (Json.mkObj [("op", .str "render_html"), ("doc", sampleFindingDoc)])
    (fun r => jBoolEq r "ok" true && hasSubstr (jStr r "output") "<!DOCTYPE html>" &&
      hasSubstr (jStr r "output") "&lt;slot&gt;")
  let tomlOk := reportPure (Json.mkObj [("op", .str "render_suppress_toml"), ("doc", sampleFindingDoc), ("reason", .str "known")])
    (fun r => jBoolEq r "ok" true && hasSubstr (jStr r "output") "[[suppress]]" &&
      hasSubstr (jStr r "output") "deadbeef01234567")
  let bugRow := Json.mkObj [
    ("id", .str "mlx-001"), ("lib", .str "mlx"), ("title", .str "OOB in softmax"),
    ("fixed", .arr #[.str "0.25.0"]), ("kernels", .arr #[.str "softmax"]), ("kinds", .arr #[.str "oob-write"])
  ]
  let osvExpOk := reportPure (Json.mkObj [("op", .str "osv_export"), ("bugs", .arr #[bugRow])])
    (fun r => jBoolEq r "ok" true && jStr r "schema_version" == "1.6.0" && jNatEq r "count" 1)
  let osvAffected := reportPure (Json.mkObj [
    ("op", .str "osv_check"), ("bugs", .arr #[bugRow]),
    ("installed", Json.mkObj [("mlx", .str "0.24.1")])
  ]) (fun r => jBoolEq r "ok" true && jArrLen (jGet r "result") "matches" == 1)
  let osvFixed := reportPure (Json.mkObj [
    ("op", .str "osv_check"), ("bugs", .arr #[bugRow]),
    ("installed", Json.mkObj [("mlx", .str "0.25.0")])
  ]) (fun r => jBoolEq r "ok" true && jArrLen (jGet r "result") "matches" == 0)
  let baseAssump := Json.mkObj [("k", Json.mkObj [("A-MEM", .str "not_triggered")])]
  let curAssump := Json.mkObj [("k", Json.mkObj [("A-MEM", .str "violated")])]
  let assumpSame := reportPure (Json.mkObj [("op", .str "assumptions_diff"), ("baseline", baseAssump), ("current", baseAssump)])
    (fun r => jBoolEq r "ok" true && jBoolEq (jGet r "result") "regressed" false)
  let assumpReg := reportPure (Json.mkObj [("op", .str "assumptions_diff"), ("baseline", baseAssump), ("current", curAssump)])
    (fun r => jBoolEq r "ok" true && jBoolEq (jGet r "result") "regressed" true &&
      jArrLen (jGet r "result") "violated" == 1)
  let diagEmpty := reportPure (Json.mkObj [("op", .str "diagnostics"), ("recording", Json.mkObj [])])
    (fun r => jBoolEq r "ok" true)
  let diagZeroWork := reportPure (Json.mkObj [
    ("op", .str "diagnostics"),
    ("recording", Json.mkObj [
      ("dispatches", .arr #[Json.mkObj [("seq", .num 0), ("kernel", .str "z"), ("grid", .arr #[.num 0, .num 1, .num 1]), ("tptg", .arr #[.num 32, .num 1, .num 1])]])
    ])
  ]) (fun r => jBoolEq r "ok" true && jArrLen (jGet r "result") "diagnostics" ≥ 1)
  let lintOk := reportPure (Json.mkObj [
    ("op", .str "report_lint"), ("doc", sampleFindingDoc),
    ("report", .str "Found 0 CONFIRMED and 1 DEFINITE finding in vec_add.")
  ]) (fun r => jBoolEq r "ok" true && jNatEq r "error_count" 0)
  let lintFail := reportPure (Json.mkObj [
    ("op", .str "report_lint"), ("doc", sampleFindingDoc),
    ("report", .str "Found 5 CONFIRMED findings.")
  ]) (fun r => jBoolEq r "ok" false && jArrLen r "errors" ≥ 1)
  let negMissing := reportPureErr (Json.mkObj [("op", .str "render_sarif")])
  let negUnknown := reportPureErr (Json.mkObj [("op", .str "no_such_report_op")])
  pingOk && sarifOk && junitOk && ghOk && mdOk && xcOk && htmlOk && tomlOk &&
  osvExpOk && osvAffected && osvFixed && assumpSame && assumpReg &&
  diagEmpty && diagZeroWork && lintOk && lintFail && negMissing && negUnknown

def check (_ : Unit) : Bool := checkFormatsAndOsv ()

end SCore1

-- ============================================================================
-- 11. core2-engine: EngineCmd (shard_merge, config, sample_tgs, group, fingerprint, suppress, telemetry)
-- ============================================================================
namespace SCore2

private def checkEngineOps (_ : Unit) : Bool :=
  let pingOk := enginePure (Json.mkObj [("op", .str "ping")])
    (fun r => jBoolEq r "ok" true && jStr r "engine" == "airlean-engine-core")
  -- shard_merge: dedup + strongest tier promotion (confirmed beats definite)
  let fDef := Json.mkObj [("kind", .str "oob-read"), ("tier", .str "definite"), ("kernel", .str "k1"), ("line", .num 10), ("rule", .str "out-of-bounds")]
  let fConf := Json.mkObj [("kind", .str "oob-read"), ("tier", .str "confirmed"), ("kernel", .str "k1"), ("line", .num 10), ("rule", .str "out-of-bounds")]
  let shard0 := Json.mkObj [("shard", Json.mkObj [("index", .num 0), ("total", .num 2)]), ("findings", .arr #[fDef]), ("coverage", Json.mkObj [("launches", .num 3), ("full", .num 3)])]
  let shard1 := Json.mkObj [("shard", Json.mkObj [("index", .num 1), ("total", .num 2)]), ("findings", .arr #[fConf]), ("coverage", Json.mkObj [("launches", .num 2), ("full", .num 2)])]
  let mergeOk := enginePure (Json.mkObj [("op", .str "shard_merge"), ("reports", .arr #[shard0, shard1])])
    (fun r =>
      let rep := jGet r "report"
      let sum := jGet rep "summary"
      jBoolEq r "ok" true && jNatEq rep "exit_code" 1 &&
      jNatEq sum "total" 1 && jNatEq sum "confirmed" 1 &&
      jBoolEq (jGet rep "shards") "complete" true)
  -- config_parse & config_validate
  let tomlOk := "strict = true\nmax-steps = 50\n"
  let cfgParse := enginePure (Json.mkObj [
    ("op", .str "config_parse"), ("text", .str tomlOk),
    ("defaults", Json.mkObj [("strict", .bool false), ("timeout", .num 30)]),
    ("cli", Json.mkObj [("max-steps", .num 10)])
  ]) (fun r =>
    let m := jGet r "merged"
    jBoolEq r "ok" true && jBoolEq m "strict" true && jNatEq m "max-steps" 10 && jNatEq m "timeout" 30)
  let cfgValOk := enginePure (Json.mkObj [("op", .str "config_validate"), ("text", .str tomlOk)])
    (fun r => jBoolEq r "ok" true && jBoolEq r "valid" true)
  let cfgValBad := enginePure (Json.mkObj [("op", .str "config_validate"), ("text", .str "broken = [unterminated")])
    (fun r => jBoolEq r "ok" true && jBoolEq r "valid" false && jArrLen r "errors" ≥ 1)
  -- sample_tgs: standard AND structural: true
  let sampStd := enginePure (Json.mkObj [
    ("op", .str "sample_tgs"), ("grid", .arr #[.num 256, .num 64, .num 1]),
    ("tg", .arr #[.num 32, .num 16, .num 1]), ("budget", .num 8), ("structural", .bool false)
  ]) (fun r => jBoolEq r "ok" true && jArrLen r "tgs" ≤ 8 && jArrLen r "tgs" ≥ 1)
  let sampStruct := enginePure (Json.mkObj [
    ("op", .str "sample_tgs"), ("grid", .arr #[.num 256, .num 64, .num 1]),
    ("tg", .arr #[.num 32, .num 16, .num 1]), ("budget", .num 8), ("structural", .bool true)
  ]) (fun r => jBoolEq r "ok" true && jArrLen r "tgs" ≤ 8 && jArrLen r "tgs" ≥ 1)
  -- group_findings, fingerprint_finding, apply_suppressions, telemetry_summary
  let ef1 := Json.mkObj [("tier", .str "definite"), ("kind", .str "oob-write"), ("kernel", .str "k"), ("rule", .str "out-of-bounds"), ("line", .num 12), ("src", .str ("/" ++ "Users/dev/proj/k.metal:12"))]
  let ef2 := Json.mkObj [("tier", .str "suspect"), ("kind", .str "race"), ("kernel", .str "k2"), ("rule", .str "race-threadgroup"), ("line", .num 20)]
  let grpOk := enginePure (Json.mkObj [("op", .str "group_findings"), ("findings", .arr #[ef2, ef1])])
    (fun r => jBoolEq r "ok" true && jNatEq r "total" 2 && jNatEq r "group_count" 2)
  let fp1 := AIRLean.Cmd.EngineCmd.handleRequestPure (Json.mkObj [("op", .str "fingerprint_finding"), ("finding", ef1)])
  let fp2 := AIRLean.Cmd.EngineCmd.handleRequestPure (Json.mkObj [
    ("op", .str "fingerprint_finding"),
    ("finding", Json.mkObj [("tier", .str "definite"), ("kind", .str "oob-write"), ("kernel", .str "k"), ("line", .num 12), ("src", .str "/other/dir/k.metal:12")])
  ])
  let fpOk := match fp1, fp2 with
    | .ok a, .ok b =>
      jBoolEq a "ok" true && (jStr a "fingerprint").length == 16 &&
      jStr a "fingerprint" == jStr b "fingerprint" && jStr a "place" == "k.metal:12"
    | _, _ => false
  let supOk := enginePure (Json.mkObj [
    ("op", .str "apply_suppressions"), ("findings", .arr #[ef1, ef2]),
    ("rules", .arr #[
      Json.mkObj [("reason", .str "accepted"), ("kind", .str "oob-write"), ("kernel", .str "k"), ("expired", .bool false)],
      Json.mkObj [("reason", .str "expired rule"), ("kind", .str "race"), ("expired", .bool true)]
    ])
  ]) (fun r => jBoolEq r "ok" true && jNatEq r "total" 2 && jNatEq r "suppressed_count" 1)
  let telOk := enginePure (Json.mkObj [
    ("op", .str "telemetry_summary"),
    ("records", .arr #[
      Json.mkObj [("stage", .str "stage_b"), ("duration_us", .num 100), ("calls", .num 1), ("rss_bytes", .num 4096), ("stop_reason", .str "ok")],
      Json.mkObj [("stage", .str "stage_b"), ("duration_us", .num 300), ("calls", .num 2), ("rss_bytes", .num 8192), ("stop_reason", .str "step limit")]
    ])
  ]) (fun r => jBoolEq r "ok" true && jNatEq (jGet r "summary") "total_calls" 3 &&
      jNatEq (jGet r "summary") "peak_rss_bytes" 8192)
  pingOk && mergeOk && cfgParse && cfgValOk && cfgValBad && sampStd && sampStruct &&
  grpOk && fpOk && supOk && telOk && enginePureErr (Json.mkObj [("op", .str "bad_engine_op")])

def check (_ : Unit) : Bool := checkEngineOps ()

end SCore2

-- ============================================================================
-- 12. core3-rec: RecCmd (rec_validate, rec_info, rec_kernels, stream_plan, rec_redact)
-- ============================================================================
namespace SCore3

private def sampleJsonlClean : String :=
  "{\"seq\":0,\"pid\":101,\"epoch\":0,\"kernel\":\"vec_add\",\"grid\":[64,1,1],\"threads_per_threadgroup\":[32,1,1],\"dispatch_kind\":\"threads\"}\n" ++
  "{\"seq\":1,\"pid\":101,\"epoch\":0,\"kernel\":\"matmul\",\"grid\":[16,16,1],\"threads_per_threadgroup\":[8,8,1],\"dispatch_kind\":\"threads\"}\n" ++
  "{\"seq\":2,\"pid\":101,\"epoch\":0,\"kernel\":\"vec_add\",\"grid\":[64,1,1],\"threads_per_threadgroup\":[32,1,1],\"dispatch_kind\":\"threads\"}\n"

private def sampleJsonlGap : String :=
  "{\"seq\":0,\"pid\":101,\"epoch\":0,\"kernel\":\"vec_add\",\"grid\":[64,1,1],\"threads_per_threadgroup\":[32,1,1]}\n" ++
  "{\"seq\":5,\"pid\":101,\"epoch\":0,\"kernel\":\"vec_add\",\"grid\":[64,1,1],\"threads_per_threadgroup\":[32,1,1]}\n"

private def sampleJsonlDup : String :=
  "{\"seq\":0,\"pid\":101,\"epoch\":0,\"kernel\":\"vec_add\",\"grid\":[64,1,1],\"threads_per_threadgroup\":[32,1,1]}\n" ++
  "{\"seq\":0,\"pid\":101,\"epoch\":0,\"kernel\":\"vec_add\",\"grid\":[64,1,1],\"threads_per_threadgroup\":[32,1,1]}\n"

def checkIO : IO Bool := do
  let rPing ← AIRLean.Cmd.RecCmd.handleRequest (Json.mkObj [("op", .str "ping")])
  let rValClean ← AIRLean.Cmd.RecCmd.handleRequest (Json.mkObj [("op", .str "rec_validate"), ("jsonl", .str sampleJsonlClean)])
  let rValGap ← AIRLean.Cmd.RecCmd.handleRequest (Json.mkObj [("op", .str "rec_validate"), ("jsonl", .str sampleJsonlGap)])
  let rValDup ← AIRLean.Cmd.RecCmd.handleRequest (Json.mkObj [("op", .str "rec_validate"), ("jsonl", .str sampleJsonlDup)])
  let rInfo ← AIRLean.Cmd.RecCmd.handleRequest (Json.mkObj [
    ("op", .str "rec_info"), ("jsonl", .str sampleJsonlClean),
    ("filter", Json.mkObj [("kernel_pattern", .str "vec_add")])
  ])
  let rKernels ← AIRLean.Cmd.RecCmd.handleRequest (Json.mkObj [
    ("op", .str "rec_kernels"), ("jsonl", .str sampleJsonlClean), ("top_n", .num 1)
  ])
  let rStream ← AIRLean.Cmd.RecCmd.handleRequest (Json.mkObj [
    ("op", .str "stream_plan"), ("now_ms", .num 1000), ("settle_ms", .num 250), ("max_pending", .num 1),
    ("segments", .arr #[
      Json.mkObj [("name", .str "seg0.jsonl"), ("has_exit_or_crash_meta", .bool true), ("mtime_ms", .num 100), ("is_latest", .bool false)],
      Json.mkObj [("name", .str "seg1.jsonl"), ("has_exit_or_crash_meta", .bool true), ("mtime_ms", .num 200), ("is_latest", .bool false)],
      Json.mkObj [("name", .str "seg2.jsonl"), ("has_exit_or_crash_meta", .bool false), ("mtime_ms", .num 950), ("is_latest", .bool true)]
    ])
  ])
  let rRedText ← AIRLean.Cmd.RecCmd.handleRequest (Json.mkObj [
    ("op", .str "rec_redact"),
    ("text", .str ("compiled /" ++ "Users/alice/secret/kernel.metal alongside /System/Library/Metal"))
  ])
  let rRedEnv ← AIRLean.Cmd.RecCmd.handleRequest (Json.mkObj [
    ("op", .str "rec_redact"),
    ("env", Json.mkObj [
      ("OPENAI_API_KEY", .str "sk-secret-123"),
      ("AUTH_TOKEN", .str "tok-999"),
      ("AIRLEAN_MODE", .str "strict")
    ])
  ])
  let rRedJson ← AIRLean.Cmd.RecCmd.handleRequest (Json.mkObj [
    ("op", .str "rec_redact"),
    ("json", Json.mkObj [
      ("hostname", .str "alice-macbook.local"),
      ("path", .str ("/" ++ "Users/alice/proj/model.metallib")),
      ("gpu_family", .str "Apple10")
    ])
  ])
  let rNeg ← AIRLean.Cmd.RecCmd.handleRequest (Json.mkObj [("op", .str "unknown_rec_op")])
  let redText := jStr rRedText "redacted_text"
  let redEnv := jGet rRedEnv "redacted_env"
  let redObj := jGet rRedJson "redacted"
  -- Codec 4 (shuffle2+zlib) & Codec 5 (uniform-fill) blob store codec checks
  let fp16Sample : ByteArray := ByteArray.mk #[0x00, 0x3c, 0x01, 0x3c, 0x02, 0x3c, 0x7f]
  let shuf2 := AIRLean.Rec.shuffle2 fp16Sample
  let shuf2Ok :=
    shuf2.data == #[0x00, 0x01, 0x02, 0x3c, 0x3c, 0x3c, 0x7f] &&
    (AIRLean.Rec.unshuffle2 shuf2).data == fp16Sample.data &&
    (AIRLean.Rec.unshuffle2 (AIRLean.Rec.shuffle2 ByteArray.empty)).size == 0
  let unifOk :=
    (AIRLean.Rec.decodeUniform (ByteArray.mk #[0x00]) 65536).map (·.size) == some 65536 &&
    (AIRLean.Rec.decodeUniform (ByteArray.mk #[0x42]) 4).map (·.data) == some #[0x42, 0x42, 0x42, 0x42] &&
    (AIRLean.Rec.decodeUniform (ByteArray.mk #[0x00, 0x01]) 4).isNone &&
    (AIRLean.Rec.decodeUniform ByteArray.empty 4).isNone
  let hdrOk :=
    AIRLean.Rec.blobHeaderOk 0 4 && AIRLean.Rec.blobHeaderOk 0 5 &&
    !AIRLean.Rec.blobHeaderOk 0 6 && !AIRLean.Rec.blobHeaderOk 2 0 &&
    (AIRLean.Rec.checkBlobRec "u" "t.blobs" { ofs := 28, n := 65536, sn := 1, kind := 0, codec := 5 }).isOk &&
    !(AIRLean.Rec.checkBlobRec "u" "t.blobs" { ofs := 28, n := 65536, sn := 2, kind := 0, codec := 5 }).isOk
  pure (
    jBoolEq rPing "ok" true &&
    jBoolEq rValClean "valid" true && jBoolEq rValClean "clean" true && jNatEq rValClean "record_count" 3 &&
    jBoolEq rValGap "valid" true && jBoolEq rValGap "clean" false && jNatEq rValGap "gap_count" 1 &&
    jBoolEq rValDup "valid" false && jNatEq rValDup "error_count" 1 &&
    jBoolEq rInfo "ok" true && jNatEq rInfo "filtered_count" 2 &&
    jBoolEq rKernels "ok" true && jNatEq rKernels "launch_count" 3 && jNatEq rKernels "unique_kernels" 2 && jArrLen rKernels "kernels" == 1 &&
    jBoolEq rStream "ok" true && jArrLen rStream "to_process" == 1 && jArrLen rStream "to_drop" == 1 && jArrLen rStream "still_open" == 1 &&
    !hasSubstr redText "alice" && hasSubstr redText "/System/Library/Metal" &&
    jGet redEnv "OPENAI_API_KEY" == .null && jGet redEnv "AUTH_TOKEN" == .null &&
    !hasSubstr (jStr redObj "hostname") "alice" && !hasSubstr (jStr redObj "path") "alice" &&
    jStr redObj "gpu_family" == "Apple10" &&
    jBoolEq rNeg "ok" false &&
    shuf2Ok && unifOk && hdrOk
  )

end SCore3

-- ============================================================================
-- 13. core4-hazard-abi: HazardExtCmd (launch limits, remanence, frame ring, gpu error, clang ABI, auto_harness)
-- ============================================================================
namespace SCore4

def checkIO : IO Bool := do
  let rPing ← AIRLean.Cmd.HazardExtCmd.handleRequest (Json.mkObj [("op", .str "ping")])
  -- check_launch_limits: clean vs exceeds max_threads & tg_limit
  let rLimOk ← AIRLean.Cmd.HazardExtCmd.handleRequest (Json.mkObj [
    ("op", .str "check_launch_limits"), ("kernel", .str "k"), ("tpt", .arr #[.num 256, .num 1, .num 1]),
    ("max_threads", .num 1024), ("grid", .arr #[.num 1024, .num 1, .num 1]), ("static_tg", .num 4096)
  ])
  let rLimBad ← AIRLean.Cmd.HazardExtCmd.handleRequest (Json.mkObj [
    ("op", .str "check_launch_limits"), ("kernel", .str "k"), ("tpt", .arr #[.num 2048, .num 1, .num 1]),
    ("max_threads", .num 1024), ("grid", .arr #[.num 1024, .num 1, .num 1]), ("static_tg", .num 80000), ("dynamic_tg", .num 0), ("tg_limit", .num 65536)
  ])
  -- extract_remanence: empty clean vs uninit buffer read
  let rRemEmpty ← AIRLean.Cmd.HazardExtCmd.handleRequest (Json.mkObj [("op", .str "extract_remanence"), ("events", .arr #[])])
  let rRemDirty ← AIRLean.Cmd.HazardExtCmd.handleRequest (Json.mkObj [
    ("op", .str "extract_remanence"),
    ("events", .arr #[
      Json.mkObj [("ev", .str "buffer"), ("n", .num 1), ("uid", .num 10), ("len", .num 128)],
      Json.mkObj [("ev", .str "dispatch"), ("n", .num 2), ("kernel", .str "read_k"), ("bufs", .arr #[.num 10])]
    ]),
    ("uninit_uids", .arr #[.num 10]),
    ("read_by_op", Json.mkObj [("2", Json.mkObj [("10", .arr #[.arr #[.num 0, .num 64]])])]),
    ("kernel_by_op", Json.mkObj [("2", .str "read_k")])
  ])
  -- extract_frame_ring: single frame clean vs two frames reusing slot 0 without sync
  let rFrClean ← AIRLean.Cmd.HazardExtCmd.handleRequest (Json.mkObj [
    ("op", .str "extract_frame_ring"),
    ("slots", .arr #[Json.mkObj [("frame_idx", .num 0), ("ring_size", .num 2), ("cb_id", .num 1), ("buf_uid", .num 7), ("gpu_read_ivs", .arr #[.arr #[.num 0, .num 16]])]])
  ])
  let rFrReuse ← AIRLean.Cmd.HazardExtCmd.handleRequest (Json.mkObj [
    ("op", .str "extract_frame_ring"),
    ("slots", .arr #[
      Json.mkObj [("frame_idx", .num 0), ("ring_size", .num 2), ("cb_id", .num 1), ("buf_uid", .num 7), ("gpu_read_ivs", .arr #[.arr #[.num 0, .num 16]]), ("is_cpu_write", .bool false)],
      Json.mkObj [("frame_idx", .num 2), ("ring_size", .num 2), ("cb_id", .num 2), ("buf_uid", .num 7), ("cpu_write_ivs", .arr #[.arr #[.num 0, .num 16]]), ("is_cpu_write", .bool true)]
    ]),
    ("diffs_by_key", .arr #[Json.mkObj [("cb_id", .num 2), ("buf_uid", .num 7), ("diffs", .arr #[Json.mkObj [("byte_off", .num 0), ("cpu_pre_val", .num 1), ("cpu_post_val", .num 2)]])]])
  ])
  -- classify_gpu_errors: timeout (code 2) never definite; memory/page fault or invalid resource program-caused
  let rGpuTimeout ← AIRLean.Cmd.HazardExtCmd.handleRequest (Json.mkObj [
    ("op", .str "classify_gpu_errors"), ("cb", .num 1), ("code", .num 2), ("later_ops", .num 1)
  ])
  let rGpuProg ← AIRLean.Cmd.HazardExtCmd.handleRequest (Json.mkObj [
    ("op", .str "classify_gpu_errors"), ("cb", .num 2), ("code", .num 10), ("later_ops", .num 1)
  ])
  -- parse_clang_abi & check_clang_vs_air_abi (float3 vs c_float3 mismatch vs packed_float3 clean)
  let clangDump := "Layout(struct Vec3Buf, size=128, align=32, fieldOffsets=[0, 32])"
  let rClang ← AIRLean.Cmd.HazardExtCmd.handleRequest (Json.mkObj [
    ("op", .str "parse_clang_abi"), ("dump_text", .str clangDump), ("in_bits", .bool true)
  ])
  let rAbiBad ← AIRLean.Cmd.HazardExtCmd.handleRequest (Json.mkObj [
    ("op", .str "check_clang_vs_air_abi"), ("struct_name", .str "P"),
    ("msl_fields", .arr #[.arr #[.str "v", .str "float3"]]),
    ("host_schema", Json.mkObj [("name", .str "P"), ("fields", .arr #[Json.mkObj [("name", .str "v"), ("type", .str "c_float3")]])])
  ])
  let rAbiGood ← AIRLean.Cmd.HazardExtCmd.handleRequest (Json.mkObj [
    ("op", .str "check_clang_vs_air_abi"), ("struct_name", .str "P"),
    ("msl_fields", .arr #[.arr #[.str "v", .str "packed_float3"]]),
    ("host_schema", Json.mkObj [("name", .str "P"), ("fields", .arr #[Json.mkObj [("name", .str "v"), ("type", .str "c_float3")]])])
  ])
  -- auto_harness & fc_matrix
  let kInfo := Json.mkObj [
    ("max_work_group_size", .num 256),
    ("args", .arr #[
      Json.mkObj [("kind", .str "buffer"), ("location", .num 0), ("address_space", .num 1), ("type_name", .str "device float*")]
    ]),
    ("function_constants", .arr #[
      Json.mkObj [("index", .num 0), ("type", .str "bool")],
      Json.mkObj [("index", .num 1), ("type", .str "int")]
    ])
  ]
  let rHarness ← AIRLean.Cmd.HazardExtCmd.handleRequest (Json.mkObj [
    ("op", .str "auto_harness"), ("file", .str "k.metal"), ("kernel", .str "saxpy"),
    ("grid", .arr #[.num 64, .num 1, .num 1]), ("threadgroup", .arr #[.num 512, .num 1, .num 1]),
    ("kernel_info", kInfo)
  ])
  let rFcMat ← AIRLean.Cmd.HazardExtCmd.handleRequest (Json.mkObj [
    ("op", .str "fc_matrix"), ("max_combinations", .num 4), ("kernel_info", kInfo)
  ])
  let rNeg ← AIRLean.Cmd.HazardExtCmd.handleRequest (Json.mkObj [("op", .str "bad_hazard_op")])
  pure (
    jBoolEq rPing "ok" true &&
    jBoolEq rLimOk "ok" true && jNatEq rLimOk "count" 0 &&
    jBoolEq rLimBad "ok" false && jArrLen rLimBad "violations" ≥ 2 &&
    jBoolEq rRemEmpty "ok" true && jNatEq rRemEmpty "count" 0 &&
    jBoolEq rRemDirty "ok" true && jArrLen rRemDirty "findings" ≥ 1 &&
    jBoolEq rFrClean "ok" true && jNatEq rFrClean "count" 0 &&
    jBoolEq rFrReuse "ok" true && jArrLen rFrReuse "findings" ≥ 1 &&
    jBoolEq rGpuTimeout "ok" true && jStr rGpuTimeout "tier" != "definite" &&
    jBoolEq rGpuProg "ok" true && jBoolEq rGpuProg "domain_ok" true &&
    jBoolEq rClang "ok" true && jNatEq rClang "count" 1 &&
    jBoolEq rAbiBad "ok" false && jStr rAbiBad "tier" == "definite" &&
    jBoolEq rAbiGood "ok" true && jStr rAbiGood "tier" == "none" &&
    jBoolEq rHarness "ok" true && jGet rHarness "spec" != .null &&
    jBoolEq rFcMat "ok" true && jArrLen rFcMat "matrix" ≥ 1 && jArrLen rFcMat "matrix" ≤ 4 &&
    jBoolEq rNeg "ok" false
  )

end SCore4

-- ============================================================================
-- 14. core5-explain-perf: ExplainPerfCmd (normalize_cpu_ir, explain_slice, patch_gen, perf_summary, perf_diff)
-- ============================================================================
namespace SCore5

private def sampleCpuIr : String :=
  "target triple = \"arm64-apple-macosx15.0.0\"\n" ++
  "define dso_local void @add_k(ptr noundef %a, i32 noundef %idx) {\n" ++
  "entry:\n" ++
  "  %p = getelementptr inbounds float, ptr %a, i32 %idx\n" ++
  "  %v = load float, ptr %p, align 4\n" ++
  "  store float %v, ptr %p, align 4\n" ++
  "  ret void\n}\n"

private def checkExplainPerf (_ : Unit) : Bool :=
  let pingOk := explainPure (Json.mkObj [("op", .str "ping")])
    (fun r => jBoolEq r "ok" true && jStr r "service" == "explain_perf")
  let normOk := explainPure (Json.mkObj [("op", .str "normalize_cpu_ir"), ("ir_text", .str sampleCpuIr)])
    (fun r => jBoolEq r "ok" true && jBoolEq r "valid" true && hasSubstr (jStr r "ir_text") "float")
  let sliceOk := explainPure (Json.mkObj [
    ("op", .str "explain_slice"), ("kernel", .str "add_k"),
    ("trace", .arr #[
      Json.mkObj [("pc", .num 1), ("line", .num 2), ("op", .str "add"), ("instruction", .str "%unrelated = add i32 1, 2")],
      Json.mkObj [("pc", .num 2), ("line", .num 3), ("op", .str "gep"), ("instruction", .str "%p = getelementptr float, float* %a, i32 %idx")],
      Json.mkObj [("pc", .num 3), ("line", .num 4), ("op", .str "barrier"), ("instruction", .str "call void @air.wg.barrier(i32 2, i32 1)")]
    ]),
    ("target", Json.mkObj [("pc", .num 4), ("line", .num 5), ("op", .str "load"), ("instruction", .str "%v = load float, float* %p, align 4")])
  ]) (fun r => jBoolEq r "ok" true && jArrLen r "causal_slice" == 3 &&
      hasSubstr (jStr r "plain_text") "add_k" && jGet r "explain_v1" != .null)
  let irLines := #["define void @k() {", "entry:", "  %v = load float, float* %p, align 4", "  ret void", "}"]
  let patchBar := explainPure (Json.mkObj [
    ("op", .str "patch_gen"), ("lines", .arr (irLines.map .str)),
    ("site", Json.mkObj [("line", .num 3), ("kind", .str "barrier"), ("barrier_scope", .str "threadgroup")])
  ]) (fun r => jBoolEq r "ok" true && hasSubstr (jStr r "unified_diff") "@air.wg.barrier")
  let patchGuard := explainPure (Json.mkObj [
    ("op", .str "patch_gen"), ("lines", .arr (irLines.map .str)),
    ("site", Json.mkObj [("line", .num 3), ("kind", .str "guard"), ("index_reg", .str "%idx"), ("limit_val", .num 64), ("is_load", .bool true), ("res_reg", .str "%v")])
  ]) (fun r => jBoolEq r "ok" true && hasSubstr (jStr r "unified_diff") "icmp ult")
  let patchInvalid := explainPure (Json.mkObj [
    ("op", .str "patch_gen"), ("lines", .arr (irLines.map .str)),
    ("site", Json.mkObj [("line", .num 99), ("kind", .str "barrier")])
  ]) (fun r => jBoolEq r "ok" false)
  let recOld := Json.mkObj [("kind", .str "perf-time"), ("kernel", .str "gemm"), ("duration_ns", .num 1000), ("launches", .num 1)]
  let recSlow := Json.mkObj [("kind", .str "perf-time"), ("kernel", .str "gemm"), ("duration_ns", .num 2000), ("launches", .num 1)]
  let recFast := Json.mkObj [("kind", .str "perf-time"), ("kernel", .str "gemm"), ("duration_ns", .num 500), ("launches", .num 1)]
  let sumOk := explainPure (Json.mkObj [("op", .str "perf_summary"), ("records", .arr #[recOld])])
    (fun r => jBoolEq r "ok" true && jNatEq (jGet r "summary") "total_launches" 1)
  let diffSame := explainPure (Json.mkObj [("op", .str "perf_diff"), ("old", .arr #[recOld]), ("new", .arr #[recOld])])
    (fun r => jBoolEq r "ok" true && jNatEq (jGet r "diff") "regressions" 0 && jNatEq (jGet r "diff") "speedups" 0)
  let diffReg := explainPure (Json.mkObj [("op", .str "perf_diff"), ("old", .arr #[recOld]), ("new", .arr #[recSlow])])
    (fun r => jBoolEq r "ok" true && jNatEq (jGet r "diff") "regressions" 1)
  let diffSpd := explainPure (Json.mkObj [("op", .str "perf_diff"), ("old", .arr #[recOld]), ("new", .arr #[recFast])])
    (fun r => jBoolEq r "ok" true && jNatEq (jGet r "diff") "speedups" 1)
  pingOk && normOk && sliceOk && patchBar && patchGuard && patchInvalid &&
  sumOk && diffSame && diffReg && diffSpd && explainPureErr (Json.mkObj [("op", .str "bad_ep_op")])

def check (_ : Unit) : Bool := checkExplainPerf ()

end SCore5

-- ============================================================================
-- 15. core6-util: UtilCmd (init_*, mutate_*, cache_*, demangle, format_summary, sanitize_text)
-- ============================================================================
namespace SCore6

private def checkUtilOps (_ : Unit) : Bool :=
  let pingOk := utilPure (Json.mkObj [("op", .str "ping")])
    (fun r => jBoolEq r "ok" true && jBoolEq r "pong" true)
  let initMlx := utilPure (Json.mkObj [
    ("op", .str "init_detect"), ("files", .arr #[.str "pyproject.toml", .str "train.py"]),
    ("dependencies", .arr #[.str "mlx"]), ("has_pytest", .bool true)
  ]) (fun r => jBoolEq r "ok" true && jStr r "project_type" == "mlx")
  let initMetal := utilPure (Json.mkObj [
    ("op", .str "init_detect"), ("files", .arr #[.str "kernels/gemm.metal"])
  ]) (fun r => jBoolEq r "ok" true && jStr r "project_type" == "metal_standalone")
  let initToml := utilPure (Json.mkObj [("op", .str "init_toml"), ("project_type", .str "mlx")])
    (fun r => jBoolEq r "ok" true && !((jStr r "toml").isEmpty))
  let initCi := utilPure (Json.mkObj [("op", .str "init_ci"), ("project_type", .str "pytorch")])
    (fun r => jBoolEq r "ok" true && hasSubstr (jStr r "yaml") "airlean")
  let srcIr :=
    "define void @k(i32 %a, i32 %b) {\n" ++
    "  call void @air.wg.barrier(i32 2, i32 1)\n" ++
    "  %c = icmp ult i32 %a, %b\n" ++
    "  %d = add nuw i32 %a, 1\n" ++
    "  ret void\n}\n"
  let mutGen := utilPure (Json.mkObj [("op", .str "mutate_gen"), ("source", .str srcIr), ("max_mutants", .num 4)])
    (fun r => jBoolEq r "ok" true && jArrLen r "mutants" ≥ 1 && jArrLen r "mutants" ≤ 4)
  let mutKilled := utilPure (Json.mkObj [("op", .str "mutate_classify"), ("status", .str "refuted"), ("has_proof_refutation", .bool true)])
    (fun r => jStr r "classification" == "killed_proof" && jBoolEq r "killed" true)
  let mutBuildErr := utilPure (Json.mkObj [("op", .str "mutate_classify"), ("status", .str "build_error"), ("has_build_error", .bool true)])
    (fun r => jStr r "classification" == "invalid_mutant" && jBoolEq r "killed" false)
  let mutSurv := utilPure (Json.mkObj [("op", .str "mutate_classify"), ("status", .str "proved")])
    (fun r => jStr r "classification" == "survived" && jBoolEq r "killed" false)
  let ckA := AIRLean.Cmd.UtilCmd.handleRequestPure (Json.mkObj [
    ("op", .str "cache_key"), ("kernel_name", .str "gemm"), ("air_sha256", .str "abc123"),
    ("launch_params", Json.mkObj [("grid", .str "64"), ("tg", .str "32")]),
    ("flags", Json.mkObj [("a", .str "1"), ("b", .str "2")])
  ])
  let ckB := AIRLean.Cmd.UtilCmd.handleRequestPure (Json.mkObj [
    ("op", .str "cache_key"), ("kernel_name", .str "gemm"), ("air_sha256", .str "abc123"),
    ("launch_params", Json.mkObj [("tg", .str "32"), ("grid", .str "64")]),
    ("flags", Json.mkObj [("b", .str "2"), ("a", .str "1")])
  ])
  let ckOk := jBoolEq ckA "ok" true && jStr ckA "cache_key" == jStr ckB "cache_key" && !((jStr ckA "cache_key").isEmpty)
  let evictOk := utilPure (Json.mkObj [
    ("op", .str "cache_evict_plan"), ("max_bytes", .num 100),
    ("entries", .arr #[
      Json.mkObj [("key", .str "pinned_old"), ("size_bytes", .num 80), ("last_access_sec", .num 1), ("pinned", .bool true)],
      Json.mkObj [("key", .str "evict_me"), ("size_bytes", .num 50), ("last_access_sec", .num 2), ("pinned", .bool false)]
    ])
  ]) (fun r => jBoolEq r "ok" true && jArrHasStr r "evict_keys" "evict_me" && jArrHasStr r "keep_keys" "pinned_old")
  let fmtOk := utilPure (Json.mkObj [
    ("op", .str "format_summary"), ("full_launches", .num 4), ("total_launches", .num 5),
    ("size_bytes", .num 2048), ("build_findings_v1", .bool true)
  ]) (fun r => jBoolEq r "ok" true && !((jStr r "summary").isEmpty) &&
      !((jStr r "size_text").isEmpty) && jGet r "findings_v1" != .null)
  let sanOk := utilPure (Json.mkObj [("op", .str "sanitize_text"), ("text", .str "hi\u001b[31mred\u001b[0m"), ("markdown", .bool true)])
    (fun r => jBoolEq r "ok" true && !hasSubstr (jStr r "sanitized") "\u001b")
  let negOk := utilPure (Json.mkObj [("op", .str "unknown_util_op")]) (fun r => jBoolEq r "ok" false)
  pingOk && initMlx && initMetal && initToml && initCi && mutGen &&
  mutKilled && mutBuildErr && mutSurv && ckOk && evictOk && fmtOk && sanOk && negOk

def check (_ : Unit) : Bool := checkUtilOps ()

end SCore6

-- ============================================================================
-- 16. verdict-ruleids-seal: RuleIds, Seal, Assumptions, StopReasons
-- ============================================================================
namespace SVerdictContracts

open AIRLean.Verdict
open AIRLean.Verdict.Seal
open AIRLean.Verdict.Assumptions
open AIRLean.Verdict.StopReasons

private def checkRuleIds (_ : Unit) : Bool :=
  let ids := ruleIdList
  !ruleIds.isEmpty &&
  ids.eraseDups.length == ids.length &&
  ruleIds.all (fun (id, basis) => !id.isEmpty && !basis.isEmpty) &&
  measuredRules.all (fun r => ids.contains r) &&
  replayedRules.all (fun r => ids.contains r)

private def checkSeal (_ : Unit) : Bool :=
  let claimConf : Claim := {
    source := "sem", kind := "oob-write", tier := Seal.CONFIRMED,
    kernel := "vec_add", line := some 12, rule := "out-of-bounds",
    observed := "gpu-validation", hasThread := true,
    nonce := some "n1", dispatchKey := some "dk1"
  }
  let claimDef : Claim := {
    source := "sem", kind := "oob-write", tier := Seal.DEFINITE,
    kernel := "vec_add", line := some 12, rule := "out-of-bounds",
    observed := "", hasThread := true,
    nonce := some "n1", dispatchKey := some "dk1"
  }
  let claimSuspect : Claim := { claimDef with tier := "suspect" }
  let claimUnknownSrc : Claim := { claimDef with source := "forged-python-source" }
  let recConf : Record := {
    decider := "verdictcheck", source := "triage", kind := "oob-write", tier := Seal.CONFIRMED,
    kernel := "vec_add", line := some 12, rule := "out-of-bounds",
    observed := "gpu-validation", nonce := some "n1", dispatchKey := some "dk1"
  }
  let recDef : Record := {
    decider := "airlean-check", source := "sem", kind := "oob-write", tier := Seal.DEFINITE,
    kernel := "vec_add", line := some 12, rule := "out-of-bounds",
    nonce := some "n1", dispatchKey := some "dk1"
  }
  let recWrongNonce : Record := { recDef with nonce := some "wrong" }
  let recWrongDk : Record := { recDef with dispatchKey := some "wrong" }
  let recDefForConf : Record := { recConf with tier := Seal.DEFINITE }
  let jsonRt := Record.ofJson? recConf.toJson == some recConf
  -- Fail-closed checks
  (allowed claimUnknownSrc).isEmpty &&
  allowed { claimDef with source := "prove" } == [("proveCheck", "prove")] &&
  allowed { claimDef with source := "wavecheck" } == [("wavecheck", "wavecheck")] &&
  !(verifySeals [] [claimDef]).isEmpty &&
  (verifySeals [recDef] [claimDef]).isEmpty &&
  (verifySeals [recConf] [claimConf]).isEmpty &&
  !(verifySeals [recDefForConf] [claimConf]).isEmpty &&
  !(verifySeals [recWrongNonce] [claimDef]).isEmpty &&
  !(verifySeals [recWrongDk] [claimDef]).isEmpty &&
  -- 1-to-1 consumption: 1 record cannot satisfy 2 identical claims
  (verifySeals [recDef] [claimDef, claimDef]).length == 1 &&
  -- Suspect claims are not blocked by empty seal log
  (verifySeals [] [claimSuspect]).isEmpty &&
  jsonRt

private def checkAssumptions (_ : Unit) : Bool :=
  registry.length == 25 &&
  validIds.eraseDups.length == 25 &&
  isKnown "A-MEM" && isKnown "A-SIMD" && isKnown "A-LLVM14" && isKnown "A-PROVE-DISJOINT-BUFS" &&
  !isKnown "A-NONEXISTENT" &&
  (lookup "A-MEM").isSome && (lookup "A-NONEXISTENT").isNone &&
  TriggerState.triggered.toJson == .bool true &&
  TriggerState.notTriggered.toJson == .bool false &&
  TriggerState.unknown.toJson == .null &&
  TriggerState.violated.toJson == .str "violated"

private def checkStopReasons (_ : Unit) : Bool :=
  StopReason.all.length == 20 &&
  StopReason.all.all (fun r => StopReason.fromCode? r.code == some r) &&
  (StopReason.all.map StopReason.code).eraseDups.length == 20 &&
  !StopReason.ok.isResourceLimit &&
  StopReason.timeLimit.isResourceLimit &&
  StopReason.oom.isResourceLimit &&
  StopReason.fromLegacy "solver timeout" == .solverTimeout &&
  StopReason.fromLegacy "out of memory" == .oom &&
  StopReason.fromLegacy "step limit reached" == .stepLimit &&
  StopReason.fromLegacy "no AIR" == .noAir &&
  StopReason.fromLegacy "totally unrecognized crash" == .interpreterError &&
  CheckStatus.all.length == 5 &&
  (CheckStatus.all.map CheckStatus.toString).eraseDups.length == 5 &&
  jStr (({ stageA := .passed, stageB := .failed } : ChecksMatrix).toJson) "stage_a" == "passed"

def check (_ : Unit) : Bool :=
  checkRuleIds () && checkSeal () && checkAssumptions () && checkStopReasons ()

end SVerdictContracts

-- ============================================================================
-- 37. Native CLI, RecReader, MetalHost, MetalToolchain, Pipeline & Checks
-- ============================================================================
namespace SNativeCli
open AIRLean.Native.CliArgs
open AIRLean.Native.RecReader
open AIRLean.Native.MetalHost
open AIRLean.Native.MetalToolchain
open AIRLean.Native.Pipeline
open AIRLean.Cmd.NativeChecks

def check (_ : Unit) : Bool :=
  -- CliArgs: help, version, nested subcommands, passthrough, unknown flag rejection
  let cliOk :=
    (match parseCliArgs ["--help"] with | .ok c => c.showHelp | .error _ => false) &&
    (match parseCliArgs ["--version"] with | .ok c => c.showVersion | .error _ => false) &&
    (match parseCliArgs ["analyze", "rec.jsonl", "--no-gpu", "--format=sarif", "--max-per-kernel", "5"] with
      | .ok c => c.cmdPath == ["analyze"] && c.hasFlag "no-gpu" && c.getFlag? "format" == some "sarif" && c.getFlagNat "max-per-kernel" == 5
      | .error _ => false) &&
    (match parseCliArgs ["rec", "validate", "r.jsonl"] with
      | .ok c => c.cmdPath == ["rec", "validate"] && c.positionals == ["r.jsonl"]
      | .error _ => false) &&
    (match parseCliArgs ["osv", "check", "--version", "0.32.4"] with
      | .ok c => c.cmdPath == ["osv", "check"] && !c.showVersion && c.getFlag? "version" == some "0.32.4"
      | .error _ => false) &&
    (match parseCliArgs ["check", "--no-gpu", "--", "python", "app.py"] with
      | .ok c => c.cmdPath == ["check"] && c.hasFlag "no-gpu" && c.passthrough == ["python", "app.py"]
      | .error _ => false) &&
    (allContractCommands.all fun sc => (renderHelp sc.cmdPath).startsWith "usage: ")
  -- RecReader: JSONL parse + filter
  let sampleJsonl := String.intercalate "\n" [
    "{\"record\":\"meta\",\"phase\":\"start\",\"pid\":1,\"epoch\":0}",
    "{\"phase\":\"mark\",\"label\":\"m1\",\"seq\":1,\"pid\":1,\"epoch\":0}",
    "{\"kernel\":\"k_keep\",\"seq\":2,\"pid\":1,\"epoch\":0,\"grid\":[64,1,1],\"threads_per_threadgroup\":[64,1,1],\"buffers\":[]}",
    "{\"kernel\":\"k_skip\",\"seq\":3,\"pid\":1,\"epoch\":0,\"grid\":[64,1,1],\"threads_per_threadgroup\":[64,1,1],\"buffers\":[]}"
  ]
  let (ds, metas, marks, warns) := parseRecordingText sampleJsonl
  let kept := filterDispatches ds marks { skipKernels := ["k_skip"] }
  let recOk := ds.length == 2 && metas.length == 1 && marks.length == 1 && warns.isEmpty &&
    kept.length == 1 && (kept.head?.map (·.kernel)) == some "k_keep"
  -- MetalHost & MetalToolchain pure codecs / arg builders
  let hostOk :=
    !(parseShaderValidationDiagnostics "line1\nMTLShaderValidation: Out of bounds store\nline3").isEmpty &&
    (parseShaderValidationDiagnostics "").isEmpty &&
    (buildMetalArgs "a.metal" "a.ll" {}).contains "-emit-llvm" &&
    isMissingToolchainError "xcrun: error: unable to find utility \"metal\""
  -- Pipeline exit precedence & Checks env/completion
  let fDef : PipelineFinding := { tier := .definite, kind := "oob-write", kernel := "k", message := "oob" }
  let pipeOk :=
    decidePipelineExit [fDef] [.definite] ["boom"] [] == 1 &&
    decidePipelineExit [] [.definite] ["boom"] [] == 4 &&
    decidePipelineExit [fDef] [.definite] [] [] == 1 &&
    decidePipelineExit [] [.definite] [] ["untrusted"] == 3 &&
    decidePipelineExit [] [.definite] [] [] == 0 &&
    ((renderEnvScript "/tmp/lib.dylib" "/tmp/out.jsonl").splitOn "DYLD_INSERT_LIBRARIES").length >= 2 &&
    (generateCompletionScript "zsh").isSome
  cliOk && recOk && hostOk && pipeOk

end SNativeCli

-- ============================================================================
-- Exported Registry of the 17 New Wave 1–9, Core 1–6, Verdict & Native Suites
-- ============================================================================

def waveAndCoreSuites : List (String × (Unit → IO Bool)) :=
  [ ("wave1-universal", fun () => SWave1.checkIO)
  , ("wave2-float-quant", fun () => pure (SWave2.check ()))
  , ("wave3-memory-residency", fun () => pure (SWave3.check ()))
  , ("wave4-concurrency", fun () => pure (SWave4.check ()))
  , ("wave5-differential", fun () => pure (SWave5.check ()))
  , ("wave6-graphics-raytrace", fun () => pure (SWave6.check ()))
  , ("wave7-security-det", fun () => pure (SWave7.check ()))
  , ("wave8-symbolic-lifting", fun () => pure (SWave8.check ()))
  , ("wave9-litmus-hw", fun () => pure (SWave9.check ()))
  , ("core1-report", fun () => pure (SCore1.check ()))
  , ("core2-engine", fun () => pure (SCore2.check ()))
  , ("core3-rec", fun () => SCore3.checkIO)
  , ("core4-hazard-abi", fun () => SCore4.checkIO)
  , ("core5-explain-perf", fun () => pure (SCore5.check ()))
  , ("core6-util", fun () => pure (SCore6.check ()))
  , ("verdict-ruleids-seal", fun () => pure (SVerdictContracts.check ()))
  , ("native-cli-pipeline", fun () => pure (SNativeCli.check ()))
  ]

end AIRLean.Cmd.NativeSuiteWaves
