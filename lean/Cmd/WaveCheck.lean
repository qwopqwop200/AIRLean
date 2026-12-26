import Lean.Data.Json
import AIRLean.JsonUtil
import AIRLean.Verdict.Lint
import AIRLean.Verdict.HwProfiles
import AIRLean.IR.Parse
import AIRLean.IR.Print
import AIRLean.IR.Dump
import Cmd.JsonRpc
-- Wave 1
import AIRLean.Verdict.AbiLayout
import AIRLean.Api.AllocMismatch
import AIRLean.Verdict.FastMathElision
import AIRLean.Verdict.CompilerTriangulate
import AIRLean.Verdict.MslUbLint
import AIRLean.Symb.PartialTg
import AIRLean.Check.PartialTgReduction
import AIRLean.IR.Metallib
import AIRLean.IR.Bitcode
import AIRLean.IR.BitcodeLift
-- Wave 2
import AIRLean.Verdict.PortabilityCheck
import AIRLean.Verdict.OptTraceGate
import AIRLean.Verdict.RepairHint
import AIRLean.Prove.ChainEquivDefs
import AIRLean.Prove.BatchInv
-- Wave 3
import AIRLean.Prove.FpExtractDefs
import AIRLean.Prove.DualAdDefs
import AIRLean.Nan.CancelCert
import AIRLean.Nan.FastMathDivDefs
import AIRLean.Nan.BlameCert
import AIRLean.Verdict.CrossFrameworkGate
-- Wave 4
import AIRLean.Verdict.TileMaskLint
import AIRLean.Overflow.WidthGuard
import AIRLean.Sem.QuantFormatDefs
-- Wave 5
import AIRLean.Hazard.RemanenceDefs
import AIRLean.Hazard.FrameRing
import AIRLean.Hazard.Mtl4Order
import AIRLean.Api.ArgBufCheck
import AIRLean.Api.HostLifecycle
import AIRLean.Api.FenceRules
-- Wave 6
import AIRLean.Sem.MeshState
import AIRLean.Sem.QuadUniform
import AIRLean.Sem.TexelRace
import AIRLean.Hazard.AccelOrder
import AIRLean.Hazard.RenderFeedback
import AIRLean.Api.IosurfaceCheck
import AIRLean.Verdict.SortCheck
import AIRLean.Verdict.AlgoOracle
import AIRLean.Verdict.FrontierLint
import AIRLean.Check.AllocRing
import AIRLean.Verdict.CpuRefGate
-- Wave 7
import AIRLean.Prove.SpinDeadlockDefs
import AIRLean.Prove.ExecBudgetDefs
import AIRLean.Symb.NonTerm
import AIRLean.Check.BarUniformDefs
import AIRLean.Sem.CollContract
import AIRLean.Prove.TgSliceAlias
import AIRLean.Prove.DeterminismCertDefs
import AIRLean.Prove.GuardAudit
import AIRLean.Prove.RobustnessCertDefs
import AIRLean.Taint.ConstTimeCheckDefs
-- Wave 8
import AIRLean.IR.ReduceDefs
import AIRLean.IR.WTODefs
import AIRLean.Prove.MultiDimBounds
-- Wave 9
import AIRLean.Model.LitmusDefs
import AIRLean.Verdict.LitmusGate

/-!
# Persistent Compiled Native JSON-RPC Dispatcher (`airlean-bin wavecheck`)

Dispatches all Wave 1–9 Lean decision, audit, extraction, reduction, and kernel-generation
operations over a persistent newline-delimited JSON-RPC loop (one JSON request line in →
one JSON response line out, zero `lake env lean --stdin` overhead at runtime).

All definitions are total (zero `sorry`, zero `partial def`, fuel-bounded parsers).
-/

namespace AIRLean.Cmd.WaveCheck

open Lean
open AIRLean.JsonUtil
open AIRLean.Cmd.JsonRpc (errJson notJsonErr okJson runJsonLoopIO)

/-! ## Common JSON helpers -/

private def expect {α : Type} (p : Json → Option α) (ty : String) (v : Json) : Except String α :=
  match p v with | some x => pure x | none => throw s!"expected {ty}, got {v.compress}"

private def optF {α : Type} (p : Json → Option α) (ty : String) (j : Json) (k : String) :
    Except String (Option α) :=
  match jGet j k with | .null => pure none | v => some <$> expect p ty v

private def fldD {α : Type} (p : Json → Option α) (ty : String) (j : Json) (k : String) (d : α) :
    Except String α :=
  (·.getD d) <$> optF p ty j k

private def parseNat := expect asNat? "non-negative integer"
private def parseInt := expect asInt? "integer"
private def parseBool := expect asBool? "bool"
private def parseStr := expect asStr? "string"

private def natD := fldD asNat? "non-negative integer"
private def intD := fldD asInt? "integer"
private def boolD := fldD asBool? "bool"
private def strD := fldD asStr? "string"
private def optStrField := optF asStr? "string"
private def optNatField := optF asNat? "non-negative integer"

private def arrField (j : Json) (k : String) : Except String (List Json) :=
  fldD asArr? "array" j k []

private def listField {α : Type} (p : Json → Except String α) (j : Json) (k : String) :
    Except String (List α) := do
  (← arrField j k).mapM p

private def natListField := listField parseNat
private def intListField := listField parseInt
private def boolListField := listField parseBool
private def strListField := listField parseStr

private def findingsObj {α : Type} (toJ : α → Json) (fs : List α) : Json :=
  Json.mkObj [("ok", .bool fs.isEmpty), ("findings", .arr (fs.map toJ).toArray)]

private def optWitnessObj (w? : Option Json) : Json :=
  match w? with
  | none => okJson [("witness", .null)]
  | some w => Json.mkObj [("ok", .bool false), ("witness", w)]

private def parseRat (j : Json) : Except String Rat :=
  match j with
  | .num n => pure ((n.mantissa : Rat) / ((10 ^ n.exponent : Nat) : Rat))
  | .arr #[a, b] => do
    let num ← parseInt a
    let den ← parseNat b
    if den == 0 then throw "rational denominator cannot be 0"
    pure (mkRat num den)
  | .obj _ => do
    let num ← reqInt j "num"
    let den ← natD j "den" 1
    if den == 0 then throw "rational denominator cannot be 0"
    pure (mkRat num den)
  | other => throw s!"expected rational (number, [num, den], or obj), got {other.compress}"

private def ratToJson (q : Rat) : Json :=
  Json.mkObj [("num", .num q.num), ("den", .num q.den)]

private def parseDy (j : Json) : Except String AIRLean.Prove.Dy :=
  match j with
  | .obj _ => do pure { m := ← reqInt j "m", e := ← intD j "e" 0 }
  | .arr #[a, b] => do pure { m := ← parseInt a, e := ← parseInt b }
  | .num n =>
    if n.exponent == 0 then pure { m := n.mantissa, e := 0 }
    else throw s!"expected dyadic obj, [m, e], or integer, got {j.compress}"
  | other => throw s!"expected dyadic, got {other.compress}"

private def dyToJson (d : AIRLean.Prove.Dy) : Json :=
  Json.mkObj [("m", .num d.m), ("e", .num d.e)]

private def parseDyEst (j : Json) : Except String AIRLean.Prove.DyEst := do
  let optDy (ks : List String) : Except String AIRLean.Prove.Dy :=
    match jFirst? j ks with | some v => parseDy v | none => pure AIRLean.Prove.Dy.zero
  pure {
    lo := ← parseDy (jGet j "lo")
    hi := ← parseDy (jGet j "hi")
    absErr := ← optDy ["abs_err", "absErr"]
    relErr := ← optDy ["rel_err", "relErr"]
  }

private def dyEstToJson (e : AIRLean.Prove.DyEst) : Json :=
  Json.mkObj [
    ("lo", dyToJson e.lo),
    ("hi", dyToJson e.hi),
    ("abs_err", dyToJson e.absErr),
    ("rel_err", dyToJson e.relErr)
  ]

private def parseFKind (s : String) : Except String AIRLean.IR.FKind :=
  match s with
  | "half" | "f16" | "fp16" | "float16" => pure .half
  | "bfloat" | "bf16" | "bfloat16" => pure .bfloat
  | "float" | "f32" | "fp32" | "float32" => pure .float
  | "double" | "f64" | "fp64" | "float64" => pure .double
  | other => throw s!"unknown float format '{other}'"

private def fkindStr : AIRLean.IR.FKind → String
  | .half => "half"
  | .bfloat => "bfloat"
  | .float => "float"
  | .double => "double"

private def parseFCmp (s : String) : Except String AIRLean.IR.FCmp :=
  match s with
  | "false" => pure .false
  | "oeq" => pure .oeq
  | "ogt" => pure .ogt
  | "oge" => pure .oge
  | "olt" => pure .olt
  | "ole" => pure .ole
  | "one" => pure .one
  | "ord" => pure .ord
  | "ueq" => pure .ueq
  | "ugt" => pure .ugt
  | "uge" => pure .uge
  | "ult" => pure .ult
  | "ule" => pure .ule
  | "une" => pure .une
  | "uno" => pure .uno
  | "true" => pure .true
  | other => throw s!"unknown fcmp predicate '{other}'"

private def apiTierStr : AIRLean.ApiRules.Tier → String
  | .none => "none"
  | .suspect => "suspect"
  | .definite => "definite"

private def hazardTierStr : AIRLean.HazardRules.Tier → String
  | .none => "none"
  | .suspect => "suspect"
  | .definite => "definite"
  | .confirmed => "confirmed"

private def parseIvs (j : Json) : Except String AIRLean.Hazard.Ivs.Ivs :=
  match j with
  | .null => pure []
  | .arr a => a.toList.mapM fun item =>
    match item with
    | .arr #[loJ, hiJ] => do
      let lo ← parseNat loJ
      let hi ← parseNat hiJ
      pure (lo, hi)
    | .obj _ => do
      let lo ← reqNat item "lo"
      let hi ← reqNat item "hi"
      pure (lo, hi)
    | v => throw s!"expected interval [lo, hi], got {v.compress}"
  | v => throw s!"expected interval list, got {v.compress}"

private def parseBufRange (j : Json) : Except String AIRLean.HeapAlias.BufRange := do
  let uid ← reqNat j "uid"
  let heapUid ← natD j "heap_uid" 0
  let heapType ← natD j "heap_type" 0
  let addr ← natD j "addr" 0
  let heapOff ← natD j "heap_off" 0
  let len ← reqNat j "len"
  let aliasable ← boolD j "aliasable" true
  let untracked ← boolD j "untracked" false
  pure { uid, heapUid, heapType, addr, heapOff, len, aliasable, untracked }

private def printModuleText (m : AIRLean.IR.Module) : String :=
  let (_, lines) :=
    (AIRLean.IR.Print.module (m := StateM (Array String)) m (fun chunk => modify (· ++ chunk))).run #[]
  String.intercalate "\n" lines.toList

/-! ## Wave 1 Handlers -/

private def parseHostField (j : Json) : Except String AIRLean.Verdict.AbiLayout.HostField := do
  let isDead ← match jFirst? j ["isDead", "is_dead"] with
    | some v => parseBool v
    | none => pure false
  pure {
    name := ← strD j "name" ""
    offset := ← reqNat j "offset"
    size := ← reqNat j "size"
    align := ← natD j "align" 1
    isDead
  }

private def parseHostStruct (j : Json) : Except String AIRLean.Verdict.AbiLayout.HostStruct := do
  let size ← reqNat j "size"
  pure {
    name := ← strD j "name" ""
    fields := ← (← arrField j "fields").mapM parseHostField
    size
    align := ← natD j "align" 1
    stride := ← natD j "stride" size
  }

private def parseAirField (j : Json) : Except String AIRLean.Verdict.AbiLayout.AirFieldLayout := do
  let size ← reqNat j "size"
  pure {
    index := ← natD j "index" 0
    offset := ← reqNat j "offset"
    size
    align := ← natD j "align" 1
    alloc := ← natD j "alloc" size
  }

private def parseAirStruct (j : Json) : Except String AIRLean.Verdict.AbiLayout.AirStructLayout := do
  let size ← reqNat j "size"
  pure {
    name := ← strD j "name" ""
    fields := ← (← arrField j "fields").mapM parseAirField
    size
    align := ← natD j "align" 1
    alloc := ← natD j "alloc" size
    packed := ← boolD j "packed" false
  }

private def abiMismatchToJson : AIRLean.Verdict.AbiLayout.AbiMismatch → Json
  | .fieldOffsetDrift fn idx ho ao => Json.mkObj [
      ("kind", .str "field-offset-drift"), ("field_name", .str fn), ("field_index", .num idx),
      ("host_offset", .num ho), ("air_offset", .num ao), ("tier", .str "definite")]
  | .strideSkew sn hs as_ => Json.mkObj [
      ("kind", .str "stride-skew"), ("struct_name", .str sn),
      ("host_stride", .num hs), ("air_stride", .num as_), ("tier", .str "definite")]
  | .sizeMismatch fn idx hs as_ => Json.mkObj [
      ("kind", .str "size-mismatch"), ("field_name", .str fn), ("field_index", .num idx),
      ("host_size", .num hs), ("air_size", .num as_), ("tier", .str "definite")]
  | .alignMismatch fn idx ha aa => Json.mkObj [
      ("kind", .str "align-mismatch"), ("field_name", .str fn), ("field_index", .num idx),
      ("host_align", .num ha), ("air_align", .num aa), ("tier", .str "definite")]

private def handleAbiLayout (j : Json) : Except String Json := do
  let ms := AIRLean.Verdict.AbiLayout.checkStructAbi (← parseHostStruct (jGet j "host")) (← parseAirStruct (jGet j "air"))
  pure <| Json.mkObj [
    ("ok", .bool ms.isEmpty),
    ("tier", .str (if ms.isEmpty then "none" else "definite")),
    ("mismatches", .arr (ms.map abiMismatchToJson).toArray)
  ]

private def allocFindingToJson : AIRLean.Api.AllocMismatch.AllocFinding → Json
  | .extentOverflow b req alloc => Json.mkObj [
      ("kind", .str "extent-overflow"), ("buffer", .str b),
      ("required_bytes", .num req), ("alloc_bytes", .num alloc), ("tier", .str "definite")]
  | .indirectRangeOob b endB alloc => Json.mkObj [
      ("kind", .str "indirect-range-oob"), ("buffer", .str b),
      ("end_byte", .num endB), ("alloc_bytes", .num alloc), ("tier", .str "definite")]
  | .wrap32HostAlloc b tr wr alloc => Json.mkObj [
      ("kind", .str "wrap32-host-alloc"), ("buffer", .str b),
      ("true_bytes", .num tr), ("wrapped_bytes", .num wr),
      ("alloc_bytes", .num alloc), ("tier", .str "definite")]

private def handleAllocMismatch (j : Json) : Except String Json := do
  let bufferName ← strD j "buffer_name" (← strD j "buffer" "buf0")
  let allocBytes ← reqNat j "alloc_bytes"
  let offset ← natD j "offset" 0
  let elemSize ← natD j "elem_size" 1
  let count ← natD j "count" 0
  let staticExtent ← natD j "static_extent" 0
  let mode ← strD j "mode" "all"
  let req : AIRLean.Api.AllocMismatch.AllocCheckReq :=
    { bufferName, allocBytes, offset, elemSize, count, staticExtent }
  let findings : List AIRLean.Api.AllocMismatch.AllocFinding := match mode with
    | "extent" => (AIRLean.Api.AllocMismatch.checkAllocExtent req).toList
    | "indirect" => (AIRLean.Api.AllocMismatch.checkIndirectRange bufferName allocBytes offset elemSize count).toList
    | "wrap32" => (AIRLean.Api.AllocMismatch.detectWrap32 bufferName allocBytes elemSize count).toList
    | _ => AIRLean.Api.AllocMismatch.checkAll req
  pure <| Json.mkObj [
    ("ok", .bool findings.isEmpty),
    ("tier", .str (if findings.isEmpty then "none" else "definite")),
    ("required_extent", .num (AIRLean.Api.AllocMismatch.requiredExtent offset elemSize count staticExtent)),
    ("findings", .arr (findings.map allocFindingToJson).toArray)
  ]

private def parseGuardKind (s : String) : Except String AIRLean.Verdict.FastMathElision.GuardKind :=
  match s with
  | "isnan" | "isnanCheck" => pure .isnanCheck
  | "isinf" | "isinfCheck" => pure .isinfCheck
  | "isfinite" | "isfiniteCheck" => pure .isfiniteCheck
  | "signed_zero" | "signedZeroCheck" => pure .signedZeroCheck
  | "abs_pos" | "absPosCheck" => pure .absPosCheck
  | other => throw s!"unknown guard_kind '{other}'"

private def guardKindStr : AIRLean.Verdict.FastMathElision.GuardKind → String
  | .isnanCheck => "isnan"
  | .isinfCheck => "isinf"
  | .isfiniteCheck => "isfinite"
  | .signedZeroCheck => "signed_zero"
  | .absPosCheck => "abs_pos"

private def parseFoldedResult (s : String) : Except String AIRLean.Verdict.FastMathElision.FoldedResult :=
  match s with
  | "preserved" | "" => pure .preserved
  | "folded_false" | "foldedFalse" => pure .foldedFalse
  | "folded_true" | "foldedTrue" => pure .foldedTrue
  | other => throw s!"unknown folded '{other}'"

private def parseFcmpSite (j : Json) : Except String AIRLean.Verdict.FastMathElision.FcmpSite := do
  let fnName ← strD j "fn_name" (← strD j "function" "")
  let line ← natD j "line" 0
  let pred ← parseFCmp (← strD j "pred" "uno")
  let flags ← strListField j "flags"
  let guardKind ← parseGuardKind (← strD j "guard_kind" "isnan")
  let selfCompare ← boolD j "self_compare" false
  let folded ← parseFoldedResult (← strD j "folded" "preserved")
  pure { fnName, line, pred, flags, guardKind, selfCompare, folded }

private def parseMathSummary (j : Json) (defaultMode : AIRLean.Verdict.FastMathElision.CompileMathMode) :
    Except String AIRLean.Verdict.FastMathElision.MathSummary := do
  let mode ← match ← strD j "mode" "" with
    | "" => pure defaultMode
    | "strict" | "strict_ieee" | "strictIEEE" => pure .strictIEEE
    | "fast" | "fast_math" | "fastMath" => pure .fastMath
    | other => throw s!"unknown math mode '{other}'"
  let sites ← (← arrField j "sites").mapM parseFcmpSite
  pure { mode, sites }

private def handleFastMathElision (j : Json) : Except String Json := do
  let loadSide (txtKey objKey : String) (mode : AIRLean.Verdict.FastMathElision.CompileMathMode) :
      Except String AIRLean.Verdict.FastMathElision.MathSummary :=
    match jGet j txtKey with
    | .str txt =>
      match AIRLean.IR.Parse.parseModule txt.toUTF8 with
      | .ok m => pure (AIRLean.Verdict.FastMathElision.extractMathSummary m mode)
      | .error e => throw s!"{txtKey} parse error line {e.line}: {e.msg}"
    | _ => parseMathSummary (jGet j objKey) mode
  let fs := AIRLean.Verdict.FastMathElision.checkFastMathElision
    (← loadSide "strict_text" "strict" .strictIEEE)
    (← loadSide "fast_text" "fast" .fastMath)
  pure <| findingsObj (fun f => Json.mkObj [
    ("function", .str f.fnName),
    ("line", .num f.line),
    ("guard_kind", .str (guardKindStr f.guardKind)),
    ("strict_pred", .str (AIRLean.IR.Dump.fcmp f.strictPred)),
    ("reason", .str f.reason),
    ("is_definite", .bool f.isDefinite),
    ("tier", .str (if f.isDefinite then "definite" else "suspect"))
  ]) fs

private def parseTriPrecond (j : Json) : Except String AIRLean.Verdict.CompilerTriangulate.TriangulatePrecond := do
  let src := match jGet j "precond" with | .null => j | p => p
  pure {
    taintFree := ← boolD src "taint_free" true
    ubFree := ← boolD src "ub_free" true
    deterministic3x := ← boolD src "deterministic_3x" true
    exactOutput := ← boolD src "exact_output" true
  }

private def handleCompilerTriangulate (j : Json) : Except String Json := do
  let precond ← parseTriPrecond j
  let leanHash ← reqStr j "lean_hash"
  let optGpuHash ← reqStr j "opt_gpu_hash"
  let unoptGpuHash ← reqStr j "unopt_gpu_hash"
  let v := AIRLean.Verdict.CompilerTriangulate.triangulate { precond, leanHash, optGpuHash, unoptGpuHash }
  pure <| Json.mkObj [
    ("verdict", .str v.toString),
    ("precond_ok", .bool precond.ok),
    ("is_miscompile", .bool (v == .agxCompilerMiscompile))
  ]

private def handleFcTriangulate (j : Json) : Except String Json := do
  let precond ← parseTriPrecond j
  let leanHash ← reqStr j "lean_hash"
  let fcGpuHash ← reqStr j "fc_gpu_hash"
  let constGpuHash ← reqStr j "const_gpu_hash"
  let v := AIRLean.Verdict.CompilerTriangulate.triangulateFc { precond, leanHash, fcGpuHash, constGpuHash }
  pure <| Json.mkObj [
    ("verdict", .str v.toString),
    ("precond_ok", .bool precond.ok),
    ("is_miscompile", .bool (v == .fcSpecializationMiscompile))
  ]

private def mslUbFindingToJson : AIRLean.Verdict.MslUbLint.MslUbFinding → Json
  | f@(.clampInvertedBounds fn line) => Json.mkObj [
      ("rule", .str f.ruleId), ("function", .str fn), ("line", .num line), ("tier", .str "definite")]
  | f@(.smoothstepInvertedEdges fn line) => Json.mkObj [
      ("rule", .str f.ruleId), ("function", .str fn), ("line", .num line), ("tier", .str "definite")]
  | f@(.vectorLaneOob fn line w lane) => Json.mkObj [
      ("rule", .str f.ruleId), ("function", .str fn), ("line", .num line),
      ("width", .num w), ("lane_idx", .num lane), ("tier", .str "definite")]
  | f@(.gridAttrTruncation fn bits maxDim) => Json.mkObj [
      ("rule", .str f.ruleId), ("function", .str fn), ("attr_bits", .num bits),
      ("max_grid_dim", .num maxDim), ("tier", .str "definite")]
  | f@(.constantAddrspace64k sym sz) => Json.mkObj [
      ("rule", .str f.ruleId), ("symbol", .str sym), ("byte_size", .num sz), ("tier", .str "definite")]
  | f@(.mul24Truncation fn line signed lhs rhs) => Json.mkObj [
      ("rule", .str f.ruleId), ("function", .str fn), ("line", .num line),
      ("is_signed", .bool signed), ("lhs", .num lhs), ("rhs", .num rhs), ("tier", .str "definite")]
  | f@(.recursiveCallCycle entry path) => Json.mkObj [
      ("rule", .str f.ruleId), ("entry", .str entry),
      ("cycle_path", jStrArr path), ("tier", .str "definite")]

private def scanModuleUb (m : AIRLean.IR.Module) : List AIRLean.Verdict.MslUbLint.MslUbFinding :=
  AIRLean.Verdict.MslUbLint.scanVectorLaneOob m ++
  AIRLean.Verdict.MslUbLint.scanModuleConstantAddrspace m ++
  AIRLean.Verdict.MslUbLint.findRecursiveCycles (AIRLean.Verdict.MslUbLint.extractCallGraph m)

private def handleMslUbLint (j : Json) : Except String Json := do
  let check ← strD j "check" "module"
  let fnName ← strD j "function" ""
  let line ← natD j "line" 0
  let findings : List AIRLean.Verdict.MslUbLint.MslUbFinding ← match check with
    | "clamp" =>
      if jGet j "lo_bits" != .null then
        pure (AIRLean.Verdict.MslUbLint.checkClampF32 fnName line (← reqNat j "lo_bits") (← reqNat j "hi_bits")).toList
      else
        pure (AIRLean.Verdict.MslUbLint.checkClampInt fnName line (← reqInt j "lo") (← reqInt j "hi")).toList
    | "smoothstep" =>
      if jGet j "edge0_bits" != .null then
        pure (AIRLean.Verdict.MslUbLint.checkSmoothstepF32 fnName line (← reqNat j "edge0_bits") (← reqNat j "edge1_bits")).toList
      else
        pure (AIRLean.Verdict.MslUbLint.checkSmoothstepInt fnName line (← reqInt j "edge0") (← reqInt j "edge1")).toList
    | "vector_lane" =>
      pure (AIRLean.Verdict.MslUbLint.checkVectorLaneOob fnName line (← reqNat j "width") (← reqNat j "lane_idx")).toList
    | "grid_trunc" =>
      pure (AIRLean.Verdict.MslUbLint.checkGridAttrTruncation fnName (← natD j "attr_bits" 16)
        (← reqNat j "grid_x") (← natD j "grid_y" 1) (← natD j "grid_z" 1)).toList
    | "const64k" =>
      pure (AIRLean.Verdict.MslUbLint.checkConstantAddrspace64k (← strD j "symbol" fnName)
        (← natD j "addr_space" 2) (← reqNat j "byte_size")).toList
    | "mul24" =>
      pure (AIRLean.Verdict.MslUbLint.checkMul24Truncation fnName line
        (← boolD j "is_signed" true) (← reqInt j "lhs") (← reqInt j "rhs")).toList
    | "call_cycle" =>
      let cg ← (← arrField j "call_graph").mapM fun item => do
        pure (← reqStr item "caller", ← strListField item "callees")
      match ← optStrField j "start" with
      | some start => pure (AIRLean.Verdict.MslUbLint.findCallCycleFrom cg start).toList
      | none => pure (AIRLean.Verdict.MslUbLint.findRecursiveCycles cg)
    | "module" =>
      match AIRLean.IR.Parse.parseModule (← reqStr j "text").toUTF8 with
      | .error e => throw s!"parse error line {e.line}: {e.msg}"
      | .ok m => pure (scanModuleUb m)
    | other => throw s!"msl_ub_lint: unknown check '{other}'"
  pure <| findingsObj mslUbFindingToJson findings

private def handlePartialTg (j : Json) : Except String Json := do
  let grid ← reqNat j "grid"
  let tpt ← reqNat j "tpt"
  let bufElems ← reqNat j "buf_elems"
  let hasGuard ← boolD j "has_guard" false
  let isThreadgroups ← boolD j "is_threadgroups" true
  let q : AIRLean.Symb.PartialTg.PartialTgQuery := { grid, tpt, bufElems, hasGuard, isThreadgroups }
  let wit := AIRLean.Symb.PartialTg.checkPartialTg q
  let edgeActive := AIRLean.Symb.PartialTg.edgeTgActiveCount q.totalThreads tpt
  let hasPartial := AIRLean.Symb.PartialTg.hasPartialEdgeTg q.totalThreads tpt
  pure <| Json.mkObj [
    ("ok", .bool wit.isNone),
    ("total_threads", .num q.totalThreads),
    ("edge_tg_active", .num edgeActive),
    ("has_partial_edge_tg", .bool hasPartial),
    ("witness", match wit with
      | none => .null
      | some w => Json.mkObj [
          ("tg_id", .num w.tgId),
          ("tid_in_tg", .num w.tidInTg),
          ("gid", .num w.gid),
          ("buf_elems", .num w.bufElems)
        ])
  ]

private def handlePartialTgReduction (j : Json) : Except String Json := do
  let leadsJson ← match jGet j "text" with
    | .str txt =>
      match AIRLean.IR.Parse.parseModule txt.toUTF8 with
      | .error e => throw s!"parse error line {e.line}: {e.msg}"
      | .ok m =>
        pure <| (AIRLean.Check.PartialTgReduction.findPartialTgRedLeads m).map fun ld => Json.mkObj [
          ("function", .str ld.fnName), ("store_line", .num ld.storeLine),
          ("barrier_line", .num ld.barrierLine), ("load_line", .num ld.loadLine)
        ]
    | _ => pure []
  let witJson ← if jGet j "dispatch_tg_size" != .null then do
      let scope : AIRLean.Check.PartialTgReduction.ReductionScope ← match ← strD j "scope" "thread" with
        | "thread" | "threadLevel" => pure .threadLevel
        | "simdgroup" | "simdgroupLevel" => pure .simdgroupLevel
        | other => throw s!"unknown scope '{other}'"
      let cfg : AIRLean.Check.PartialTgReduction.PartialTgRedConfig := {
        kernel := ← strD j "kernel" ""
        scope
        dispatchTgSize := ← reqNat j "dispatch_tg_size"
        actualTgSize := ← reqNat j "actual_tg_size"
        simdWidth := ← natD j "simd_width" 32
        readSlots := ← reqNat j "read_slots"
        zeroInitTail := ← boolD j "zero_init_tail" false
      }
      pure <| match AIRLean.Check.PartialTgReduction.verifyPartialTgRedWitness cfg with
        | none => .null
        | some w => Json.mkObj [
            ("kernel", .str w.kernel),
            ("scope", .str (match w.scope with | .threadLevel => "thread" | .simdgroupLevel => "simdgroup")),
            ("uninit_slot", .num w.uninitSlot),
            ("written_slots", .num w.writtenSlots),
            ("read_slots", .num w.readSlots),
            ("dispatch_slots", .num w.dispatchSlots)
          ]
    else pure .null
  pure <| Json.mkObj [
    ("ok", .bool (witJson == .null)),
    ("leads", .arr leadsJson.toArray),
    ("witness", witJson)
  ]

private def frontierLeadFields (ld : AIRLean.Verdict.FrontierLint.FrontierLead) : List (String × Json) := [
  ("kind", .str ld.kind),
  ("tier", .str (match ld.tier with | .suspect => "suspect" | .definite => "definite")),
  ("function", .str ld.function),
  ("atomic_line", .num ld.atomicLine),
  ("store_line", .num ld.storeLine),
  ("slot_reg", .str ld.slotReg)
]

/-- Lint an `AIRLean.IR.Module` with Lint, MslUbLint, TileMaskLint, and FrontierLint. -/
private def lintModuleAll (m : AIRLean.IR.Module) : List Json :=
  let cas := (AIRLean.Verdict.Lint.findings m).map fun f => Json.mkObj [
    ("source", .str "float-cas-lint"), ("tier", .str "definite"),
    ("function", .str f.function), ("line", .num f.line),
    ("predicate", .str (AIRLean.IR.Dump.fcmp f.pred)), ("cmpxchg_line", .num f.cmpxchgLine)
  ]
  let ub := (scanModuleUb m).map mslUbFindingToJson
  let tile := (AIRLean.Verdict.TileMaskLint.leads m none).flatMap fun (fn, ls) =>
    ls.map fun x => Json.mkObj [
      ("source", .str "tile-mask-lint"), ("function", .str fn),
      ("line", .num x.line), ("rule", .str x.rule), ("tier", .str x.tier)
    ]
  let front := (AIRLean.Verdict.FrontierLint.lintModule m).map fun ld =>
    Json.mkObj (("source", .str "frontier-lint") :: frontierLeadFields ld)
  cas ++ ub ++ tile ++ front

/-- Audit a `.metallib` (or raw bitcode) file directly in pure Lean 4: container integrity,
SHA-256 hash verification, bitcode lifting via `BitcodeLift`, and static IR lints. -/
def auditMetallibPath (path : String) (extraLlText? : Option String := none) : IO Json := do
  let bytes ← try
      IO.FS.readBinFile path
    catch e =>
      return Json.mkObj [
        ("ok", .bool false), ("path", .str path),
        ("error", .str s!"cannot read metallib file: {e}")
      ]
  if !AIRLean.IR.Metallib.hasMagic bytes then
    return Json.mkObj [
      ("ok", .bool false), ("path", .str path),
      ("integrity_issues", .arr #[Json.mkObj [
        ("code", .str "metallib-invalid-magic"),
        ("message", .str "file does not start with MTLB magic")
      ]]),
      ("error", .str "invalid metallib magic (expected MTLB)")
    ]
  match AIRLean.IR.Metallib.parseMetallib bytes with
  | .error e =>
    return Json.mkObj [
      ("ok", .bool false), ("path", .str path),
      ("integrity_issues", .arr #[Json.mkObj [
        ("code", .str "metallib-parse-error"), ("message", .str e)
      ]]),
      ("error", .str e)
    ]
  | .ok lib =>
    let uniqueOk := AIRLean.IR.Metallib.hasUniqueNames lib
    let hashesOk := AIRLean.IR.Metallib.verifyAllHashes lib
    let mut issues : Array Json := #[]
    if !uniqueOk then
      issues := issues.push (Json.mkObj [
        ("code", .str "metallib-duplicate-names"),
        ("message", .str "metallib contains duplicate function names")
      ])
    if !hashesOk then
      issues := issues.push (Json.mkObj [
        ("code", .str "metallib-hash-mismatch"),
        ("message", .str "one or more bitcode slices failed MTLB SHA-256 verification")
      ])
    let mut fnEntries : Array Json := #[]
    let mut allFindings : Array Json := #[]
    let mut liftedCount : Nat := 0
    for fn in lib.functions do
      if fn.bcSize == 0 then
        issues := issues.push (Json.mkObj [
          ("code", .str "metallib-empty-bitcode"),
          ("function", .str fn.name),
          ("message", .str s!"function '{fn.name}' has empty bitcode slice")
        ])
      if fn.hashVerified == some false then
        issues := issues.push (Json.mkObj [
          ("code", .str "metallib-hash-mismatch"),
          ("function", .str fn.name),
          ("message", .str s!"SHA-256 mismatch for '{fn.name}'")
        ])
      let liftStatus : Json ← match AIRLean.IR.BitcodeLift.liftBitcode fn.bitcode with
        | .ok liftedMod =>
          let fs := lintModuleAll liftedMod
          liftedCount := liftedCount + 1
          for f in fs do
            allFindings := allFindings.push f
          pure (Json.mkObj [("lifted", .bool true), ("findings_count", .num fs.length)])
        | .error msg =>
          pure (Json.mkObj [("lifted", .bool false), ("lift_note", .str msg)])
      fnEntries := fnEntries.push <| Json.mkObj [
        ("name", .str fn.name),
        ("kind", .str fn.kind.toString),
        ("bc_offset", .num fn.bcOffset),
        ("bc_size", .num fn.bcSize),
        ("sha256", .str fn.sha256Hex),
        ("hash_verified", jOptBool fn.hashVerified),
        ("lift", liftStatus)
      ]
    match extraLlText? with
    | some llText =>
      match AIRLean.IR.Parse.parseModule llText.toUTF8 with
      | .ok m =>
        for f in lintModuleAll m do
          allFindings := allFindings.push f
      | .error e =>
        issues := issues.push (Json.mkObj [
          ("code", .str "ll-parse-error"),
          ("message", .str s!"line {e.line}: {e.msg}")
        ])
    | none => pure ()
    let h := lib.header
    let ok := issues.isEmpty && uniqueOk && hashesOk
    return Json.mkObj [
      ("ok", .bool ok),
      ("path", .str path),
      ("format", .str "metallib"),
      ("magic", .str "MTLB"),
      ("version", .str s!"{h.versionMajor.toNat}.{h.versionMinor.toNat}"),
      ("file_size", .num h.fileSize),
      ("unique_names", .bool uniqueOk),
      ("all_hashes_verified", .bool hashesOk),
      ("function_count", .num lib.functions.length),
      ("lifted_count", .num liftedCount),
      ("functions", .arr fnEntries),
      ("integrity_issues", .arr issues),
      ("findings", .arr allFindings)
    ]

/-! ## Wave 2 Handlers -/

-- Wave 2 modules already expose clean JSON entrypoints:
-- PortabilityCheck.answerPortabilityCheck
-- OptTraceGate.answerOptTraceGate
-- RepairHint.answerRepairHint
-- ChainEquiv.verifyChainFusionCertJson
-- BatchInv.checkBatchIndependentJson

/-! ## Wave 3 Handlers -/

private def fpExprExtToJsonAux : Nat → AIRLean.Prove.FpExtract.FpExprExt → Json
  | 0, _ => .str "<depth-limit>"
  | fuel + 1, e =>
    match e with
    | .var name fk => Json.mkObj [("op", .str "var"), ("name", .str name), ("fmt", .str (fkindStr fk))]
    | .const v fk => Json.mkObj [("op", .str "const"), ("val", dyToJson v), ("fmt", .str (fkindStr fk))]
    | .neg fk a => Json.mkObj [("op", .str "neg"), ("fmt", .str (fkindStr fk)), ("a", fpExprExtToJsonAux fuel a)]
    | .fpext s d a => Json.mkObj [("op", .str "fpext"), ("src", .str (fkindStr s)), ("dst", .str (fkindStr d)), ("a", fpExprExtToJsonAux fuel a)]
    | .fptrunc s d a => Json.mkObj [("op", .str "fptrunc"), ("src", .str (fkindStr s)), ("dst", .str (fkindStr d)), ("a", fpExprExtToJsonAux fuel a)]
    | .add fk a b => Json.mkObj [("op", .str "add"), ("fmt", .str (fkindStr fk)), ("a", fpExprExtToJsonAux fuel a), ("b", fpExprExtToJsonAux fuel b)]
    | .sub fk a b => Json.mkObj [("op", .str "sub"), ("fmt", .str (fkindStr fk)), ("a", fpExprExtToJsonAux fuel a), ("b", fpExprExtToJsonAux fuel b)]
    | .mul fk a b => Json.mkObj [("op", .str "mul"), ("fmt", .str (fkindStr fk)), ("a", fpExprExtToJsonAux fuel a), ("b", fpExprExtToJsonAux fuel b)]
    | .div fk a b => Json.mkObj [("op", .str "div"), ("fmt", .str (fkindStr fk)), ("a", fpExprExtToJsonAux fuel a), ("b", fpExprExtToJsonAux fuel b)]
    | .fma fk a b c => Json.mkObj [("op", .str "fma"), ("fmt", .str (fkindStr fk)), ("a", fpExprExtToJsonAux fuel a), ("b", fpExprExtToJsonAux fuel b), ("c", fpExprExtToJsonAux fuel c)]
    | .sqrt fk a => Json.mkObj [("op", .str "sqrt"), ("fmt", .str (fkindStr fk)), ("a", fpExprExtToJsonAux fuel a)]
    | .reduceSum fk ts => Json.mkObj [("op", .str "reduce_sum"), ("fmt", .str (fkindStr fk)), ("terms", .arr (ts.map (fpExprExtToJsonAux fuel)).toArray)]
    | .loopAccum fk init bs => Json.mkObj [("op", .str "loop_accum"), ("fmt", .str (fkindStr fk)), ("init", fpExprExtToJsonAux fuel init), ("body_terms", .arr (bs.map (fpExprExtToJsonAux fuel)).toArray)]

private def handleFpExtract (j : Json) : Except String Json := do
  let text ← reqStr j "text"
  let m ← match AIRLean.IR.Parse.parseModule text.toUTF8 with
    | .ok m => pure m
    | .error e => throw s!"fp_extract parse error line {e.line}: {e.msg}"
  let fn ← match ← optStrField j "function" with
    | some name =>
      match m.functions.find? (fun f => f.name == name) with
      | some f => pure f
      | none => throw s!"fp_extract: function '{name}' not found"
    | none =>
      match m.functions.find? (fun f => !f.isDecl) with
      | some f => pure f
      | none => throw "fp_extract: module has no defined functions"
  let target ← reqStr j "target"
  let targetFk ← parseFKind (← strD j "format" "float")
  let ftz ← boolD j "ftz" false
  let fuel ← natD j "fuel" 256
  let expr ← AIRLean.Prove.FpExtract.extractFpExpr fn target targetFk [] fuel
  let estJson ← match jGet j "box" with
    | .null => pure .null
    | .arr entries =>
      let box ← entries.toList.mapM fun item => do
        pure (← reqStr item "name", ({ lo := ← parseDy (jGet item "lo"), hi := ← parseDy (jGet item "hi") } : AIRLean.Prove.FpCert.DyInterval))
      pure <| match AIRLean.Prove.FpExtract.evalEstExt? ftz box expr with
        | some est => dyEstToJson est
        | none => .null
    | v => throw s!"fp_extract: box must be an array, got {v.compress}"
  pure <| okJson [
    ("function", .str fn.name),
    ("target", .str target),
    ("format", .str (fkindStr targetFk)),
    ("acyclic", .bool (AIRLean.Prove.FpExtract.isCfgAcyclic fn)),
    ("expr", fpExprExtToJsonAux 64 expr),
    ("bound", estJson)
  ]

private def parseAdExprFuel : Nat → Json → Except String AIRLean.Prove.DualAd.AdExpr
  | 0, _ => throw "dual_ad: expression depth limit exceeded"
  | fuel + 1, j => do
    match ← reqStr j "op" with
    | "const" => .const <$> parseRat (jGet j "val")
    | "var" => .var <$> reqNat j "id"
    | "dvar" => .dvar <$> reqNat j "id"
    | "cotan" => .cotan <$> reqNat j "id"
    | "param" => .param <$> reqNat j "id"
    | "neg" => .neg <$> parseAdExprFuel fuel (jGet j "a")
    | "scale" => .scale <$> parseRat (jGet j "c") <*> parseAdExprFuel fuel (jGet j "a")
    | "add" => .add <$> parseAdExprFuel fuel (jGet j "a") <*> parseAdExprFuel fuel (jGet j "b")
    | "sub" => .sub <$> parseAdExprFuel fuel (jGet j "a") <*> parseAdExprFuel fuel (jGet j "b")
    | "mul" => .mul <$> parseAdExprFuel fuel (jGet j "a") <*> parseAdExprFuel fuel (jGet j "b")
    | "fma" => .fma <$> parseAdExprFuel fuel (jGet j "a") <*> parseAdExprFuel fuel (jGet j "b") <*> parseAdExprFuel fuel (jGet j "c")
    | "inv" => .inv <$> parseAdExprFuel fuel (jGet j "a")
    | "exp" => .exp <$> parseAdExprFuel fuel (jGet j "a")
    | "rsqrt" => .rsqrt <$> parseAdExprFuel fuel (jGet j "a")
    | "fold_sum" => .foldSum <$> ((← arrField j "xs").mapM (parseAdExprFuel fuel))
    | other => throw s!"dual_ad: unknown AdExpr op '{other}'"

private def handleDualAd (j : Json) : Except String Json := do
  let (fwd, bwd) ← match ← optStrField j "preset" with
    | some "linear" => pure (AIRLean.Prove.DualAd.linearFwd, AIRLean.Prove.DualAd.linearBwd)
    | some "quadratic" => pure (AIRLean.Prove.DualAd.quadraticFwd, AIRLean.Prove.DualAd.quadraticBwd)
    | some "rmsnorm" => pure (AIRLean.Prove.DualAd.rmsnormFwd, AIRLean.Prove.DualAd.rmsnormBwd)
    | some "rmsnorm_buggy" => pure (AIRLean.Prove.DualAd.rmsnormFwd, AIRLean.Prove.DualAd.rmsnormBwdBuggy)
    | some "swiglu" => pure (AIRLean.Prove.DualAd.swigluFwd, AIRLean.Prove.DualAd.swigluBwd)
    | some "softmax" => pure (AIRLean.Prove.DualAd.softmaxFwd, AIRLean.Prove.DualAd.softmaxBwd)
    | some other => throw s!"dual_ad: unknown preset '{other}'"
    | none => pure (← (← arrField j "fwd").mapM (parseAdExprFuel 128), ← (← arrField j "bwd").mapM (parseAdExprFuel 128))
  let eq := AIRLean.Prove.DualAd.checkAdjointEquiv fwd bwd
  pure <| Json.mkObj [("ok", .bool eq), ("adjoint_equiv", .bool eq), ("fwd_len", .num fwd.length), ("bwd_len", .num bwd.length)]

private def handleCancelCert (j : Json) : Except String Json := do
  match ← strD j "kind" "cancel" with
  | "cancel" =>
    let format ← parseFKind (← strD j "format" "float")
    let got ← match jGet j "got" with | .null => pure none | v => some <$> parseRat v
    let tol ← match jGet j "tol" with | .null => pure none | v => some <$> parseRat v
    let valid := AIRLean.Nan.CancelCert.checkCancelWitness {
      format, a := ← parseRat (jGet j "a"), b := ← parseRat (jGet j "b"), k := ← reqNat j "k", got, tol
    }
    pure <| Json.mkObj [("kind", .str "cancel"), ("valid", .bool valid)]
  | "absorption" =>
    let format ← parseFKind (← strD j "format" "float")
    let valid := AIRLean.Nan.CancelCert.checkAbsorptionWitness {
      format, a := ← parseRat (jGet j "a"), b := ← parseRat (jGet j "b"), got := ← parseRat (jGet j "got")
    }
    pure <| Json.mkObj [("kind", .str "absorption"), ("valid", .bool valid)]
  | "variance" =>
    let xs ← (← arrField j "xs").mapM parseRat
    let refuted := AIRLean.Nan.CancelCert.checkVarianceRefutation xs (← parseRat (jGet j "computed_var")) (← parseRat (jGet j "tol"))
    pure <| Json.mkObj [("kind", .str "variance"), ("refuted", .bool refuted), ("exact_variance", ratToJson (AIRLean.Nan.CancelCert.exactVariance xs))]
  | other => throw s!"cancel_cert: unknown kind '{other}'"

private def parseCls (s : String) : Except String AIRLean.Nan.Cls :=
  match s with
  | "nan" => pure .nan | "inf" => pure .inf | "zero" => pure .zero | "fin" | "finite" => pure .fin
  | other => throw s!"unknown float class '{other}'"

private def parseReplayLane (j : Json) : Except String AIRLean.Nan.FastMathDiv.ReplayLane := do
  pure {
    cls := ← parseCls (← strD j "cls" "zero")
    neg := ← boolD j "neg" false
    val := ← match jGet j "val" with | .null => pure none | v => some <$> parseRat v
  }

private def handleFastmathDiv (j : Json) : Except String Json := do
  let (tier, kind) := AIRLean.Nan.FastMathDiv.decideFastMathDiv {
    format := ← parseFKind (← strD j "format" "float")
    inputsFinite := ← boolD j "inputs_finite" true
    taintFree := ← boolD j "taint_free" true
    safeDeterministic := ← boolD j "safe_deterministic" true
    fastDeterministic := ← boolD j "fast_deterministic" true
    safeReps := ← natD j "safe_reps" 2
    fastReps := ← natD j "fast_reps" 2
    safeLane := ← parseReplayLane (jGet j "safe_lane")
    fastLane := ← parseReplayLane (jGet j "fast_lane")
    maxUlp := ← natD j "max_ulp" 4
  }
  let tierStr := match tier with | .clean => "clean" | .suspect => "suspect" | .definite => "definite"
  let kindStr := match kind with
    | .none => "none" | .finiteVsNan => "finite_vs_nan" | .finiteVsInf => "finite_vs_inf"
    | .nanVsInf => "nan_vs_inf" | .signFlip => "sign_flip" | .ulpGapExceeded => "ulp_gap_exceeded"
  pure <| Json.mkObj [("tier", .str tierStr), ("kind", .str kindStr)]

private def handleBlameCert (j : Json) : Except String Json := do
  let blameSet ← natListField j "blame_set"
  let dropEvals ← (← arrField j "drop_evals").mapM fun item =>
    match item with
    | .arr #[sJ, eJ] => do pure (← parseNat sJ, ← parseRat eJ)
    | .obj _ => do pure (← reqNat item "site", ← parseRat (jGet item "err"))
    | v => throw s!"blame_cert: invalid drop_eval {v.compress}"
  let valid := AIRLean.Nan.BlameCert.checkBlameCert {
    tol := ← parseRat (jGet j "tol"), baseErr := ← parseRat (jGet j "base_err"),
    blameSet, promotedErr := ← parseRat (jGet j "promoted_err"), dropEvals
  }
  pure <| Json.mkObj [("ok", .bool valid), ("valid", .bool valid), ("blame_size", .num blameSet.length)]

private def handleCrossFramework (j : Json) : Except String Json := do
  match AIRLean.Verdict.CrossFrameworkGate.CrossFrameworkObs.ofJson? j with
  | none => throw "cross_framework: invalid observation payload"
  | some obs =>
    let tier := AIRLean.Verdict.CrossFrameworkGate.decideTier obs
    pure <| Json.mkObj [
      ("tier", .str tier),
      ("confirmed", .bool (tier == AIRLean.Verdict.CONFIRMED)),
      ("has_arbiter", .bool (AIRLean.Verdict.CrossFrameworkGate.hasArbiter obs)),
      ("failing_conditions", jStrArr (AIRLean.Verdict.CrossFrameworkGate.failingConditions obs))
    ]

/-! ## Wave 4 Handlers -/

private def handleWidthGuard (j : Json) : Except String Json := do
  let numelLimit ← natD j "numel_limit" AIRLean.Overflow.WidthGuard.int32Max
  let offsetLimit : AIRLean.Overflow.WidthGuard.OffsetLimit ← match ← strD j "offset_limit" "i32" with
    | "i32" => pure .i32
    | "u32" => pure .u32
    | other => throw s!"width_guard: unknown offset_limit '{other}'"
  let mode ← strD j "mode" "check"
  match mode with
  | "synthesize" =>
    let elemBytes ← natD j "elem_bytes" 2
    match AIRLean.Overflow.WidthGuard.synthesizeWidthGuardWitness numelLimit elemBytes offsetLimit with
    | some wit => pure <| Json.mkObj [("bypass", .bool true), ("witness", AIRLean.Overflow.WidthGuard.witnessJson wit)]
    | none => pure <| Json.mkObj [("bypass", .bool false), ("witness", .null)]
  | _ =>
    let dims ← natListField j "dims"
    let strides ← intListField j "strides"
    let elemBytes ← natD j "elem_bytes" 4
    let sh : AIRLean.Overflow.WidthGuard.StridedShape := { dims, strides, elemBytes }
    match AIRLean.Overflow.WidthGuard.checkWidthGuard sh numelLimit offsetLimit with
    | some wit => pure <| Json.mkObj [("bypass", .bool true), ("witness", AIRLean.Overflow.WidthGuard.witnessJson wit)]
    | none => pure <| Json.mkObj [
        ("bypass", .bool false),
        ("numel", .num (AIRLean.Overflow.WidthGuard.prodDims dims)),
        ("max_offset_bytes", .num (sh.maxReachableElemOffset * elemBytes)),
        ("witness", .null)
      ]

private def handleQuantFormat (j : Json) : Except String Json := do
  let action ← strD j "action" "ue4m3_to_f32"
  match action with
  | "ue4m3_to_f32" =>
    let b ← reqNat j "bits"
    let f32 := AIRLean.Sem.QuantFormat.fp8UE4M3ToF32 (UInt8.ofNat b)
    pure <| Json.mkObj [("f32_bits", .num f32.toNat)]
  | "f32_to_ue4m3" =>
    let bits ← reqNat j "f32_bits"
    let rm ← natD j "rm" 0
    let b := AIRLean.Sem.QuantFormat.f32ToFp8UE4M3 (UInt64.ofNat bits) rm
    pure <| Json.mkObj [("bits", .num b.toNat)]
  | "fp6_e2m3_to_f32" =>
    let b ← reqNat j "bits"
    let f32 := AIRLean.Sem.QuantFormat.fp6E2M3ToF32 (UInt8.ofNat b)
    pure <| Json.mkObj [("f32_bits", .num f32.toNat)]
  | "fp6_e3m2_to_f32" =>
    let b ← reqNat j "bits"
    let f32 := AIRLean.Sem.QuantFormat.fp6E3M2ToF32 (UInt8.ofNat b)
    pure <| Json.mkObj [("f32_bits", .num f32.toNat)]
  | "dequant" =>
    let spec ← match ← reqStr j "spec" with
      | "nvfp4" => pure AIRLean.Sem.QuantFormat.nvfp4Spec
      | "mxfp6_e2m3" => pure AIRLean.Sem.QuantFormat.mxfp6E2M3Spec
      | "mxfp6_e3m2" => pure AIRLean.Sem.QuantFormat.mxfp6E3M2Spec
      | "affine_sub_zp_q4" => pure AIRLean.Sem.QuantFormat.affineSubZpQ4Spec
      | "iq4xs" => pure AIRLean.Sem.QuantFormat.iq4xsSpec
      | "iq2xxs" => pure AIRLean.Sem.QuantFormat.iq2xxsSpec
      | other => throw s!"quant_format: unknown spec '{other}'"
    let qBits := UInt64.ofNat (← reqNat j "q_bits")
    let blockScaleBits := UInt64.ofNat (← natD j "block_scale_bits" 0)
    let superScaleBits := UInt64.ofNat (← natD j "super_scale_bits" 0)
    let globalScaleBits := UInt64.ofNat (← natD j "global_scale_bits" 0)
    let zpOrMinBits := UInt64.ofNat (← natD j "zp_or_min_bits" 0)
    let out := AIRLean.Sem.QuantFormat.dequantF32 spec qBits blockScaleBits superScaleBits globalScaleBits zpOrMinBits
    pure <| Json.mkObj [("spec", .str spec.name), ("f32_bits", .num out.toNat)]
  | other => throw s!"quant_format: unknown action '{other}'"

/-! ## Wave 5 Handlers -/

private def parseRemMap (j : Json) : Except String AIRLean.Hazard.Remanence.RemMap := do
  (← arrField j "init").mapM fun item => do
    pure (← reqNat item "uid", ← parseIvs (jGet item "ivs"))

private def parseHopStep (j : Json) : Except String AIRLean.Hazard.Remanence.HopStep := do
  let opN ← natD j "op_n" 0
  match ← reqStr j "kind" with
  | "alloc_uninit" => pure (.allocUninit opN (← reqNat j "uid") (← reqNat j "len"))
  | "dispatch_write" => pure (.dispatchWrite opN (← reqNat j "uid") (← parseIvs (jGet j "written")))
  | "blit_fill" => pure (.blitFill opN (← reqNat j "uid") (← reqNat j "lo") (← reqNat j "hi"))
  | "blit_copy" => pure (.blitCopy opN (← reqNat j "src_uid") (← reqNat j "dst_uid")
      (← natD j "src_off" 0) (← natD j "dst_off" 0) (← reqNat j "size"))
  | "heap_alias" => pure (.heapAlias opN (← parseBufRange (jGet j "prior")) (← parseBufRange (jGet j "new")))
  | other => throw s!"remanence: unknown hop step kind '{other}'"

private def handleRemanence (j : Json) : Except String Json := do
  let t := AIRLean.Hazard.Remanence.remanenceTier (← parseRemMap j)
    (← (← arrField j "chain").mapM parseHopStep) (← reqNat j "consumer_uid")
    (← parseIvs (jGet j "consumed")) (← boolD j "exact_chain" true) (← boolD j "proven_origin" true)
  pure <| Json.mkObj [("tier", .str (hazardTierStr t))]

private def handleIndirectUnwritten (j : Json) : Except String Json := do
  let t := AIRLean.Hazard.Remanence.indirectUnwrittenTier (← parseRemMap j)
    (← (← arrField j "chain").mapM parseHopStep) (← reqNat j "args_uid")
    (← natD j "args_off" 0) (← reqNat j "args_size") (← boolD j "exact_chain" true)
  pure <| Json.mkObj [("tier", .str (hazardTierStr t))]

private def parseSyncEdge (j : Json) : Except String AIRLean.Hazard.FrameRing.SyncEdge := do
  let kind : AIRLean.Hazard.FrameRing.SyncEdgeKind ← match ← strD j "kind" "wait_until_completed" with
    | "completion_handler" | "completionHandler" => pure .completionHandler
    | "wait_until_completed" | "waitUntilCompleted" => pure .waitUntilCompleted
    | "semaphore_signal_wait" | "semaphoreSignalWait" => pure .semaphoreSignalWait
    | "shared_event" | "sharedEvent" => pure .sharedEvent
    | other => throw s!"frame_ring: unknown sync edge kind '{other}'"
  pure { srcCb := ← reqNat j "src_cb", dstCb := ← reqNat j "dst_cb", kind, verified := ← boolD j "verified" true }

private def parseFrameSlotUse (j : Json) : Except String AIRLean.Hazard.FrameRing.FrameSlotUse := do
  pure {
    frameIdx := ← reqNat j "frame_idx", ringSize := ← reqNat j "ring_size"
    cbId := ← reqNat j "cb_id", bufUid := ← reqNat j "buf_uid"
    presentEpoch := ← natD j "present_epoch" 0
    gpuReadIvs := ← parseIvs (jGet j "gpu_read_ivs")
    cpuWriteIvs := ← parseIvs (jGet j "cpu_write_ivs")
    isCpuWrite := ← boolD j "is_cpu_write" false
  }

private def handleFrameRing (j : Json) : Except String Json := do
  let edges ← (← arrField j "edges").mapM parseSyncEdge
  let oldUse ← parseFrameSlotUse (jGet j "old_use")
  let newUse ← parseFrameSlotUse (jGet j "new_use")
  let parseDiff (d : Json) : Except String AIRLean.Hazard.FrameRing.CpuByteDiff := do
    pure {
      byteOff := ← reqNat d "byte_off"
      cpuPreVal := UInt8.ofNat (← reqNat d "cpu_pre_val")
      cpuPostVal := UInt8.ofNat (← reqNat d "cpu_post_val")
      exactGpuRead := ← boolD d "exact_gpu_read" true
    }
  let diffs : List AIRLean.Hazard.FrameRing.CpuByteDiff ← match jGet j "diffs" with
    | .arr a => a.toList.mapM parseDiff
    | _ => match jGet j "diff" with | .null => pure [] | d => do pure [← parseDiff d]
  let t := AIRLean.Hazard.FrameRing.frameRingTier edges oldUse newUse diffs
  pure <| Json.mkObj [
    ("tier", .str (hazardTierStr t)),
    ("ordered", .bool (AIRLean.Hazard.FrameRing.orderedBeforeB edges oldUse.cbId newUse.cbId)),
    ("same_slot", .bool (AIRLean.Hazard.FrameRing.sameRingSlot oldUse newUse))
  ]

private def parseMtl4Op (j : Json) : Except String AIRLean.Hazard.Mtl4Order.Mtl4Op := do
  let intermediatesRange ← match jGet j "intermediates_range" with
    | .null => pure none
    | r => some <$> parseBufRange r
  pure {
    n := ← reqNat j "n", enc := ← natD j "enc" 0, cb := ← natD j "cb" 0
    stage := ← natD j "stage" 1, bufUid := ← reqNat j "buf_uid", intermediatesRange
  }

private def parseMtl4Barrier (j : Json) : Except String AIRLean.Hazard.Mtl4Order.Mtl4Barrier := do
  pure {
    n := ← reqNat j "n", enc := ← natD j "enc" 0, cb := ← natD j "cb" 0
    afterStages := ← natD j "after_stages" 1, beforeStages := ← natD j "before_stages" 1
    vis := ← natD j "vis" 1, isQueueBarrier := ← boolD j "is_queue_barrier" false
    isProducer := ← boolD j "is_producer" false
  }

private def parseAllocEvent (j : Json) : Except String AIRLean.Hazard.Mtl4Order.AllocEvent := do
  match ← reqStr j "kind" with
  | "begin_cb" | "beginCB" => .beginCB <$> reqNat j "cb_id"
  | "end_cb" | "endCB" => .endCB <$> reqNat j "cb_id"
  | "commit_cb" | "commitCB" => .commitCB <$> reqNat j "cb_id"
  | "complete_cb" | "completeCB" => .completeCB <$> reqNat j "cb_id"
  | "reset" => pure .reset
  | other => throw s!"mtl4_order: unknown alloc event '{other}'"

private def handleMtl4Order (j : Json) : Except String Json := do
  match ← strD j "mode" "order" with
  | "alloc" =>
    let st := AIRLean.Hazard.Mtl4Order.allocRun .idle (← (← arrField j "events").mapM parseAllocEvent)
    pure <| Json.mkObj [("tier", .str (hazardTierStr (AIRLean.Hazard.Mtl4Order.allocFaultTier st))), ("is_fault", .bool st.isFault)]
  | _ =>
    let bars ← (← arrField j "barriers").mapM parseMtl4Barrier
    let a ← parseMtl4Op (jGet j "op_a")
    let b ← parseMtl4Op (jGet j "op_b")
    let t := AIRLean.Hazard.Mtl4Order.mtl4OrderTier bars a b (← boolD j "has_write" true)
    pure <| Json.mkObj [("tier", .str (hazardTierStr t)), ("ordered", .bool (AIRLean.Hazard.Mtl4Order.anyBarrierOrders bars a b))]

private def parseArgKind (s : String) : Except String AIRLean.Api.ArgBufCheck.ArgKind :=
  match s with
  | "buffer" => pure .buffer | "texture" => pure .texture | "sampler" => pure .sampler
  | "accel" => pure .accel | "vft" => pure .vft | "ift" => pure .ift | "constant" => pure .constant
  | other => throw s!"arg_buf: unknown arg kind '{other}'"

private def parseTexType (s : String) : Except String AIRLean.Api.ArgBufCheck.TexType :=
  match s with
  | "tex1D" | "1d" => pure .tex1D | "tex1DArray" | "1d_array" => pure .tex1DArray
  | "tex2D" | "2d" => pure .tex2D | "tex2DArray" | "2d_array" => pure .tex2DArray
  | "tex2DMultisample" | "2d_ms" => pure .tex2DMultisample
  | "texCube" | "cube" => pure .texCube | "texCubeArray" | "cube_array" => pure .texCubeArray
  | "tex3D" | "3d" => pure .tex3D | "texBuffer" | "buffer" => pure .texBuffer
  | "any" | "" => pure .any
  | other => throw s!"arg_buf: unknown tex_type '{other}'"

private def handleArgBuf (j : Json) : Except String Json := do
  let sj := jGet j "slot"
  let rj := jGet j "reflected"
  let slot : AIRLean.Api.ArgBufCheck.ArgBufSlot := {
    argbufUid := ← natD sj "argbuf_uid" 0, slotIdx := ← natD sj "slot_idx" 0, byteOff := ← natD sj "byte_off" 0
    kind := ← parseArgKind (← strD sj "kind" "buffer"), targetUid := ← natD sj "target_uid" 0
    align := ← natD sj "align" 4, texType := ← parseTexType (← strD sj "tex_type" "any")
    resident := ← boolD sj "resident" true, usageMask := ← natD sj "usage_mask" 1
    freedOrEvicted := ← boolD sj "freed_or_evicted" false
  }
  let refl : AIRLean.Api.ArgBufCheck.ReflectedSlot := {
    slotIdx := ← natD rj "slot_idx" slot.slotIdx
    expectedKind := ← parseArgKind (← strD rj "expected_kind" "buffer")
    requiredAlign := ← natD rj "required_align" 4
    expectedTexType := ← parseTexType (← strD rj "expected_tex_type" "any")
    requiredUsage := ← natD rj "required_usage" 1
    argAccessProven := ← boolD rj "arg_access_proven" true
    censusComplete := ← boolD rj "census_complete" true
  }
  pure <| Json.mkObj [
    ("tier", .str (apiTierStr (AIRLean.Api.ArgBufCheck.checkSlotTier slot refl))),
    ("type_mismatch_tier", .str (apiTierStr (AIRLean.Api.ArgBufCheck.slotTypeMismatchTier slot refl))),
    ("residency_tier", .str (apiTierStr (AIRLean.Api.ArgBufCheck.residencyTier slot refl))),
    ("usage_tier", .str (apiTierStr (AIRLean.Api.ArgBufCheck.usageTier slot refl))),
    ("uaf_tier", .str (apiTierStr (AIRLean.Api.ArgBufCheck.bindlessUafTier slot refl)))
  ]

private def parseWaitNode (j : Json) : Except String AIRLean.Api.HostLifecycle.WaitNode := do
  match ← reqStr j "kind" with
  | "thread" => .thread <$> reqNat j "id"
  | "cb" => .cb <$> reqNat j "id"
  | "event" => .event <$> reqNat j "id" <*> natD j "val" 0
  | "queue" => .queue <$> reqNat j "id"
  | other => throw s!"host_lifecycle: unknown wait node '{other}'"

private def parseWaitReason (s : String) : Except String AIRLean.Api.HostLifecycle.WaitReason :=
  match s with
  | "wait_until_completed" | "waitUntilCompleted" => pure .waitUntilCompleted
  | "wait_event" | "waitEvent" => pure .waitEvent
  | "signals_event" | "signalsEvent" => pure .signalsEvent
  | "queue_order" | "queueOrder" => pure .queueOrder
  | "uncommitted_enqueue" | "uncommittedEnqueue" => pure .uncommittedEnqueue
  | other => throw s!"host_lifecycle: unknown wait reason '{other}'"

private def handleHostLifecycle (j : Json) : Except String Json := do
  match ← strD j "check" "wait_cycle" with
  | "wait_cycle" =>
    let edges ← (← arrField j "edges").mapM fun e => do
      pure ({ src := ← parseWaitNode (jGet e "src"), dst := ← parseWaitNode (jGet e "dst"),
              reason := ← parseWaitReason (← strD e "reason" "wait_until_completed") } : AIRLean.Api.HostLifecycle.WaitEdge)
    let t := AIRLean.Api.HostLifecycle.waitForCycleTier edges (← (← arrField j "witness").mapM parseWaitNode)
    pure <| Json.mkObj [("tier", .str (apiTierStr t)), ("is_cycle", .bool (t == .definite))]
  | "uncommitted_wait" =>
    let t := AIRLean.Api.HostLifecycle.uncommittedWaitTier {
      cbId := ← natD j "cb_id" 0, waitEnterN := ← natD j "wait_enter_n" 0
      enqueued := ← boolD j "enqueued" false, committed := ← boolD j "committed" false
      completed := ← boolD j "completed" false
      sameQueueAheadUncommitted := ← boolD j "same_queue_ahead_uncommitted" false
    }
    pure <| Json.mkObj [("tier", .str (apiTierStr t))]
  | "missing_end_encoding" =>
    let evs ← (← arrField j "events").mapM fun e => do
      match ← reqStr e "kind" with
      | "end_encoding" | "endEncoding" => .endEncoding <$> reqNat e "enc_id"
      | "commit_cb" | "commitCB" => .commitCB <$> reqNat e "cb_id"
      | other => throw s!"host_lifecycle: unknown enc event '{other}'"
    let st := evs.foldl AIRLean.Api.HostLifecycle.encLifecycleStep (.openEnc (← natD j "enc_id" 0) (← natD j "cb_id" 0))
    pure <| Json.mkObj [("tier", .str (apiTierStr (AIRLean.Api.HostLifecycle.missingEndEncodingTier st)))]
  | "silent_error" =>
    let t := AIRLean.Api.HostLifecycle.silentErrorTier {
      cbId := ← natD j "cb_id" 0, status := ← reqNat j "status"
      programCausedCode := ← boolD j "program_caused_code" true
      errorInspected := ← boolD j "error_inspected" false
      downstreamConsumerCb := ← optNatField j "downstream_consumer_cb"
    }
    pure <| Json.mkObj [("tier", .str (apiTierStr t))]
  | "purge" =>
    let evs ← (← arrField j "events").mapM fun e => do
      match ← parseStr e with
      | "set_non_volatile" | "setNonVolatile" => pure AIRLean.Api.HostLifecycle.PurgeEvent.setNonVolatile
      | "set_volatile" | "setVolatile" => pure .setVolatile
      | "set_empty" | "setEmpty" => pure .setEmpty
      | "os_evict" | "osEvict" => pure .osEvict
      | "gpu_write_full" | "gpuWriteFull" => pure .gpuWriteFull
      | other => throw s!"host_lifecycle: unknown purge event '{other}'"
    let st := AIRLean.Api.HostLifecycle.purgeRun .nonVolatile evs
    let t := AIRLean.Api.HostLifecycle.purgeReadTier st (← boolD j "access_proven" true)
    let stStr := match st with
      | .nonVolatile => "non_volatile" | .volatile => "volatile" | .empty => "empty" | .evicted => "evicted"
    pure <| Json.mkObj [("tier", .str (apiTierStr t)), ("state", .str stStr)]
  | other => throw s!"host_lifecycle: unknown check '{other}'"

private def handleFenceRules (j : Json) : Except String Json := do
  match ← strD j "check" "self_wait" with
  | "self_wait" =>
    let ops ← (← arrField j "ops").mapM fun o => do
      pure ({ n := ← reqNat o "n", enc := ← reqNat o "enc", cb := ← natD o "cb" 0, q := ← natD o "q" 0,
              fence := ← reqNat o "fence", isUpdate := ← reqBool o "is_update",
              mtl4Stages := ← optNatField o "mtl4_stages" } : AIRLean.Api.FenceRules.FenceOp)
    pure <| Json.mkObj [("tier", .str (apiTierStr (AIRLean.Api.FenceRules.selfWaitTier ops)))]
  | "cycle" =>
    let edges ← (← arrField j "edges").mapM fun e => do
      let kind : AIRLean.Api.FenceRules.FenceDepKind ← match ← strD e "kind" "fence_wait" with
        | "queue_order" => .queueOrder <$> natD e "q" 0
        | _ => .fenceWait <$> natD e "fence" 0
      pure ({ waiterCb := ← reqNat e "waiter_cb", providerCb := ← reqNat e "provider_cb", kind } : AIRLean.Api.FenceRules.FenceDep)
    let t := AIRLean.Api.FenceRules.fenceCycleTier edges (← natListField j "witness")
    pure <| Json.mkObj [("tier", .str (apiTierStr t)), ("is_cycle", .bool (t == .definite))]
  | other => throw s!"fence_rules: unknown check '{other}'"

/-! ## Wave 6 Handlers -/

private def meshFindingToJson : AIRLean.Sem.MeshState.MeshFinding → Json
  | .primCountOverflow tid cnt maxP => Json.mkObj [
      ("kind", .str "prim_count_overflow"), ("tid", .num tid), ("count", .num cnt), ("max_primitives", .num maxP)]
  | .primCountRace t1 t2 c1 c2 => Json.mkObj [
      ("kind", .str "prim_count_race"), ("tid1", .num t1), ("tid2", .num t2), ("count1", .num c1), ("count2", .num c2)]
  | .oobVertex tid v maxV => Json.mkObj [
      ("kind", .str "oob_vertex"), ("tid", .num tid), ("vertex", .num v), ("max_vertices", .num maxV)]
  | .oobPosition tid v maxV => Json.mkObj [
      ("kind", .str "oob_position"), ("tid", .num tid), ("vertex", .num v), ("max_vertices", .num maxV)]
  | .oobIndex tid slot maxI => Json.mkObj [
      ("kind", .str "oob_index"), ("tid", .num tid), ("slot", .num slot), ("max_indices", .num maxI)]
  | .oobIndexTarget tid slot tv maxV => Json.mkObj [
      ("kind", .str "oob_index_target"), ("tid", .num tid), ("slot", .num slot),
      ("target_vertex", .num tv), ("max_vertices", .num maxV)]
  | .objectGridUnset => Json.mkObj [("kind", .str "object_grid_unset")]
  | .objectGridLimitExceeded gx gy gz tot maxT => Json.mkObj [
      ("kind", .str "object_grid_limit_exceeded"), ("gx", .num gx), ("gy", .num gy), ("gz", .num gz),
      ("total", .num tot), ("max_total", .num maxT)]

private def handleMeshState (j : Json) : Except String Json := do
  match ← strD j "mode" "mesh" with
  | "object_grid" =>
    let st0 : AIRLean.Sem.MeshState.ObjectGridState := {}
    let st1 ← match jGet j "grid" with
      | .null => pure st0
      | g => pure (st0.setThreadgroupsPerGrid (← reqNat g "x") (← natD g "y" 1) (← natD g "z" 1))
    pure <| findingsObj meshFindingToJson st1.finalize.findings.reverse
  | _ =>
    let top : AIRLean.Sem.MeshState.Topology ← match ← strD j "topology" "triangle" with
      | "point" => pure .point | "line" => pure .line | "triangle" => pure .triangle
      | other => throw s!"mesh_state: unknown topology '{other}'"
    let cfg : AIRLean.Sem.MeshState.MeshConfig := {
      maxVertices := ← reqNat j "max_vertices", maxPrimitives := ← reqNat j "max_primitives", topology := top
    }
    let ops ← (← arrField j "ops").mapM fun o => do
      let tid ← natD o "tid" 0
      match ← reqStr o "kind" with
      | "set_primitive_count" => pure (.setPrimitiveCount tid (← reqNat o "count"))
      | "set_vertex" => pure (.setVertex tid (← reqNat o "vertex"))
      | "set_position" => pure (.setPosition tid (← reqNat o "vertex"))
      | "set_index" => pure (.setIndex tid (← reqNat o "slot") (← reqNat o "target_vertex"))
      | other => throw s!"mesh_state: unknown op '{other}'"
    pure <| findingsObj meshFindingToJson (AIRLean.Sem.MeshState.runMeshOps cfg ops).findings.reverse

private def parseDerivOp (s : String) : Except String AIRLean.Sem.QuadUniform.DerivOp :=
  match s with
  | "dfdx" => pure .dfdx | "dfdy" => pure .dfdy | "fwidth" => pure .fwidth
  | "sample_implicit_lod" | "sampleImplicitLod" => pure .sampleImplicitLod
  | other => throw s!"quad_uniform: unknown deriv op '{other}'"

private def handleQuadUniform (j : Json) : Except String Json := do
  let entry ← natD j "entry" 0
  let blocks ← (← arrField j "blocks").mapM fun b => do
    let instrs ← (← arrField b "instrs").mapM fun ins => do
      match ← reqStr ins "kind" with
      | "other" => pure AIRLean.Sem.QuadUniform.QuadInstr.other
      | "discard" | "discard_fragment" => pure .discardFragment
      | "deriv" => pure (.deriv (← parseDerivOp (← reqStr ins "op")) (← natD ins "line" 0))
      | "sample_explicit_lod" => pure (.sampleExplicitLod (← natD ins "line" 0))
      | other => throw s!"quad_uniform: unknown instr '{other}'"
    let tj := jGet b "term"
    let term : AIRLean.Sem.QuadUniform.QuadTerm ← match ← strD tj "kind" "ret" with
      | "ret" => pure .ret
      | "br" => pure (.br (← reqNat tj "target"))
      | "cond_br" | "condBr" => pure (.condBr
          (← boolD tj "cond_uniform" true) (← boolD tj "provably_non_uniform" false)
          (← reqNat tj "t_blk") (← reqNat tj "f_blk") (← optNatField tj "ipdom"))
      | other => throw s!"quad_uniform: unknown term '{other}'"
    pure ({ id := ← reqNat b "id", instrs, term } : AIRLean.Sem.QuadUniform.QuadBlock)
  pure <| findingsObj (fun f => Json.mkObj [
    ("block_id", .num f.blockId), ("line", .num f.line),
    ("op", .str (match f.op with | .dfdx => "dfdx" | .dfdy => "dfdy" | .fwidth => "fwidth" | .sampleImplicitLod => "sample_implicit_lod")),
    ("flow", .str (match f.flow with | .uniform => "uniform" | .nonUniform => "non_uniform" | .afterDiscard => "after_discard")),
    ("tier", .str (match f.tier with | .safe => "safe" | .suspect => "suspect" | .definite => "definite"))
  ]) (AIRLean.Sem.QuadUniform.analyzeCFG { entry, blocks })

private def handleTexelRace (j : Json) : Except String Json := do
  let events ← (← arrField j "events").mapM fun e => do
    let lj := jGet e "loc"
    let loc : AIRLean.Sem.TexelRace.TexelLoc := {
      texId := ← reqNat lj "tex_id", mip := ← natD lj "mip" 0, slice := ← natD lj "slice" 0,
      x := ← natD lj "x" 0, y := ← natD lj "y" 0, z := ← natD lj "z" 0
    }
    let kind : AIRLean.Sem.TexelRace.TexAccessKind ← match ← reqStr e "kind" with
      | "read" => pure .read | "write" => pure .write | "read_write" => pure .readWrite
      | other => throw s!"texel_race: unknown access kind '{other}'"
    pure ({ pos := ← reqNat e "pos", passId := ← natD e "pass_id" 0, threadId := ← natD e "thread_id" 0,
            loc, kind, exact := ← boolD e "exact" true } : AIRLean.Sem.TexelRace.TexelEvent)
  let barriers ← (← arrField j "barriers").mapM fun b => do
    let scope : AIRLean.Sem.TexelRace.TexBarrierScope ← match ← strD b "scope" "textures" with
      | "none" => pure .none | "buffers_only" => pure .buffersOnly
      | "textures" => pure .textures | "all" => pure .all
      | other => throw s!"texel_race: unknown barrier scope '{other}'"
    pure ({ pos := ← reqNat b "pos", passId := ← natD b "pass_id" 0, scope,
            texIds := ← natListField b "tex_ids" } : AIRLean.Sem.TexelRace.TexBarrierEv)
  let passEdges ← (← arrField j "pass_edges").mapM fun pe => do
    pure ({ srcPass := ← reqNat pe "src_pass", dstPass := ← reqNat pe "dst_pass" } : AIRLean.Sem.TexelRace.PassEdge)
  pure <| findingsObj (fun f => Json.mkObj [
    ("pos1", .num f.pos1), ("pos2", .num f.pos2), ("pass1", .num f.pass1), ("pass2", .num f.pass2),
    ("tex_id", .num f.loc.texId),
    ("hazard", .str (match f.hazard with | .raw => "raw" | .war => "war" | .waw => "waw"))
  ]) (AIRLean.Sem.TexelRace.checkTexelRaces { events, barriers, passEdges })

private def handleAccelOrder (j : Json) : Except String Json := do
  let events ← (← arrField j "events").mapM fun e => do
    let kind : AIRLean.Hazard.AccelOrder.AccelOpKind ← match ← reqStr e "kind" with
      | "build" => pure .build | "refit" => pure .refit | "copy" => pure .copy
      | "compact" => pure .compact | "write_size" => pure .writeSize | "trace_ray" => pure .traceRay
      | other => throw s!"accel_order: unknown op kind '{other}'"
    let scratch? ← match jGet e "scratch" with
      | .null => pure none
      | s => pure <| some ({ bufId := ← reqNat s "buf_id", offset := ← natD s "offset" 0, size := ← reqNat s "size" } : AIRLean.Hazard.AccelOrder.BufRange)
    let ift? ← match jGet e "ift" with
      | .null => pure none
      | i => pure <| some ({
          iftId := ← reqNat i "ift_id", tableSize := ← reqNat i "table_size",
          boundSlots := ← natListField i "bound_slots", usedSlots := ← natListField i "used_slots"
        } : AIRLean.Hazard.AccelOrder.IftBinding)
    pure ({
      id := ← reqNat e "id", pos := ← natD e "pos" 0, encId := ← natD e "enc_id" 0,
      kind, accelId := ← natD e "accel_id" 0, childBlas := ← natListField e "child_blas",
      scratch?, sizeBuf? := ← optNatField e "size_buf", ift?
    } : AIRLean.Hazard.AccelOrder.AccelEvent)
  let orderedEncs ← (← arrField j "ordered_encs").mapM fun
    | .arr #[a, b] => do pure (← parseNat a, ← parseNat b)
    | _ => throw "accel_order: ordered_encs entry must be [a, b]"
  let serialEncs ← natListField j "serial_encs"
  pure <| findingsObj (fun
    | .missingFence p c r => Json.mkObj [("kind", .str "missing_fence"), ("prod_id", .num p), ("cons_id", .num c), ("reason", .str r)]
    | .scratchOverlap o1 o2 b => Json.mkObj [("kind", .str "scratch_overlap"), ("op1_id", .num o1), ("op2_id", .num o2), ("buf_id", .num b)]
    | .iftUnsetSlot op ift sl => Json.mkObj [("kind", .str "ift_unset_slot"), ("op_id", .num op), ("ift_id", .num ift), ("slot", .num sl)]
    | .iftOobSlot op ift sl sz => Json.mkObj [("kind", .str "ift_oob_slot"), ("op_id", .num op), ("ift_id", .num ift), ("slot", .num sl), ("table_size", .num sz)]
  ) (AIRLean.Hazard.AccelOrder.checkAccelTrace { events, orderedEncs, serialEncs })

private def renderFindingToJson : AIRLean.Hazard.RenderFeedback.RenderFeedbackFinding → Json
  | .feedbackLoop pid tid k => Json.mkObj [
      ("kind", .str "feedback_loop"), ("pass_id", .num pid), ("tex_id", .num tid),
      ("attachment", .str (match k with | .color => "color" | .depth => "depth" | .stencil => "stencil"))]
  | .memorylessStoreInvalid pid tid => Json.mkObj [("kind", .str "memoryless_store_invalid"), ("pass_id", .num pid), ("tex_id", .num tid)]
  | .memorylessLoadInvalid pid tid => Json.mkObj [("kind", .str "memoryless_load_invalid"), ("pass_id", .num pid), ("tex_id", .num tid)]
  | .msaaResolveInvalid pid tid r => Json.mkObj [("kind", .str "msaa_resolve_invalid"), ("pass_id", .num pid), ("tex_id", .num tid), ("reason", .str r)]
  | .stageHazard p c tid => Json.mkObj [("kind", .str "stage_hazard"), ("prod_id", .num p), ("cons_id", .num c), ("tex_id", .num tid)]

private def handleRenderFeedback (j : Json) : Except String Json := do
  let mut fs : List AIRLean.Hazard.RenderFeedback.RenderFeedbackFinding := []
  if jGet j "pass" != .null then
    let pj := jGet j "pass"
    let attachments ← (← arrField pj "attachments").mapM fun a => do
      let kind : AIRLean.Hazard.RenderFeedback.AttachmentKind ← match ← strD a "kind" "color" with
        | "color" => pure .color | "depth" => pure .depth | "stencil" => pure .stencil
        | other => throw s!"render_feedback: unknown attachment kind '{other}'"
      let loadAction : AIRLean.Hazard.RenderFeedback.LoadAction ← match ← strD a "load_action" "clear" with
        | "dont_care" => pure .dontCare | "load" => pure .load | "clear" => pure .clear
        | other => throw s!"render_feedback: unknown load_action '{other}'"
      let storeAction : AIRLean.Hazard.RenderFeedback.StoreAction ← match ← strD a "store_action" "store" with
        | "dont_care" => pure .dontCare | "store" => pure .store
        | "multisample_resolve" => pure .multisampleResolve
        | "store_and_multisample_resolve" => pure .storeAndMultisampleResolve
        | "unknown" => pure .unknown
        | other => throw s!"render_feedback: unknown store_action '{other}'"
      let storageMode : AIRLean.Hazard.RenderFeedback.StorageMode ← match ← strD a "storage_mode" "private" with
        | "private" => pure .privateMode | "shared" => pure .sharedMode | "memoryless" => pure .memoryless
        | other => throw s!"render_feedback: unknown storage_mode '{other}'"
      pure ({ texId := ← reqNat a "tex_id", kind, loadAction, storeAction, storageMode,
              sampleCount := ← natD a "sample_count" 1, resolveTexId? := ← optNatField a "resolve_tex_id",
              writable := ← boolD a "writable" true } : AIRLean.Hazard.RenderFeedback.Attachment)
    fs := fs ++ AIRLean.Hazard.RenderFeedback.checkRenderPass {
      passId := ← natD pj "pass_id" 0, attachments, sampledTexIds := ← natListField pj "sampled_tex_ids"
    }
  if jGet j "stage_ops" != .null then
    let ops ← (← arrField j "stage_ops").mapM fun o => do
      pure ({ opId := ← reqNat o "op_id", passId := ← natD o "pass_id" 0, pos := ← natD o "pos" 0,
              stageMask := ← natD o "stage_mask" 1, texId := ← reqNat o "tex_id",
              isWrite := ← reqBool o "is_write" } : AIRLean.Hazard.RenderFeedback.StageOp)
    let bars ← (← arrField j "barriers").mapM fun b => do
      pure ({ srcPassId := ← natD b "src_pass_id" 0, dstPassId := ← natD b "dst_pass_id" 0,
              afterStages := ← natD b "after_stages" 1, beforeStages := ← natD b "before_stages" 1 } : AIRLean.Hazard.RenderFeedback.StageBarrier)
    fs := fs ++ AIRLean.Hazard.RenderFeedback.checkStageHazards ops bars
  pure <| findingsObj renderFindingToJson fs

private def handleIosurfaceCheck (j : Json) : Except String Json := do
  let fmt : AIRLean.Api.IosurfaceCheck.PixelFormat ← match ← reqStr j "format" with
    | "nv12" => pure .nv12 | "p010" => pure .p010 | "i420" => pure .i420 | "bgra8" => pure .bgra8
    | other => throw s!"iosurface_check: unknown format '{other}'"
  let planes ← (← arrField j "planes").mapM fun p => do
    pure ({ planeIdx := ← reqNat p "plane_idx", width := ← reqNat p "width", height := ← reqNat p "height",
            bytesPerRow := ← reqNat p "bytes_per_row", bytesPerElement := ← reqNat p "bytes_per_element",
            offset := ← natD p "offset" 0, allocBytes := ← reqNat p "alloc_bytes",
            minRowAlign := ← natD p "min_row_align" 16 } : AIRLean.Api.IosurfaceCheck.PlaneSpec)
  pure <| findingsObj (fun
    | .missingPlane exp act => Json.mkObj [("kind", .str "missing_plane"), ("expected", .num exp), ("actual", .num act)]
    | .chromaUnderalloc pi act req ax => Json.mkObj [("kind", .str "chroma_underalloc"), ("plane_idx", .num pi), ("actual", .num act), ("required", .num req), ("axis", .str ax)]
    | .elemSizeMismatch pi act req => Json.mkObj [("kind", .str "elem_size_mismatch"), ("plane_idx", .num pi), ("actual", .num act), ("required", .num req)]
    | .invalidAlign pi a => Json.mkObj [("kind", .str "invalid_align"), ("plane_idx", .num pi), ("min_row_align", .num a)]
    | .strideUnaligned pi bpr a => Json.mkObj [("kind", .str "stride_unaligned"), ("plane_idx", .num pi), ("bytes_per_row", .num bpr), ("min_row_align", .num a)]
    | .strideTooSmall pi bpr req => Json.mkObj [("kind", .str "stride_too_small"), ("plane_idx", .num pi), ("bytes_per_row", .num bpr), ("min_required", .num req)]
    | .planeOutOfBounds pi req alloc => Json.mkObj [("kind", .str "plane_out_of_bounds"), ("plane_idx", .num pi), ("required_bytes", .num req), ("alloc_bytes", .num alloc)]
  ) (AIRLean.Api.IosurfaceCheck.checkIosurface {
    format := fmt, lumaWidth := ← reqNat j "luma_width", lumaHeight := ← reqNat j "luma_height", planes
  })

private def parseKVEntry (j : Json) : Except String AIRLean.Verdict.SortCheck.KVEntry := do
  pure { keyBits := UInt64.ofNat (← reqNat j "key_bits"), origIdx := ← natD j "orig_idx" 0, payload := UInt64.ofNat (← natD j "payload" 0) }

private def sortWitnessToJson : AIRLean.Verdict.SortCheck.SortWitness → Json
  | .lengthMismatch exp act => Json.mkObj [("kind", .str "length_mismatch"), ("expected", .num exp), ("actual", .num act)]
  | .multisetMismatch e ec ac => Json.mkObj [("kind", .str "multiset_mismatch"), ("key_bits", .num e.keyBits.toNat), ("expected_count", .num ec), ("actual_count", .num ac)]
  | .inversion idx a b => Json.mkObj [("kind", .str "inversion"), ("idx", .num idx), ("a_key", .num a.keyBits.toNat), ("b_key", .num b.keyBits.toNat)]
  | .stabilityViolation idx a b => Json.mkObj [("kind", .str "stability_violation"), ("idx", .num idx), ("a_orig", .num a.origIdx), ("b_orig", .num b.origIdx)]
  | .topKPartitionViolation ki ti te le => Json.mkObj [("kind", .str "topk_partition_violation"), ("k_idx", .num ki), ("tail_idx", .num ti), ("top_key", .num te.keyBits.toNat), ("tail_key", .num le.keyBits.toNat)]

private def handleSortCheck (j : Json) : Except String Json := do
  let ord : AIRLean.Verdict.SortCheck.KeyOrder ← match ← strD j "order" "u32" with
    | "u32" => pure .u32 | "s32" => pure .s32 | "u64" => pure .u64
    | "s64" => pure .s64 | "f32" | "f32_total" => pure .f32Total | "f64" | "f64_total" => pure .f64Total
    | other => throw s!"sort_check: unknown order '{other}'"
  let inp ← (← arrField j "input").mapM parseKVEntry
  let verdict ← match ← strD j "mode" "sort" with
    | "topk" => pure (AIRLean.Verdict.SortCheck.checkTopK ord (← boolD j "descending" true) (← reqNat j "k")
        inp (← (← arrField j "top_k").mapM parseKVEntry) (← (← arrField j "tail").mapM parseKVEntry))
    | _ => pure (AIRLean.Verdict.SortCheck.checkSort ord (← boolD j "require_stable" false)
        inp (← (← arrField j "output").mapM parseKVEntry))
  pure <| optWitnessObj (match verdict with | .ok => none | .failed w => some (sortWitnessToJson w))

private def handleAlgoOracle (j : Json) : Except String Json := do
  match ← reqStr j "algo" with
  | "scan" =>
    let kind : AIRLean.Verdict.AlgoOracle.ScanKind ← match ← strD j "kind" "inclusive" with
      | "inclusive" => pure .inclusive | "exclusive" => pure .exclusive
      | other => throw s!"algo_oracle: unknown scan kind '{other}'"
    pure <| optWitnessObj <| (AIRLean.Verdict.AlgoOracle.checkScan kind (← intListField j "input") (← intListField j "output")).map fun
      | .lengthMismatch e a => Json.mkObj [("kind", .str "length_mismatch"), ("expected", .num e), ("actual", .num a)]
      | .valueMismatch idx e a => Json.mkObj [("kind", .str "value_mismatch"), ("idx", .num idx), ("expected", .num e), ("actual", .num a)]
  | "histogram" =>
    pure <| optWitnessObj <| (AIRLean.Verdict.AlgoOracle.checkHistogram (← reqNat j "num_bins") (← natListField j "input") (← natListField j "bins")).map fun
      | .outOfRangeInput idx v nb => Json.mkObj [("kind", .str "out_of_range_input"), ("idx", .num idx), ("val", .num v), ("num_bins", .num nb)]
      | .binLengthMismatch e a => Json.mkObj [("kind", .str "bin_length_mismatch"), ("expected", .num e), ("actual", .num a)]
      | .conservationViolation e a => Json.mkObj [("kind", .str "conservation_violation"), ("expected", .num e), ("actual", .num a)]
      | .binCountMismatch b e a => Json.mkObj [("kind", .str "bin_count_mismatch"), ("bin_idx", .num b), ("expected", .num e), ("actual", .num a)]
  | "compact" =>
    pure <| optWitnessObj <| (AIRLean.Verdict.AlgoOracle.checkCompact (← intListField j "input") (← boolListField j "mask") (← intListField j "output")).map fun
      | .lengthMismatch e a => Json.mkObj [("kind", .str "length_mismatch"), ("expected", .num e), ("actual", .num a)]
      | .elemMismatch idx e a => Json.mkObj [("kind", .str "elem_mismatch"), ("idx", .num idx), ("expected", .num e), ("actual", .num a)]
  | other => throw s!"algo_oracle: unknown algo '{other}'"

private def handleFrontierLint (j : Json) : Except String Json := do
  let leads ← AIRLean.Verdict.FrontierLint.lintText (← reqStr j "text")
  pure <| Json.mkObj [("ok", .bool leads.isEmpty), ("leads", .arr (leads.map (Json.mkObj ∘ frontierLeadFields)).toArray)]

private def handleAllocRing (j : Json) : Except String Json := do
  match ← strD j "mode" "slab" with
  | "ring" =>
    let ops ← (← arrField j "ops").mapM fun o => do
      let tid ← natD o "tid" 0
      match ← reqStr o "kind" with
      | "produce" => pure (AIRLean.Check.AllocRing.RingOp.produce tid)
      | "consume" => pure (AIRLean.Check.AllocRing.RingOp.consume tid)
      | other => throw s!"alloc_ring: unknown ring op '{other}'"
    pure <| optWitnessObj <| (AIRLean.Check.AllocRing.checkRingTrace (← reqNat j "cap") ops).map fun
      | .ringWrapOverwrite tid slot h t c step => Json.mkObj [("kind", .str "ring_wrap_overwrite"), ("tid", .num tid), ("slot", .num slot), ("head", .num h), ("tail", .num t), ("cap", .num c), ("step_idx", .num step)]
      | .ringUnderflow tid h t step => Json.mkObj [("kind", .str "ring_underflow"), ("tid", .num tid), ("head", .num h), ("tail", .num t), ("step_idx", .num step)]
  | _ =>
    let ops ← (← arrField j "ops").mapM fun o => do
      let tid ← natD o "tid" 0
      let slot ← reqNat o "slot"
      match ← reqStr o "kind" with
      | "alloc" => pure (AIRLean.Check.AllocRing.SlabOp.alloc tid slot)
      | "free" => pure (AIRLean.Check.AllocRing.SlabOp.free tid slot)
      | "write_slot" | "write" => pure (AIRLean.Check.AllocRing.SlabOp.writeSlot tid slot)
      | other => throw s!"alloc_ring: unknown slab op '{other}'"
    pure <| optWitnessObj <| (AIRLean.Check.AllocRing.checkSlabTrace ops).map fun
      | .doubleAlloc slot ow nt step => Json.mkObj [("kind", .str "double_alloc"), ("slot", .num slot), ("owner_tid", .num ow), ("new_tid", .num nt), ("step_idx", .num step)]
      | .doubleFree slot tid step => Json.mkObj [("kind", .str "double_free"), ("slot", .num slot), ("tid", .num tid), ("step_idx", .num step)]
      | .unownedWrite slot tid step => Json.mkObj [("kind", .str "unowned_write"), ("slot", .num slot), ("tid", .num tid), ("step_idx", .num step)]

private def parseByteList (j : Json) : Except String (List UInt8) :=
  match j with
  | .arr a => a.toList.mapM fun x => UInt8.ofNat <$> parseNat x
  | .null => pure []
  | v => throw s!"expected byte array, got {v.compress}"

private def handleCpuRefGate (j : Json) : Except String Json := do
  let dtype : AIRLean.Verdict.CpuRefGate.ElemKind ← match ← strD j "dtype" "bytes" with
    | "bytes" | "u8" => pure .bytes | "u32" => pure .u32 | "i32" => pure .i32
    | "f16" => pure .f16 | "bf16" => pure .bf16 | "f32" => pure .f32 | "f64" => pure .f64
    | other => throw s!"cpu_ref_gate: unknown dtype '{other}'"
  match AIRLean.Verdict.CpuRefGate.gateCpuRef {
    dtype
    canonicalizeQNaN := ← boolD j "canonicalize_qnan" true
    cpuExitOk := ← boolD j "cpu_exit_ok" true
    sandboxClean := ← boolD j "sandbox_clean" true
    hasKernelUB := ← boolD j "has_kernel_ub" false
    gpuRuns := ← (← arrField j "gpu_runs").mapM parseByteList
    cpuOut := ← parseByteList (jGet j "cpu_out")
  } with
  | .pass => pure <| Json.mkObj [("verdict", .str "pass"), ("tier", .str "none"), ("witness", .null)]
  | .confirmed (.sizeMismatch gl cl) => pure <| Json.mkObj [
      ("verdict", .str "confirmed"), ("tier", .str "confirmed"),
      ("witness", Json.mkObj [("kind", .str "size_mismatch"), ("gpu_len", .num gl), ("cpu_len", .num cl)])]
  | .confirmed (.byteMismatch off gb cb) => pure <| Json.mkObj [
      ("verdict", .str "confirmed"), ("tier", .str "confirmed"),
      ("witness", Json.mkObj [("kind", .str "byte_mismatch"), ("offset", .num off), ("gpu_byte", .num gb.toNat), ("cpu_byte", .num cb.toNat)])]
  | .suspect reason => pure <| Json.mkObj [("verdict", .str "suspect"), ("tier", .str "suspect"), ("reason", .str reason)]

/-! ## Wave 7 Handlers -/

private def parseSpinWaitGraph (j : Json) : Except String AIRLean.Prove.SpinDeadlock.SpinWaitGraph := do
  let numTgs ← reqNat j "num_tgs"
  let threadsPerTg ← natD j "threads_per_tg" 1
  let coResidency ← reqNat j "co_residency"
  let edges ← (← arrField j "edges").mapM fun e => do
    pure ({
      waiterTg := ← reqNat e "waiter_tg"
      waiterThread := ← natD e "waiter_thread" 0
      waitPc := ← natD e "wait_pc" 0
      flagLoc := ← reqNat e "flag_loc"
      releaserTg := ← reqNat e "releaser_tg"
      maxRetries := ← optNatField e "max_retries"
    } : AIRLean.Prove.SpinDeadlock.SpinEdge)
  pure { numTgs, threadsPerTg, coResidency, edges }

private def handleSpinDeadlock (j : Json) : Except String Json := do
  let g ← parseSpinWaitGraph j
  let dead := AIRLean.Prove.SpinDeadlock.checkObeDeadlockB g
  let win := AIRLean.Prove.SpinDeadlock.findObeDeadlockWindow? g
  pure <| Json.mkObj [
    ("ok", .bool (!dead)),
    ("deadlock", .bool dead),
    ("window_start_tg", jOptNat win),
    ("tier", .str (if dead then "definite" else "none"))
  ]

private def parseMemSpace (s : String) : Except String AIRLean.Prove.ExecBudget.MemSpace :=
  match s with
  | "thread" => pure .thread | "constant" => pure .constant
  | "device" => pure .device | "threadgroup" => pure .threadgroup
  | other => throw s!"exec_budget: unknown mem space '{other}'"

private def parseExitSliceOp (j : Json) : Except String AIRLean.Prove.ExecBudget.ExitSliceOp := do
  match ← reqStr j "kind" with
  | "pure_arith" => pure .pureArith
  | "read_mem" => .readMem <$> parseMemSpace (← reqStr j "space")
  | "atomic_rmw" => .atomicRmw <$> parseMemSpace (← strD j "space" "device")
  | "external_call" => pure .externalCall
  | other => throw s!"exec_budget: unknown exit_slice op '{other}'"

private def parseLoopMeasureCert (j : Json) : Except String AIRLean.Prove.UniversalSafety.LoopMeasureCert := do
  let dir : AIRLean.Prove.UniversalSafety.LoopDir ← match ← strD j "dir" "ascending" with
    | "ascending" => pure .ascending | "descending" => pure .descending
    | other => throw s!"exec_budget: unknown loop dir '{other}'"
  pure {
    loopName := ← strD j "loop_name" ""
    dir
    initBound := ← reqInt j "init_bound"
    stepDelta := ← reqInt j "step_delta"
    exitBound := ← reqInt j "exit_bound"
    bitWidth := ← natD j "bit_width" 64
  }

private def parseLoopTreeFuel : Nat → Json → Except String AIRLean.Prove.ExecBudget.LoopTree
  | 0, _ => throw "exec_budget: loop tree depth limit exceeded"
  | fuel + 1, j => do
    match ← reqStr j "kind" with
    | "leaf" => .leaf <$> reqNat j "body_ops"
    | "seq" => .seq <$> parseLoopTreeFuel fuel (jGet j "a") <*> parseLoopTreeFuel fuel (jGet j "b")
    | "branch" => .branch <$> parseLoopTreeFuel fuel (jGet j "a") <*> parseLoopTreeFuel fuel (jGet j "b")
    | "loop" =>
      let cert ← parseLoopMeasureCert (jGet j "cert")
      let sj := jGet j "exit_slice"
      let slice : AIRLean.Prove.ExecBudget.ExitSlice := {
        loopName := ← strD sj "loop_name" cert.loopName
        ops := ← (← arrField sj "ops").mapM parseExitSliceOp
      }
      pure (.loop cert slice (← parseLoopTreeFuel fuel (jGet j "body")))
    | other => throw s!"exec_budget: unknown LoopTree kind '{other}'"

private def handleExecBudget (j : Json) : Except String Json := do
  let tree ← parseLoopTreeFuel 64 (jGet j "tree")
  let maxBudget ← reqNat j "max_budget"
  pure <| Json.mkObj [
    ("ok", .bool (AIRLean.Prove.ExecBudget.checkExecBudgetB tree maxBudget)),
    ("step_budget", .num tree.stepBudget),
    ("max_budget", .num maxBudget),
    ("pure_exits", .bool tree.pureExitsB),
    ("measures_ok", .bool tree.measuresOkB)
  ]

private def parseLiveState (j : Json) : Except String AIRLean.Symb.NonTerm.LiveState := do
  let liveRegs ← (← arrField j "live_regs").mapM fun
    | .arr #[kJ, vJ] => do pure (← parseNat kJ, UInt64.ofNat (← parseNat vJ))
    | r@(.obj _) => do pure (← reqNat r "reg", UInt64.ofNat (← reqNat r "val"))
    | v => throw s!"non_term: invalid live_reg {v.compress}"
  pure { pc := ← reqNat j "pc", liveRegs }

private def parseTraceStep (j : Json) : Except String AIRLean.Symb.NonTerm.TraceStep := do
  pure {
    pre := ← parseLiveState (jGet j "pre"), post := ← parseLiveState (jGet j "post")
    hasExternalWrite := ← boolD j "has_external_write" false
    readsVolatile := ← boolD j "reads_volatile" false
  }

private def handleNonTerm (j : Json) : Except String Json := do
  let w : AIRLean.Symb.NonTerm.NonTermWitness := {
    kernel := ← strD j "kernel" "", entry := ← parseLiveState (jGet j "entry")
    prefixSteps := ← (← arrField j "prefix_steps").mapM parseTraceStep
    cycleSteps := ← (← arrField j "cycle_steps").mapM parseTraceStep
  }
  let valid := AIRLean.Symb.NonTerm.checkNonTermWitnessB w
  pure <| Json.mkObj [("valid", .bool valid), ("tier", .str (if valid then "definite" else "none")), ("witness", w.toJson)]

private def parseUniformScope (s : String) : Except String AIRLean.Check.BarUniform.UniformScope :=
  match s with
  | "simdgroup" => pure .simdgroup | "threadgroup" | "" => pure .threadgroup
  | other => throw s!"bar_uniform: unknown scope '{other}'"

private def handleBarUniform (j : Json) : Except String Json := do
  let staticOk ← match jGet j "cfg" with
    | .null => boolD j "static_cert_ok" false
    | cj =>
      let scope ← parseUniformScope (← strD cj "scope" "threadgroup")
      let entry ← natD cj "entry" 0
      let blocks ← (← arrField cj "blocks").mapM fun b => do
        pure ({ id := ← reqNat b "id", succs := ← natListField b "succs",
                isLoopHeader := ← boolD b "is_loop_header" false, condUniform := ← boolD b "cond_uniform" true,
                joinBlock? := ← optNatField b "join_block", barriers := ← natListField b "barriers" } : AIRLean.Check.BarUniform.CfgBlockSpec)
      let blockUniform ← boolListField j "block_uniform"
      pure (AIRLean.Check.BarUniform.checkBarUniformCertB { scope, entry, blocks := blocks.toArray } blockUniform.toArray)
  let wit? ← match jGet j "witness" with
    | .null => pure none
    | wj => pure <| some ({
        scope := ← parseUniformScope (← strD wj "scope" "threadgroup")
        threadA := ← reqNat wj "thread_a", threadB := ← reqNat wj "thread_b"
        sitesA := ← natListField wj "sites_a", sitesB := ← natListField wj "sites_b"
      } : AIRLean.Check.BarUniform.BarTraceWitness)
  let tier := AIRLean.Check.BarUniform.classifyBarUniform staticOk wit?
  let divKindJson := match wit?.bind AIRLean.Check.BarUniform.checkDivergentBarrierWitnessB with
    | none => .null
    | some (.mismatchedSite ep a b) => Json.mkObj [("kind", .str "mismatched_site"), ("epoch", .num ep), ("site_a", .num a), ("site_b", .num b)]
    | some (.exitWhilePeerParked a b) => Json.mkObj [("kind", .str "exit_while_peer_parked"), ("count_a", .num a), ("count_b", .num b)]
  pure <| Json.mkObj [("static_cert_ok", .bool staticOk), ("tier", .str tier.toString), ("divergence", divKindJson)]

private def parseCollKind (s : String) : Except String AIRLean.Sem.Group.CollKind :=
  match s with
  | "sum" | "reduce_sum" => pure (.reduce .sum false)
  | "min" | "reduce_min" => pure (.reduce .min false)
  | "max" | "reduce_max" => pure (.reduce .max false)
  | "scan_sum" | "prefix_sum" => pure (.scan .sum false true)
  | "any" => pure .any
  | "all" => pure .all
  | "ballot" => pure (.ballot 32)
  | "active_mask" => pure (.activeMask 32)
  | "is_first" => pure .isFirst
  | "shuffle" => pure .shuffle
  | "broadcast" => pure .broadcast
  | "broadcast_first" => pure .broadcastFirst
  | "shuffle_down" => pure .shuffleDown
  | "shuffle_up" => pure .shuffleUp
  | "shuffle_xor" => pure .shuffleXor
  | "sync" => pure .sync
  | "mma" => pure (.mma .float)
  | other => throw s!"coll_contract: unknown collective kind '{other}'"

private def handleCollContract (j : Json) : Except String Json := do
  let events ← (← arrField j "events").mapM fun e => do
    let kind ← parseCollKind (← reqStr e "kind")
    let quad ← boolD e "quad" false
    let ftz ← boolD e "ftz" false
    let bcast ← (← arrField e "broadcast_lane_ids").mapM fun p =>
      match p with
      | .arr #[a, b] => do pure (← parseNat a, ← parseNat b)
      | _ => throw "coll_contract: broadcast_lane_ids entry must be [lane, src]"
    pure ({
      sg := ← natD e "sg" 0
      site := ← natD e "site" 0
      coll := { kind, quad, ftz }
      activeMask := UInt32.ofNat (← reqNat e "active_mask")
      armId := ← natD e "arm_id" 0
      broadcastLaneIds := bcast
    } : AIRLean.Sem.CollContract.CollCallEvent)
  let vs := AIRLean.Sem.CollContract.checkCollTraceB events
  pure <| Json.mkObj [
    ("ok", .bool vs.isEmpty),
    ("violations", .arr (vs.map AIRLean.Sem.CollContract.CollViolation.toJson).toArray)
  ]

private def handleTgSliceAlias (j : Json) : Except String Json := do
  let tgLen ← reqNat j "tg_len"
  let slices ← (← arrField j "slices").mapM fun s => do
    let access : AIRLean.Prove.TgSliceAlias.SliceAccess ← match ← strD s "access" "read_write" with
      | "read_only" => pure .readOnly | "write_only" => pure .writeOnly | "read_write" => pure .readWrite
      | other => throw s!"tg_slice_alias: unknown access '{other}'"
    pure ({
      name := ← reqStr s "name"
      base := ← reqNat s "base"
      size := ← reqNat s "size"
      align := ← natD s "align" 1
      epoch := ← natD s "epoch" 0
      access
    } : AIRLean.Prove.TgSliceAlias.TgSlice)
  let w : AIRLean.Prove.TgSliceAlias.TgWindow := { tgLen, slices }
  let ok := AIRLean.Prove.TgSliceAlias.checkTgWindowB w
  let ov := AIRLean.Prove.TgSliceAlias.findTgSliceOverlap w
  pure <| Json.mkObj [
    ("ok", .bool ok),
    ("overlap", match ov with | some o => o.toJson | none => .null)
  ]

private def parseAtomicRedOp (s : String) : Except String AIRLean.Prove.AtomicRedOp :=
  match s with
  | "add" => pure .add | "and" => pure .and | "or" => pure .or | "xor" => pure .xor
  | "umin" => pure .umin | "umax" => pure .umax | "smin" => pure .smin | "smax" => pure .smax
  | other => throw s!"determinism_cert: unknown AtomicRedOp '{other}'"

private def handleDeterminismCert (j : Json) : Except String Json := do
  if jGet j "witness" != .null then
    let wj := jGet j "witness"
    let w : AIRLean.Prove.DeterminismCert.NondetWitness := {
      runAHash := ← strD wj "run_a_hash" "", runBHash := ← strD wj "run_b_hash" ""
      diffByteOffset := ← natD wj "diff_byte_offset" 0
      byteA := UInt8.ofNat (← reqNat wj "byte_a"), byteB := UInt8.ofNat (← reqNat wj "byte_b")
      inputsIdentical := ← boolD wj "inputs_identical" true
    }
    pure <| Json.mkObj [("refuted", .bool (AIRLean.Prove.DeterminismCert.checkNondetWitnessB w)), ("witness", w.toJson)]
  else
    let mode : AIRLean.Prove.DeterminismCert.DetMode ← match ← strD j "mode" "strict" with
      | "strict" | "strict_det" => pure .strictDet
      | "bounded_float" | "bounded_float_det" => .boundedFloatDet <$> parseDy (jGet j "max_drift")
      | other => throw s!"determinism_cert: unknown mode '{other}'"
    let writes ← (← arrField j "writes").mapM fun w => do
      pure ({ alloc := ← natD w "alloc" 0, addrSpace := ← natD w "addr_space" 1, base := ← natD w "base" 0,
              strideTid := ← reqNat w "stride_tid", spanBytes := ← reqNat w "span_bytes",
              isWrite := ← boolD w "is_write" true, epoch := ← natD w "epoch" 0 } : AIRLean.Prove.UniversalSafety.ThreadWriteSpec)
    let barriers ← (← arrField j "barriers").mapM fun b => do
      pure ({ epoch := ← reqNat b "epoch", memFlags := ← natD b "mem_flags" 1 } : AIRLean.Prove.UniversalSafety.BarrierEpochSpec)
    let rmws ← (← arrField j "rmws").mapM fun r => do
      match ← reqStr r "kind" with
      | "int_red" => pure (.intRed (← parseAtomicRedOp (← reqStr r "op")) (← natD r "width" 32) (← boolD r "ret_used" false))
      | "float_add" =>
        pure (.floatAdd (← parseDy (jGet r "u")) (← parseDy (jGet r "eta"))
          (← (← arrField r "terms").mapM parseDyEst) (← boolD r "ret_used" false))
      | "non_commuting" => pure (.nonCommuting (← strD r "name" "atomic_exchange"))
      | other => throw s!"determinism_cert: unknown rmw kind '{other}'"
    let spec : AIRLean.Prove.DeterminismCert.DetGateSpec := {
      kernelName := ← strD j "kernel_name" "", mode, gridDim := ← reqNat j "grid_dim", writes, barriers,
      crossTgDisjoint := ← boolD j "cross_tg_disjoint" true,
      benignWWAllAgree := ← boolD j "benign_ww_all_agree" true, rmws
    }
    pure <| Json.mkObj [("ok", .bool (AIRLean.Prove.DeterminismCert.checkDetGateB spec)), ("mode", .str mode.toString), ("spec", spec.toJson)]

private def parseGuardAuditSpec (j : Json) : Except String AIRLean.Prove.GuardAudit.GuardAuditSpec := do
  let guard : AIRLean.Prove.GuardAudit.GuardKind ← match ← reqStr j "guard" with
    | "min_len_minus_one" => pure .minLenMinusOne
    | "clamp_zero_len_minus_one" => pure .clampZeroLenMinusOne
    | "if_ult_len" => pure .ifUltLen
    | "if_slt_len" => pure .ifSltLen
    | "if_len_pos_then_min" => pure .ifLenPosThenMin
    | "none" => pure .none
    | other => throw s!"guard_audit: unknown guard kind '{other}'"
  pure {
    accessName := ← strD j "access_name" "", guard
    allowZeroLen := ← boolD j "allow_zero_len" true
    stride := UInt32.ofNat (← natD j "stride" 4), elemBytes := UInt32.ofNat (← natD j "elem_bytes" 4)
    maxLen := UInt32.ofNat (← reqNat j "max_len"), bufBytes := ← reqNat j "buf_bytes"
    hasSideEffectBarrier := ← boolD j "has_side_effect_barrier" true
  }

private def handleGuardAudit (j : Json) : Except String Json := do
  let spec ← parseGuardAuditSpec j
  pure <| Json.mkObj [
    ("ok", .bool (AIRLean.Prove.GuardAudit.checkGuardCompleteB spec)),
    ("defect", jOpt AIRLean.Prove.GuardAudit.GuardDefect.toJson (AIRLean.Prove.GuardAudit.auditGuard spec))
  ]

private def handleRobustnessCert (j : Json) : Except String Json := do
  let cert : AIRLean.Prove.RobustnessCert.RobustnessCert := {
    kernelName := ← strD j "kernel_name" ""
    guards := ← (← arrField j "guards").mapM parseGuardAuditSpec
    loopTree := ← parseLoopTreeFuel 64 (jGet j "loop_tree")
    maxStepBudget := ← reqNat j "max_step_budget"
    spinGraph := ← parseSpinWaitGraph (jGet j "spin_graph")
    requireSideEffectBarriers := ← boolD j "require_side_effect_barriers" true
  }
  pure <| Json.mkObj [
    ("ok", .bool (AIRLean.Prove.RobustnessCert.checkRobustnessCertB cert)),
    ("failures", .arr ((AIRLean.Prove.RobustnessCert.diagnoseRobustness cert).map AIRLean.Prove.RobustnessCert.RobustnessFailure.toJson).toArray)
  ]

private def parseCtKind (s : String) : Except String AIRLean.Taint.ConstTimeCheck.CtKind :=
  match s with
  | "ct_branch_leak" | "branch" => pure .ctBranchLeak
  | "ct_addr_leak" | "addr" => pure .ctAddrLeak
  | "ct_select_regression" | "select_regression" => pure .ctSelectRegression
  | other => throw s!"const_time: unknown kind '{other}'"

private def parseCtRunObs (j : Json) : Except String AIRLean.Taint.ConstTimeCheck.CtRunObs := do
  let branchTrace ← (← arrField j "branch_trace").mapM fun
    | .arr #[pcJ, takenJ] => do pure (← parseNat pcJ, ← parseBool takenJ)
    | _ => throw "const_time: branch_trace entry must be [pc, taken]"
  let addrTrace ← (← arrField j "addr_trace").mapM fun
    | .arr #[pcJ, bufJ, offJ] => do pure (← parseNat pcJ, ← parseNat bufJ, ← parseInt offJ)
    | _ => throw "const_time: addr_trace entry must be [pc, buf, off]"
  pure { branchTrace, addrTrace }

private def parseCtTwoRunWitness (j : Json) : Except String AIRLean.Taint.ConstTimeCheck.CtTwoRunWitness := do
  let parseRegPairs (k : String) : Except String (List (Nat × Int)) := do
    (← arrField j k).mapM fun
      | .arr #[rJ, vJ] => do pure (← parseNat rJ, ← parseInt vJ)
      | _ => throw s!"const_time: {k} entry must be [reg, val]"
  let parseMemTriples (k : String) : Except String (List (Nat × Int × Int)) := do
    (← arrField j k).mapM fun
      | .arr #[bJ, oJ, vJ] => do pure (← parseNat bJ, ← parseInt oJ, ← parseInt vJ)
      | _ => throw s!"const_time: {k} entry must be [buf, off, val]"
  pure {
    kernel := ← strD j "kernel" "", secretBufs := ← natListField j "secret_bufs",
    regs1 := ← parseRegPairs "regs1", regs2 := ← parseRegPairs "regs2",
    mem1 := ← parseMemTriples "mem1", mem2 := ← parseMemTriples "mem2",
    obs1 := ← parseCtRunObs (jGet j "obs1"), obs2 := ← parseCtRunObs (jGet j "obs2")
  }

private def handleConstTime (j : Json) : Except String Json := do
  let staticLead? ← match jGet j "static_lead" with
    | .null => pure none
    | sj => pure <| some ({
        kernel := ← strD sj "kernel" "", line := ← natD sj "line" 0,
        kind := ← parseCtKind (← strD sj "kind" "ct_branch_leak"),
        taintedReg := ← natD sj "tainted_reg" 0
      } : AIRLean.Taint.ConstTimeCheck.CtStaticLead)
  let wit? ← match jGet j "witness" with
    | .null => pure none
    | wj => some <$> parseCtTwoRunWitness wj
  let selectRegOk ← match jGet j "select_regression" with
    | .null => pure none
    | srj =>
      pure <| some <| AIRLean.Taint.ConstTimeCheck.checkSelectRegressionB {
        sourceHasSelect := ← reqBool srj "source_has_select"
        airHasCondBrOnSecret := ← reqBool srj "air_has_cond_br_on_secret"
        pc := ← natD srj "pc" 0
        twoRun := ← parseCtTwoRunWitness (jGet srj "two_run")
      }
  match AIRLean.Taint.ConstTimeCheck.classifyCtFinding staticLead? wit? with
  | none => pure <| Json.mkObj [
      ("ok", .bool (selectRegOk != some true)),
      ("tier", .str (if selectRegOk == some true then "definite" else "none")),
      ("kind", if selectRegOk == some true then .str "ct-select-regression" else .null),
      ("select_regression_confirmed", jOptBool selectRegOk)
    ]
  | some (tier, kind) => pure <| Json.mkObj [
      ("ok", .bool false), ("tier", .str tier.toString), ("kind", .str kind.toString),
      ("select_regression_confirmed", jOptBool selectRegOk)
    ]

/-! ## Wave 8 Handlers -/

private def handleAirReduce (j : Json) : Except String Json := do
  let m ← match AIRLean.IR.Parse.parseModule (← reqStr j "text").toUTF8 with
    | .ok m => pure m
    | .error e => throw s!"air_reduce parse error line {e.line}: {e.msg}"
  let targetFnName? ← optStrField j "function"
  let steps ← if jGet j "steps" != .null then
      (← arrField j "steps").mapM fun sj => do
        match ← reqStr sj "kind" with
        | "backward_slice" => pure (AIRLean.IR.Reduce.ReduceStep.backwardSlice (← reqStr sj "target_block") (← reqNat sj "target_idx"))
        | "elim_dead" => pure (.elimDead (← strListField sj "keep_vars"))
        | "simplify_branches" => pure .simplifyBranches
        | other => throw s!"air_reduce: unknown step kind '{other}'"
    else
      match ← strD j "mode" "elim_dead" with
      | "backward_slice" => pure [.backwardSlice (← reqStr j "target_block") (← reqNat j "target_idx")]
      | "simplify_branches" => pure [.simplifyBranches]
      | _ => pure [.elimDead (← strListField j "keep_vars")]
  let beforeCount := m.functions.foldl (fun acc f => acc + AIRLean.IR.Reduce.fnInstrCount f) 0
  let fns' := m.functions.map fun f =>
    let apply := match targetFnName? with | some name => f.name == name | none => !f.isDecl
    if apply then steps.foldl (fun cur st => AIRLean.IR.Reduce.reduceStep st cur) f else f
  let m' : AIRLean.IR.Module := { m with functions := fns' }
  let afterCount := fns'.foldl (fun acc f => acc + AIRLean.IR.Reduce.fnInstrCount f) 0
  pure <| okJson [("before_instrs", .num beforeCount), ("after_instrs", .num afterCount), ("text", .str (printModuleText m'))]

private def wtoElemToJsonFuel : Nat → AIRLean.IR.WTO.WtoElem → Json
  | 0, _ => .str "<depth-limit>"
  | _ + 1, .vertex b => Json.mkObj [("kind", .str "vertex"), ("block", .num b)]
  | fuel + 1, .comp h body => Json.mkObj [
      ("kind", .str "component"), ("head", .num h),
      ("body", .arr (body.map (wtoElemToJsonFuel fuel)).toArray)
    ]

private def parseWtoElemFuel : Nat → Json → Except String AIRLean.IR.WTO.WtoElem
  | 0, _ => throw "wto_check: WTO depth limit exceeded"
  | fuel + 1, j => do
    match ← reqStr j "kind" with
    | "vertex" => .vertex <$> reqNat j "block"
    | "component" => pure (.comp (← reqNat j "head") (← (← arrField j "body").mapM (parseWtoElemFuel fuel)))
    | other => throw s!"wto_check: unknown WtoElem kind '{other}'"

private def handleWtoCheck (j : Json) : Except String Json := do
  let g : AIRLean.IR.CFG.Graph := (← (← arrField j "graph").mapM fun
    | .arr xs => (·.toArray) <$> (xs.toList.mapM parseNat)
    | v => throw s!"wto_check: graph row must be array of nats, got {v.compress}").toArray
  let entry ← natD j "entry" 0
  let wto ← match jGet j "wto" with
    | .null => pure (AIRLean.IR.WTO.buildWto g entry)
    | .arr xs => xs.toList.mapM (parseWtoElemFuel 64)
    | v => throw s!"wto_check: wto must be array, got {v.compress}"
  let valid := AIRLean.IR.WTO.checkWtoB g (AIRLean.IR.WTO.computeReachable g entry) wto
  pure <| Json.mkObj [("ok", .bool valid), ("valid", .bool valid), ("wto", .arr (wto.map (wtoElemToJsonFuel 64)).toArray)]

private def handleMultiDimBounds (j : Json) : Except String Json := do
  let acc : AIRLean.Prove.MultiDimBounds.MultiDimAccess := {
    base := ← natD j "base" 0, off := ← natD j "off" 0,
    elemBytes := ← reqNat j "elem_bytes", bufBytes := ← reqNat j "buf_bytes",
    dims := ← (← arrField j "dims").mapM fun d => do
      pure ({ dim := ← reqNat d "dim", strideBound := ← reqNat d "stride_bound" } : AIRLean.Prove.MultiDimBounds.DimSpec)
  }
  let inBounds := AIRLean.Prove.MultiDimBounds.checkMultiDimBoundsB acc
  pure <| Json.mkObj [
    ("ok", .bool inBounds), ("in_bounds", .bool inBounds),
    ("no_wrap_32", .bool (AIRLean.Prove.MultiDimBounds.checkMultiDimNoWrap32B acc)),
    ("no_wrap_64", .bool (AIRLean.Prove.MultiDimBounds.checkMultiDimNoWrap64B acc)),
    ("max_offset", .num (AIRLean.Prove.MultiDimBounds.maxOffset acc))
  ]

/-! ## Wave 9 Handlers -/

private def parseLitmusKind (s : String) : Except String AIRLean.Model.Litmus.LitmusKind :=
  match s with
  | "MP" => pure .MP | "SB" => pure .SB | "LB" => pure .LB
  | "IRIW" => pure .IRIW | "CoRR" => pure .CoRR | "WRC" => pure .WRC | "RWC" => pure .RWC
  | other => throw s!"litmus: unknown kind '{other}'"

private def parseMemScope (s : String) : Except String AIRLean.Model.Litmus.MemScope :=
  match s with
  | "threadgroup" => pure .threadgroup | "device" => pure .device
  | other => throw s!"litmus: unknown scope '{other}'"

private def parseMemOrder (s : String) : Except String AIRLean.Model.Litmus.MemOrder :=
  match s with
  | "relaxed" => pure .relaxed | "acq_rel" | "acqRel" => pure .acqRel | "seq_cst" | "seqCst" => pure .seqCst
  | other => throw s!"litmus: unknown order '{other}'"

private def parseFenceKind (s : String) : Except String AIRLean.Model.Litmus.FenceKind :=
  match s with
  | "none" => pure .none | "tg_barrier" | "tgBarrier" => pure .tgBarrier
  | "device_barrier" | "deviceBarrier" => pure .deviceBarrier | "mtl_fence" | "mtlFence" => pure .mtlFence
  | other => throw s!"litmus: unknown fence '{other}'"

private def resolveProfile (j : Json) : Except String AIRLean.Verdict.HardwareProfile := do
  match jGet j "profile" with
  | pj@(.obj _) =>
    pure {
      id := ← strD pj "id" "custom", family := ← strD pj "family" "Apple9",
      macos := ← strD pj "macos" "", osBuild := ← strD pj "os_build" "",
      chip := ← strD pj "chip" "Apple Silicon",
      verifiedRules := ← strListField pj "verified_rules",
      verifiedSources := ← strListField pj "verified_sources"
    }
  | _ =>
    let pid ← strD j "profile_id" ""
    if pid.isEmpty then
      match AIRLean.Verdict.testedProfiles with | p :: _ => pure p | [] => throw "litmus_gate: no testedProfiles available"
    else
      match AIRLean.Verdict.testedProfiles.find? (fun p => p.id == pid) with
      | some p => pure p
      | none => throw s!"litmus_gate: unknown profile_id '{pid}'"

private def handleLitmusGate (j : Json) : Except String Json := do
  let kind ← parseLitmusKind (← reqStr j "kind")
  let scope ← parseMemScope (← strD j "scope" "device")
  let order ← parseMemOrder (← strD j "order" "relaxed")
  let fence ← parseFenceKind (← strD j "fence" "none")
  let profile ← resolveProfile j
  let weakOutcome : AIRLean.Model.Litmus.LitmusOutcome ← match jGet j "weak_outcome" with
    | .arr #[a, b] => pure { r0 := ← parseNat a, r1 := ← parseNat b }
    | .arr #[a, b, c] => pure { r0 := ← parseNat a, r1 := ← parseNat b, r2 := ← parseNat c }
    | .arr #[a, b, c, d] => pure { r0 := ← parseNat a, r1 := ← parseNat b, r2 := ← parseNat c, r3 := ← parseNat d }
    | .null => pure (AIRLean.Model.Litmus.canonicalWeakOutcome kind)
    | v => throw s!"litmus_gate: weak_outcome must be [r0, r1, ...], got {v.compress}"
  let v := AIRLean.Verdict.LitmusGate.decideLitmus {
    test := { kind, scope, order, fence }, profile,
    totalIterations := ← natD j "total_iterations" 1000,
    weakCount := ← natD j "weak_count" 0, weakOutcome,
    hardwareConfirmed := ← boolD j "hardware_confirmed" false,
    reproducibleRuns := ← natD j "reproducible_runs" 1
  }
  pure <| Json.mkObj [
    ("profile_id", .str profile.id), ("classification", .str v.classification.code),
    ("tier", .str v.tier.code), ("flagged", .bool v.flagged), ("reason", .str v.reason)
  ]

private def litmusNumActors : AIRLean.Model.Litmus.LitmusKind → Nat
  | .MP | .SB | .LB | .CoRR => 2
  | .WRC | .RWC => 3
  | .IRIW => 4

private def litmusNumRegs : AIRLean.Model.Litmus.LitmusKind → Nat
  | .MP | .SB | .LB | .CoRR => 2
  | .WRC | .RWC => 3
  | .IRIW => 4

private def litmusWeakDesc : AIRLean.Model.Litmus.LitmusKind → String
  | .MP => "r0 == 1 && r1 == 0 (observed flag=1 with stale data=0)"
  | .SB => "r0 == 0 && r1 == 0 (both threads missed the other's store)"
  | .LB => "r0 == 1 && r1 == 1 (cyclic load-store reordering)"
  | .IRIW => "r0 == 1 && r1 == 0 && r2 == 1 && r3 == 0 (non-multi-copy-atomic writes)"
  | .CoRR => "r1 < r0 (same-location coherence violation)"
  | .WRC => "r0 == 1 && r1 == 1 && r2 == 0 (non-transitive write-to-read causality)"
  | .RWC => "r0 == 1 && r1 == 0 && r2 == 0 (read-to-write causality violation)"

private def emitLitmusFence (scope : AIRLean.Model.Litmus.MemScope) (fence : AIRLean.Model.Litmus.FenceKind) : String :=
  match fence with
  | .none => "/* no explicit fence */"
  | .tgBarrier =>
    let mf := if scope == .threadgroup then "mem_flags::mem_threadgroup" else "mem_flags::mem_device"
    s!"threadgroup_barrier({mf});"
  | .deviceBarrier =>
    "atomic_thread_fence(mem_flags::mem_device, memory_order_seq_cst, thread_scope_device);"
  | .mtlFence =>
    "atomic_thread_fence(mem_flags::mem_device, memory_order_seq_cst, thread_scope_device); /* mtl_fence */"

private def emitLitmusHelpers (scope : AIRLean.Model.Litmus.MemScope) (order : AIRLean.Model.Litmus.MemOrder) : String :=
  let addr := if scope == .threadgroup then "threadgroup" else "device"
  let mf := if scope == .threadgroup then "mem_flags::mem_threadgroup" else "mem_flags::mem_device"
  let ts := if scope == .threadgroup then "thread_scope_threadgroup" else "thread_scope_device"
  match order with
  | .relaxed =>
    s!"static inline void litmus_store({addr} atomic_uint* p, uint v) \{\n" ++
    "  atomic_store_explicit(p, v, memory_order_relaxed);\n}\n" ++
    s!"static inline uint litmus_load({addr} atomic_uint* p) \{\n" ++
    "  return atomic_load_explicit(p, memory_order_relaxed);\n}\n"
  | .acqRel =>
    s!"static inline void litmus_store({addr} atomic_uint* p, uint v) \{\n" ++
    s!"  atomic_thread_fence({mf}, memory_order_seq_cst, {ts});\n" ++
    "  atomic_store_explicit(p, v, memory_order_relaxed);\n}\n" ++
    s!"static inline uint litmus_load({addr} atomic_uint* p) \{\n" ++
    "  uint v = atomic_load_explicit(p, memory_order_relaxed);\n" ++
    s!"  atomic_thread_fence({mf}, memory_order_seq_cst, {ts});\n  return v;\n}\n"
  | .seqCst =>
    s!"static inline void litmus_store({addr} atomic_uint* p, uint v) \{\n" ++
    s!"  atomic_thread_fence({mf}, memory_order_seq_cst, {ts});\n" ++
    "  atomic_store_explicit(p, v, memory_order_relaxed);\n" ++
    s!"  atomic_thread_fence({mf}, memory_order_seq_cst, {ts});\n}\n" ++
    s!"static inline uint litmus_load({addr} atomic_uint* p) \{\n" ++
    s!"  atomic_thread_fence({mf}, memory_order_seq_cst, {ts});\n" ++
    "  uint v = atomic_load_explicit(p, memory_order_relaxed);\n" ++
    s!"  atomic_thread_fence({mf}, memory_order_seq_cst, {ts});\n  return v;\n}\n"

private def emitLitmusBody (kind : AIRLean.Model.Litmus.LitmusKind) (fenceStmt : String) : String :=
  match kind with
  | .MP =>
    s!"  if (actor == 0u) \{\n    litmus_store(px, 1u);\n    {fenceStmt}\n    litmus_store(py, 1u);\n" ++
    s!"  } else if (actor == 1u) \{\n    uint r0 = litmus_load(py);\n    {fenceStmt}\n    uint r1 = litmus_load(px);\n" ++
    "    out_regs[4u * k + 0u] = r0; out_regs[4u * k + 1u] = r1; out_regs[4u * k + 2u] = 0u; out_regs[4u * k + 3u] = 0u;\n  }"
  | .SB =>
    s!"  if (actor == 0u) \{\n    litmus_store(px, 1u);\n    {fenceStmt}\n    uint r0 = litmus_load(py);\n" ++
    "    out_regs[4u * k + 0u] = r0; out_regs[4u * k + 2u] = 0u;\n" ++
    s!"  } else if (actor == 1u) \{\n    litmus_store(py, 1u);\n    {fenceStmt}\n    uint r1 = litmus_load(px);\n" ++
    "    out_regs[4u * k + 1u] = r1; out_regs[4u * k + 3u] = 0u;\n  }"
  | .LB =>
    s!"  if (actor == 0u) \{\n    uint r0 = litmus_load(px);\n    {fenceStmt}\n    litmus_store(py, 1u);\n" ++
    "    out_regs[4u * k + 0u] = r0; out_regs[4u * k + 2u] = 0u;\n" ++
    s!"  } else if (actor == 1u) \{\n    uint r1 = litmus_load(py);\n    {fenceStmt}\n    litmus_store(px, 1u);\n" ++
    "    out_regs[4u * k + 1u] = r1; out_regs[4u * k + 3u] = 0u;\n  }"
  | .CoRR =>
    s!"  if (actor == 0u) \{\n    litmus_store(px, 1u);\n    {fenceStmt}\n    litmus_store(px, 2u);\n" ++
    s!"  } else if (actor == 1u) \{\n    uint r0 = litmus_load(px);\n    {fenceStmt}\n    uint r1 = litmus_load(px);\n" ++
    "    out_regs[4u * k + 0u] = r0; out_regs[4u * k + 1u] = r1; out_regs[4u * k + 2u] = 0u; out_regs[4u * k + 3u] = 0u;\n  }"
  | .WRC =>
    s!"  if (actor == 0u) \{\n    litmus_store(px, 1u);\n    {fenceStmt}\n" ++
    s!"  } else if (actor == 1u) \{\n    uint r0 = litmus_load(px);\n    {fenceStmt}\n    if (r0 == 1u) \{ litmus_store(py, 1u); }\n    out_regs[4u * k + 0u] = r0;\n" ++
    s!"  } else if (actor == 2u) \{\n    uint r1 = litmus_load(py);\n    {fenceStmt}\n    uint r2 = litmus_load(px);\n    out_regs[4u * k + 1u] = r1; out_regs[4u * k + 2u] = r2; out_regs[4u * k + 3u] = 0u;\n  }"
  | .RWC =>
    s!"  if (actor == 0u) \{\n    litmus_store(px, 1u);\n    {fenceStmt}\n" ++
    s!"  } else if (actor == 1u) \{\n    uint r0 = litmus_load(px);\n    {fenceStmt}\n    uint r1 = litmus_load(py);\n    out_regs[4u * k + 0u] = r0; out_regs[4u * k + 1u] = r1;\n" ++
    s!"  } else if (actor == 2u) \{\n    litmus_store(py, 1u);\n    {fenceStmt}\n    uint r2 = litmus_load(px);\n    out_regs[4u * k + 2u] = r2; out_regs[4u * k + 3u] = 0u;\n  }"
  | .IRIW =>
    s!"  if (actor == 0u) \{\n    litmus_store(px, 1u);\n    {fenceStmt}\n" ++
    s!"  } else if (actor == 1u) \{\n    litmus_store(py, 1u);\n    {fenceStmt}\n" ++
    s!"  } else if (actor == 2u) \{\n    uint r0 = litmus_load(px);\n    {fenceStmt}\n    uint r1 = litmus_load(py);\n    out_regs[4u * k + 0u] = r0; out_regs[4u * k + 1u] = r1;\n" ++
    s!"  } else if (actor == 3u) \{\n    uint r2 = litmus_load(py);\n    {fenceStmt}\n    uint r3 = litmus_load(px);\n    out_regs[4u * k + 2u] = r2; out_regs[4u * k + 3u] = r3;\n  }"

private def handleLitmusKernel (j : Json) : Except String Json := do
  let kind ← parseLitmusKind (← reqStr j "kind")
  let scope ← parseMemScope (← strD j "scope" "device")
  let order ← parseMemOrder (← strD j "order" "relaxed")
  let fence ← parseFenceKind (← strD j "fence" "none")
  let cacheThrash ← boolD j "cache_thrash" true
  let stride ← natD j "stride" 64
  let nActors := litmusNumActors kind
  let nRegs := litmusNumRegs kind
  let kname := s!"litmus_{kind.code.toLower}_{scope.code}_{order.code}_{fence.code}"
  let helpers := emitLitmusHelpers scope order
  let body := emitLitmusBody kind (emitLitmusFence scope fence)
  let stress := if cacheThrash then
      "    uint s = tg * 1103515245u + lid * 12345u + seed;\n" ++
      "    for (uint i = 0u; i < 32u; ++i) { s = s * 1664525u + 1013904223u; scratch[(s >> 8u) & scratch_mask] = s; }\n    return;"
    else "    return;"
  let scratchParam := if cacheThrash then "device uint* scratch [[buffer(3)]], " else ""
  let scratchMaskParam := if cacheThrash then "constant uint& scratch_mask [[buffer(6)]], " else ""
  let header :=
    s!"// AIRLean Hardware Weak-Memory Litmus Kernel\n" ++
    s!"// kind={kind.code} scope={scope.code} order={order.code} fence={fence.code} cache_thrash={cacheThrash}\n" ++
    s!"// weak outcome: {litmusWeakDesc kind}\n#include <metal_stdlib>\nusing namespace metal;\n"
  let src := match scope with
    | .device =>
      header ++ s!"#define LITMUS_STRIDE {stride}u\n#define LITMUS_ACTORS {nActors}u\n{helpers}\n" ++
      s!"kernel void {kname}(\n" ++
      "    device atomic_uint* x_buf [[buffer(0)]],\n" ++
      "    device atomic_uint* y_buf [[buffer(1)]],\n" ++
      "    device uint* out_regs [[buffer(2)]],\n" ++
      s!"    {scratchParam}constant uint& ntrials [[buffer(4)]],\n" ++
      "    constant uint& seed [[buffer(5)]],\n" ++
      s!"    {scratchMaskParam}uint lid [[thread_position_in_threadgroup]],\n" ++
      "    uint tg [[threadgroup_position_in_grid]]) {\n" ++
      "  uint k = tg / LITMUS_ACTORS;\n  uint actor = tg % LITMUS_ACTORS;\n  if (k >= ntrials) { return; }\n" ++
      s!"  if (lid != 0u) \{\n{stress}\n  }\n" ++
      "  uint px_idx = ((k * 2654435761u + seed) % ntrials) * LITMUS_STRIDE;\n" ++
      "  uint py_idx = ((k * 40503u + seed * 7u + 13u) % ntrials) * LITMUS_STRIDE;\n" ++
      "  device atomic_uint* px = &x_buf[px_idx];\n  device atomic_uint* py = &y_buf[py_idx];\n" ++
      s!"{body}\n}\n"
    | .threadgroup =>
      header ++ s!"#define LITMUS_ACTORS {nActors}u\n{helpers}\n" ++
      s!"kernel void {kname}(\n" ++
      "    device atomic_uint* x_unused [[buffer(0)]],\n" ++
      "    device atomic_uint* y_unused [[buffer(1)]],\n" ++
      "    device uint* out_regs [[buffer(2)]],\n" ++
      s!"    {scratchParam}constant uint& ntrials [[buffer(4)]],\n" ++
      "    constant uint& seed [[buffer(5)]],\n" ++
      s!"    {scratchMaskParam}uint lid [[thread_position_in_threadgroup]],\n" ++
      "    uint tg [[threadgroup_position_in_grid]]) {\n" ++
      "  (void)x_unused; (void)y_unused;\n  uint k = tg;\n  if (k >= ntrials) { return; }\n" ++
      "  threadgroup atomic_uint tg_mem[64];\n" ++
      "  if (lid == 0u) { atomic_store_explicit(&tg_mem[0], 0u, memory_order_relaxed); atomic_store_explicit(&tg_mem[32], 0u, memory_order_relaxed); }\n" ++
      "  threadgroup_barrier(mem_flags::mem_threadgroup);\n" ++
      "  uint actor = lid >> 5u; uint lane = lid & 31u;\n" ++
      s!"  if (lane != 0u || actor >= LITMUS_ACTORS) \{\n{stress}\n  }\n" ++
      "  threadgroup atomic_uint* px = &tg_mem[0];\n  threadgroup atomic_uint* py = &tg_mem[32];\n" ++
      s!"{body}\n}\n"
  pure <| Json.mkObj [
    ("ok", .bool true),
    ("kernel_name", .str kname),
    ("num_actors", .num nActors),
    ("num_registers", .num nRegs),
    ("uses_scratch", .bool cacheThrash),
    ("weak_outcome_description", .str (litmusWeakDesc kind)),
    ("source", .str src)
  ]

/-! ## Master Dispatcher & Persistent Loop -/

/-- Complete self-discovery list of all supported `wavecheck` RPC operations across Waves 1–9. -/
def supportedOps : List String := [
  "ping",
  -- Wave 1
  "abi_layout", "alloc_mismatch", "fast_math_elision", "compiler_triangulate",
  "fc_triangulate", "msl_ub_lint", "partial_tg", "partial_tg_reduction", "metallib_audit",
  -- Wave 2
  "portability_check", "opt_trace_gate", "repair_hint", "chain_equiv", "batch_inv",
  -- Wave 3
  "fp_extract", "dual_ad", "cancel_cert", "fastmath_div", "blame_cert", "cross_framework",
  -- Wave 4
  "tile_mask_lint", "width_guard", "quant_format",
  -- Wave 5
  "remanence", "indirect_unwritten", "frame_ring", "mtl4_order", "arg_buf",
  "host_lifecycle", "fence_rules",
  -- Wave 6
  "mesh_state", "quad_uniform", "texel_race", "accel_order", "render_feedback",
  "iosurface_check", "sort_check", "algo_oracle", "frontier_lint", "alloc_ring", "cpu_ref_gate",
  -- Wave 7
  "spin_deadlock", "exec_budget", "non_term", "bar_uniform", "coll_contract",
  "tg_slice_alias", "determinism_cert", "guard_audit", "robustness_cert", "const_time",
  -- Wave 8
  "air_reduce", "wto_check", "multi_dim_bounds",
  -- Wave 9
  "litmus_gate", "litmus_kernel"
]

/-- Pure JSON request dispatcher for all non-IO Wave 1–9 operations. -/
def answerPure (j : Json) : Except String Json :=
  match jGet j "op" with
  | .str "ping" => pure <| okJson [("ops", jStrArr supportedOps)]
  -- Wave 1
  | .str "abi_layout" => handleAbiLayout j
  | .str "alloc_mismatch" => handleAllocMismatch j
  | .str "fast_math_elision" => handleFastMathElision j
  | .str "compiler_triangulate" => handleCompilerTriangulate j
  | .str "fc_triangulate" => handleFcTriangulate j
  | .str "msl_ub_lint" => handleMslUbLint j
  | .str "partial_tg" => handlePartialTg j
  | .str "partial_tg_reduction" => handlePartialTgReduction j
  -- Wave 2
  | .str "portability_check" => AIRLean.Verdict.PortabilityCheck.answerPortabilityCheck j
  | .str "opt_trace_gate" => AIRLean.Verdict.OptTraceGate.answerOptTraceGate j
  | .str "repair_hint" => AIRLean.Verdict.RepairHint.answerRepairHint j
  | .str "chain_equiv" => pure (AIRLean.Prove.ChainEquiv.verifyChainFusionCertJson j)
  | .str "batch_inv" => pure (AIRLean.Prove.BatchInv.checkBatchIndependentJson j)
  -- Wave 3
  | .str "fp_extract" => handleFpExtract j
  | .str "dual_ad" => handleDualAd j
  | .str "cancel_cert" => handleCancelCert j
  | .str "fastmath_div" => handleFastmathDiv j
  | .str "blame_cert" => handleBlameCert j
  | .str "cross_framework" => handleCrossFramework j
  -- Wave 4
  | .str "tile_mask_lint" => AIRLean.Verdict.TileMaskLint.answer j
  | .str "width_guard" => handleWidthGuard j
  | .str "quant_format" => handleQuantFormat j
  -- Wave 5
  | .str "remanence" => handleRemanence j
  | .str "indirect_unwritten" => handleIndirectUnwritten j
  | .str "frame_ring" => handleFrameRing j
  | .str "mtl4_order" => handleMtl4Order j
  | .str "arg_buf" => handleArgBuf j
  | .str "host_lifecycle" => handleHostLifecycle j
  | .str "fence_rules" => handleFenceRules j
  -- Wave 6
  | .str "mesh_state" => handleMeshState j
  | .str "quad_uniform" => handleQuadUniform j
  | .str "texel_race" => handleTexelRace j
  | .str "accel_order" => handleAccelOrder j
  | .str "render_feedback" => handleRenderFeedback j
  | .str "iosurface_check" => handleIosurfaceCheck j
  | .str "sort_check" => handleSortCheck j
  | .str "algo_oracle" => handleAlgoOracle j
  | .str "frontier_lint" => handleFrontierLint j
  | .str "alloc_ring" => handleAllocRing j
  | .str "cpu_ref_gate" => handleCpuRefGate j
  -- Wave 7
  | .str "spin_deadlock" => handleSpinDeadlock j
  | .str "exec_budget" => handleExecBudget j
  | .str "non_term" => handleNonTerm j
  | .str "bar_uniform" => handleBarUniform j
  | .str "coll_contract" => handleCollContract j
  | .str "tg_slice_alias" => handleTgSliceAlias j
  | .str "determinism_cert" => handleDeterminismCert j
  | .str "guard_audit" => handleGuardAudit j
  | .str "robustness_cert" => handleRobustnessCert j
  | .str "const_time" => handleConstTime j
  -- Wave 8
  | .str "air_reduce" => handleAirReduce j
  | .str "wto_check" => handleWtoCheck j
  | .str "multi_dim_bounds" => handleMultiDimBounds j
  -- Wave 9
  | .str "litmus_gate" => handleLitmusGate j
  | .str "litmus_kernel" => handleLitmusKernel j
  | .str op => throw s!"wavecheck: unknown op '{op}'"
  | op => throw s!"wavecheck: op must be a string, got {op.compress}"

/-- IO-capable dispatcher (handles `metallib_audit` file reading plus all pure ops). -/
def answerIO (j : Json) : IO Json := do
  match jGet j "op" with
  | .str "metallib_audit" =>
    match jStr? j "path" with
    | some path => auditMetallibPath path (jStr? j "text")
    | none => pure (errJson "metallib_audit: missing string 'path'")
  | _ =>
    pure (match answerPure j with | .ok a => a | .error e => errJson e)

/-- Persistent newline-delimited JSON-RPC loop (zero `partial def`). -/
def main : IO UInt32 :=
  runJsonLoopIO answerIO (onParseErr := notJsonErr)

end AIRLean.Cmd.WaveCheck
