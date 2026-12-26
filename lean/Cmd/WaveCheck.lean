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

/-! # Persistent Compiled Native JSON-RPC Dispatcher (`airlean-bin wavecheck`)
Dispatches all Wave 1–9 Lean decision, audit, extraction, reduction, and kernel-generation ops. -/

namespace AIRLean.Cmd.WaveCheck

open Lean AIRLean.JsonUtil
open AIRLean.Cmd.JsonRpc (errJson notJsonErr okJson runJsonLoopIO)

/-! ## Common JSON & Enum Helpers -/

private def expect {α : Type} (p : Json → Option α) (ty : String) (v : Json) : Except String α :=
  match p v with | some x => pure x | none => throw s!"expected {ty}, got {v.compress}"

private def optF {α : Type} (p : Json → Option α) (ty : String) (j : Json) (k : String) :
    Except String (Option α) :=
  match jGet j k with | .null => pure none | v => some <$> expect p ty v

private def fldD {α : Type} (p : Json → Option α) (ty : String) (j : Json) (k : String) (d : α) :
    Except String α :=
  (·.getD d) <$> optF p ty j k

private def optSub {α : Type} (j : Json) (k : String) (p : Json → Except String α) :
    Except String (Option α) :=
  match jGet j k with | .null => pure none | v => some <$> p v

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
private def arrField (j : Json) (k : String) : Except String (List Json) := fldD asArr? "array" j k []
private def listField {α : Type} (p : Json → Except String α) (j : Json) (k : String) :
    Except String (List α) := do (← arrField j k).mapM p
private def natListField := listField parseNat
private def intListField := listField parseInt
private def boolListField := listField parseBool
private def strListField := listField parseStr

private def parsePairList {α β : Type} (msg : String) (pa : Json → Except String α)
    (pb : Json → Except String β) (j : Json) (k : String) : Except String (List (α × β)) :=
  listField (fun | .arr #[a, b] => do pure (← pa a, ← pb b) | _ => throw msg) j k

private def parseTripleList {α β γ : Type} (msg : String) (pa : Json → Except String α)
    (pb : Json → Except String β) (pc : Json → Except String γ) (j : Json) (k : String) :
    Except String (List (α × β × γ)) :=
  listField (fun | .arr #[a, b, c] => do pure (← pa a, ← pb b, ← pc c) | _ => throw msg) j k

private def parseEnum {α : Type} (errPrefix : String) (tbl : List (String × α)) (s : String) :
    Except String α :=
  match tbl.lookup s with | some v => pure v | none => throw s!"{errPrefix} '{s}'"

private def parseEnumD {α : Type} (errPrefix : String) (tbl : List (String × α))
    (j : Json) (k d : String) : Except String α := do
  parseEnum errPrefix tbl (← strD j k d)

private def parseEnumReq {α : Type} (errPrefix : String) (tbl : List (String × α))
    (j : Json) (k : String) : Except String α := do
  parseEnum errPrefix tbl (← reqStr j k)

private def enumStr {α : Type} [BEq α] (tbl : List (String × α)) (v : α) : String :=
  (tbl.find? (·.2 == v)).map (·.1) |>.getD ""

private def parseModuleOrThrow (ctx txt : String) : Except String AIRLean.IR.Module :=
  (AIRLean.IR.Parse.parseModule txt.toUTF8).mapError fun e => s!"{ctx}line {e.line}: {e.msg}"

private def arrMap {α : Type} (toJ : α → Json) (xs : List α) : Json := .arr (xs.map toJ).toArray
private def kindObj (k : String) (fs : List (String × Json) := []) : Json := Json.mkObj (("kind", .str k) :: fs)
private def defObj (k : String) (fs : List (String × Json)) : Json :=
  Json.mkObj ([("kind", .str k)] ++ fs ++ [("tier", .str "definite")])
private def ruleDefObj (r : String) (fs : List (String × Json)) : Json :=
  Json.mkObj ([("rule", .str r)] ++ fs ++ [("tier", .str "definite")])
private def findingsObj {α : Type} (toJ : α → Json) (fs : List α) : Json :=
  Json.mkObj [("ok", .bool fs.isEmpty), ("findings", arrMap toJ fs)]
private def optWitnessObj : Option Json → Json
  | none => okJson [("witness", .null)]
  | some w => Json.mkObj [("ok", .bool false), ("witness", w)]

private def parseRat : Json → Except String Rat
  | .num n => pure ((n.mantissa : Rat) / ((10 ^ n.exponent : Nat) : Rat))
  | .arr #[a, b] => do
    let num ← parseInt a; let den ← parseNat b
    if den == 0 then throw "rational denominator cannot be 0"
    pure (mkRat num den)
  | j@(.obj _) => do
    let num ← reqInt j "num"; let den ← natD j "den" 1
    if den == 0 then throw "rational denominator cannot be 0"
    pure (mkRat num den)
  | other => throw s!"expected rational (number, [num, den], or obj), got {other.compress}"

private def ratToJson (q : Rat) : Json := Json.mkObj [("num", .num q.num), ("den", .num q.den)]

private def parseDy : Json → Except String AIRLean.Prove.Dy
  | j@(.obj _) => do pure { m := ← reqInt j "m", e := ← intD j "e" 0 }
  | .arr #[a, b] => do pure { m := ← parseInt a, e := ← parseInt b }
  | j@(.num n) =>
    if n.exponent == 0 then pure { m := n.mantissa, e := 0 }
    else throw s!"expected dyadic obj, [m, e], or integer, got {j.compress}"
  | other => throw s!"expected dyadic, got {other.compress}"

private def dyToJson (d : AIRLean.Prove.Dy) : Json := Json.mkObj [("m", .num d.m), ("e", .num d.e)]

private def parseDyEst (j : Json) : Except String AIRLean.Prove.DyEst := do
  let optDy (ks : List String) := (jFirst? j ks).elim (pure AIRLean.Prove.Dy.zero) parseDy
  pure { lo := ← parseDy (jGet j "lo"), hi := ← parseDy (jGet j "hi"),
         absErr := ← optDy ["abs_err", "absErr"], relErr := ← optDy ["rel_err", "relErr"] }

private def dyEstToJson (e : AIRLean.Prove.DyEst) : Json :=
  Json.mkObj [("lo", dyToJson e.lo), ("hi", dyToJson e.hi),
    ("abs_err", dyToJson e.absErr), ("rel_err", dyToJson e.relErr)]

private def fkindTable : List (String × AIRLean.IR.FKind) :=
  [("half", .half), ("f16", .half), ("fp16", .half), ("float16", .half),
   ("bfloat", .bfloat), ("bf16", .bfloat), ("bfloat16", .bfloat),
   ("float", .float), ("f32", .float), ("fp32", .float), ("float32", .float),
   ("double", .double), ("f64", .double), ("fp64", .double), ("float64", .double)]

private def parseFKind : String → Except String AIRLean.IR.FKind := parseEnum "unknown float format" fkindTable

private def fcmpTable : List (String × AIRLean.IR.FCmp) :=
  [AIRLean.IR.FCmp.false, .oeq, .ogt, .oge, .olt, .ole, .one, .ord,
   .ueq, .ugt, .uge, .ult, .ule, .une, .uno, .true].map fun p => (AIRLean.IR.Dump.fcmp p, p)

private def parseFCmp : String → Except String AIRLean.IR.FCmp := parseEnum "unknown fcmp predicate" fcmpTable

private def apiTierStr : AIRLean.ApiRules.Tier → String
  | .none => "none" | .suspect => "suspect" | .definite => "definite"

private def hazardTierStr : AIRLean.HazardRules.Tier → String
  | .none => "none" | .suspect => "suspect" | .definite => "definite" | .confirmed => "confirmed"

private def parseIvs : Json → Except String AIRLean.Hazard.Ivs.Ivs
  | .null => pure []
  | .arr a => a.toList.mapM fun
      | .arr #[loJ, hiJ] => do pure (← parseNat loJ, ← parseNat hiJ)
      | item@(.obj _) => do pure (← reqNat item "lo", ← reqNat item "hi")
      | v => throw s!"expected interval [lo, hi], got {v.compress}"
  | v => throw s!"expected interval list, got {v.compress}"

private def parseBufRange (j : Json) : Except String AIRLean.HeapAlias.BufRange := do
  pure { uid := ← reqNat j "uid", heapUid := ← natD j "heap_uid" 0, heapType := ← natD j "heap_type" 0,
         addr := ← natD j "addr" 0, heapOff := ← natD j "heap_off" 0, len := ← reqNat j "len",
         aliasable := ← boolD j "aliasable" true, untracked := ← boolD j "untracked" false }

private def printModuleText (m : AIRLean.IR.Module) : String :=
  let (_, lines) :=
    (AIRLean.IR.Print.module (m := StateM (Array String)) m (fun chunk => modify (· ++ chunk))).run #[]
  String.intercalate "\n" lines.toList

/-! ## Wave 1 Handlers -/

private def parseHostField (j : Json) : Except String AIRLean.Verdict.AbiLayout.HostField := do
  pure { name := ← strD j "name" "", offset := ← reqNat j "offset", size := ← reqNat j "size",
         align := ← natD j "align" 1, isDead := ← (jFirst? j ["isDead", "is_dead"]).elim (pure false) parseBool }

private def parseHostStruct (j : Json) : Except String AIRLean.Verdict.AbiLayout.HostStruct := do
  let size ← reqNat j "size"
  pure { name := ← strD j "name" "", fields := ← listField parseHostField j "fields",
         size, align := ← natD j "align" 1, stride := ← natD j "stride" size }

private def parseAirField (j : Json) : Except String AIRLean.Verdict.AbiLayout.AirFieldLayout := do
  let size ← reqNat j "size"
  pure { index := ← natD j "index" 0, offset := ← reqNat j "offset", size,
         align := ← natD j "align" 1, alloc := ← natD j "alloc" size }

private def parseAirStruct (j : Json) : Except String AIRLean.Verdict.AbiLayout.AirStructLayout := do
  let size ← reqNat j "size"
  pure { name := ← strD j "name" "", fields := ← listField parseAirField j "fields", size,
         align := ← natD j "align" 1, alloc := ← natD j "alloc" size, packed := ← boolD j "packed" false }

private def abiMismatchToJson : AIRLean.Verdict.AbiLayout.AbiMismatch → Json
  | .fieldOffsetDrift fn idx ho ao => defObj "field-offset-drift"
      [("field_name", .str fn), ("field_index", .num idx), ("host_offset", .num ho), ("air_offset", .num ao)]
  | .strideSkew sn hs as_ => defObj "stride-skew" [("struct_name", .str sn), ("host_stride", .num hs), ("air_stride", .num as_)]
  | .sizeMismatch fn idx hs as_ => defObj "size-mismatch"
      [("field_name", .str fn), ("field_index", .num idx), ("host_size", .num hs), ("air_size", .num as_)]
  | .alignMismatch fn idx ha aa => defObj "align-mismatch"
      [("field_name", .str fn), ("field_index", .num idx), ("host_align", .num ha), ("air_align", .num aa)]

private def handleAbiLayout (j : Json) : Except String Json := do
  let ms := AIRLean.Verdict.AbiLayout.checkStructAbi (← parseHostStruct (jGet j "host")) (← parseAirStruct (jGet j "air"))
  pure <| Json.mkObj [("ok", .bool ms.isEmpty), ("tier", .str (if ms.isEmpty then "none" else "definite")),
    ("mismatches", arrMap abiMismatchToJson ms)]

private def allocFindingToJson : AIRLean.Api.AllocMismatch.AllocFinding → Json
  | .extentOverflow b req alloc => defObj "extent-overflow"
      [("buffer", .str b), ("required_bytes", .num req), ("alloc_bytes", .num alloc)]
  | .indirectRangeOob b endB alloc => defObj "indirect-range-oob"
      [("buffer", .str b), ("end_byte", .num endB), ("alloc_bytes", .num alloc)]
  | .wrap32HostAlloc b tr wr alloc => defObj "wrap32-host-alloc"
      [("buffer", .str b), ("true_bytes", .num tr), ("wrapped_bytes", .num wr), ("alloc_bytes", .num alloc)]

private def handleAllocMismatch (j : Json) : Except String Json := do
  let bufferName ← strD j "buffer_name" (← strD j "buffer" "buf0")
  let allocBytes ← reqNat j "alloc_bytes"; let offset ← natD j "offset" 0
  let elemSize ← natD j "elem_size" 1; let count ← natD j "count" 0; let staticExtent ← natD j "static_extent" 0
  let req : AIRLean.Api.AllocMismatch.AllocCheckReq := { bufferName, allocBytes, offset, elemSize, count, staticExtent }
  let findings := match ← strD j "mode" "all" with
    | "extent" => (AIRLean.Api.AllocMismatch.checkAllocExtent req).toList
    | "indirect" => (AIRLean.Api.AllocMismatch.checkIndirectRange bufferName allocBytes offset elemSize count).toList
    | "wrap32" => (AIRLean.Api.AllocMismatch.detectWrap32 bufferName allocBytes elemSize count).toList
    | _ => AIRLean.Api.AllocMismatch.checkAll req
  pure <| Json.mkObj [("ok", .bool findings.isEmpty), ("tier", .str (if findings.isEmpty then "none" else "definite")),
    ("required_extent", .num (AIRLean.Api.AllocMismatch.requiredExtent offset elemSize count staticExtent)),
    ("findings", arrMap allocFindingToJson findings)]

private def guardKindTable : List (String × AIRLean.Verdict.FastMathElision.GuardKind) :=
  [("isnan", .isnanCheck), ("isnanCheck", .isnanCheck), ("isinf", .isinfCheck), ("isinfCheck", .isinfCheck),
   ("isfinite", .isfiniteCheck), ("isfiniteCheck", .isfiniteCheck), ("signed_zero", .signedZeroCheck),
   ("signedZeroCheck", .signedZeroCheck), ("abs_pos", .absPosCheck), ("absPosCheck", .absPosCheck)]

private def foldedTable : List (String × AIRLean.Verdict.FastMathElision.FoldedResult) :=
  [("preserved", .preserved), ("", .preserved), ("folded_false", .foldedFalse), ("foldedFalse", .foldedFalse),
   ("folded_true", .foldedTrue), ("foldedTrue", .foldedTrue)]

private def mathModeTable : List (String × AIRLean.Verdict.FastMathElision.CompileMathMode) :=
  [("strict", .strictIEEE), ("strict_ieee", .strictIEEE), ("strictIEEE", .strictIEEE),
   ("fast", .fastMath), ("fast_math", .fastMath), ("fastMath", .fastMath)]

private def parseFcmpSite (j : Json) : Except String AIRLean.Verdict.FastMathElision.FcmpSite := do
  pure { fnName := ← strD j "fn_name" (← strD j "function" ""), line := ← natD j "line" 0,
         pred := ← parseFCmp (← strD j "pred" "uno"), flags := ← strListField j "flags",
         guardKind := ← parseEnumD "unknown guard_kind" guardKindTable j "guard_kind" "isnan",
         selfCompare := ← boolD j "self_compare" false,
         folded := ← parseEnumD "unknown folded" foldedTable j "folded" "preserved" }

private def handleFastMathElision (j : Json) : Except String Json := do
  let loadSide (txtKey objKey : String) (defaultMode : AIRLean.Verdict.FastMathElision.CompileMathMode) :
      Except String AIRLean.Verdict.FastMathElision.MathSummary :=
    match jGet j txtKey with
    | .str txt => (AIRLean.Verdict.FastMathElision.extractMathSummary · defaultMode) <$>
        parseModuleOrThrow s!"{txtKey} parse error " txt
    | _ => do
      let oj := jGet j objKey
      let mStr ← strD oj "mode" ""
      let mode ← if mStr.isEmpty then pure defaultMode else parseEnum "unknown math mode" mathModeTable mStr
      pure { mode, sites := ← listField parseFcmpSite oj "sites" }
  let fs := AIRLean.Verdict.FastMathElision.checkFastMathElision
    (← loadSide "strict_text" "strict" .strictIEEE) (← loadSide "fast_text" "fast" .fastMath)
  pure <| findingsObj (fun f => Json.mkObj [
    ("function", .str f.fnName), ("line", .num f.line),
    ("guard_kind", .str (enumStr guardKindTable f.guardKind)),
    ("strict_pred", .str (AIRLean.IR.Dump.fcmp f.strictPred)), ("reason", .str f.reason),
    ("is_definite", .bool f.isDefinite), ("tier", .str (if f.isDefinite then "definite" else "suspect"))]) fs

private def runTriangulate (k1 k2 : String)
    (decide : AIRLean.Verdict.CompilerTriangulate.TriangulatePrecond → String → String → String →
      AIRLean.Verdict.CompilerTriangulate.TriangulateVerdict)
    (miscompile : AIRLean.Verdict.CompilerTriangulate.TriangulateVerdict) (j : Json) : Except String Json := do
  let src := match jGet j "precond" with | .null => j | p => p
  let precond : AIRLean.Verdict.CompilerTriangulate.TriangulatePrecond := {
    taintFree := ← boolD src "taint_free" true, ubFree := ← boolD src "ub_free" true,
    deterministic3x := ← boolD src "deterministic_3x" true, exactOutput := ← boolD src "exact_output" true }
  let v := decide precond (← reqStr j "lean_hash") (← reqStr j k1) (← reqStr j k2)
  pure <| Json.mkObj [("verdict", .str v.toString), ("precond_ok", .bool precond.ok), ("is_miscompile", .bool (v == miscompile))]

private def mslUbFindingToJson : AIRLean.Verdict.MslUbLint.MslUbFinding → Json
  | f@(.clampInvertedBounds fn line) => ruleDefObj f.ruleId [("function", .str fn), ("line", .num line)]
  | f@(.smoothstepInvertedEdges fn line) => ruleDefObj f.ruleId [("function", .str fn), ("line", .num line)]
  | f@(.vectorLaneOob fn line w lane) =>
      ruleDefObj f.ruleId [("function", .str fn), ("line", .num line), ("width", .num w), ("lane_idx", .num lane)]
  | f@(.gridAttrTruncation fn bits maxDim) =>
      ruleDefObj f.ruleId [("function", .str fn), ("attr_bits", .num bits), ("max_grid_dim", .num maxDim)]
  | f@(.constantAddrspace64k sym sz) => ruleDefObj f.ruleId [("symbol", .str sym), ("byte_size", .num sz)]
  | f@(.mul24Truncation fn line signed lhs rhs) => ruleDefObj f.ruleId
      [("function", .str fn), ("line", .num line), ("is_signed", .bool signed), ("lhs", .num lhs), ("rhs", .num rhs)]
  | f@(.recursiveCallCycle entry path) => ruleDefObj f.ruleId [("entry", .str entry), ("cycle_path", jStrArr path)]

private def scanModuleUb (m : AIRLean.IR.Module) : List AIRLean.Verdict.MslUbLint.MslUbFinding :=
  AIRLean.Verdict.MslUbLint.scanVectorLaneOob m ++
  AIRLean.Verdict.MslUbLint.scanModuleConstantAddrspace m ++
  AIRLean.Verdict.MslUbLint.findRecursiveCycles (AIRLean.Verdict.MslUbLint.extractCallGraph m)

private def handleMslUbLint (j : Json) : Except String Json := do
  let fnName ← strD j "function" ""; let line ← natD j "line" 0
  let findings : List AIRLean.Verdict.MslUbLint.MslUbFinding ← match ← strD j "check" "module" with
    | "clamp" =>
      if jGet j "lo_bits" != .null then
        pure (AIRLean.Verdict.MslUbLint.checkClampF32 fnName line (← reqNat j "lo_bits") (← reqNat j "hi_bits")).toList
      else pure (AIRLean.Verdict.MslUbLint.checkClampInt fnName line (← reqInt j "lo") (← reqInt j "hi")).toList
    | "smoothstep" =>
      if jGet j "edge0_bits" != .null then
        pure (AIRLean.Verdict.MslUbLint.checkSmoothstepF32 fnName line (← reqNat j "edge0_bits") (← reqNat j "edge1_bits")).toList
      else pure (AIRLean.Verdict.MslUbLint.checkSmoothstepInt fnName line (← reqInt j "edge0") (← reqInt j "edge1")).toList
    | "vector_lane" => pure (AIRLean.Verdict.MslUbLint.checkVectorLaneOob fnName line (← reqNat j "width") (← reqNat j "lane_idx")).toList
    | "grid_trunc" => pure (AIRLean.Verdict.MslUbLint.checkGridAttrTruncation fnName (← natD j "attr_bits" 16)
        (← reqNat j "grid_x") (← natD j "grid_y" 1) (← natD j "grid_z" 1)).toList
    | "const64k" => pure (AIRLean.Verdict.MslUbLint.checkConstantAddrspace64k (← strD j "symbol" fnName)
        (← natD j "addr_space" 2) (← reqNat j "byte_size")).toList
    | "mul24" => pure (AIRLean.Verdict.MslUbLint.checkMul24Truncation fnName line
        (← boolD j "is_signed" true) (← reqInt j "lhs") (← reqInt j "rhs")).toList
    | "call_cycle" =>
      let cg ← listField (fun item => do pure (← reqStr item "caller", ← strListField item "callees")) j "call_graph"
      match ← optStrField j "start" with
      | some start => pure (AIRLean.Verdict.MslUbLint.findCallCycleFrom cg start).toList
      | none => pure (AIRLean.Verdict.MslUbLint.findRecursiveCycles cg)
    | "module" => scanModuleUb <$> parseModuleOrThrow "parse error " (← reqStr j "text")
    | other => throw s!"msl_ub_lint: unknown check '{other}'"
  pure <| findingsObj mslUbFindingToJson findings

private def handlePartialTg (j : Json) : Except String Json := do
  let q : AIRLean.Symb.PartialTg.PartialTgQuery := {
    grid := ← reqNat j "grid", tpt := ← reqNat j "tpt", bufElems := ← reqNat j "buf_elems",
    hasGuard := ← boolD j "has_guard" false, isThreadgroups := ← boolD j "is_threadgroups" true }
  let wit := AIRLean.Symb.PartialTg.checkPartialTg q
  pure <| Json.mkObj [
    ("ok", .bool wit.isNone), ("total_threads", .num q.totalThreads),
    ("edge_tg_active", .num (AIRLean.Symb.PartialTg.edgeTgActiveCount q.totalThreads q.tpt)),
    ("has_partial_edge_tg", .bool (AIRLean.Symb.PartialTg.hasPartialEdgeTg q.totalThreads q.tpt)),
    ("witness", jOpt (fun w => Json.mkObj [("tg_id", .num w.tgId), ("tid_in_tg", .num w.tidInTg),
      ("gid", .num w.gid), ("buf_elems", .num w.bufElems)]) wit)]

private def redScopeTable : List (String × AIRLean.Check.PartialTgReduction.ReductionScope) :=
  [("thread", .threadLevel), ("threadLevel", .threadLevel), ("simdgroup", .simdgroupLevel), ("simdgroupLevel", .simdgroupLevel)]

private def handlePartialTgReduction (j : Json) : Except String Json := do
  let leadsJson ← match jGet j "text" with
    | .str txt =>
      let m ← parseModuleOrThrow "parse error " txt
      pure <| (AIRLean.Check.PartialTgReduction.findPartialTgRedLeads m).map fun ld => Json.mkObj [
        ("function", .str ld.fnName), ("store_line", .num ld.storeLine),
        ("barrier_line", .num ld.barrierLine), ("load_line", .num ld.loadLine)]
    | _ => pure []
  let witJson ← if jGet j "dispatch_tg_size" != .null then do
      let cfg : AIRLean.Check.PartialTgReduction.PartialTgRedConfig := {
        kernel := ← strD j "kernel" "", scope := ← parseEnumD "unknown scope" redScopeTable j "scope" "thread",
        dispatchTgSize := ← reqNat j "dispatch_tg_size", actualTgSize := ← reqNat j "actual_tg_size",
        simdWidth := ← natD j "simd_width" 32, readSlots := ← reqNat j "read_slots",
        zeroInitTail := ← boolD j "zero_init_tail" false }
      pure <| jOpt (fun w => Json.mkObj [
        ("kernel", .str w.kernel), ("scope", .str (enumStr redScopeTable w.scope)),
        ("uninit_slot", .num w.uninitSlot), ("written_slots", .num w.writtenSlots),
        ("read_slots", .num w.readSlots), ("dispatch_slots", .num w.dispatchSlots)])
        (AIRLean.Check.PartialTgReduction.verifyPartialTgRedWitness cfg)
    else pure .null
  pure <| Json.mkObj [("ok", .bool (witJson == .null)), ("leads", .arr leadsJson.toArray), ("witness", witJson)]

private def frontierLeadFields (ld : AIRLean.Verdict.FrontierLint.FrontierLead) : List (String × Json) := [
  ("kind", .str ld.kind), ("tier", .str (match ld.tier with | .suspect => "suspect" | .definite => "definite")),
  ("function", .str ld.function), ("atomic_line", .num ld.atomicLine),
  ("store_line", .num ld.storeLine), ("slot_reg", .str ld.slotReg)]

private def lintModuleAll (m : AIRLean.IR.Module) : List Json :=
  let cas := (AIRLean.Verdict.Lint.findings m).map fun f => Json.mkObj [
    ("source", .str "float-cas-lint"), ("tier", .str "definite"), ("function", .str f.function),
    ("line", .num f.line), ("predicate", .str (AIRLean.IR.Dump.fcmp f.pred)), ("cmpxchg_line", .num f.cmpxchgLine)]
  let ub := (scanModuleUb m).map mslUbFindingToJson
  let tile := (AIRLean.Verdict.TileMaskLint.leads m none).flatMap fun (fn, ls) =>
    ls.map fun x => Json.mkObj [("source", .str "tile-mask-lint"), ("function", .str fn),
      ("line", .num x.line), ("rule", .str x.rule), ("tier", .str x.tier)]
  let front := (AIRLean.Verdict.FrontierLint.lintModule m).map fun ld =>
    Json.mkObj (("source", .str "frontier-lint") :: frontierLeadFields ld)
  cas ++ ub ++ tile ++ front

/-- Audit a `.metallib` file directly in pure Lean 4: container integrity, SHA-256 verification,
bitcode lifting via `BitcodeLift`, and static IR lints. -/
def auditMetallibPath (path : String) (extraLlText? : Option String := none) : IO Json := do
  let mkIssue (code msg : String) (fn? : Option String := none) : Json :=
    Json.mkObj ([("code", .str code)] ++ jOptField "function" .str fn? ++ [("message", .str msg)])
  let failPath (code msg : String) (err : String := msg) : Json :=
    Json.mkObj [("ok", .bool false), ("path", .str path),
      ("integrity_issues", .arr #[mkIssue code msg]), ("error", .str err)]
  let bytes ← try IO.FS.readBinFile path catch e =>
    return Json.mkObj [("ok", .bool false), ("path", .str path), ("error", .str s!"cannot read metallib file: {e}")]
  if !AIRLean.IR.Metallib.hasMagic bytes then
    return failPath "metallib-invalid-magic" "file does not start with MTLB magic" "invalid metallib magic (expected MTLB)"
  match AIRLean.IR.Metallib.parseMetallib bytes with
  | .error e => return failPath "metallib-parse-error" e
  | .ok lib =>
    let uniqueOk := AIRLean.IR.Metallib.hasUniqueNames lib
    let hashesOk := AIRLean.IR.Metallib.verifyAllHashes lib
    let mut issues : Array Json := #[]
    if !uniqueOk then issues := issues.push (mkIssue "metallib-duplicate-names" "metallib contains duplicate function names")
    if !hashesOk then issues := issues.push (mkIssue "metallib-hash-mismatch" "one or more bitcode slices failed MTLB SHA-256 verification")
    let mut fnEntries : Array Json := #[]; let mut allFindings : Array Json := #[]; let mut liftedCount : Nat := 0
    for fn in lib.functions do
      if fn.bcSize == 0 then
        issues := issues.push (mkIssue "metallib-empty-bitcode" s!"function '{fn.name}' has empty bitcode slice" (some fn.name))
      if fn.hashVerified == some false then
        issues := issues.push (mkIssue "metallib-hash-mismatch" s!"SHA-256 mismatch for '{fn.name}'" (some fn.name))
      let liftStatus : Json ← match AIRLean.IR.BitcodeLift.liftBitcode fn.bitcode with
        | .ok liftedMod =>
          let fs := lintModuleAll liftedMod
          liftedCount := liftedCount + 1; allFindings := allFindings ++ fs.toArray
          pure (Json.mkObj [("lifted", .bool true), ("findings_count", .num fs.length)])
        | .error msg => pure (Json.mkObj [("lifted", .bool false), ("lift_note", .str msg)])
      fnEntries := fnEntries.push <| Json.mkObj [
        ("name", .str fn.name), ("kind", .str fn.kind.toString), ("bc_offset", .num fn.bcOffset),
        ("bc_size", .num fn.bcSize), ("sha256", .str fn.sha256Hex),
        ("hash_verified", jOptBool fn.hashVerified), ("lift", liftStatus)]
    if let some llText := extraLlText? then
      match parseModuleOrThrow "" llText with
      | .ok m => allFindings := allFindings ++ (lintModuleAll m).toArray
      | .error e => issues := issues.push (mkIssue "ll-parse-error" e)
    let h := lib.header
    return Json.mkObj [
      ("ok", .bool (issues.isEmpty && uniqueOk && hashesOk)), ("path", .str path),
      ("format", .str "metallib"), ("magic", .str "MTLB"),
      ("version", .str s!"{h.versionMajor.toNat}.{h.versionMinor.toNat}"), ("file_size", .num h.fileSize),
      ("unique_names", .bool uniqueOk), ("all_hashes_verified", .bool hashesOk),
      ("function_count", .num lib.functions.length), ("lifted_count", .num liftedCount),
      ("functions", .arr fnEntries), ("integrity_issues", .arr issues), ("findings", .arr allFindings)]

/-! ## Wave 3 Handlers -/

private def fpExprExtToJsonAux : Nat → AIRLean.Prove.FpExtract.FpExprExt → Json
  | 0, _ => .str "<depth-limit>"
  | fuel + 1, e =>
    let fk := AIRLean.IR.Dump.fkind
    let rec' := fpExprExtToJsonAux fuel
    let opObj (op : String) (f : AIRLean.IR.FKind) (fs : List (String × Json)) :=
      Json.mkObj ([("op", .str op), ("fmt", .str (fk f))] ++ fs)
    let castObj (op : String) (s d : AIRLean.IR.FKind) (a : AIRLean.Prove.FpExtract.FpExprExt) :=
      Json.mkObj [("op", .str op), ("src", .str (fk s)), ("dst", .str (fk d)), ("a", rec' a)]
    match e with
    | .var name f => Json.mkObj [("op", .str "var"), ("name", .str name), ("fmt", .str (fk f))]
    | .const v f => Json.mkObj [("op", .str "const"), ("val", dyToJson v), ("fmt", .str (fk f))]
    | .neg f a => opObj "neg" f [("a", rec' a)]
    | .fpext s d a => castObj "fpext" s d a
    | .fptrunc s d a => castObj "fptrunc" s d a
    | .add f a b => opObj "add" f [("a", rec' a), ("b", rec' b)]
    | .sub f a b => opObj "sub" f [("a", rec' a), ("b", rec' b)]
    | .mul f a b => opObj "mul" f [("a", rec' a), ("b", rec' b)]
    | .div f a b => opObj "div" f [("a", rec' a), ("b", rec' b)]
    | .fma f a b c => opObj "fma" f [("a", rec' a), ("b", rec' b), ("c", rec' c)]
    | .sqrt f a => opObj "sqrt" f [("a", rec' a)]
    | .reduceSum f ts => opObj "reduce_sum" f [("terms", arrMap rec' ts)]
    | .loopAccum f init bs => opObj "loop_accum" f [("init", rec' init), ("body_terms", arrMap rec' bs)]

private def handleFpExtract (j : Json) : Except String Json := do
  let m ← parseModuleOrThrow "fp_extract parse error " (← reqStr j "text")
  let fn ← match ← optStrField j "function" with
    | some name => (m.functions.find? (·.name == name)).elim (throw s!"fp_extract: function '{name}' not found") pure
    | none => (m.functions.find? (!·.isDecl)).elim (throw "fp_extract: module has no defined functions") pure
  let target ← reqStr j "target"
  let targetFk ← parseFKind (← strD j "format" "float")
  let ftz ← boolD j "ftz" false
  let expr ← AIRLean.Prove.FpExtract.extractFpExpr fn target targetFk [] (← natD j "fuel" 256)
  let estJson ← match jGet j "box" with
    | .null => pure .null
    | .arr entries =>
      let box ← entries.toList.mapM fun item => do
        pure (← reqStr item "name", ({ lo := ← parseDy (jGet item "lo"), hi := ← parseDy (jGet item "hi") } : AIRLean.Prove.FpCert.DyInterval))
      pure <| jOpt dyEstToJson (AIRLean.Prove.FpExtract.evalEstExt? ftz box expr)
    | v => throw s!"fp_extract: box must be an array, got {v.compress}"
  pure <| okJson [("function", .str fn.name), ("target", .str target), ("format", .str (AIRLean.IR.Dump.fkind targetFk)),
    ("acyclic", .bool (AIRLean.Prove.FpExtract.isCfgAcyclic fn)), ("expr", fpExprExtToJsonAux 64 expr), ("bound", estJson)]

private def parseAdExprFuel : Nat → Json → Except String AIRLean.Prove.DualAd.AdExpr
  | 0, _ => throw "dual_ad: expression depth limit exceeded"
  | fuel + 1, j => do
    let rec' (k : String) := parseAdExprFuel fuel (jGet j k)
    let idOps : List (String × (Nat → AIRLean.Prove.DualAd.AdExpr)) :=
      [("var", .var), ("dvar", .dvar), ("cotan", .cotan), ("param", .param)]
    let unOps : List (String × (AIRLean.Prove.DualAd.AdExpr → AIRLean.Prove.DualAd.AdExpr)) :=
      [("neg", .neg), ("inv", .inv), ("exp", .exp), ("rsqrt", .rsqrt)]
    let binOps : List (String × (AIRLean.Prove.DualAd.AdExpr → AIRLean.Prove.DualAd.AdExpr → AIRLean.Prove.DualAd.AdExpr)) :=
      [("add", .add), ("sub", .sub), ("mul", .mul)]
    let op ← reqStr j "op"
    if let some f := idOps.lookup op then f <$> reqNat j "id"
    else if let some f := unOps.lookup op then f <$> rec' "a"
    else if let some f := binOps.lookup op then f <$> rec' "a" <*> rec' "b"
    else match op with
      | "const" => .const <$> parseRat (jGet j "val")
      | "scale" => .scale <$> parseRat (jGet j "c") <*> rec' "a"
      | "fma" => .fma <$> rec' "a" <*> rec' "b" <*> rec' "c"
      | "fold_sum" => .foldSum <$> listField (parseAdExprFuel fuel) j "xs"
      | other => throw s!"dual_ad: unknown AdExpr op '{other}'"

private def dualAdPresets : List (String × (List AIRLean.Prove.DualAd.AdExpr × List AIRLean.Prove.DualAd.AdExpr)) :=
  [("linear", (AIRLean.Prove.DualAd.linearFwd, AIRLean.Prove.DualAd.linearBwd)),
   ("quadratic", (AIRLean.Prove.DualAd.quadraticFwd, AIRLean.Prove.DualAd.quadraticBwd)),
   ("rmsnorm", (AIRLean.Prove.DualAd.rmsnormFwd, AIRLean.Prove.DualAd.rmsnormBwd)),
   ("rmsnorm_buggy", (AIRLean.Prove.DualAd.rmsnormFwd, AIRLean.Prove.DualAd.rmsnormBwdBuggy)),
   ("swiglu", (AIRLean.Prove.DualAd.swigluFwd, AIRLean.Prove.DualAd.swigluBwd)),
   ("softmax", (AIRLean.Prove.DualAd.softmaxFwd, AIRLean.Prove.DualAd.softmaxBwd))]

private def handleDualAd (j : Json) : Except String Json := do
  let (fwd, bwd) ← match ← optStrField j "preset" with
    | some p => parseEnum "dual_ad: unknown preset" dualAdPresets p
    | none => pure (← listField (parseAdExprFuel 128) j "fwd", ← listField (parseAdExprFuel 128) j "bwd")
  let eq := AIRLean.Prove.DualAd.checkAdjointEquiv fwd bwd
  pure <| Json.mkObj [("ok", .bool eq), ("adjoint_equiv", .bool eq), ("fwd_len", .num fwd.length), ("bwd_len", .num bwd.length)]

private def handleCancelCert (j : Json) : Except String Json := do
  match ← strD j "kind" "cancel" with
  | "cancel" =>
    let valid := AIRLean.Nan.CancelCert.checkCancelWitness {
      format := ← parseFKind (← strD j "format" "float"), a := ← parseRat (jGet j "a"),
      b := ← parseRat (jGet j "b"), k := ← reqNat j "k",
      got := ← optSub j "got" parseRat, tol := ← optSub j "tol" parseRat }
    pure <| kindObj "cancel" [("valid", .bool valid)]
  | "absorption" =>
    let valid := AIRLean.Nan.CancelCert.checkAbsorptionWitness {
      format := ← parseFKind (← strD j "format" "float"), a := ← parseRat (jGet j "a"),
      b := ← parseRat (jGet j "b"), got := ← parseRat (jGet j "got") }
    pure <| kindObj "absorption" [("valid", .bool valid)]
  | "variance" =>
    let xs ← listField parseRat j "xs"
    let refuted := AIRLean.Nan.CancelCert.checkVarianceRefutation xs (← parseRat (jGet j "computed_var")) (← parseRat (jGet j "tol"))
    pure <| kindObj "variance" [("refuted", .bool refuted), ("exact_variance", ratToJson (AIRLean.Nan.CancelCert.exactVariance xs))]
  | other => throw s!"cancel_cert: unknown kind '{other}'"

private def clsTable : List (String × AIRLean.Nan.Cls) :=
  [("nan", .nan), ("inf", .inf), ("zero", .zero), ("fin", .fin), ("finite", .fin)]

private def parseReplayLane (j : Json) : Except String AIRLean.Nan.FastMathDiv.ReplayLane := do
  pure { cls := ← parseEnumD "unknown float class" clsTable j "cls" "zero",
         neg := ← boolD j "neg" false, val := ← optSub j "val" parseRat }

private def handleFastmathDiv (j : Json) : Except String Json := do
  let (tier, kind) := AIRLean.Nan.FastMathDiv.decideFastMathDiv {
    format := ← parseFKind (← strD j "format" "float"),
    inputsFinite := ← boolD j "inputs_finite" true, taintFree := ← boolD j "taint_free" true,
    safeDeterministic := ← boolD j "safe_deterministic" true, fastDeterministic := ← boolD j "fast_deterministic" true,
    safeReps := ← natD j "safe_reps" 2, fastReps := ← natD j "fast_reps" 2,
    safeLane := ← parseReplayLane (jGet j "safe_lane"), fastLane := ← parseReplayLane (jGet j "fast_lane"),
    maxUlp := ← natD j "max_ulp" 4 }
  let tierStr := match tier with | .clean => "clean" | .suspect => "suspect" | .definite => "definite"
  let kindStr := match kind with
    | .none => "none" | .finiteVsNan => "finite_vs_nan" | .finiteVsInf => "finite_vs_inf"
    | .nanVsInf => "nan_vs_inf" | .signFlip => "sign_flip" | .ulpGapExceeded => "ulp_gap_exceeded"
  pure <| Json.mkObj [("tier", .str tierStr), ("kind", .str kindStr)]

private def handleBlameCert (j : Json) : Except String Json := do
  let blameSet ← natListField j "blame_set"
  let dropEvals ← listField (fun
    | .arr #[sJ, eJ] => do pure (← parseNat sJ, ← parseRat eJ)
    | item@(.obj _) => do pure (← reqNat item "site", ← parseRat (jGet item "err"))
    | v => throw s!"blame_cert: invalid drop_eval {v.compress}") j "drop_evals"
  let valid := AIRLean.Nan.BlameCert.checkBlameCert {
    tol := ← parseRat (jGet j "tol"), baseErr := ← parseRat (jGet j "base_err"),
    blameSet, promotedErr := ← parseRat (jGet j "promoted_err"), dropEvals }
  pure <| Json.mkObj [("ok", .bool valid), ("valid", .bool valid), ("blame_size", .num blameSet.length)]

private def handleCrossFramework (j : Json) : Except String Json := do
  let some obs := AIRLean.Verdict.CrossFrameworkGate.CrossFrameworkObs.ofJson? j
    | throw "cross_framework: invalid observation payload"
  let tier := AIRLean.Verdict.CrossFrameworkGate.decideTier obs
  pure <| Json.mkObj [("tier", .str tier), ("confirmed", .bool (tier == AIRLean.Verdict.CONFIRMED)),
    ("has_arbiter", .bool (AIRLean.Verdict.CrossFrameworkGate.hasArbiter obs)),
    ("failing_conditions", jStrArr (AIRLean.Verdict.CrossFrameworkGate.failingConditions obs))]

/-! ## Wave 4 Handlers -/

private def handleWidthGuard (j : Json) : Except String Json := do
  let numelLimit ← natD j "numel_limit" AIRLean.Overflow.WidthGuard.int32Max
  let offsetLimit ← parseEnumD "width_guard: unknown offset_limit"
    [("i32", AIRLean.Overflow.WidthGuard.OffsetLimit.i32), ("u32", .u32)] j "offset_limit" "i32"
  match ← strD j "mode" "check" with
  | "synthesize" =>
    match AIRLean.Overflow.WidthGuard.synthesizeWidthGuardWitness numelLimit (← natD j "elem_bytes" 2) offsetLimit with
    | some wit => pure <| Json.mkObj [("bypass", .bool true), ("witness", AIRLean.Overflow.WidthGuard.witnessJson wit)]
    | none => pure <| Json.mkObj [("bypass", .bool false), ("witness", .null)]
  | _ =>
    let dims ← natListField j "dims"; let elemBytes ← natD j "elem_bytes" 4
    let sh : AIRLean.Overflow.WidthGuard.StridedShape := { dims, strides := ← intListField j "strides", elemBytes }
    match AIRLean.Overflow.WidthGuard.checkWidthGuard sh numelLimit offsetLimit with
    | some wit => pure <| Json.mkObj [("bypass", .bool true), ("witness", AIRLean.Overflow.WidthGuard.witnessJson wit)]
    | none => pure <| Json.mkObj [("bypass", .bool false), ("numel", .num (AIRLean.Overflow.WidthGuard.prodDims dims)),
        ("max_offset_bytes", .num (sh.maxReachableElemOffset * elemBytes)), ("witness", .null)]

private def toF32Actions : List (String × (UInt8 → UInt64)) :=
  [("ue4m3_to_f32", AIRLean.Sem.QuantFormat.fp8UE4M3ToF32),
   ("fp6_e2m3_to_f32", AIRLean.Sem.QuantFormat.fp6E2M3ToF32),
   ("fp6_e3m2_to_f32", AIRLean.Sem.QuantFormat.fp6E3M2ToF32)]

private def quantSpecs : List (String × AIRLean.Sem.QuantFormat.QuantBlockSpec) :=
  [("nvfp4", AIRLean.Sem.QuantFormat.nvfp4Spec), ("mxfp6_e2m3", AIRLean.Sem.QuantFormat.mxfp6E2M3Spec),
   ("mxfp6_e3m2", AIRLean.Sem.QuantFormat.mxfp6E3M2Spec), ("affine_sub_zp_q4", AIRLean.Sem.QuantFormat.affineSubZpQ4Spec),
   ("iq4xs", AIRLean.Sem.QuantFormat.iq4xsSpec), ("iq2xxs", AIRLean.Sem.QuantFormat.iq2xxsSpec)]

private def handleQuantFormat (j : Json) : Except String Json := do
  let action ← strD j "action" "ue4m3_to_f32"
  if let some conv := toF32Actions.lookup action then
    return Json.mkObj [("f32_bits", .num (conv (UInt8.ofNat (← reqNat j "bits"))).toNat)]
  match action with
  | "f32_to_ue4m3" =>
    let b := AIRLean.Sem.QuantFormat.f32ToFp8UE4M3 (UInt64.ofNat (← reqNat j "f32_bits")) (← natD j "rm" 0)
    pure <| Json.mkObj [("bits", .num b.toNat)]
  | "dequant" =>
    let spec ← parseEnumReq "quant_format: unknown spec" quantSpecs j "spec"
    let u64D (k : String) := UInt64.ofNat <$> natD j k 0
    let out := AIRLean.Sem.QuantFormat.dequantF32 spec (UInt64.ofNat (← reqNat j "q_bits"))
      (← u64D "block_scale_bits") (← u64D "super_scale_bits") (← u64D "global_scale_bits") (← u64D "zp_or_min_bits")
    pure <| Json.mkObj [("spec", .str spec.name), ("f32_bits", .num out.toNat)]
  | other => throw s!"quant_format: unknown action '{other}'"

/-! ## Wave 5 Handlers -/

private def parseRemMap (j : Json) : Except String AIRLean.Hazard.Remanence.RemMap :=
  listField (fun item => do pure (← reqNat item "uid", ← parseIvs (jGet item "ivs"))) j "init"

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
  let t := AIRLean.Hazard.Remanence.remanenceTier (← parseRemMap j) (← listField parseHopStep j "chain")
    (← reqNat j "consumer_uid") (← parseIvs (jGet j "consumed")) (← boolD j "exact_chain" true) (← boolD j "proven_origin" true)
  pure <| Json.mkObj [("tier", .str (hazardTierStr t))]

private def handleIndirectUnwritten (j : Json) : Except String Json := do
  let t := AIRLean.Hazard.Remanence.indirectUnwrittenTier (← parseRemMap j) (← listField parseHopStep j "chain")
    (← reqNat j "args_uid") (← natD j "args_off" 0) (← reqNat j "args_size") (← boolD j "exact_chain" true)
  pure <| Json.mkObj [("tier", .str (hazardTierStr t))]

private def syncEdgeKindTable : List (String × AIRLean.Hazard.FrameRing.SyncEdgeKind) :=
  [("completion_handler", .completionHandler), ("completionHandler", .completionHandler),
   ("wait_until_completed", .waitUntilCompleted), ("waitUntilCompleted", .waitUntilCompleted),
   ("semaphore_signal_wait", .semaphoreSignalWait), ("semaphoreSignalWait", .semaphoreSignalWait),
   ("shared_event", .sharedEvent), ("sharedEvent", .sharedEvent)]

private def parseFrameSlotUse (j : Json) : Except String AIRLean.Hazard.FrameRing.FrameSlotUse := do
  pure { frameIdx := ← reqNat j "frame_idx", ringSize := ← reqNat j "ring_size", cbId := ← reqNat j "cb_id",
         bufUid := ← reqNat j "buf_uid", presentEpoch := ← natD j "present_epoch" 0,
         gpuReadIvs := ← parseIvs (jGet j "gpu_read_ivs"), cpuWriteIvs := ← parseIvs (jGet j "cpu_write_ivs"),
         isCpuWrite := ← boolD j "is_cpu_write" false }

private def handleFrameRing (j : Json) : Except String Json := do
  let edges ← listField (fun e => do
    pure ({ srcCb := ← reqNat e "src_cb", dstCb := ← reqNat e "dst_cb",
            kind := ← parseEnumD "frame_ring: unknown sync edge kind" syncEdgeKindTable e "kind" "wait_until_completed",
            verified := ← boolD e "verified" true } : AIRLean.Hazard.FrameRing.SyncEdge)) j "edges"
  let oldUse ← parseFrameSlotUse (jGet j "old_use"); let newUse ← parseFrameSlotUse (jGet j "new_use")
  let parseDiff (d : Json) : Except String AIRLean.Hazard.FrameRing.CpuByteDiff := do
    pure { byteOff := ← reqNat d "byte_off", cpuPreVal := UInt8.ofNat (← reqNat d "cpu_pre_val"),
           cpuPostVal := UInt8.ofNat (← reqNat d "cpu_post_val"), exactGpuRead := ← boolD d "exact_gpu_read" true }
  let diffs ← match jGet j "diffs" with
    | .arr a => a.toList.mapM parseDiff
    | _ => (·.toList) <$> optSub j "diff" parseDiff
  pure <| Json.mkObj [("tier", .str (hazardTierStr (AIRLean.Hazard.FrameRing.frameRingTier edges oldUse newUse diffs))),
    ("ordered", .bool (AIRLean.Hazard.FrameRing.orderedBeforeB edges oldUse.cbId newUse.cbId)),
    ("same_slot", .bool (AIRLean.Hazard.FrameRing.sameRingSlot oldUse newUse))]

private def parseMtl4Op (j : Json) : Except String AIRLean.Hazard.Mtl4Order.Mtl4Op := do
  pure { n := ← reqNat j "n", enc := ← natD j "enc" 0, cb := ← natD j "cb" 0, stage := ← natD j "stage" 1,
         bufUid := ← reqNat j "buf_uid", intermediatesRange := ← optSub j "intermediates_range" parseBufRange }

private def handleMtl4Order (j : Json) : Except String Json := do
  match ← strD j "mode" "order" with
  | "alloc" =>
    let evs : List AIRLean.Hazard.Mtl4Order.AllocEvent ← listField (fun e => do match ← reqStr e "kind" with
      | "begin_cb" | "beginCB" => .beginCB <$> reqNat e "cb_id"
      | "end_cb" | "endCB" => .endCB <$> reqNat e "cb_id"
      | "commit_cb" | "commitCB" => .commitCB <$> reqNat e "cb_id"
      | "complete_cb" | "completeCB" => .completeCB <$> reqNat e "cb_id"
      | "reset" => pure .reset
      | other => throw s!"mtl4_order: unknown alloc event '{other}'") j "events"
    let st := AIRLean.Hazard.Mtl4Order.allocRun .idle evs
    pure <| Json.mkObj [("tier", .str (hazardTierStr (AIRLean.Hazard.Mtl4Order.allocFaultTier st))), ("is_fault", .bool st.isFault)]
  | _ =>
    let bars ← listField (fun b => do
      pure ({ n := ← reqNat b "n", enc := ← natD b "enc" 0, cb := ← natD b "cb" 0,
              afterStages := ← natD b "after_stages" 1, beforeStages := ← natD b "before_stages" 1,
              vis := ← natD b "vis" 1, isQueueBarrier := ← boolD b "is_queue_barrier" false,
              isProducer := ← boolD b "is_producer" false } : AIRLean.Hazard.Mtl4Order.Mtl4Barrier)) j "barriers"
    let a ← parseMtl4Op (jGet j "op_a"); let b ← parseMtl4Op (jGet j "op_b")
    let t := AIRLean.Hazard.Mtl4Order.mtl4OrderTier bars a b (← boolD j "has_write" true)
    pure <| Json.mkObj [("tier", .str (hazardTierStr t)), ("ordered", .bool (AIRLean.Hazard.Mtl4Order.anyBarrierOrders bars a b))]

private def argKindTable : List (String × AIRLean.Api.ArgBufCheck.ArgKind) :=
  [("buffer", .buffer), ("texture", .texture), ("sampler", .sampler),
   ("accel", .accel), ("vft", .vft), ("ift", .ift), ("constant", .constant)]

private def texTypeTable : List (String × AIRLean.Api.ArgBufCheck.TexType) :=
  [("tex1D", .tex1D), ("1d", .tex1D), ("tex1DArray", .tex1DArray), ("1d_array", .tex1DArray),
   ("tex2D", .tex2D), ("2d", .tex2D), ("tex2DArray", .tex2DArray), ("2d_array", .tex2DArray),
   ("tex2DMultisample", .tex2DMultisample), ("2d_ms", .tex2DMultisample), ("texCube", .texCube), ("cube", .texCube),
   ("texCubeArray", .texCubeArray), ("cube_array", .texCubeArray), ("tex3D", .tex3D), ("3d", .tex3D),
   ("texBuffer", .texBuffer), ("buffer", .texBuffer), ("any", .any), ("", .any)]

private def handleArgBuf (j : Json) : Except String Json := do
  let sj := jGet j "slot"; let rj := jGet j "reflected"
  let slot : AIRLean.Api.ArgBufCheck.ArgBufSlot := {
    argbufUid := ← natD sj "argbuf_uid" 0, slotIdx := ← natD sj "slot_idx" 0, byteOff := ← natD sj "byte_off" 0,
    kind := ← parseEnumD "arg_buf: unknown arg kind" argKindTable sj "kind" "buffer",
    targetUid := ← natD sj "target_uid" 0, align := ← natD sj "align" 4,
    texType := ← parseEnumD "arg_buf: unknown tex_type" texTypeTable sj "tex_type" "any",
    resident := ← boolD sj "resident" true, usageMask := ← natD sj "usage_mask" 1,
    freedOrEvicted := ← boolD sj "freed_or_evicted" false }
  let refl : AIRLean.Api.ArgBufCheck.ReflectedSlot := {
    slotIdx := ← natD rj "slot_idx" slot.slotIdx,
    expectedKind := ← parseEnumD "arg_buf: unknown arg kind" argKindTable rj "expected_kind" "buffer",
    requiredAlign := ← natD rj "required_align" 4,
    expectedTexType := ← parseEnumD "arg_buf: unknown tex_type" texTypeTable rj "expected_tex_type" "any",
    requiredUsage := ← natD rj "required_usage" 1,
    argAccessProven := ← boolD rj "arg_access_proven" true, censusComplete := ← boolD rj "census_complete" true }
  pure <| Json.mkObj [
    ("tier", .str (apiTierStr (AIRLean.Api.ArgBufCheck.checkSlotTier slot refl))),
    ("type_mismatch_tier", .str (apiTierStr (AIRLean.Api.ArgBufCheck.slotTypeMismatchTier slot refl))),
    ("residency_tier", .str (apiTierStr (AIRLean.Api.ArgBufCheck.residencyTier slot refl))),
    ("usage_tier", .str (apiTierStr (AIRLean.Api.ArgBufCheck.usageTier slot refl))),
    ("uaf_tier", .str (apiTierStr (AIRLean.Api.ArgBufCheck.bindlessUafTier slot refl)))]

private def parseWaitNode (j : Json) : Except String AIRLean.Api.HostLifecycle.WaitNode := do
  match ← reqStr j "kind" with
  | "thread" => .thread <$> reqNat j "id"
  | "cb" => .cb <$> reqNat j "id"
  | "event" => .event <$> reqNat j "id" <*> natD j "val" 0
  | "queue" => .queue <$> reqNat j "id"
  | other => throw s!"host_lifecycle: unknown wait node '{other}'"

private def waitReasonTable : List (String × AIRLean.Api.HostLifecycle.WaitReason) :=
  [("wait_until_completed", .waitUntilCompleted), ("waitUntilCompleted", .waitUntilCompleted),
   ("wait_event", .waitEvent), ("waitEvent", .waitEvent), ("signals_event", .signalsEvent),
   ("signalsEvent", .signalsEvent), ("queue_order", .queueOrder), ("queueOrder", .queueOrder),
   ("uncommitted_enqueue", .uncommittedEnqueue), ("uncommittedEnqueue", .uncommittedEnqueue)]

private def purgeEventTable : List (String × AIRLean.Api.HostLifecycle.PurgeEvent) :=
  [("set_non_volatile", .setNonVolatile), ("setNonVolatile", .setNonVolatile),
   ("set_volatile", .setVolatile), ("setVolatile", .setVolatile), ("set_empty", .setEmpty),
   ("setEmpty", .setEmpty), ("os_evict", .osEvict), ("osEvict", .osEvict),
   ("gpu_write_full", .gpuWriteFull), ("gpuWriteFull", .gpuWriteFull)]

private def handleHostLifecycle (j : Json) : Except String Json := do
  match ← strD j "check" "wait_cycle" with
  | "wait_cycle" =>
    let edges ← listField (fun e => do
      pure ({ src := ← parseWaitNode (jGet e "src"), dst := ← parseWaitNode (jGet e "dst"),
              reason := ← parseEnumD "host_lifecycle: unknown wait reason" waitReasonTable e "reason" "wait_until_completed" } : AIRLean.Api.HostLifecycle.WaitEdge)) j "edges"
    let t := AIRLean.Api.HostLifecycle.waitForCycleTier edges (← listField parseWaitNode j "witness")
    pure <| Json.mkObj [("tier", .str (apiTierStr t)), ("is_cycle", .bool (t == .definite))]
  | "uncommitted_wait" =>
    let t := AIRLean.Api.HostLifecycle.uncommittedWaitTier {
      cbId := ← natD j "cb_id" 0, waitEnterN := ← natD j "wait_enter_n" 0,
      enqueued := ← boolD j "enqueued" false, committed := ← boolD j "committed" false,
      completed := ← boolD j "completed" false, sameQueueAheadUncommitted := ← boolD j "same_queue_ahead_uncommitted" false }
    pure <| Json.mkObj [("tier", .str (apiTierStr t))]
  | "missing_end_encoding" =>
    let evs : List AIRLean.Api.HostLifecycle.EncLifecycleEvent ← listField (fun e => do match ← reqStr e "kind" with
      | "end_encoding" | "endEncoding" => .endEncoding <$> reqNat e "enc_id"
      | "commit_cb" | "commitCB" => .commitCB <$> reqNat e "cb_id"
      | other => throw s!"host_lifecycle: unknown enc event '{other}'") j "events"
    let st := evs.foldl AIRLean.Api.HostLifecycle.encLifecycleStep (.openEnc (← natD j "enc_id" 0) (← natD j "cb_id" 0))
    pure <| Json.mkObj [("tier", .str (apiTierStr (AIRLean.Api.HostLifecycle.missingEndEncodingTier st)))]
  | "silent_error" =>
    let t := AIRLean.Api.HostLifecycle.silentErrorTier {
      cbId := ← natD j "cb_id" 0, status := ← reqNat j "status",
      programCausedCode := ← boolD j "program_caused_code" true,
      errorInspected := ← boolD j "error_inspected" false,
      downstreamConsumerCb := ← optNatField j "downstream_consumer_cb" }
    pure <| Json.mkObj [("tier", .str (apiTierStr t))]
  | "purge" =>
    let evs ← listField (fun e => parseStr e >>= parseEnum "host_lifecycle: unknown purge event" purgeEventTable) j "events"
    let st := AIRLean.Api.HostLifecycle.purgeRun .nonVolatile evs
    let stStr := match st with | .nonVolatile => "non_volatile" | .volatile => "volatile" | .empty => "empty" | .evicted => "evicted"
    pure <| Json.mkObj [("tier", .str (apiTierStr (AIRLean.Api.HostLifecycle.purgeReadTier st (← boolD j "access_proven" true)))),
      ("state", .str stStr)]
  | other => throw s!"host_lifecycle: unknown check '{other}'"

private def handleFenceRules (j : Json) : Except String Json := do
  match ← strD j "check" "self_wait" with
  | "self_wait" =>
    let ops ← listField (fun o => do
      pure ({ n := ← reqNat o "n", enc := ← reqNat o "enc", cb := ← natD o "cb" 0, q := ← natD o "q" 0,
              fence := ← reqNat o "fence", isUpdate := ← reqBool o "is_update",
              mtl4Stages := ← optNatField o "mtl4_stages" } : AIRLean.Api.FenceRules.FenceOp)) j "ops"
    pure <| Json.mkObj [("tier", .str (apiTierStr (AIRLean.Api.FenceRules.selfWaitTier ops)))]
  | "cycle" =>
    let edges ← listField (fun e => do
      let kind : AIRLean.Api.FenceRules.FenceDepKind ← match ← strD e "kind" "fence_wait" with
        | "queue_order" => .queueOrder <$> natD e "q" 0
        | _ => .fenceWait <$> natD e "fence" 0
      pure ({ waiterCb := ← reqNat e "waiter_cb", providerCb := ← reqNat e "provider_cb", kind } : AIRLean.Api.FenceRules.FenceDep)) j "edges"
    let t := AIRLean.Api.FenceRules.fenceCycleTier edges (← natListField j "witness")
    pure <| Json.mkObj [("tier", .str (apiTierStr t)), ("is_cycle", .bool (t == .definite))]
  | other => throw s!"fence_rules: unknown check '{other}'"

/-! ## Wave 6 Handlers -/

private def meshFindingToJson : AIRLean.Sem.MeshState.MeshFinding → Json
  | .primCountOverflow tid cnt maxP => kindObj "prim_count_overflow" [("tid", .num tid), ("count", .num cnt), ("max_primitives", .num maxP)]
  | .primCountRace t1 t2 c1 c2 => kindObj "prim_count_race" [("tid1", .num t1), ("tid2", .num t2), ("count1", .num c1), ("count2", .num c2)]
  | .oobVertex tid v maxV => kindObj "oob_vertex" [("tid", .num tid), ("vertex", .num v), ("max_vertices", .num maxV)]
  | .oobPosition tid v maxV => kindObj "oob_position" [("tid", .num tid), ("vertex", .num v), ("max_vertices", .num maxV)]
  | .oobIndex tid slot maxI => kindObj "oob_index" [("tid", .num tid), ("slot", .num slot), ("max_indices", .num maxI)]
  | .oobIndexTarget tid slot tv maxV => kindObj "oob_index_target"
      [("tid", .num tid), ("slot", .num slot), ("target_vertex", .num tv), ("max_vertices", .num maxV)]
  | .objectGridUnset => kindObj "object_grid_unset"
  | .objectGridLimitExceeded gx gy gz tot maxT => kindObj "object_grid_limit_exceeded"
      [("gx", .num gx), ("gy", .num gy), ("gz", .num gz), ("total", .num tot), ("max_total", .num maxT)]

private def handleMeshState (j : Json) : Except String Json := do
  match ← strD j "mode" "mesh" with
  | "object_grid" =>
    let st0 : AIRLean.Sem.MeshState.ObjectGridState := {}
    let st1 ← match jGet j "grid" with
      | .null => pure st0
      | g => pure (st0.setThreadgroupsPerGrid (← reqNat g "x") (← natD g "y" 1) (← natD g "z" 1))
    pure <| findingsObj meshFindingToJson st1.finalize.findings.reverse
  | _ =>
    let cfg : AIRLean.Sem.MeshState.MeshConfig := {
      maxVertices := ← reqNat j "max_vertices", maxPrimitives := ← reqNat j "max_primitives",
      topology := ← parseEnumD "mesh_state: unknown topology"
        [("point", AIRLean.Sem.MeshState.Topology.point), ("line", .line), ("triangle", .triangle)] j "topology" "triangle" }
    let ops : List AIRLean.Sem.MeshState.MeshOp ← listField (fun o => do
      let tid ← natD o "tid" 0
      match ← reqStr o "kind" with
      | "set_primitive_count" => pure (.setPrimitiveCount tid (← reqNat o "count"))
      | "set_vertex" => pure (.setVertex tid (← reqNat o "vertex"))
      | "set_position" => pure (.setPosition tid (← reqNat o "vertex"))
      | "set_index" => pure (.setIndex tid (← reqNat o "slot") (← reqNat o "target_vertex"))
      | other => throw s!"mesh_state: unknown op '{other}'") j "ops"
    pure <| findingsObj meshFindingToJson (AIRLean.Sem.MeshState.runMeshOps cfg ops).findings.reverse

private def derivOpTable : List (String × AIRLean.Sem.QuadUniform.DerivOp) :=
  [("dfdx", .dfdx), ("dfdy", .dfdy), ("fwidth", .fwidth),
   ("sample_implicit_lod", .sampleImplicitLod), ("sampleImplicitLod", .sampleImplicitLod)]

private def handleQuadUniform (j : Json) : Except String Json := do
  let blocks ← listField (fun b => do
    let instrs ← listField (fun ins => do match ← reqStr ins "kind" with
      | "other" => pure AIRLean.Sem.QuadUniform.QuadInstr.other
      | "discard" | "discard_fragment" => pure .discardFragment
      | "deriv" => pure (.deriv (← parseEnumReq "quad_uniform: unknown deriv op" derivOpTable ins "op") (← natD ins "line" 0))
      | "sample_explicit_lod" => pure (.sampleExplicitLod (← natD ins "line" 0))
      | other => throw s!"quad_uniform: unknown instr '{other}'") b "instrs"
    let tj := jGet b "term"
    let term : AIRLean.Sem.QuadUniform.QuadTerm ← match ← strD tj "kind" "ret" with
      | "ret" => pure .ret
      | "br" => .br <$> reqNat tj "target"
      | "cond_br" | "condBr" => pure (.condBr (← boolD tj "cond_uniform" true)
          (← boolD tj "provably_non_uniform" false) (← reqNat tj "t_blk") (← reqNat tj "f_blk") (← optNatField tj "ipdom"))
      | other => throw s!"quad_uniform: unknown term '{other}'"
    pure ({ id := ← reqNat b "id", instrs, term } : AIRLean.Sem.QuadUniform.QuadBlock)) j "blocks"
  pure <| findingsObj (fun f => Json.mkObj [
    ("block_id", .num f.blockId), ("line", .num f.line), ("op", .str (enumStr derivOpTable f.op)),
    ("flow", .str (match f.flow with | .uniform => "uniform" | .nonUniform => "non_uniform" | .afterDiscard => "after_discard")),
    ("tier", .str (match f.tier with | .safe => "safe" | .suspect => "suspect" | .definite => "definite"))
  ]) (AIRLean.Sem.QuadUniform.analyzeCFG { entry := ← natD j "entry" 0, blocks })

private def handleTexelRace (j : Json) : Except String Json := do
  let events ← listField (fun e => do
    let lj := jGet e "loc"
    let loc : AIRLean.Sem.TexelRace.TexelLoc := {
      texId := ← reqNat lj "tex_id", mip := ← natD lj "mip" 0, slice := ← natD lj "slice" 0,
      x := ← natD lj "x" 0, y := ← natD lj "y" 0, z := ← natD lj "z" 0 }
    let kind ← parseEnumReq "texel_race: unknown access kind"
      [("read", AIRLean.Sem.TexelRace.TexAccessKind.read), ("write", .write), ("read_write", .readWrite)] e "kind"
    pure ({ pos := ← reqNat e "pos", passId := ← natD e "pass_id" 0, threadId := ← natD e "thread_id" 0,
            loc, kind, exact := ← boolD e "exact" true } : AIRLean.Sem.TexelRace.TexelEvent)) j "events"
  let barriers ← listField (fun b => do
    let scope ← parseEnumD "texel_race: unknown barrier scope"
      [("none", AIRLean.Sem.TexelRace.TexBarrierScope.none), ("buffers_only", .buffersOnly),
       ("textures", .textures), ("all", .all)] b "scope" "textures"
    pure ({ pos := ← reqNat b "pos", passId := ← natD b "pass_id" 0, scope,
            texIds := ← natListField b "tex_ids" } : AIRLean.Sem.TexelRace.TexBarrierEv)) j "barriers"
  let passEdges ← listField (fun pe => do
    pure ({ srcPass := ← reqNat pe "src_pass", dstPass := ← reqNat pe "dst_pass" } : AIRLean.Sem.TexelRace.PassEdge)) j "pass_edges"
  pure <| findingsObj (fun f => Json.mkObj [
    ("pos1", .num f.pos1), ("pos2", .num f.pos2), ("pass1", .num f.pass1), ("pass2", .num f.pass2),
    ("tex_id", .num f.loc.texId),
    ("hazard", .str (match f.hazard with | .raw => "raw" | .war => "war" | .waw => "waw"))
  ]) (AIRLean.Sem.TexelRace.checkTexelRaces { events, barriers, passEdges })

private def accelOpTable : List (String × AIRLean.Hazard.AccelOrder.AccelOpKind) :=
  [("build", .build), ("refit", .refit), ("copy", .copy),
   ("compact", .compact), ("write_size", .writeSize), ("trace_ray", .traceRay)]

private def handleAccelOrder (j : Json) : Except String Json := do
  let events ← listField (fun e => do
    let scratch? ← optSub e "scratch" fun s => do
      pure ({ bufId := ← reqNat s "buf_id", offset := ← natD s "offset" 0, size := ← reqNat s "size" } : AIRLean.Hazard.AccelOrder.BufRange)
    let ift? ← optSub e "ift" fun i => do
      pure ({ iftId := ← reqNat i "ift_id", tableSize := ← reqNat i "table_size",
              boundSlots := ← natListField i "bound_slots", usedSlots := ← natListField i "used_slots" } : AIRLean.Hazard.AccelOrder.IftBinding)
    pure ({ id := ← reqNat e "id", pos := ← natD e "pos" 0, encId := ← natD e "enc_id" 0,
            kind := ← parseEnumReq "accel_order: unknown op kind" accelOpTable e "kind",
            accelId := ← natD e "accel_id" 0, childBlas := ← natListField e "child_blas",
            scratch?, sizeBuf? := ← optNatField e "size_buf", ift? } : AIRLean.Hazard.AccelOrder.AccelEvent)) j "events"
  let orderedEncs ← parsePairList "accel_order: ordered_encs entry must be [a, b]" parseNat parseNat j "ordered_encs"
  pure <| findingsObj (fun
    | .missingFence p c r => kindObj "missing_fence" [("prod_id", .num p), ("cons_id", .num c), ("reason", .str r)]
    | .scratchOverlap o1 o2 b => kindObj "scratch_overlap" [("op1_id", .num o1), ("op2_id", .num o2), ("buf_id", .num b)]
    | .iftUnsetSlot op ift sl => kindObj "ift_unset_slot" [("op_id", .num op), ("ift_id", .num ift), ("slot", .num sl)]
    | .iftOobSlot op ift sl sz => kindObj "ift_oob_slot" [("op_id", .num op), ("ift_id", .num ift), ("slot", .num sl), ("table_size", .num sz)]
  ) (AIRLean.Hazard.AccelOrder.checkAccelTrace { events, orderedEncs, serialEncs := ← natListField j "serial_encs" })

private def renderFindingToJson : AIRLean.Hazard.RenderFeedback.RenderFeedbackFinding → Json
  | .feedbackLoop pid tid k => kindObj "feedback_loop" [("pass_id", .num pid), ("tex_id", .num tid),
      ("attachment", .str (match k with | .color => "color" | .depth => "depth" | .stencil => "stencil"))]
  | .memorylessStoreInvalid pid tid => kindObj "memoryless_store_invalid" [("pass_id", .num pid), ("tex_id", .num tid)]
  | .memorylessLoadInvalid pid tid => kindObj "memoryless_load_invalid" [("pass_id", .num pid), ("tex_id", .num tid)]
  | .msaaResolveInvalid pid tid r => kindObj "msaa_resolve_invalid" [("pass_id", .num pid), ("tex_id", .num tid), ("reason", .str r)]
  | .stageHazard p c tid => kindObj "stage_hazard" [("prod_id", .num p), ("cons_id", .num c), ("tex_id", .num tid)]

private def handleRenderFeedback (j : Json) : Except String Json := do
  let mut fs : List AIRLean.Hazard.RenderFeedback.RenderFeedbackFinding := []
  if jGet j "pass" != .null then
    let pj := jGet j "pass"
    let attachments ← listField (fun a => do
      pure ({ texId := ← reqNat a "tex_id",
              kind := ← parseEnumD "render_feedback: unknown attachment kind"
                [("color", .color), ("depth", .depth), ("stencil", .stencil)] a "kind" "color",
              loadAction := ← parseEnumD "render_feedback: unknown load_action"
                [("dont_care", .dontCare), ("load", .load), ("clear", .clear)] a "load_action" "clear",
              storeAction := ← parseEnumD "render_feedback: unknown store_action"
                [("dont_care", .dontCare), ("store", .store), ("multisample_resolve", .multisampleResolve),
                 ("store_and_multisample_resolve", .storeAndMultisampleResolve), ("unknown", .unknown)] a "store_action" "store",
              storageMode := ← parseEnumD "render_feedback: unknown storage_mode"
                [("private", .privateMode), ("shared", .sharedMode), ("memoryless", .memoryless)] a "storage_mode" "private",
              sampleCount := ← natD a "sample_count" 1, resolveTexId? := ← optNatField a "resolve_tex_id",
              writable := ← boolD a "writable" true } : AIRLean.Hazard.RenderFeedback.Attachment)) pj "attachments"
    fs := fs ++ AIRLean.Hazard.RenderFeedback.checkRenderPass
      { passId := ← natD pj "pass_id" 0, attachments, sampledTexIds := ← natListField pj "sampled_tex_ids" }
  if jGet j "stage_ops" != .null then
    let ops ← listField (fun o => do
      pure ({ opId := ← reqNat o "op_id", passId := ← natD o "pass_id" 0, pos := ← natD o "pos" 0,
              stageMask := ← natD o "stage_mask" 1, texId := ← reqNat o "tex_id",
              isWrite := ← reqBool o "is_write" } : AIRLean.Hazard.RenderFeedback.StageOp)) j "stage_ops"
    let bars ← listField (fun b => do
      pure ({ srcPassId := ← natD b "src_pass_id" 0, dstPassId := ← natD b "dst_pass_id" 0,
              afterStages := ← natD b "after_stages" 1, beforeStages := ← natD b "before_stages" 1 } : AIRLean.Hazard.RenderFeedback.StageBarrier)) j "barriers"
    fs := fs ++ AIRLean.Hazard.RenderFeedback.checkStageHazards ops bars
  pure <| findingsObj renderFindingToJson fs

private def handleIosurfaceCheck (j : Json) : Except String Json := do
  let fmt ← parseEnumReq "iosurface_check: unknown format"
    [("nv12", AIRLean.Api.IosurfaceCheck.PixelFormat.nv12), ("p010", .p010), ("i420", .i420), ("bgra8", .bgra8)] j "format"
  let planes ← listField (fun p => do
    pure ({ planeIdx := ← reqNat p "plane_idx", width := ← reqNat p "width", height := ← reqNat p "height",
            bytesPerRow := ← reqNat p "bytes_per_row", bytesPerElement := ← reqNat p "bytes_per_element",
            offset := ← natD p "offset" 0, allocBytes := ← reqNat p "alloc_bytes",
            minRowAlign := ← natD p "min_row_align" 16 } : AIRLean.Api.IosurfaceCheck.PlaneSpec)) j "planes"
  pure <| findingsObj (fun
    | .missingPlane exp act => kindObj "missing_plane" [("expected", .num exp), ("actual", .num act)]
    | .chromaUnderalloc pi act req ax => kindObj "chroma_underalloc" [("plane_idx", .num pi), ("actual", .num act), ("required", .num req), ("axis", .str ax)]
    | .elemSizeMismatch pi act req => kindObj "elem_size_mismatch" [("plane_idx", .num pi), ("actual", .num act), ("required", .num req)]
    | .invalidAlign pi a => kindObj "invalid_align" [("plane_idx", .num pi), ("min_row_align", .num a)]
    | .strideUnaligned pi bpr a => kindObj "stride_unaligned" [("plane_idx", .num pi), ("bytes_per_row", .num bpr), ("min_row_align", .num a)]
    | .strideTooSmall pi bpr req => kindObj "stride_too_small" [("plane_idx", .num pi), ("bytes_per_row", .num bpr), ("min_required", .num req)]
    | .planeOutOfBounds pi req alloc => kindObj "plane_out_of_bounds" [("plane_idx", .num pi), ("required_bytes", .num req), ("alloc_bytes", .num alloc)]
  ) (AIRLean.Api.IosurfaceCheck.checkIosurface { format := fmt, lumaWidth := ← reqNat j "luma_width", lumaHeight := ← reqNat j "luma_height", planes })

private def parseKVEntry (j : Json) : Except String AIRLean.Verdict.SortCheck.KVEntry := do
  pure { keyBits := UInt64.ofNat (← reqNat j "key_bits"), origIdx := ← natD j "orig_idx" 0, payload := UInt64.ofNat (← natD j "payload" 0) }

private def sortWitnessToJson : AIRLean.Verdict.SortCheck.SortWitness → Json
  | .lengthMismatch exp act => kindObj "length_mismatch" [("expected", .num exp), ("actual", .num act)]
  | .multisetMismatch e ec ac => kindObj "multiset_mismatch" [("key_bits", .num e.keyBits.toNat), ("expected_count", .num ec), ("actual_count", .num ac)]
  | .inversion idx a b => kindObj "inversion" [("idx", .num idx), ("a_key", .num a.keyBits.toNat), ("b_key", .num b.keyBits.toNat)]
  | .stabilityViolation idx a b => kindObj "stability_violation" [("idx", .num idx), ("a_orig", .num a.origIdx), ("b_orig", .num b.origIdx)]
  | .topKPartitionViolation ki ti te le => kindObj "topk_partition_violation"
      [("k_idx", .num ki), ("tail_idx", .num ti), ("top_key", .num te.keyBits.toNat), ("tail_key", .num le.keyBits.toNat)]

private def handleSortCheck (j : Json) : Except String Json := do
  let ord ← parseEnumD "sort_check: unknown order"
    [("u32", AIRLean.Verdict.SortCheck.KeyOrder.u32), ("s32", .s32), ("u64", .u64), ("s64", .s64),
     ("f32", .f32Total), ("f32_total", .f32Total), ("f64", .f64Total), ("f64_total", .f64Total)] j "order" "u32"
  let inp ← listField parseKVEntry j "input"
  let verdict ← match ← strD j "mode" "sort" with
    | "topk" => pure (AIRLean.Verdict.SortCheck.checkTopK ord (← boolD j "descending" true) (← reqNat j "k")
        inp (← listField parseKVEntry j "top_k") (← listField parseKVEntry j "tail"))
    | _ => pure (AIRLean.Verdict.SortCheck.checkSort ord (← boolD j "require_stable" false)
        inp (← listField parseKVEntry j "output"))
  pure <| optWitnessObj (match verdict with | .ok => none | .failed w => some (sortWitnessToJson w))

private def handleAlgoOracle (j : Json) : Except String Json := do
  match ← reqStr j "algo" with
  | "scan" =>
    let kind ← parseEnumD "algo_oracle: unknown scan kind"
      [("inclusive", AIRLean.Verdict.AlgoOracle.ScanKind.inclusive), ("exclusive", .exclusive)] j "kind" "inclusive"
    pure <| optWitnessObj <| (AIRLean.Verdict.AlgoOracle.checkScan kind (← intListField j "input") (← intListField j "output")).map fun
      | .lengthMismatch e a => kindObj "length_mismatch" [("expected", .num e), ("actual", .num a)]
      | .valueMismatch idx e a => kindObj "value_mismatch" [("idx", .num idx), ("expected", .num e), ("actual", .num a)]
  | "histogram" =>
    pure <| optWitnessObj <| (AIRLean.Verdict.AlgoOracle.checkHistogram (← reqNat j "num_bins") (← natListField j "input") (← natListField j "bins")).map fun
      | .outOfRangeInput idx v nb => kindObj "out_of_range_input" [("idx", .num idx), ("val", .num v), ("num_bins", .num nb)]
      | .binLengthMismatch e a => kindObj "bin_length_mismatch" [("expected", .num e), ("actual", .num a)]
      | .conservationViolation e a => kindObj "conservation_violation" [("expected", .num e), ("actual", .num a)]
      | .binCountMismatch b e a => kindObj "bin_count_mismatch" [("bin_idx", .num b), ("expected", .num e), ("actual", .num a)]
  | "compact" =>
    pure <| optWitnessObj <| (AIRLean.Verdict.AlgoOracle.checkCompact (← intListField j "input") (← boolListField j "mask") (← intListField j "output")).map fun
      | .lengthMismatch e a => kindObj "length_mismatch" [("expected", .num e), ("actual", .num a)]
      | .elemMismatch idx e a => kindObj "elem_mismatch" [("idx", .num idx), ("expected", .num e), ("actual", .num a)]
  | other => throw s!"algo_oracle: unknown algo '{other}'"

private def handleFrontierLint (j : Json) : Except String Json := do
  let leads ← AIRLean.Verdict.FrontierLint.lintText (← reqStr j "text")
  pure <| Json.mkObj [("ok", .bool leads.isEmpty), ("leads", arrMap (Json.mkObj ∘ frontierLeadFields) leads)]

private def handleAllocRing (j : Json) : Except String Json := do
  match ← strD j "mode" "slab" with
  | "ring" =>
    let ops ← listField (fun o => do
      let tid ← natD o "tid" 0
      match ← reqStr o "kind" with
      | "produce" => pure (AIRLean.Check.AllocRing.RingOp.produce tid)
      | "consume" => pure (.consume tid)
      | other => throw s!"alloc_ring: unknown ring op '{other}'") j "ops"
    pure <| optWitnessObj <| (AIRLean.Check.AllocRing.checkRingTrace (← reqNat j "cap") ops).map fun
      | .ringWrapOverwrite tid slot h t c step => kindObj "ring_wrap_overwrite" [("tid", .num tid), ("slot", .num slot), ("head", .num h), ("tail", .num t), ("cap", .num c), ("step_idx", .num step)]
      | .ringUnderflow tid h t step => kindObj "ring_underflow" [("tid", .num tid), ("head", .num h), ("tail", .num t), ("step_idx", .num step)]
  | _ =>
    let ops ← listField (fun o => do
      let tid ← natD o "tid" 0; let slot ← reqNat o "slot"
      match ← reqStr o "kind" with
      | "alloc" => pure (AIRLean.Check.AllocRing.SlabOp.alloc tid slot)
      | "free" => pure (.free tid slot)
      | "write_slot" | "write" => pure (.writeSlot tid slot)
      | other => throw s!"alloc_ring: unknown slab op '{other}'") j "ops"
    pure <| optWitnessObj <| (AIRLean.Check.AllocRing.checkSlabTrace ops).map fun
      | .doubleAlloc slot ow nt step => kindObj "double_alloc" [("slot", .num slot), ("owner_tid", .num ow), ("new_tid", .num nt), ("step_idx", .num step)]
      | .doubleFree slot tid step => kindObj "double_free" [("slot", .num slot), ("tid", .num tid), ("step_idx", .num step)]
      | .unownedWrite slot tid step => kindObj "unowned_write" [("slot", .num slot), ("tid", .num tid), ("step_idx", .num step)]

private def parseByteList : Json → Except String (List UInt8)
  | .arr a => a.toList.mapM fun x => UInt8.ofNat <$> parseNat x
  | .null => pure []
  | v => throw s!"expected byte array, got {v.compress}"

private def handleCpuRefGate (j : Json) : Except String Json := do
  let dtype ← parseEnumD "cpu_ref_gate: unknown dtype"
    [("bytes", AIRLean.Verdict.CpuRefGate.ElemKind.bytes), ("u8", .bytes), ("u32", .u32), ("i32", .i32),
     ("f16", .f16), ("bf16", .bf16), ("f32", .f32), ("f64", .f64)] j "dtype" "bytes"
  let confObj (w : Json) := Json.mkObj [("verdict", .str "confirmed"), ("tier", .str "confirmed"), ("witness", w)]
  match AIRLean.Verdict.CpuRefGate.gateCpuRef {
    dtype, canonicalizeQNaN := ← boolD j "canonicalize_qnan" true, cpuExitOk := ← boolD j "cpu_exit_ok" true,
    sandboxClean := ← boolD j "sandbox_clean" true, hasKernelUB := ← boolD j "has_kernel_ub" false,
    gpuRuns := ← listField parseByteList j "gpu_runs", cpuOut := ← parseByteList (jGet j "cpu_out") } with
  | .pass => pure <| Json.mkObj [("verdict", .str "pass"), ("tier", .str "none"), ("witness", .null)]
  | .confirmed (.sizeMismatch gl cl) => pure <| confObj (kindObj "size_mismatch" [("gpu_len", .num gl), ("cpu_len", .num cl)])
  | .confirmed (.byteMismatch off gb cb) =>
      pure <| confObj (kindObj "byte_mismatch" [("offset", .num off), ("gpu_byte", .num gb.toNat), ("cpu_byte", .num cb.toNat)])
  | .suspect reason => pure <| Json.mkObj [("verdict", .str "suspect"), ("tier", .str "suspect"), ("reason", .str reason)]

/-! ## Wave 7 Handlers -/

private def parseSpinWaitGraph (j : Json) : Except String AIRLean.Prove.SpinDeadlock.SpinWaitGraph := do
  let edges ← listField (fun e => do
    pure ({ waiterTg := ← reqNat e "waiter_tg", waiterThread := ← natD e "waiter_thread" 0,
            waitPc := ← natD e "wait_pc" 0, flagLoc := ← reqNat e "flag_loc",
            releaserTg := ← reqNat e "releaser_tg", maxRetries := ← optNatField e "max_retries" } : AIRLean.Prove.SpinDeadlock.SpinEdge)) j "edges"
  pure { numTgs := ← reqNat j "num_tgs", threadsPerTg := ← natD j "threads_per_tg" 1,
         coResidency := ← reqNat j "co_residency", edges }

private def handleSpinDeadlock (j : Json) : Except String Json := do
  let g ← parseSpinWaitGraph j
  let dead := AIRLean.Prove.SpinDeadlock.checkObeDeadlockB g
  pure <| Json.mkObj [("ok", .bool (!dead)), ("deadlock", .bool dead),
    ("window_start_tg", jOptNat (AIRLean.Prove.SpinDeadlock.findObeDeadlockWindow? g)),
    ("tier", .str (if dead then "definite" else "none"))]

private def memSpaceTable : List (String × AIRLean.Prove.ExecBudget.MemSpace) :=
  [("thread", .thread), ("constant", .constant), ("device", .device), ("threadgroup", .threadgroup)]

private def parseExitSliceOp (j : Json) : Except String AIRLean.Prove.ExecBudget.ExitSliceOp := do
  match ← reqStr j "kind" with
  | "pure_arith" => pure .pureArith
  | "read_mem" => .readMem <$> parseEnumReq "exec_budget: unknown mem space" memSpaceTable j "space"
  | "atomic_rmw" => .atomicRmw <$> parseEnumD "exec_budget: unknown mem space" memSpaceTable j "space" "device"
  | "external_call" => pure .externalCall
  | other => throw s!"exec_budget: unknown exit_slice op '{other}'"

private def parseLoopMeasureCert (j : Json) : Except String AIRLean.Prove.UniversalSafety.LoopMeasureCert := do
  pure { loopName := ← strD j "loop_name" "",
         dir := ← parseEnumD "exec_budget: unknown loop dir" [("ascending", .ascending), ("descending", .descending)] j "dir" "ascending",
         initBound := ← reqInt j "init_bound", stepDelta := ← reqInt j "step_delta",
         exitBound := ← reqInt j "exit_bound", bitWidth := ← natD j "bit_width" 64 }

private def parseLoopTreeFuel : Nat → Json → Except String AIRLean.Prove.ExecBudget.LoopTree
  | 0, _ => throw "exec_budget: loop tree depth limit exceeded"
  | fuel + 1, j => do
    match ← reqStr j "kind" with
    | "leaf" => .leaf <$> reqNat j "body_ops"
    | "seq" => .seq <$> parseLoopTreeFuel fuel (jGet j "a") <*> parseLoopTreeFuel fuel (jGet j "b")
    | "branch" => .branch <$> parseLoopTreeFuel fuel (jGet j "a") <*> parseLoopTreeFuel fuel (jGet j "b")
    | "loop" =>
      let cert ← parseLoopMeasureCert (jGet j "cert"); let sj := jGet j "exit_slice"
      pure (.loop cert { loopName := ← strD sj "loop_name" cert.loopName, ops := ← listField parseExitSliceOp sj "ops" }
        (← parseLoopTreeFuel fuel (jGet j "body")))
    | other => throw s!"exec_budget: unknown LoopTree kind '{other}'"

private def handleExecBudget (j : Json) : Except String Json := do
  let tree ← parseLoopTreeFuel 64 (jGet j "tree"); let maxBudget ← reqNat j "max_budget"
  pure <| Json.mkObj [("ok", .bool (AIRLean.Prove.ExecBudget.checkExecBudgetB tree maxBudget)),
    ("step_budget", .num tree.stepBudget), ("max_budget", .num maxBudget),
    ("pure_exits", .bool tree.pureExitsB), ("measures_ok", .bool tree.measuresOkB)]

private def parseLiveState (j : Json) : Except String AIRLean.Symb.NonTerm.LiveState := do
  let liveRegs ← listField (fun
    | .arr #[kJ, vJ] => do pure (← parseNat kJ, UInt64.ofNat (← parseNat vJ))
    | r@(.obj _) => do pure (← reqNat r "reg", UInt64.ofNat (← reqNat r "val"))
    | v => throw s!"non_term: invalid live_reg {v.compress}") j "live_regs"
  pure { pc := ← reqNat j "pc", liveRegs }

private def parseTraceStep (j : Json) : Except String AIRLean.Symb.NonTerm.TraceStep := do
  pure { pre := ← parseLiveState (jGet j "pre"), post := ← parseLiveState (jGet j "post"),
         hasExternalWrite := ← boolD j "has_external_write" false, readsVolatile := ← boolD j "reads_volatile" false }

private def handleNonTerm (j : Json) : Except String Json := do
  let w : AIRLean.Symb.NonTerm.NonTermWitness := {
    kernel := ← strD j "kernel" "", entry := ← parseLiveState (jGet j "entry"),
    prefixSteps := ← listField parseTraceStep j "prefix_steps", cycleSteps := ← listField parseTraceStep j "cycle_steps" }
  let valid := AIRLean.Symb.NonTerm.checkNonTermWitnessB w
  pure <| Json.mkObj [("valid", .bool valid), ("tier", .str (if valid then "definite" else "none")), ("witness", w.toJson)]

private def uniformScopeTable : List (String × AIRLean.Check.BarUniform.UniformScope) :=
  [("simdgroup", .simdgroup), ("threadgroup", .threadgroup), ("", .threadgroup)]

private def handleBarUniform (j : Json) : Except String Json := do
  let staticOk ← match jGet j "cfg" with
    | .null => boolD j "static_cert_ok" false
    | cj =>
      let scope ← parseEnumD "bar_uniform: unknown scope" uniformScopeTable cj "scope" "threadgroup"
      let blocks ← listField (fun b => do
        pure ({ id := ← reqNat b "id", succs := ← natListField b "succs",
                isLoopHeader := ← boolD b "is_loop_header" false, condUniform := ← boolD b "cond_uniform" true,
                joinBlock? := ← optNatField b "join_block", barriers := ← natListField b "barriers" } : AIRLean.Check.BarUniform.CfgBlockSpec)) cj "blocks"
      pure (AIRLean.Check.BarUniform.checkBarUniformCertB { scope, entry := ← natD cj "entry" 0, blocks := blocks.toArray }
        (← boolListField j "block_uniform").toArray)
  let wit? ← optSub j "witness" fun wj => do
    pure ({ scope := ← parseEnumD "bar_uniform: unknown scope" uniformScopeTable wj "scope" "threadgroup",
            threadA := ← reqNat wj "thread_a", threadB := ← reqNat wj "thread_b",
            sitesA := ← natListField wj "sites_a", sitesB := ← natListField wj "sites_b" } : AIRLean.Check.BarUniform.BarTraceWitness)
  let divKindJson := jOpt (fun
    | .mismatchedSite ep a b => kindObj "mismatched_site" [("epoch", .num ep), ("site_a", .num a), ("site_b", .num b)]
    | .exitWhilePeerParked a b => kindObj "exit_while_peer_parked" [("count_a", .num a), ("count_b", .num b)])
    (wit?.bind AIRLean.Check.BarUniform.checkDivergentBarrierWitnessB)
  pure <| Json.mkObj [("static_cert_ok", .bool staticOk),
    ("tier", .str (AIRLean.Check.BarUniform.classifyBarUniform staticOk wit?).toString), ("divergence", divKindJson)]

private def collKindTable : List (String × AIRLean.Sem.Group.CollKind) :=
  [("sum", .reduce .sum false), ("reduce_sum", .reduce .sum false),
   ("min", .reduce .min false), ("reduce_min", .reduce .min false),
   ("max", .reduce .max false), ("reduce_max", .reduce .max false),
   ("scan_sum", .scan .sum false true), ("prefix_sum", .scan .sum false true),
   ("any", .any), ("all", .all), ("ballot", .ballot 32), ("active_mask", .activeMask 32),
   ("is_first", .isFirst), ("shuffle", .shuffle), ("broadcast", .broadcast),
   ("broadcast_first", .broadcastFirst), ("shuffle_down", .shuffleDown),
   ("shuffle_up", .shuffleUp), ("shuffle_xor", .shuffleXor), ("sync", .sync), ("mma", .mma .float)]

private def handleCollContract (j : Json) : Except String Json := do
  let events ← listField (fun e => do
    pure ({ sg := ← natD e "sg" 0, site := ← natD e "site" 0,
            coll := { kind := ← parseEnumReq "coll_contract: unknown collective kind" collKindTable e "kind",
                      quad := ← boolD e "quad" false, ftz := ← boolD e "ftz" false },
            activeMask := UInt32.ofNat (← reqNat e "active_mask"), armId := ← natD e "arm_id" 0,
            broadcastLaneIds := ← parsePairList "coll_contract: broadcast_lane_ids entry must be [lane, src]" parseNat parseNat e "broadcast_lane_ids" } : AIRLean.Sem.CollContract.CollCallEvent)) j "events"
  let vs := AIRLean.Sem.CollContract.checkCollTraceB events
  pure <| Json.mkObj [("ok", .bool vs.isEmpty), ("violations", arrMap AIRLean.Sem.CollContract.CollViolation.toJson vs)]

private def handleTgSliceAlias (j : Json) : Except String Json := do
  let slices ← listField (fun s => do
    pure ({ name := ← reqStr s "name", base := ← reqNat s "base", size := ← reqNat s "size",
            align := ← natD s "align" 1, epoch := ← natD s "epoch" 0,
            access := ← parseEnumD "tg_slice_alias: unknown access"
              [("read_only", .readOnly), ("write_only", .writeOnly), ("read_write", .readWrite)] s "access" "read_write" } : AIRLean.Prove.TgSliceAlias.TgSlice)) j "slices"
  let w : AIRLean.Prove.TgSliceAlias.TgWindow := { tgLen := ← reqNat j "tg_len", slices }
  pure <| Json.mkObj [("ok", .bool (AIRLean.Prove.TgSliceAlias.checkTgWindowB w)),
    ("overlap", jOpt (·.toJson) (AIRLean.Prove.TgSliceAlias.findTgSliceOverlap w))]

private def atomicRedOpTable : List (String × AIRLean.Prove.AtomicRedOp) :=
  [("add", .add), ("and", .and), ("or", .or), ("xor", .xor),
   ("umin", .umin), ("umax", .umax), ("smin", .smin), ("smax", .smax)]

private def handleDeterminismCert (j : Json) : Except String Json := do
  if jGet j "witness" != .null then
    let wj := jGet j "witness"
    let w : AIRLean.Prove.DeterminismCert.NondetWitness := {
      runAHash := ← strD wj "run_a_hash" "", runBHash := ← strD wj "run_b_hash" "",
      diffByteOffset := ← natD wj "diff_byte_offset" 0, byteA := UInt8.ofNat (← reqNat wj "byte_a"),
      byteB := UInt8.ofNat (← reqNat wj "byte_b"), inputsIdentical := ← boolD wj "inputs_identical" true }
    pure <| Json.mkObj [("refuted", .bool (AIRLean.Prove.DeterminismCert.checkNondetWitnessB w)), ("witness", w.toJson)]
  else
    let mode : AIRLean.Prove.DeterminismCert.DetMode ← match ← strD j "mode" "strict" with
      | "strict" | "strict_det" => pure .strictDet
      | "bounded_float" | "bounded_float_det" => .boundedFloatDet <$> parseDy (jGet j "max_drift")
      | other => throw s!"determinism_cert: unknown mode '{other}'"
    let writes ← listField (fun w => do
      pure ({ alloc := ← natD w "alloc" 0, addrSpace := ← natD w "addr_space" 1, base := ← natD w "base" 0,
              strideTid := ← reqNat w "stride_tid", spanBytes := ← reqNat w "span_bytes",
              isWrite := ← boolD w "is_write" true, epoch := ← natD w "epoch" 0 } : AIRLean.Prove.UniversalSafety.ThreadWriteSpec)) j "writes"
    let barriers ← listField (fun b => do
      pure ({ epoch := ← reqNat b "epoch", memFlags := ← natD b "mem_flags" 1 } : AIRLean.Prove.UniversalSafety.BarrierEpochSpec)) j "barriers"
    let rmws : List AIRLean.Prove.DeterminismCert.AtomicRmwSpec ← listField (fun r => do match ← reqStr r "kind" with
      | "int_red" => pure (.intRed (← parseEnumReq "determinism_cert: unknown AtomicRedOp" atomicRedOpTable r "op") (← natD r "width" 32) (← boolD r "ret_used" false))
      | "float_add" => pure (.floatAdd (← parseDy (jGet r "u")) (← parseDy (jGet r "eta")) (← listField parseDyEst r "terms") (← boolD r "ret_used" false))
      | "non_commuting" => pure (.nonCommuting (← strD r "name" "atomic_exchange"))
      | other => throw s!"determinism_cert: unknown rmw kind '{other}'") j "rmws"
    let spec : AIRLean.Prove.DeterminismCert.DetGateSpec := {
      kernelName := ← strD j "kernel_name" "", mode, gridDim := ← reqNat j "grid_dim", writes, barriers,
      crossTgDisjoint := ← boolD j "cross_tg_disjoint" true, benignWWAllAgree := ← boolD j "benign_ww_all_agree" true, rmws }
    pure <| Json.mkObj [("ok", .bool (AIRLean.Prove.DeterminismCert.checkDetGateB spec)), ("mode", .str mode.toString), ("spec", spec.toJson)]

private def guardAuditKindTable : List (String × AIRLean.Prove.GuardAudit.GuardKind) :=
  [("min_len_minus_one", .minLenMinusOne), ("clamp_zero_len_minus_one", .clampZeroLenMinusOne),
   ("if_ult_len", .ifUltLen), ("if_slt_len", .ifSltLen), ("if_len_pos_then_min", .ifLenPosThenMin), ("none", .none)]

private def parseGuardAuditSpec (j : Json) : Except String AIRLean.Prove.GuardAudit.GuardAuditSpec := do
  pure { accessName := ← strD j "access_name" "",
         guard := ← parseEnumReq "guard_audit: unknown guard kind" guardAuditKindTable j "guard",
         allowZeroLen := ← boolD j "allow_zero_len" true, stride := UInt32.ofNat (← natD j "stride" 4),
         elemBytes := UInt32.ofNat (← natD j "elem_bytes" 4), maxLen := UInt32.ofNat (← reqNat j "max_len"),
         bufBytes := ← reqNat j "buf_bytes", hasSideEffectBarrier := ← boolD j "has_side_effect_barrier" true }

private def handleGuardAudit (j : Json) : Except String Json := do
  let spec ← parseGuardAuditSpec j
  pure <| Json.mkObj [("ok", .bool (AIRLean.Prove.GuardAudit.checkGuardCompleteB spec)),
    ("defect", jOpt AIRLean.Prove.GuardAudit.GuardDefect.toJson (AIRLean.Prove.GuardAudit.auditGuard spec))]

private def handleRobustnessCert (j : Json) : Except String Json := do
  let cert : AIRLean.Prove.RobustnessCert.RobustnessCert := {
    kernelName := ← strD j "kernel_name" "", guards := ← listField parseGuardAuditSpec j "guards",
    loopTree := ← parseLoopTreeFuel 64 (jGet j "loop_tree"), maxStepBudget := ← reqNat j "max_step_budget",
    spinGraph := ← parseSpinWaitGraph (jGet j "spin_graph"), requireSideEffectBarriers := ← boolD j "require_side_effect_barriers" true }
  pure <| Json.mkObj [("ok", .bool (AIRLean.Prove.RobustnessCert.checkRobustnessCertB cert)),
    ("failures", arrMap AIRLean.Prove.RobustnessCert.RobustnessFailure.toJson (AIRLean.Prove.RobustnessCert.diagnoseRobustness cert))]

private def ctKindTable : List (String × AIRLean.Taint.ConstTimeCheck.CtKind) :=
  [("ct_branch_leak", .ctBranchLeak), ("branch", .ctBranchLeak), ("ct_addr_leak", .ctAddrLeak),
   ("addr", .ctAddrLeak), ("ct_select_regression", .ctSelectRegression), ("select_regression", .ctSelectRegression)]

private def parseCtRunObs (j : Json) : Except String AIRLean.Taint.ConstTimeCheck.CtRunObs := do
  pure { branchTrace := ← parsePairList "const_time: branch_trace entry must be [pc, taken]" parseNat parseBool j "branch_trace",
         addrTrace := ← parseTripleList "const_time: addr_trace entry must be [pc, buf, off]" parseNat parseNat parseInt j "addr_trace" }

private def parseCtTwoRunWitness (j : Json) : Except String AIRLean.Taint.ConstTimeCheck.CtTwoRunWitness := do
  let regs (k : String) := parsePairList s!"const_time: {k} entry must be [reg, val]" parseNat parseInt j k
  let mems (k : String) := parseTripleList s!"const_time: {k} entry must be [buf, off, val]" parseNat parseInt parseInt j k
  pure { kernel := ← strD j "kernel" "", secretBufs := ← natListField j "secret_bufs",
         regs1 := ← regs "regs1", regs2 := ← regs "regs2", mem1 := ← mems "mem1", mem2 := ← mems "mem2",
         obs1 := ← parseCtRunObs (jGet j "obs1"), obs2 := ← parseCtRunObs (jGet j "obs2") }

private def handleConstTime (j : Json) : Except String Json := do
  let staticLead? ← optSub j "static_lead" fun sj => do
    pure ({ kernel := ← strD sj "kernel" "", line := ← natD sj "line" 0,
            kind := ← parseEnumD "const_time: unknown kind" ctKindTable sj "kind" "ct_branch_leak",
            taintedReg := ← natD sj "tainted_reg" 0 } : AIRLean.Taint.ConstTimeCheck.CtStaticLead)
  let wit? ← optSub j "witness" parseCtTwoRunWitness
  let selectRegOk ← optSub j "select_regression" fun srj => do
    pure <| AIRLean.Taint.ConstTimeCheck.checkSelectRegressionB {
      sourceHasSelect := ← reqBool srj "source_has_select",
      airHasCondBrOnSecret := ← reqBool srj "air_has_cond_br_on_secret",
      pc := ← natD srj "pc" 0, twoRun := ← parseCtTwoRunWitness (jGet srj "two_run") }
  let (ok, tier, kind) := match AIRLean.Taint.ConstTimeCheck.classifyCtFinding staticLead? wit? with
    | none => (selectRegOk != some true, if selectRegOk == some true then "definite" else "none",
               if selectRegOk == some true then Json.str "ct-select-regression" else Json.null)
    | some (tier, kind) => (false, tier.toString, Json.str kind.toString)
  pure <| Json.mkObj [("ok", .bool ok), ("tier", .str tier), ("kind", kind), ("select_regression_confirmed", jOptBool selectRegOk)]

/-! ## Wave 8 Handlers -/

private def handleAirReduce (j : Json) : Except String Json := do
  let m ← parseModuleOrThrow "air_reduce parse error " (← reqStr j "text")
  let targetFnName? ← optStrField j "function"
  let steps : List AIRLean.IR.Reduce.ReduceStep ← if jGet j "steps" != .null then
      listField (fun sj => do match ← reqStr sj "kind" with
        | "backward_slice" => pure (AIRLean.IR.Reduce.ReduceStep.backwardSlice (← reqStr sj "target_block") (← reqNat sj "target_idx"))
        | "elim_dead" => pure (.elimDead (← strListField sj "keep_vars"))
        | "simplify_branches" => pure .simplifyBranches
        | other => throw s!"air_reduce: unknown step kind '{other}'") j "steps"
    else match ← strD j "mode" "elim_dead" with
      | "backward_slice" => pure [.backwardSlice (← reqStr j "target_block") (← reqNat j "target_idx")]
      | "simplify_branches" => pure [.simplifyBranches]
      | _ => pure [.elimDead (← strListField j "keep_vars")]
  let countInstrs (fns : List AIRLean.IR.Function) := fns.foldl (fun acc f => acc + AIRLean.IR.Reduce.fnInstrCount f) 0
  let fns' := m.functions.map fun f =>
    if targetFnName?.elim (!f.isDecl) (f.name == ·) then steps.foldl (fun cur st => AIRLean.IR.Reduce.reduceStep st cur) f else f
  pure <| okJson [("before_instrs", .num (countInstrs m.functions)), ("after_instrs", .num (countInstrs fns')),
    ("text", .str (printModuleText { m with functions := fns' }))]

private def wtoElemToJsonFuel : Nat → AIRLean.IR.WTO.WtoElem → Json
  | 0, _ => .str "<depth-limit>"
  | _ + 1, .vertex b => kindObj "vertex" [("block", .num b)]
  | fuel + 1, .comp h body => kindObj "component" [("head", .num h), ("body", arrMap (wtoElemToJsonFuel fuel) body)]

private def parseWtoElemFuel : Nat → Json → Except String AIRLean.IR.WTO.WtoElem
  | 0, _ => throw "wto_check: WTO depth limit exceeded"
  | fuel + 1, j => do match ← reqStr j "kind" with
    | "vertex" => .vertex <$> reqNat j "block"
    | "component" => .comp <$> reqNat j "head" <*> listField (parseWtoElemFuel fuel) j "body"
    | other => throw s!"wto_check: unknown WtoElem kind '{other}'"

private def handleWtoCheck (j : Json) : Except String Json := do
  let g : AIRLean.IR.CFG.Graph := (← listField (fun
    | .arr xs => List.toArray <$> xs.toList.mapM parseNat
    | v => throw s!"wto_check: graph row must be array of nats, got {v.compress}") j "graph").toArray
  let entry ← natD j "entry" 0
  let wto ← match jGet j "wto" with
    | .null => pure (AIRLean.IR.WTO.buildWto g entry)
    | .arr xs => xs.toList.mapM (parseWtoElemFuel 64)
    | v => throw s!"wto_check: wto must be array, got {v.compress}"
  let valid := AIRLean.IR.WTO.checkWtoB g (AIRLean.IR.WTO.computeReachable g entry) wto
  pure <| Json.mkObj [("ok", .bool valid), ("valid", .bool valid), ("wto", arrMap (wtoElemToJsonFuel 64) wto)]

private def handleMultiDimBounds (j : Json) : Except String Json := do
  let acc : AIRLean.Prove.MultiDimBounds.MultiDimAccess := {
    base := ← natD j "base" 0, off := ← natD j "off" 0,
    elemBytes := ← reqNat j "elem_bytes", bufBytes := ← reqNat j "buf_bytes",
    dims := ← listField (fun d => do pure ({ dim := ← reqNat d "dim", strideBound := ← reqNat d "stride_bound" } : AIRLean.Prove.MultiDimBounds.DimSpec)) j "dims" }
  let inBounds := AIRLean.Prove.MultiDimBounds.checkMultiDimBoundsB acc
  pure <| Json.mkObj [("ok", .bool inBounds), ("in_bounds", .bool inBounds),
    ("no_wrap_32", .bool (AIRLean.Prove.MultiDimBounds.checkMultiDimNoWrap32B acc)),
    ("no_wrap_64", .bool (AIRLean.Prove.MultiDimBounds.checkMultiDimNoWrap64B acc)),
    ("max_offset", .num (AIRLean.Prove.MultiDimBounds.maxOffset acc))]

/-! ## Wave 9 Handlers -/

private def litmusKindTable : List (String × AIRLean.Model.Litmus.LitmusKind) :=
  [("MP", .MP), ("SB", .SB), ("LB", .LB), ("IRIW", .IRIW), ("CoRR", .CoRR), ("WRC", .WRC), ("RWC", .RWC)]

/-- Shared `LitmusKind` parser reused by `Cmd.NativeChecks`. -/
def parseLitmusKindOpt (s : String) : Option AIRLean.Model.Litmus.LitmusKind := litmusKindTable.lookup s

private def parseLitmusKind := parseEnum "litmus: unknown kind" litmusKindTable
private def memScopeTable : List (String × AIRLean.Model.Litmus.MemScope) := [("threadgroup", .threadgroup), ("device", .device)]
private def memOrderTable : List (String × AIRLean.Model.Litmus.MemOrder) :=
  [("relaxed", .relaxed), ("acq_rel", .acqRel), ("acqRel", .acqRel), ("seq_cst", .seqCst), ("seqCst", .seqCst)]
private def fenceKindTable : List (String × AIRLean.Model.Litmus.FenceKind) :=
  [("none", .none), ("tg_barrier", .tgBarrier), ("tgBarrier", .tgBarrier),
   ("device_barrier", .deviceBarrier), ("deviceBarrier", .deviceBarrier), ("mtl_fence", .mtlFence), ("mtlFence", .mtlFence)]

private def parseLitmusParams (j : Json) :
    Except String (AIRLean.Model.Litmus.LitmusKind × AIRLean.Model.Litmus.MemScope ×
      AIRLean.Model.Litmus.MemOrder × AIRLean.Model.Litmus.FenceKind) := do
  pure (← parseLitmusKind (← reqStr j "kind"),
        ← parseEnumD "litmus: unknown scope" memScopeTable j "scope" "device",
        ← parseEnumD "litmus: unknown order" memOrderTable j "order" "relaxed",
        ← parseEnumD "litmus: unknown fence" fenceKindTable j "fence" "none")

private def resolveProfile (j : Json) : Except String AIRLean.Verdict.HardwareProfile := do
  match jGet j "profile" with
  | pj@(.obj _) => pure {
      id := ← strD pj "id" "custom", family := ← strD pj "family" "Apple9",
      macos := ← strD pj "macos" "", osBuild := ← strD pj "os_build" "",
      chip := ← strD pj "chip" "Apple Silicon",
      verifiedRules := ← strListField pj "verified_rules", verifiedSources := ← strListField pj "verified_sources" }
  | _ =>
    let pid ← strD j "profile_id" ""
    if pid.isEmpty then
      match AIRLean.Verdict.testedProfiles with | p :: _ => pure p | [] => throw "litmus_gate: no testedProfiles available"
    else
      (AIRLean.Verdict.testedProfiles.find? (·.id == pid)).elim (throw s!"litmus_gate: unknown profile_id '{pid}'") pure

private def handleLitmusGate (j : Json) : Except String Json := do
  let (kind, scope, order, fence) ← parseLitmusParams j
  let profile ← resolveProfile j
  let weakOutcome : AIRLean.Model.Litmus.LitmusOutcome ← match jGet j "weak_outcome" with
    | .arr #[a, b] => pure { r0 := ← parseNat a, r1 := ← parseNat b }
    | .arr #[a, b, c] => pure { r0 := ← parseNat a, r1 := ← parseNat b, r2 := ← parseNat c }
    | .arr #[a, b, c, d] => pure { r0 := ← parseNat a, r1 := ← parseNat b, r2 := ← parseNat c, r3 := ← parseNat d }
    | .null => pure (AIRLean.Model.Litmus.canonicalWeakOutcome kind)
    | v => throw s!"litmus_gate: weak_outcome must be [r0, r1, ...], got {v.compress}"
  let v := AIRLean.Verdict.LitmusGate.decideLitmus {
    test := { kind, scope, order, fence }, profile, totalIterations := ← natD j "total_iterations" 1000,
    weakCount := ← natD j "weak_count" 0, weakOutcome,
    hardwareConfirmed := ← boolD j "hardware_confirmed" false, reproducibleRuns := ← natD j "reproducible_runs" 1 }
  pure <| Json.mkObj [("profile_id", .str profile.id), ("classification", .str v.classification.code),
    ("tier", .str v.tier.code), ("flagged", .bool v.flagged), ("reason", .str v.reason)]

private def litmusNumActors : AIRLean.Model.Litmus.LitmusKind → Nat
  | .MP | .SB | .LB | .CoRR => 2 | .WRC | .RWC => 3 | .IRIW => 4

private def litmusWeakDesc : AIRLean.Model.Litmus.LitmusKind → String
  | .MP => "r0 == 1 && r1 == 0 (observed flag=1 with stale data=0)"
  | .SB => "r0 == 0 && r1 == 0 (both threads missed the other's store)"
  | .LB => "r0 == 1 && r1 == 1 (cyclic load-store reordering)"
  | .IRIW => "r0 == 1 && r1 == 0 && r2 == 1 && r3 == 0 (non-multi-copy-atomic writes)"
  | .CoRR => "r1 < r0 (same-location coherence violation)"
  | .WRC => "r0 == 1 && r1 == 1 && r2 == 0 (non-transitive write-to-read causality)"
  | .RWC => "r0 == 1 && r1 == 0 && r2 == 0 (read-to-write causality violation)"

private def emitLitmusFence (scope : AIRLean.Model.Litmus.MemScope) : AIRLean.Model.Litmus.FenceKind → String
  | .none => "/* no explicit fence */"
  | .tgBarrier =>
    let mf := if scope == .threadgroup then "mem_flags::mem_threadgroup" else "mem_flags::mem_device"
    s!"threadgroup_barrier({mf});"
  | .deviceBarrier => "atomic_thread_fence(mem_flags::mem_device, memory_order_seq_cst, thread_scope_device);"
  | .mtlFence => "atomic_thread_fence(mem_flags::mem_device, memory_order_seq_cst, thread_scope_device); /* mtl_fence */"

private def emitLitmusHelpers (scope : AIRLean.Model.Litmus.MemScope) (order : AIRLean.Model.Litmus.MemOrder) : String :=
  let addr := if scope == .threadgroup then "threadgroup" else "device"
  let mf := if scope == .threadgroup then "mem_flags::mem_threadgroup" else "mem_flags::mem_device"
  let ts := if scope == .threadgroup then "thread_scope_threadgroup" else "thread_scope_device"
  let fence := s!"  atomic_thread_fence({mf}, memory_order_seq_cst, {ts});\n"
  let (preS, postS, preL, postL) := match order with
    | .relaxed => ("", "", "", "") | .acqRel => (fence, "", "", fence) | .seqCst => (fence, fence, fence, fence)
  let loadBody := if postL.isEmpty then s!"{preL}  return atomic_load_explicit(p, memory_order_relaxed);\n"
    else s!"{preL}  uint v = atomic_load_explicit(p, memory_order_relaxed);\n{postL}  return v;\n"
  s!"static inline void litmus_store({addr} atomic_uint* p, uint v) \{\n{preS}  atomic_store_explicit(p, v, memory_order_relaxed);\n{postS}}\n" ++
  s!"static inline uint litmus_load({addr} atomic_uint* p) \{\n{loadBody}}\n"

private def emitLitmusBody (kind : AIRLean.Model.Litmus.LitmusKind) (fenceStmt : String) : String :=
  let actors : List (List String) := match kind with
    | .MP => [["litmus_store(px, 1u);", fenceStmt, "litmus_store(py, 1u);"],
              ["uint r0 = litmus_load(py);", fenceStmt, "uint r1 = litmus_load(px);",
               "out_regs[4u * k + 0u] = r0; out_regs[4u * k + 1u] = r1; out_regs[4u * k + 2u] = 0u; out_regs[4u * k + 3u] = 0u;"]]
    | .SB => [["litmus_store(px, 1u);", fenceStmt, "uint r0 = litmus_load(py);", "out_regs[4u * k + 0u] = r0; out_regs[4u * k + 2u] = 0u;"],
              ["litmus_store(py, 1u);", fenceStmt, "uint r1 = litmus_load(px);", "out_regs[4u * k + 1u] = r1; out_regs[4u * k + 3u] = 0u;"]]
    | .LB => [["uint r0 = litmus_load(px);", fenceStmt, "litmus_store(py, 1u);", "out_regs[4u * k + 0u] = r0; out_regs[4u * k + 2u] = 0u;"],
              ["uint r1 = litmus_load(py);", fenceStmt, "litmus_store(px, 1u);", "out_regs[4u * k + 1u] = r1; out_regs[4u * k + 3u] = 0u;"]]
    | .CoRR => [["litmus_store(px, 1u);", fenceStmt, "litmus_store(px, 2u);"],
                ["uint r0 = litmus_load(px);", fenceStmt, "uint r1 = litmus_load(px);",
                 "out_regs[4u * k + 0u] = r0; out_regs[4u * k + 1u] = r1; out_regs[4u * k + 2u] = 0u; out_regs[4u * k + 3u] = 0u;"]]
    | .WRC => [["litmus_store(px, 1u);", fenceStmt],
               ["uint r0 = litmus_load(px);", fenceStmt, "if (r0 == 1u) { litmus_store(py, 1u); }", "out_regs[4u * k + 0u] = r0;"],
               ["uint r1 = litmus_load(py);", fenceStmt, "uint r2 = litmus_load(px);",
                "out_regs[4u * k + 1u] = r1; out_regs[4u * k + 2u] = r2; out_regs[4u * k + 3u] = 0u;"]]
    | .RWC => [["litmus_store(px, 1u);", fenceStmt],
               ["uint r0 = litmus_load(px);", fenceStmt, "uint r1 = litmus_load(py);", "out_regs[4u * k + 0u] = r0; out_regs[4u * k + 1u] = r1;"],
               ["litmus_store(py, 1u);", fenceStmt, "uint r2 = litmus_load(px);", "out_regs[4u * k + 2u] = r2; out_regs[4u * k + 3u] = 0u;"]]
    | .IRIW => [["litmus_store(px, 1u);", fenceStmt], ["litmus_store(py, 1u);", fenceStmt],
                ["uint r0 = litmus_load(px);", fenceStmt, "uint r1 = litmus_load(py);", "out_regs[4u * k + 0u] = r0; out_regs[4u * k + 1u] = r1;"],
                ["uint r2 = litmus_load(py);", fenceStmt, "uint r3 = litmus_load(px);", "out_regs[4u * k + 2u] = r2; out_regs[4u * k + 3u] = r3;"]]
  let arms := actors.zipIdx.map fun (stmts, i) =>
    let hdr := if i == 0 then s!"  if (actor == {i}u) \{\n" else s!"  } else if (actor == {i}u) \{\n"
    hdr ++ String.join (stmts.map fun s => s!"    {s}\n")
  String.join arms ++ "  }"

private def handleLitmusKernel (j : Json) : Except String Json := do
  let (kind, scope, order, fence) ← parseLitmusParams j
  let cacheThrash ← boolD j "cache_thrash" true; let stride ← natD j "stride" 64
  let nActors := litmusNumActors kind
  let kname := s!"litmus_{kind.code.toLower}_{scope.code}_{order.code}_{fence.code}"
  let stress := if cacheThrash then
      "    uint s = tg * 1103515245u + lid * 12345u + seed;\n" ++
      "    for (uint i = 0u; i < 32u; ++i) { s = s * 1664525u + 1013904223u; scratch[(s >> 8u) & scratch_mask] = s; }\n    return;"
    else "    return;"
  let scratchParam := if cacheThrash then "device uint* scratch [[buffer(3)]], " else ""
  let scratchMaskParam := if cacheThrash then "constant uint& scratch_mask [[buffer(6)]], " else ""
  let (defs, xyParams, setup) := match scope with
    | .device => (s!"#define LITMUS_STRIDE {stride}u\n#define LITMUS_ACTORS {nActors}u\n",
        "    device atomic_uint* x_buf [[buffer(0)]],\n    device atomic_uint* y_buf [[buffer(1)]],\n",
        "  uint k = tg / LITMUS_ACTORS;\n  uint actor = tg % LITMUS_ACTORS;\n  if (k >= ntrials) { return; }\n" ++
        s!"  if (lid != 0u) \{\n{stress}\n  }\n" ++
        "  uint px_idx = ((k * 2654435761u + seed) % ntrials) * LITMUS_STRIDE;\n" ++
        "  uint py_idx = ((k * 40503u + seed * 7u + 13u) % ntrials) * LITMUS_STRIDE;\n" ++
        "  device atomic_uint* px = &x_buf[px_idx];\n  device atomic_uint* py = &y_buf[py_idx];\n")
    | .threadgroup => (s!"#define LITMUS_ACTORS {nActors}u\n",
        "    device atomic_uint* x_unused [[buffer(0)]],\n    device atomic_uint* y_unused [[buffer(1)]],\n",
        "  (void)x_unused; (void)y_unused;\n  uint k = tg;\n  if (k >= ntrials) { return; }\n" ++
        "  threadgroup atomic_uint tg_mem[64];\n" ++
        "  if (lid == 0u) { atomic_store_explicit(&tg_mem[0], 0u, memory_order_relaxed); atomic_store_explicit(&tg_mem[32], 0u, memory_order_relaxed); }\n" ++
        "  threadgroup_barrier(mem_flags::mem_threadgroup);\n  uint actor = lid >> 5u; uint lane = lid & 31u;\n" ++
        s!"  if (lane != 0u || actor >= LITMUS_ACTORS) \{\n{stress}\n  }\n" ++
        "  threadgroup atomic_uint* px = &tg_mem[0];\n  threadgroup atomic_uint* py = &tg_mem[32];\n")
  let src :=
    s!"// AIRLean Hardware Weak-Memory Litmus Kernel\n" ++
    s!"// kind={kind.code} scope={scope.code} order={order.code} fence={fence.code} cache_thrash={cacheThrash}\n" ++
    s!"// weak outcome: {litmusWeakDesc kind}\n#include <metal_stdlib>\nusing namespace metal;\n" ++
    s!"{defs}{emitLitmusHelpers scope order}\nkernel void {kname}(\n{xyParams}" ++
    "    device uint* out_regs [[buffer(2)]],\n" ++
    s!"    {scratchParam}constant uint& ntrials [[buffer(4)]],\n    constant uint& seed [[buffer(5)]],\n" ++
    s!"    {scratchMaskParam}uint lid [[thread_position_in_threadgroup]],\n    uint tg [[threadgroup_position_in_grid]]) \{\n" ++
    s!"{setup}{emitLitmusBody kind (emitLitmusFence scope fence)}\n}\n"
  pure <| okJson [("kernel_name", .str kname), ("num_actors", .num nActors), ("num_registers", .num nActors),
    ("uses_scratch", .bool cacheThrash), ("weak_outcome_description", .str (litmusWeakDesc kind)), ("source", .str src)]

/-! ## Master Dispatcher & Persistent Loop -/

private inductive OpHandler where
  | pure (f : Json → Except String Json)
  | io (f : Json → IO Json)

private def opTable : List (String × OpHandler) := [
  -- Wave 1
  ("abi_layout", .pure handleAbiLayout),
  ("alloc_mismatch", .pure handleAllocMismatch),
  ("fast_math_elision", .pure handleFastMathElision),
  ("compiler_triangulate", .pure (runTriangulate "opt_gpu_hash" "unopt_gpu_hash"
    (fun precond leanHash optGpuHash unoptGpuHash => AIRLean.Verdict.CompilerTriangulate.triangulate { precond, leanHash, optGpuHash, unoptGpuHash })
    .agxCompilerMiscompile)),
  ("fc_triangulate", .pure (runTriangulate "fc_gpu_hash" "const_gpu_hash"
    (fun precond leanHash fcGpuHash constGpuHash => AIRLean.Verdict.CompilerTriangulate.triangulateFc { precond, leanHash, fcGpuHash, constGpuHash })
    .fcSpecializationMiscompile)),
  ("msl_ub_lint", .pure handleMslUbLint),
  ("partial_tg", .pure handlePartialTg),
  ("partial_tg_reduction", .pure handlePartialTgReduction),
  ("metallib_audit", .io fun j =>
    match jStr? j "path" with
    | some path => auditMetallibPath path (jStr? j "text")
    | none => pure (errJson "metallib_audit: missing string 'path'")),
  -- Wave 2
  ("portability_check", .pure AIRLean.Verdict.PortabilityCheck.answerPortabilityCheck),
  ("opt_trace_gate", .pure AIRLean.Verdict.OptTraceGate.answerOptTraceGate),
  ("repair_hint", .pure AIRLean.Verdict.RepairHint.answerRepairHint),
  ("chain_equiv", .pure (fun j => pure (AIRLean.Prove.ChainEquiv.verifyChainFusionCertJson j))),
  ("batch_inv", .pure (fun j => pure (AIRLean.Prove.BatchInv.checkBatchIndependentJson j))),
  -- Wave 3
  ("fp_extract", .pure handleFpExtract),
  ("dual_ad", .pure handleDualAd),
  ("cancel_cert", .pure handleCancelCert),
  ("fastmath_div", .pure handleFastmathDiv),
  ("blame_cert", .pure handleBlameCert),
  ("cross_framework", .pure handleCrossFramework),
  -- Wave 4
  ("tile_mask_lint", .pure AIRLean.Verdict.TileMaskLint.answer),
  ("width_guard", .pure handleWidthGuard),
  ("quant_format", .pure handleQuantFormat),
  -- Wave 5
  ("remanence", .pure handleRemanence),
  ("indirect_unwritten", .pure handleIndirectUnwritten),
  ("frame_ring", .pure handleFrameRing),
  ("mtl4_order", .pure handleMtl4Order),
  ("arg_buf", .pure handleArgBuf),
  ("host_lifecycle", .pure handleHostLifecycle),
  ("fence_rules", .pure handleFenceRules),
  -- Wave 6
  ("mesh_state", .pure handleMeshState),
  ("quad_uniform", .pure handleQuadUniform),
  ("texel_race", .pure handleTexelRace),
  ("accel_order", .pure handleAccelOrder),
  ("render_feedback", .pure handleRenderFeedback),
  ("iosurface_check", .pure handleIosurfaceCheck),
  ("sort_check", .pure handleSortCheck),
  ("algo_oracle", .pure handleAlgoOracle),
  ("frontier_lint", .pure handleFrontierLint),
  ("alloc_ring", .pure handleAllocRing),
  ("cpu_ref_gate", .pure handleCpuRefGate),
  -- Wave 7
  ("spin_deadlock", .pure handleSpinDeadlock),
  ("exec_budget", .pure handleExecBudget),
  ("non_term", .pure handleNonTerm),
  ("bar_uniform", .pure handleBarUniform),
  ("coll_contract", .pure handleCollContract),
  ("tg_slice_alias", .pure handleTgSliceAlias),
  ("determinism_cert", .pure handleDeterminismCert),
  ("guard_audit", .pure handleGuardAudit),
  ("robustness_cert", .pure handleRobustnessCert),
  ("const_time", .pure handleConstTime),
  -- Wave 8
  ("air_reduce", .pure handleAirReduce),
  ("wto_check", .pure handleWtoCheck),
  ("multi_dim_bounds", .pure handleMultiDimBounds),
  -- Wave 9
  ("litmus_gate", .pure handleLitmusGate),
  ("litmus_kernel", .pure handleLitmusKernel)
]

/-- Complete self-discovery list of all supported `wavecheck` RPC operations across Waves 1–9. -/
def supportedOps : List String := "ping" :: opTable.map Prod.fst

/-- Pure JSON request dispatcher for all non-IO Wave 1–9 operations. -/
def answerPure (j : Json) : Except String Json :=
  match jGet j "op" with
  | .str "ping" => pure <| okJson [("ops", jStrArr supportedOps)]
  | .str op => match opTable.lookup op with
    | some (.pure f) => f j
    | _ => throw s!"wavecheck: unknown op '{op}'"
  | op => throw s!"wavecheck: op must be a string, got {op.compress}"

/-- IO-capable dispatcher (handles `metallib_audit` file reading plus all pure ops). -/
def answerIO (j : Json) : IO Json := do
  match jGet j "op" with
  | .str op => match opTable.lookup op with
    | some (.io f) => f j
    | _ => pure (match answerPure j with | .ok a => a | .error e => errJson e)
  | _ => pure (match answerPure j with | .ok a => a | .error e => errJson e)

/-- Persistent newline-delimited JSON-RPC loop (zero `partial def`). -/
def main : IO UInt32 := runJsonLoopIO answerIO (onParseErr := notJsonErr)

end AIRLean.Cmd.WaveCheck
