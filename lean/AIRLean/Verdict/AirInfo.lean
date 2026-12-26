import AIRLean.IR.Kernel
import AIRLean.IR.Devirt
import AIRLean.IR.Dump
import AIRLean.JsonUtil
import AIRLean.Verdict.AirFacts
import AIRLean.Verdict.Py

/-! # Kernel AIR metadata queries (`verdictcheck`) -/

namespace AIRLean.Verdict.AirInfo
open Lean AIRLean.IR AIRLean.Verdict.AirFacts
open AIRLean.JsonUtil (jOpt jOptNat jOptStr jStr jStrArr)

private def unparsed (reason : String) : Json :=
  Json.mkObj [("parsed", .bool false), ("reason", .str reason)]

private def unsupported (e : String) : Json :=
  Json.mkObj [("unsupported", .str e)]

initialize cache : IO.Ref (Std.HashMap String Json) ← IO.mkRef {}

def cached (ll key : String) (f : ByteArray → Json) : IO Json := do
  let md ← try some <$> System.FilePath.metadata ll catch _ => pure none
  let some md := md | return unparsed s!"cannot read {ll}"
  let k := s!"{ll}\x00{md.byteSize}\x00{md.modified.sec}.{md.modified.nsec}\x00{key}"
  if let some a := (← cache.get)[k]? then return a
  let b ← try IO.FS.readBinFile ll catch e => return unparsed s!"cannot read {ll}: {e}"
  let a := f b
  cache.modify fun c => (if c.size ≥ 256 then {} else c).insert k a
  return a

def packedElem? (raw : String) : Option String :=
  let s := ((raw.toLower.splitOn "<").headD "").trimAscii.toString
  let nonQual := (s.splitOn " ").filter fun w =>
    !w.isEmpty && !["const", "volatile", "device", "constant"].contains w
  match nonQual with
  | [tok] =>
    let tok := if tok.startsWith "metal::" then (tok.drop 7).toString else tok
    let tok := if tok.startsWith "packed_" then (tok.drop 7).toString else tok
    match tok with
    | "metal_fp8_e4m3_format" | "metal_fp8_e4m3" | "fp8_e4m3" | "fp8e4m3" => some "fp8_e4m3"
    | "metal_fp8_e5m2_format" | "metal_fp8_e5m2" | "fp8_e5m2" | "fp8e5m2" => some "fp8_e5m2"
    | "metal_fp8_ue8m0_format" | "metal_fp8_ue8m0" | "fp8_ue8m0" | "ue8m0" => some "fp8_ue8m0"
    | "metal_fp4_e2m1_format" | "metal_fp4_e2m1" | "fp4_e2m1" | "fp4e2m1" => some "fp4_e2m1"
    | _ => none
  | _ => none

def argJson (a : KernelArg) : Json :=
  let t := elemType a.typeName
  let elem := match Fk.ofString? t with
    | some k => .str k.name
    | none => match packedElem? a.typeName with
      | some pk => .str pk
      | none => if (intSizes.lookup t).isSome then .str "int" else .null
  Json.mkObj [("index", .num a.index), ("kind", .str (Dump.argKind a.kind)), ("name", .str a.name),
    ("type_name", .str a.typeName), ("address_space", jOptNat a.addressSpace),
    ("location_index", jOptNat a.location), ("access", jOptStr a.access),
    ("unused", .bool a.unused), ("elem", elem),
    ("type_size", jOptNat a.typeSize), ("align_size", jOptNat a.alignSize),
    ("buffer_size", jOptNat a.bufferSize), ("builtin", jOptStr a.builtin)]

def reached (m : AIRLean.IR.Module) (ki : KernelInfo) : Std.HashSet String :=
  let mdGlobals := ki.args.flatMap fun a => (a.raw.filter (·.startsWith "@")).map (·.drop 1 |>.toString)
  reach m (ki.name :: m.staticInits ++ (if m.staticInits.isEmpty then [] else ["llvm.global_ctors"]) ++ mdGlobals)

def kernelAnswer (b : ByteArray) (kernel : String) : Json :=
  match Kernel.parseKernel b kernel with
  | .error e => unparsed s!"line {e.line}: {e.msg}"
  | .ok m =>
    match m.kernels.find? (·.name == kernel) with
    | none => unparsed s!"{kernel} is not a kernel"
    | some ki =>
      let r := reached m ki
      let fcs := m.functionConstants.filter fun c => c.global.any r.contains
      let ext := ((m.globals.filter fun g => g.externallyInitialized && r.contains g.name).map (·.name)).toArray.qsort (· < ·)
      Json.mkObj [("parsed", .bool true), ("args", .arr (ki.args.map argJson).toArray),
        ("function_constants", .arr (fcs.map fun c => Json.mkObj [("global", jOptStr c.global),
          ("type", jOptStr c.type), ("name", jOptStr c.name), ("index", jOptNat c.index)]).toArray),
        ("ext_globals", .arr (ext.map .str)),
        ("store_kind", jOpt (fun k => .str k.name) (deviceStoreKind m.functions)),
        ("max_work_group_size", jOptNat ki.maxWorkGroupSize)]

def firstGlobal? (t : String) : Option String :=
  let cs := t.toList.toArray
  let plain (c : Char) : Bool := c.isAlphanum || "-$._".toList.contains c
  (List.range cs.size).findSome? fun i => do
    guard (cs[i]! == '@')
    if cs[i + 1]? == some '"' then
      let j ← (List.range' (i + 2) (cs.size - min cs.size (i + 2))).find? (cs[·]! == '"')
      return Lex.unesc (String.ofList (cs.extract (i + 2) j).toList)
    let e := Devirt.run cs plain (i + 1)
    guard (e > i + 1)
    return String.ofList (cs.extract (i + 1) e).toList

def kernelsAnswer (b : ByteArray) : Json :=
  match Parse.scan b true with
  | .error e => Json.mkObj [("reason", .str s!"line {e.line}: {e.msg}")]
  | .ok (t, _, _) =>
    Json.mkObj [("kernels", .arr ((Parse.entryRefs t).filterMap fun r =>
      (t.mdRaw.get? r).bind fun (txt, _) => (firstGlobal? txt).map .str))]

def zeroOf : Ty → String
  | .int _ => "0" | .float _ => "0.0" | .ptr .. => "null" | _ => "zeroinitializer"

def guardSite (m : AIRLean.IR.Module) (kernel : String) (line : Nat) : Option Json := do
  let (fn, blk, acc) ← m.functions.findSome? fun f => f.blocks.toList.findSome? fun b =>
    (b.instrs.find? (·.line == line)).map (f, b, ·)
  guard (fn.name == kernel)
  let (isLoad, ptr) ← match acc.op with | .load _ p _ => some (true, p) | .store _ p _ => some (false, p) | _ => none
  let .local pn _ := ptr | none
  let gep ← fn.blocks.toList.findSome? fun b => b.instrs.find? (·.res == some pn)
  let .gep _ (.local base _) [.local idx idxTy] := gep.op | none
  let pi ← fn.params.findIdx? (·.name == base)
  let arg ← (← m.kernels.find? (·.name == kernel)).args[pi]?
  let phis := fn.blocks.toList.flatMap fun b => b.instrs.toList.filterMap fun i =>
    match i.op with | .phi inc => if inc.any (·.2 == blk.label) then some (.num i.line) else none | _ => none
  return Json.mkObj [("op", .str (if isLoad then "load" else "store")), ("res", jOptStr acc.res),
    ("ty", if isLoad then .str (Dump.ty acc.ty) else .null),
    ("zero", if isLoad then .str (zeroOf acc.ty) else .null), ("label", .str blk.label),
    ("gep_line", .num gep.line), ("idx", .str idx), ("idx_ty", .str (Dump.ty idxTy)),
    ("arg", argJson arg), ("phis", .arr phis.toArray)]

def calledOf (j : Json) : List (String × String × List String) :=
  match get j "called" with
  | .arr a => a.toList.filterMap fun
    | .arr #[.str n, .str r, .arr ps] => some (n, r, ps.toList.filterMap JsonUtil.asStr?)
    | _ => none
  | _ => []

def calledJson (cs : List (String × String × List String)) : Json :=
  .arr (cs.map fun (n, r, ps) => Json.arr #[.str n, .str r, jStrArr ps]).toArray

def tablesOf (j : Json) : Except String (List Devirt.Table) := do
  let .arr ts := get j "tables" | throw "function_tables is not a list"
  ts.toList.mapM fun t => do
    let bad := s!"visible function table at buffer({(get t "index").compress}): its entries"
    let some idx := strictInt (get t "index") | throw bad
    if idx < 0 then throw bad
    let .arr es := get t "entries" | throw bad
    if strictInt (get t "size") != some (es.size : Int) then throw bad
    let entries ← es.toList.mapM fun
      | .null => pure none
      | .str s => if !s.isEmpty && s.all Devirt.nameC then pure (some s) else throw bad
      | _ => throw bad
    return { index := idx.toNat, entries }

def answer? (j : Json) : IO (Option Json) := do
  let ll := jStr j "ll"; let kernel := jStr j "kernel"
  match get j "op" with
  | .str "kernel" => return some (← cached ll s!"kernel\x00{kernel}" (kernelAnswer · kernel))
  | .str "kernels" => return some (← cached ll "kernels" kernelsAnswer)
  | .str "guard_site" =>
    let line := ((int? (get j "line")).getD 0).toNat
    return some (← cached ll s!"guard\x00{kernel}\x00{line}" fun b =>
      match Kernel.parseKernel b kernel with
      | .ok m => Json.mkObj [("site", (guardSite m kernel line).getD .null)]
      | .error _ => Json.mkObj [("site", .null)])
  | .str "devirtualize" =>
    return some <| match (do Devirt.devirtualize (jStr j "text") kernel (← tablesOf j)) with
      | .error e => unsupported e
      | .ok (text, changed, called) =>
        Json.mkObj [("text", .str text), ("changed", .bool changed), ("called", calledJson called)]
  | .str "devirt_check" =>
    return some <| match Devirt.checkCalled (jStr j "text") (calledOf j) with
      | .error e => unsupported e
      | .ok () => Json.mkObj [("unsupported", .null)]
  | _ => return none

end AIRLean.Verdict.AirInfo
