import AIRLean.IR.Kernel
import AIRLean.IR.Devirt
import AIRLean.IR.Dump
import AIRLean.Verdict.AirFacts
import AIRLean.Verdict.Py

/-!
# What Python asks of a kernel's AIR (`verdictcheck`)

Python no longer parses AIR: what it needs of a kernel to set up its runs and word its reports it
asks here, of what the kernel uses of the `.ll` file (`IR.Kernel.parseKernel`).

* `kernel` `{ll, kernel}` -> `{parsed: true, args, function_constants, ext_globals, store_kind}`,
  or `{parsed: false, reason}`: the kernel's arguments (`[{index, kind, name, type_name,
  address_space, location_index, access, unused, elem}]`, `elem` the float type or `int` of a
  buffer's MSL element type, `AirFacts.elemType`), the function constants and externally
  initialised globals (sorted) the kernel reaches, and the one float type of its device stores
  (`AirFacts.deviceStoreKind`);
* `kernels` `{ll}` -> `{kernels}` (or `{reason}`): the names `!air.kernel` lists, in order;
* `guard_site` `{ll, kernel, line}` -> `{site}`: the load or store of the kernel at an AIR line
  whose address is `getelementptr` of a kernel parameter and one local index (the advisory
  patch's guard, `airlean/report/patch.py`), or null;
* `devirtualize` `{text, kernel, tables}` -> `{text, changed, called}` or `{unsupported}`
  (`IR.Devirt.devirtualize`; `tables` the dispatch's `function_tables`);
  `devirt_check` `{text, called}` -> `{unsupported}` (`IR.Devirt.checkCalled`, null when fine).

Answers of `kernel`, `kernels` and `guard_site` are kept per file (path, size and modification
time) and request.
-/

namespace AIRLean.Verdict.AirInfo
open Lean AIRLean.IR AIRLean.Verdict.AirFacts

def jstr (s : String) : Json := .str s
def jnat (n : Nat) : Json := .num (n : Int)
def jopt {α} (f : α → Json) : Option α → Json
  | some x => f x
  | none => .null

def str? (j : Json) (k : String) : Option String :=
  match get j k with | .str s => some s | _ => none

initialize cache : IO.Ref (Std.HashMap String Json) ← IO.mkRef {}

/-- The answer `f` gives the bytes of file `ll`, kept per path, size, modification time and `key`. -/
def cached (ll key : String) (f : ByteArray → Json) : IO Json := do
  let md ← try some <$> System.FilePath.metadata ll catch _ => pure none
  let some md := md | return Json.mkObj [("parsed", .bool false), ("reason", jstr s!"cannot read {ll}")]
  let k := s!"{ll}\x00{md.byteSize}\x00{md.modified.sec}.{md.modified.nsec}\x00{key}"
  if let some a := (← cache.get)[k]? then return a
  let b ← try IO.FS.readBinFile ll
    catch e => return Json.mkObj [("parsed", .bool false), ("reason", jstr s!"cannot read {ll}: {e}")]
  let a := f b
  cache.modify fun c => (if c.size ≥ 256 then {} else c).insert k a
  return a

/-- Recognize Metal 4.1 OCP packed float buffer element types (`fp8_e4m3`, `fp8_e5m2`,
`fp8_ue8m0`, `fp4_e2m1`) from an AIR `arg_type_name` string using exact Metal type tokens. -/
def packedElem? (raw : String) : Option String :=
  let s := ((raw.toLower.splitOn "<").headD "").trimAscii.toString
  let ws := (s.splitOn " ").filter (!·.isEmpty)
  let nonQual := ws.filter fun w => w != "const" && w != "volatile" && w != "device" && w != "constant"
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
    | some k => jstr k.name
    | none => match packedElem? a.typeName with
      | some pk => jstr pk
      | none => if (intSizes.lookup t).isSome then jstr "int" else .null
  Json.mkObj [("index", jnat a.index), ("kind", jstr (Dump.argKind a.kind)), ("name", jstr a.name),
    ("type_name", jstr a.typeName), ("address_space", jopt jnat a.addressSpace),
    ("location_index", jopt jnat a.location), ("access", jopt jstr a.access),
    ("unused", .bool a.unused), ("elem", elem),
    ("type_size", jopt jnat a.typeSize), ("align_size", jopt jnat a.alignSize),
    ("buffer_size", jopt jnat a.bufferSize), ("builtin", jopt jstr a.builtin)]

/-- The globals the kernel reaches: from it, the static initialisers and the globals its
arguments' metadata names (`air.function_constant` guards), through code and initialisers. -/
def reached (m : AIRLean.IR.Module) (ki : KernelInfo) : Std.HashSet String :=
  let mdGlobals := ki.args.flatMap fun a => (a.raw.filter (·.startsWith "@")).map (·.drop 1 |>.toString)
  reach m (ki.name :: m.staticInits ++ (if m.staticInits.isEmpty then [] else ["llvm.global_ctors"])
    ++ mdGlobals)

def kernelAnswer (b : ByteArray) (kernel : String) : Json :=
  match Kernel.parseKernel b kernel with
  | .error e => Json.mkObj [("parsed", .bool false), ("reason", jstr s!"line {e.line}: {e.msg}")]
  | .ok m =>
    match m.kernels.find? (·.name == kernel) with
    | none => Json.mkObj [("parsed", .bool false), ("reason", jstr s!"{kernel} is not a kernel")]
    | some ki =>
      let r := reached m ki
      let fcs := m.functionConstants.filter fun c => match c.global with
        | some g => r.contains g
        | none => false
      Json.mkObj [("parsed", .bool true), ("args", .arr (ki.args.map argJson).toArray),
        ("function_constants", .arr (fcs.map fun c => Json.mkObj [("global", jopt jstr c.global),
          ("type", jopt jstr c.type), ("name", jopt jstr c.name), ("index", jopt jnat c.index)]).toArray),
        ("ext_globals", .arr (((m.globals.filter fun g => g.externallyInitialized && r.contains g.name).map
          (·.name)).toArray.qsort (· < ·) |>.map jstr)),
        ("store_kind", jopt (jstr ·.name) (deviceStoreKind m.functions)),
        ("max_work_group_size", jopt jnat ki.maxWorkGroupSize)]

/-- The name of the first `@` token of a metadata node's text (`"quoted"` or plain). -/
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
  | .error e => Json.mkObj [("reason", jstr s!"line {e.line}: {e.msg}")]
  | .ok (t, _, _) =>
    let refs := Parse.entryRefs t
    Json.mkObj [("kernels", .arr (refs.filterMap fun r =>
      (t.mdRaw.get? r).bind fun (txt, _) => (firstGlobal? txt).map jstr))]

def zeroOf : Ty → String
  | .int _ => "0"
  | .float _ => "0.0"
  | .ptr .. => "null"
  | _ => "zeroinitializer"

/-- The guard site at `line` (`guard_site`), or none. -/
def guardSite (m : AIRLean.IR.Module) (kernel : String) (line : Nat) : Option Json := do
  let (fn, blk, acc) ← m.functions.findSome? fun f => f.blocks.toList.findSome? fun b =>
    (b.instrs.find? (·.line == line)).map (f, b, ·)
  guard (fn.name == kernel)
  let (isLoad, ptr) ← match acc.op with
    | .load _ p _ => some (true, p)
    | .store _ p _ => some (false, p)
    | _ => none
  let .local pn _ := ptr | none
  let gep ← fn.blocks.toList.findSome? fun b => b.instrs.find? (·.res == some pn)
  let .gep _ (.local base _) [.local idx idxTy] := gep.op | none
  let pi ← fn.params.findIdx? (·.name == base)
  let ki ← m.kernels.find? (·.name == kernel)
  let arg ← ki.args[pi]?
  let phis := fn.blocks.toList.flatMap fun b => b.instrs.toList.filterMap fun i =>
    match i.op with
    | .phi inc => if inc.any (·.2 == blk.label) then some (jnat i.line) else none
    | _ => none
  return Json.mkObj [("op", jstr (if isLoad then "load" else "store")), ("res", jopt jstr acc.res),
    ("ty", if isLoad then jstr (Dump.ty acc.ty) else .null),
    ("zero", if isLoad then jstr (zeroOf acc.ty) else .null), ("label", jstr blk.label),
    ("gep_line", jnat gep.line), ("idx", jstr idx), ("idx_ty", jstr (Dump.ty idxTy)),
    ("arg", argJson arg), ("phis", .arr phis.toArray)]

def calledOf (j : Json) : List (String × String × List String) :=
  match get j "called" with
  | .arr a => a.toList.filterMap fun c => match c with
    | .arr #[.str n, .str r, .arr ps] => some (n, r, ps.toList.filterMap fun | .str s => some s | _ => none)
    | _ => none
  | _ => []

def calledJson (cs : List (String × String × List String)) : Json :=
  .arr (cs.map fun (n, r, ps) => Json.arr #[jstr n, jstr r, .arr (ps.map jstr).toArray]).toArray

/-- The recorded tables (`airlean/engine/pipeline.py` sends `function_tables`), or why they cannot be
read: every table's entries are a list of its size, each null or a `[\w.$]+` name. -/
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

/-- The answer to a request of this file's ops, `none` for another op. -/
def answer? (j : Json) : IO (Option Json) := do
  let ll := (str? j "ll").getD ""
  let kernel := (str? j "kernel").getD ""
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
    let r := do
      let tables ← tablesOf j
      Devirt.devirtualize ((str? j "text").getD "") kernel tables
    return some <| match r with
      | .error e => Json.mkObj [("unsupported", jstr e)]
      | .ok (text, changed, called) =>
        Json.mkObj [("text", jstr text), ("changed", .bool changed), ("called", calledJson called)]
  | .str "devirt_check" =>
    return some <| match Devirt.checkCalled ((str? j "text").getD "") (calledOf j) with
      | .error e => Json.mkObj [("unsupported", jstr e)]
      | .ok () => Json.mkObj [("unsupported", .null)]
  | _ => return none

end AIRLean.Verdict.AirInfo
