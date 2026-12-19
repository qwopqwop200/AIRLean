import AIRLean.IR.Parse
import AIRLean.Verdict.StageD
import AIRLean.Verdict.Replays

/-!
# `verdictcheck`'s requests that read files

The premises of `AirFacts`, `StageD` and `Replays` come from files Python names: the `.ll` file
of a launch (parsed here, `AIRLean.IR.Parse.parseModule`) and the bytes of GPU runs and of Lean's
reference runs. The facts of a `.ll` file are kept per path, size and modification time.

* `nondet` `{exact, plain_ok, ll, differs, fixups, oob}` -> `{tier, atomics}`;
  `atomics` `{ll}` -> `{atomics}` (whether the nondeterminism check can apply);
* `stage_d` (`airlean/gpu/diffexec.py`, `_stage_d`) -> `StageD.run`'s answer;
* `triage` -> `{verdict}`, `fill` -> `{observed, stable, differs}`, `live` -> `{reports}`;
* `air_facts` `{ll, kernel}` -> the facts `AirFacts` reads (for the differential test).
-/

namespace AIRLean.Verdict.Requests
open Lean AIRLean.Verdict AIRLean.Verdict.AirFacts AIRLean.Verdict.StageD

/-! ## JSON fields -/

def str? (j : Json) (k : String) : Option String :=
  match get j k with | .str s => some s | _ => none

def nat? (j : Json) (k : String) : Option Nat :=
  (int? (get j k)).bind fun i => if i ≥ 0 then some i.toNat else none

def natD (j : Json) (k : String) (d : Nat := 0) : Nat := (nat? j k).getD d

def intOpt (j : Json) (k : String) : Option Int :=
  match get j k with | .null => none | v => int? v

def arr (j : Json) (k : String) : List Json :=
  match get j k with | .arr a => a.toList | _ => []

def strList (j : Json) (k : String) : List String :=
  (arr j k).filterMap fun | .str s => some s | _ => none

def natList (j : Json) (k : String) : List Nat :=
  (arr j k).filterMap fun v => (int? v).bind fun i => if i ≥ 0 then some i.toNat else none

def at? (a : Array Json) (i : Nat) : Json := a[i]?.getD .null

def jsonNat (n : Nat) : Json := .num (n : Int)

def jsonOpt {α} (f : α → Json) : Option α → Json
  | some x => f x
  | none => .null

/-- A float as its binary64 bits (Python: `struct.unpack("<d", ...)`): exact both ways. -/
def floatBits (x : Float) : Json := jsonNat x.toBits.toNat

def bitsFloat (j : Json) : Float :=
  match int? j with
  | some i => Float.ofBits i.toNat.toUInt64
  | none => 0.0 / 0.0

/-! ## `.ll` facts, cached -/

/-- Parsed modules by path, size and modification time (`moduleOf`). -/
abbrev Cache := IO.Ref (Std.HashMap String (Option AIRLean.IR.Module))

/-- The parsed module of `path` (`none`: missing, unreadable, or the parser rejects it), kept
while the file keeps its size and modification time; at most 64 modules are kept. -/
def moduleOf (llCache : Cache) (path : String) : IO (Option AIRLean.IR.Module) := do
  let md ← try some <$> System.FilePath.metadata path catch _ => pure none
  let some md := md | return none
  let key := s!"{path}\x00{md.byteSize}\x00{md.modified.sec}.{md.modified.nsec}"
  if let some m := (← llCache.get)[key]? then return m
  let bytes ← try some <$> IO.FS.readBinFile path catch _ => pure none
  let m := bytes.bind fun b => (AIRLean.IR.Parse.parseModule b).toOption
  llCache.modify fun c => (if c.size ≥ 64 then {} else c).insert key m
  return m

/-- Whether the module at `path` may use atomics (`AirFacts.atomicsOf` over every function). -/
def atomicsOfFile (c : Cache) (ll : Option String) : IO (Option Bool) := do
  let some p := ll | return none
  return (← moduleOf c p).bind fun m => atomicsOf m m.functions

def codeOf (c : Cache) (ll : Option String) (kernel : String) : IO Code := do
  let none' : Code := { atomics := none, tensorOps := false, types := [], bytes := [], storeKind := none }
  let some p := ll | return none'
  return match ← moduleOf c p with
    | some m => Code.ofModule m kernel
    | none => none'

/-! ## Files of bytes -/

def readFile? (p : String) : IO (Option ByteArray) :=
  try some <$> IO.FS.readBinFile p catch _ => pure none

/-- The views `dir/{i}.data`, `dir/{i}.cls` of a reference run. -/
def loadRun (j : Json) : IO StageD.Run := do
  let dir := (str? j "dir").getD ""
  let idx := natList j "indices"
  let mut views : Std.HashMap Nat View := {}
  for i in idx do
    if let (some d, some c) := (← readFile? s!"{dir}/{i}.data", ← readFile? s!"{dir}/{i}.cls") then
      if d.size == c.size then views := views.insert i ⟨d, c⟩
  let findings := (arr j "findings").filterMap fun
    | .arr f => match at? f 0, at? f 1 with
      | .str kind, .str tier =>
        some { kind, tier, benign := truthy (at? f 2),
               elementAligned := ((int? (at? f 3)).map Int.toNat).getD 0,
               align := ((int? (at? f 4)).map Int.toNat).getD 0 : RunFinding }
      | _, _ => none
    | _ => none
  let facts : RunFacts :=
    { branch := nat? j "branch", dst := nat? j "dst",
      nonterminating := truthy (get j "nonterminating"), findings, tgsRun := natD j "tgs_run",
      rounded := natD j "rounded", roundFailed := truthy (get j "round_failed") }
  return { views := (views[·]?), facts, indices := idx }

def loadGpu (j : Json) : IO (Nat → Option ByteArray) := do
  let dir := (str? j "dir").getD ""
  let mut outs : Std.HashMap Nat ByteArray := {}
  for i in natList j "indices" do
    if let some b ← readFile? s!"{dir}/{i}.bin" then outs := outs.insert i b
  return (outs[·]?)

/-! ## Answers -/

def fkJson (k : Fk) : Json := .str k.name

def idxMap {α} (f : α → Json) (xs : List (Nat × α)) : Json :=
  Json.mkObj (xs.map fun (i, x) => (toString i, f x))

def elemsJson (es : List (Nat × Nat × Bool)) : Json :=
  .arr (es.map fun (e0, e1, w) => Json.arr #[jsonNat e0, jsonNat e1, .bool w]).toArray

def badJson (bs : List ApproxBad) : Json :=
  .arr (bs.map fun b => Json.arr #[jsonNat b.e0, floatBits b.spread, floatBits b.tol]).toArray

def strsJson (xs : List String) : Json := .arr (xs.map .str).toArray

def stageD (c : Cache) (j : Json) : IO Json := do
  let kernel := (str? j "kernel").getD ""
  let code ← codeOf c (str? j "ll") kernel
  let bindings := (arr j "bindings").filterMap fun
    | .arr b => match int? (at? b 0), int? (at? b 1) with
      | some i, some o => some { index := i.toNat, offset := o.toNat,
                                 bufferId := match at? b 2 with | .str s => s | _ => "" : Binding }
      | _, _ => none
    | _ => none
  let tol := match get j "tol" with
    | .arr t => { spread := bitsFloat (at? t 0), ulps := bitsFloat (at? t 1), rel := bitsFloat (at? t 2) }
    | _ => { spread := 0.0 / 0.0, ulps := 0.0 / 0.0, rel := 0.0 / 0.0 }
  let gpu ← (arr j "gpu").toArray.mapM loadGpu
  let L : Launch :=
    { code, bindings, gpu, tol, fixups := natD j "fixups",
      tgTotal := AIRLean.Rec.tgTotal ((str? j "dispatch_kind").getD "threadgroups")
        (natList j "grid").toArray (natList j "tpt").toArray }
  let some aj := (get? j "a") | throw (IO.userError "no run a")
  let a ← loadRun aj
  let b ← match get j "b" with | .null => pure none | v => some <$> loadRun v
  let mcs ← match get j "mc" with | .arr r => some <$> r.toList.mapM loadRun | _ => pure none
  let models ← (arr j "models").mapM fun m => do
    let some xj := get? m "x" | throw (IO.userError "model without x")
    pure { roundTo := natD m "round_to", x := ← loadRun xj,
           y := ← (match get m "y" with | .null => pure none | v => some <$> loadRun v),
           mcs := ← (match get m "mc" with | .arr r => some <$> r.toList.mapM loadRun | _ => pure none)
           : ModelRuns }
  let o := StageD.run { launch := L, a, b, mcs, models }
  let firstMatch := o.models.find? fun s => s.model.matches
  return Json.mkObj [
    ("caps", strsJson o.caps), ("kinds", idxMap fkJson o.cl.kinds),
    ("inferred", idxMap fkJson o.cl.inferred), ("order", .arr (o.cl.order.map jsonNat).toArray),
    ("full", .bool (a.full L)), ("tgs_total", jsonNat L.tgTotal),
    ("exact_bytes", jsonNat o.cl.exactBytes), ("nondet_bytes", jsonNat o.cl.nondetBytes),
    ("exact", idxMap elemsJson o.cl.exact), ("need_b", .bool o.needB),
    ("tainted_equal_bytes", jsonNat o.taintedEqual), ("approx_elems", jsonNat o.approxElems),
    ("cands", idxMap (fun c => .arr (c.map jsonNat).toArray) o.cands),
    ("approx_bad", idxMap badJson o.approxBad),
    ("misaligned", .bool o.misaligned), ("blocked", strsJson o.blocked),
    ("rounds", .arr (o.rounds.map jsonNat).toArray),
    ("need_approx", .bool (o.cl.order.any fun i => (o.cl.kinds.lookup i).isSome)),
    ("models", .arr (o.models.map fun s => Json.mkObj [
      ("round_to", jsonNat s.roundTo), ("why", jsonOpt .str s.why),
      ("exact_bytes", jsonNat s.exactBytes), ("approx_elems", jsonNat s.approxElems),
      ("mismatches", jsonOpt jsonNat s.mismatches), ("covered", .bool s.covered),
      ("need_mc", .bool s.needMc), ("matches", .bool s.model.matches)]).toArray),
    ("confirmed", .bool o.mis), ("round_to", jsonOpt (jsonNat ·.roundTo) (if o.mis then firstMatch else none)),
    ("found", .arr (o.found.map fun f => Json.mkObj [
      ("binding", jsonNat f.index), ("path", .str (if f.approx then "approx" else "exact")),
      ("kind", jsonOpt fkJson f.kind), ("elements", elemsJson f.elems), ("bad", badJson f.bad),
      ("tier", .str f.tier), ("rule", jsonOpt .str f.rule),
      ("signatures", .arr (f.sigs.map (jsonOpt .str)).toArray)]).toArray)]

def bufOf (j : Json) : Option Buf :=
  match j with
  | .arr b => do
    let i ← int? (at? b 0)
    let o ← int? (at? b 1)
    let n ← int? (at? b 2)
    pure { index := i, offset := o.toNat, length := n.toNat,
           allocLength := ((int? (at? b 3)).map Int.toNat).getD 0,
           bufferId := match at? b 4 with | .str s => s | _ => "", exact := isTrue (at? b 5) }
  | _ => none

def triageJ (j : Json) : Json :=
  let textures := (arr j "textures").filterMap fun
    | .arr t => (int? (at? t 0)).map fun ty => (ty.toNat, match at? t 1 with | .str s => some s | _ => none)
    | _ => none
  let v := triage ((str? j "kind").getD "") ((str? j "alloc").getD "") (intOpt j "offset")
    (intOpt j "bytes") (intOpt j "size") ((str? j "kernel").getD "") ((arr j "buffers").filterMap bufOf)
    ((arr j "targets").filterMap bufOf) textures ((str? j "status").getD "") (strList j "messages")
    (isTrue (get j "sure"))
  let applies := triageApplies ((str? j "kind").getD "") ((str? j "alloc").getD "")
    ((arr j "buffers").filterMap bufOf) ((arr j "targets").filterMap bufOf) textures
  Json.mkObj [("applies", .bool applies), ("binding", jsonOpt jsonNat (allocIndex ((str? j "alloc").getD ""))),
    ("verdict", if applies then jsonOpt .str v else .null)]

def fillJ (j : Json) : IO Json := do
  let runs ← (arr j "runs").mapM fun r => do
    match r with
    | .null => pure none
    | _ =>
      let claimed ← readFile? ((str? r "claimed").getD "")
      let outs ← (arr r "outputs").mapM fun o => match o with
        | .arr kv => do
          let k := (int? (at? kv 0)).getD (-1)
          pure ((← readFile? (match at? kv 1 with | .str s => s | _ => "")).map (k, ·))
        | _ => pure none
      pure (if outs.all Option.isSome then claimed.map ({ claimed := ·, outputs := outs.filterMap id } : ByteArray → FillRun)
            else none)
  let runs := if runs.all Option.isSome then runs.filterMap id else []
  let s := match natList j "sentinels" with | [a, b] => (a, b) | _ => (256, 256)
  let r := fill (isTrue (get j "write")) (natD j "offset") (natD j "nbytes") (natD j "length")
    (natD j "binding_offset") (natD j "alloc_length") (isTrue (get j "exact")) s runs
  let applies := fillApplies (natD j "offset") (natD j "nbytes") (natD j "length") (natD j "binding_offset")
    (natD j "alloc_length") (isTrue (get j "exact"))
  return match r with
    | some (o, st, df) => Json.mkObj [("applies", .bool true), ("observed", .bool o), ("stable", .bool st),
        ("differs", .bool df)]
    | none => Json.mkObj [("applies", .bool applies), ("observed", .null)]

def liveJ (j : Json) : Json :=
  let reps := (arr j "reports").zipIdx.map fun (r, i) =>
    let rs := match parseValidation (liveLines (strList r "lines")) with | [] => [unparsed] | rs => rs
    let apple := truthy (get r "apple")
    let codes := strList r "codes"
    Json.arr (rs.map fun x => Json.mkObj [("op", .str x.op), ("space", .str x.space),
      ("offset", jsonOpt jsonNat x.offset), ("address", jsonOpt .str x.address),
      ("function", jsonOpt .str x.function), ("frame", jsonOpt .str x.frame),
      ("kind", .str (findingKind x.op)), ("tier", .str (liveTier i x apple codes))]).toArray
  Json.mkObj [("reports", .arr reps.toArray)]

/-- The answer to a request of this file's ops, `none` for another op. -/
def answer? (c : Cache) (j : Json) : IO (Option (Except String Json)) := do
  let wrap (x : IO Json) : IO (Option (Except String Json)) := do
    try return some (.ok (← x)) catch e => return some (.error (toString e))
  match get j "op" with
  | .str "nondet" => wrap do
    let atomics ← atomicsOfFile c (str? j "ll")
    let t := nondetTier (isTrue (get j "exact")) (isTrue (get j "plain_ok")) atomics
      (isTrue (get j "differs")) (isTrue (get j "fixups")) (isTrue (get j "oob"))
    return Json.mkObj [("tier", jsonOpt .str t), ("atomics", jsonOpt .bool atomics)]
  | .str "atomics" => wrap do
    return Json.mkObj [("atomics", jsonOpt .bool (← atomicsOfFile c (str? j "ll")))]
  | .str "air_facts" => wrap do
    let kernel := (str? j "kernel").getD ""
    let some p := str? j "ll" | return Json.mkObj [("parsed", .bool false)]
    let some m ← moduleOf c p | return Json.mkObj [("parsed", .bool false)]
    let code := Code.ofModule m kernel
    return Json.mkObj [("parsed", .bool true), ("atomics", jsonOpt .bool (atomicsOf m m.functions)),
      ("kernel_atomics", jsonOpt .bool code.atomics), ("tensor_ops", .bool code.tensorOps),
      ("types", .arr (code.types.map fun (i, k, n) => Json.arr #[jsonNat i, jsonOpt fkJson k, jsonNat n]).toArray),
      ("bytes", .arr (code.bytes.map jsonNat).toArray), ("store_kind", jsonOpt fkJson code.storeKind)]
  | .str "stage_d" => wrap (stageD c j)
  | .str "triage" => wrap (pure (triageJ j))
  | .str "fill" => wrap (fillJ j)
  | .str "live" => wrap (pure (liveJ j))
  | _ => return none

end AIRLean.Verdict.Requests
