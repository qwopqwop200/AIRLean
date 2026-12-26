import AIRLean.JsonUtil
import AIRLean.IR.Parse
import AIRLean.Rec.Launches
import AIRLean.Verdict.StageD
import AIRLean.Verdict.Replays

/-! # `verdictcheck`'s requests that read files (`AIRLean.Verdict.Requests`) -/

namespace AIRLean.Verdict.Requests
open Lean AIRLean.JsonUtil AIRLean.Verdict AIRLean.Verdict.AirFacts AIRLean.Verdict.StageD

/-! ## JSON fields -/

def nat? (j : Json) (k : String) : Option Nat :=
  (strictInt (get j k)).bind fun i => if i ≥ 0 then some i.toNat else none

def intOpt (j : Json) (k : String) : Option Int :=
  match get j k with | .null => none | v => strictInt v

def at? (a : Array Json) (i : Nat) : Json := a[i]?.getD .null
def jsonNat (n : Nat) : Json := .num (n : Int)
def floatBits (x : Float) : Json := jsonNat x.toBits.toNat

def bitsFloat (j : Json) : Float :=
  match strictInt j with
  | some i => if 0 ≤ i && i < (2 ^ 64 : Int) then Float.ofBits i.toNat.toUInt64 else 0.0 / 0.0
  | none => 0.0 / 0.0

private def parseNatIO (what : String) (v : Json) : IO Nat :=
  match strictInt v with
  | some i => if i ≥ 0 then pure i.toNat else throw (IO.userError s!"{what} is negative: {i}")
  | none => throw (IO.userError s!"{what} is not a non-negative integer: {v.compress}")

def optNatIO (what : String) : Json → IO Nat
  | .null => pure 0 | v => parseNatIO what v

def optNatFieldIO (j : Json) (k : String) : IO (Option Nat) :=
  match get j k with | .null => pure none | v => some <$> parseNatIO k v

def reqNatIO (j : Json) (k : String) : IO Nat := parseNatIO k (get j k)

def optArr (j : Json) (k : String) : IO (List Json) :=
  match get j k with
  | .arr a => pure a.toList | .null => pure []
  | v => throw (IO.userError s!"{k} is not a list: {v.compress}")

def natListIO (j : Json) (k : String) : IO (List Nat) := do (← optArr j k).mapM (parseNatIO k)

def reqNatArr (j : Json) (k : String) : IO (Array Nat) := do
  let .arr a := get j k | throw (IO.userError s!"{k} must be a non-empty array of non-negative integers")
  if a.isEmpty then throw (IO.userError s!"{k} must be a non-empty array of non-negative integers")
  a.mapM (parseNatIO k)

/-! ## `.ll` facts & byte files -/

abbrev Cache := IO.Ref (Std.HashMap String (Option AIRLean.IR.Module))

def readFile? (p : String) : IO (Option ByteArray) :=
  try some <$> IO.FS.readBinFile p catch _ => pure none

def moduleOf (llCache : Cache) (path : String) : IO (Option AIRLean.IR.Module) := do
  let some md ← (try some <$> System.FilePath.metadata path catch _ => pure none) | return none
  let key := s!"{path}\x00{md.byteSize}\x00{md.modified.sec}.{md.modified.nsec}"
  if let some m := (← llCache.get)[key]? then return m
  let m := (← readFile? path).bind fun b => (AIRLean.IR.Parse.parseModule b).toOption
  llCache.modify fun c => (if c.size ≥ 64 then {} else c).insert key m
  return m

def atomicsOfFile (c : Cache) (ll : Option String) : IO (Option Bool) := do
  let some p := ll | return none
  return (← moduleOf c p).bind fun m => atomicsOf m m.functions

def codeOf (c : Cache) (ll : Option String) (kernel : String) : IO Code := do
  let none' : Code := { atomics := none, tensorOps := false, types := [], bytes := [], storeKind := none }
  let some p := ll | return none'
  return ((← moduleOf c p).map (Code.ofModule · kernel)).getD none'

def loadRun (j : Json) : IO StageD.Run := do
  let dir := jStr j "dir"; let idx ← natListIO j "indices"
  let mut views : Std.HashMap Nat View := {}
  for i in idx do
    if let (some d, some c) := (← readFile? s!"{dir}/{i}.data", ← readFile? s!"{dir}/{i}.cls") then
      if d.size == c.size then views := views.insert i ⟨d, c⟩
  let findings ← (← optArr j "findings").mapM fun
    | .arr f => match at? f 0, at? f 1 with
      | .str kind, .str tier => do
        pure { kind, tier, benign := truthy (at? f 2),
               elementAligned := ← optNatIO "element_aligned" (at? f 3),
               align := ← optNatIO "align" (at? f 4) : RunFinding }
      | _, _ => throw (IO.userError s!"malformed finding entry: {(Json.arr f).compress}")
    | v => throw (IO.userError s!"malformed finding entry: {v.compress}")
  let facts : RunFacts :=
    { branch := ← optNatFieldIO j "branch", dst := ← optNatFieldIO j "dst",
      nonterminating := truthy (get j "nonterminating"), findings, tgsRun := ← reqNatIO j "tgs_run",
      rounded := ← reqNatIO j "rounded", roundFailed := truthy (get j "round_failed") }
  return { views := (views[·]?), facts, indices := idx }

def loadGpu (j : Json) : IO (Nat → Option ByteArray) := do
  let dir := jStr j "dir"; let mut outs : Std.HashMap Nat ByteArray := {}
  for i in ← natListIO j "indices" do
    if let some b ← readFile? s!"{dir}/{i}.bin" then outs := outs.insert i b
  return (outs[·]?)

/-! ## Answers -/

def fkJson (k : Fk) : Json := .str k.name
def idxMap {α} (f : α → Json) (xs : List (Nat × α)) : Json := Json.mkObj (xs.map fun (i, x) => (toString i, f x))
def elemsJson (es : List (Nat × Nat × Bool)) : Json :=
  .arr (es.map fun (e0, e1, w) => Json.arr #[jsonNat e0, jsonNat e1, .bool w]).toArray
def badJson (bs : List ApproxBad) : Json :=
  .arr (bs.map fun b => Json.arr #[jsonNat b.e0, floatBits b.spread, floatBits b.tol]).toArray

private def optRun (j : Json) (k : String) : IO (Option StageD.Run) :=
  match get j k with | .null => pure none | v => some <$> loadRun v

private def optRuns (j : Json) (k : String) : IO (Option (List StageD.Run)) :=
  match get j k with | .arr r => some <$> r.toList.mapM loadRun | _ => pure none

def stageD (c : Cache) (j : Json) : IO Json := do
  let code ← codeOf c (jStr? j "ll") (jStr j "kernel")
  let bindings ← (← optArr j "bindings").mapM fun
    | .arr b => do
      let some i := strictInt (at? b 0) | throw (IO.userError s!"binding index is not an integer: {(at? b 0).compress}")
      let some o := strictInt (at? b 1) | throw (IO.userError s!"binding offset is not an integer: {(at? b 1).compress}")
      if i < 0 || o < 0 then throw (IO.userError s!"binding has negative index or offset: {i}, {o}")
      let bufferId ← match at? b 2 with
        | .str s => pure s | .null => pure ""
        | v => throw (IO.userError s!"binding buffer_id is not a string: {v.compress}")
      pure { index := i.toNat, offset := o.toNat, bufferId : Binding }
    | v => throw (IO.userError s!"malformed binding entry: {v.compress}")
  let tol : Tol := match get j "tol" with
    | .arr t => { spread := bitsFloat (at? t 0), ulps := bitsFloat (at? t 1), rel := bitsFloat (at? t 2) }
    | _ => { spread := 0.0 / 0.0, ulps := 0.0 / 0.0, rel := 0.0 / 0.0 }
  let gpu ← (jArr j "gpu").toArray.mapM loadGpu
  let dispatchKind ← match get j "dispatch_kind" with
    | .str "threadgroups" => pure "threadgroups" | .str "threads" => pure "threads"
    | v => throw (IO.userError s!"invalid dispatch_kind: {v.compress}")
  let grid ← reqNatArr j "grid"; let tpt ← reqNatArr j "tpt"
  if dispatchKind == "threads" && tpt.any (· == 0) then throw (IO.userError "tpt contains 0 axis for threads dispatch")
  let L : Launch :=
    { code, bindings, gpu, tol, fixups := ← reqNatIO j "fixups", tgTotal := AIRLean.Rec.tgTotal dispatchKind grid tpt }
  let some aj := get? j "a" | throw (IO.userError "no run a")
  let a ← loadRun aj; let b ← optRun j "b"; let mcs ← optRuns j "mc"
  let models ← (jArr j "models").mapM fun m => do
    let some xj := get? m "x" | throw (IO.userError "model without x")
    pure { roundTo := ← reqNatIO m "round_to", x := ← loadRun xj,
           y := ← optRun m "y", mcs := ← optRuns m "mc" : ModelRuns }
  let o := StageD.run { launch := L, a, b, mcs, models }
  let firstMatch := o.models.find? (·.model.matches)
  return Json.mkObj [
    ("caps", jStrArr o.caps), ("kinds", idxMap fkJson o.cl.kinds), ("inferred", idxMap fkJson o.cl.inferred),
    ("order", jNatArr o.cl.order), ("full", .bool (a.full L)), ("tgs_total", jsonNat L.tgTotal),
    ("exact_bytes", jsonNat o.cl.exactBytes), ("nondet_bytes", jsonNat o.cl.nondetBytes),
    ("exact", idxMap elemsJson o.cl.exact), ("need_b", .bool o.needB),
    ("tainted_equal_bytes", jsonNat o.taintedEqual), ("approx_elems", jsonNat o.approxElems),
    ("cands", idxMap jNatArr o.cands), ("approx_bad", idxMap badJson o.approxBad),
    ("misaligned", .bool o.misaligned), ("blocked", jStrArr o.blocked), ("rounds", jNatArr o.rounds),
    ("need_approx", .bool (o.cl.order.any fun i => (o.cl.kinds.lookup i).isSome)),
    ("models", .arr (o.models.map fun s => Json.mkObj [
      ("round_to", jsonNat s.roundTo), ("why", jOptStr s.why),
      ("exact_bytes", jsonNat s.exactBytes), ("approx_elems", jsonNat s.approxElems),
      ("mismatches", jOptNat s.mismatches), ("covered", .bool s.covered),
      ("need_mc", .bool s.needMc), ("matches", .bool s.model.matches)]).toArray),
    ("confirmed", .bool o.mis), ("round_to", jOpt (jsonNat ·.roundTo) (if o.mis then firstMatch else none)),
    ("found", .arr (o.found.map fun f => Json.mkObj [
      ("binding", jsonNat f.index), ("path", .str (if f.approx then "approx" else "exact")),
      ("kind", jOpt fkJson f.kind), ("elements", elemsJson f.elems), ("bad", badJson f.bad),
      ("tier", .str f.tier), ("rule", jOptStr f.rule),
      ("signatures", .arr (f.sigs.map jOptStr).toArray)]).toArray)]

private def optStrVal : Json → Option (Option String)
  | .str s => some (some s) | .null => some none | _ => none

def bufOf : Json → Option Buf
  | .arr b => do
    let i ← strictInt (at? b 0); let o ← strictInt (at? b 1); let n ← strictInt (at? b 2)
    guard (o ≥ 0 ∧ n ≥ 0)
    let al ← match at? b 3 with
      | .null => some 0 | v => do let a ← strictInt v; guard (a ≥ 0); pure a.toNat
    let bufferId := (← optStrVal (at? b 4)).getD ""
    let exact ← asBool? (at? b 5)
    pure { index := i, offset := o.toNat, length := n.toNat, allocLength := al, bufferId, exact }
  | _ => none

def texOf : Json → Option (Nat × Option String)
  | .arr t => do
    let ty ← strictInt (at? t 0); guard (ty ≥ 0)
    pure (ty.toNat, ← optStrVal (at? t 1))
  | _ => none

private def parseEntries {α} (j : Json) (k label : String) (f : Json → Option α) : IO (List α) := do
  (← optArr j k).mapM fun x => (f x).elim (throw (IO.userError s!"malformed {label} entry: {x.compress}")) pure

def triageJ (j : Json) : IO Json := do
  let buffers ← parseEntries j "buffers" "buffer" bufOf
  let targets ← parseEntries j "targets" "target" bufOf
  let textures ← parseEntries j "textures" "texture" texOf
  let kind := jStr j "kind"; let alloc := jStr j "alloc"
  let v := triage kind alloc (intOpt j "offset") (intOpt j "bytes") (intOpt j "size")
    (jStr j "kernel") buffers targets textures (jStr j "status") (jStrList j "messages") (isTrue (get j "sure"))
  let applies := triageApplies kind alloc buffers targets textures
  return Json.mkObj [("applies", .bool applies), ("binding", jOptNat (allocIndex alloc)),
    ("verdict", if applies then jOptStr v else .null)]

def fillJ (j : Json) : IO Json := do
  let runs ← (jArr j "runs").mapM fun
    | .null => pure none
    | r => do
      let claimed ← readFile? (jStr r "claimed")
      let outs ← (jArr r "outputs").mapM fun
        | .arr kv => do
          match strictInt (at? kv 0) with
          | some k => pure ((← readFile? ((asStr? (at? kv 1)).getD "")).map (k, ·))
          | none => pure none
        | _ => pure none
      pure (if outs.all Option.isSome then claimed.map fun c => ({ claimed := c, outputs := outs.filterMap id } : FillRun) else none)
  let runs := if runs.all Option.isSome then runs.filterMap id else []
  let sent? : Option (Nat × Nat) := match get j "sentinels" with
    | .arr #[ja, jb] => do
      let a ← strictInt ja; let b ← strictInt jb
      guard (0 ≤ a && a < 256 && 0 ≤ b && b < 256 && a != b)
      pure (a.toNat, b.toNat)
    | _ => none
  let params? : Option (Nat × Nat × Nat × Nat × Nat) := do
    pure (← nat? j "offset", ← nat? j "nbytes", ← nat? j "length", ← nat? j "binding_offset", ← nat? j "alloc_length")
  let r := do
    let s ← sent?; let (off, nb, len, bo, al) ← params?
    fill (isTrue (get j "write")) off nb len bo al (isTrue (get j "exact")) s runs
  let applies := (params?.map fun (off, nb, len, bo, al) =>
    fillApplies off nb len bo al (isTrue (get j "exact"))).getD false
  return match r with
    | some (o, st, df) => Json.mkObj [("applies", .bool true), ("observed", .bool o), ("stable", .bool st), ("differs", .bool df)]
    | none => Json.mkObj [("applies", .bool applies), ("observed", .null)]

def liveJ (j : Json) : Json :=
  let reps := (jArr j "reports").zipIdx.map fun (r, i) =>
    let lines := jStrList r "lines"; let fallbackFn := lines.findSome? functionOf
    let rs := match parseValidation (liveLines lines) with | [] => [unparsed] | rs => rs
    let apple := truthy (get r "apple"); let codes := jStrList r "codes"
    Json.arr (rs.map fun x => Json.mkObj [
      ("op", .str x.op), ("space", .str x.space), ("offset", jOptNat x.offset),
      ("address", jOptStr x.address), ("function", jOptStr (x.function <|> fallbackFn)),
      ("frame", jOptStr x.frame), ("kind", .str (findingKind x.op)), ("tier", .str (liveTier i x apple codes))]).toArray
  Json.mkObj [("reports", .arr reps.toArray)]

def answer? (c : Cache) (j : Json) : IO (Option (Except String Json)) := do
  let wrap (x : IO Json) : IO (Option (Except String Json)) := do
    try return some (.ok (← x)) catch e => return some (.error (toString e))
  match get j "op" with
  | .str "nondet" => wrap do
    let atomics ← atomicsOfFile c (jStr? j "ll")
    let t := nondetTier (isTrue (get j "exact")) (isTrue (get j "plain_ok")) atomics
      (isTrue (get j "differs")) (isTrue (get j "fixups")) (isTrue (get j "oob"))
    return Json.mkObj [("tier", jOptStr t), ("atomics", jOptBool atomics)]
  | .str "atomics" => wrap do return Json.mkObj [("atomics", jOptBool (← atomicsOfFile c (jStr? j "ll")))]
  | .str "air_facts" => wrap do
    let some p := jStr? j "ll" | return Json.mkObj [("parsed", .bool false)]
    let some m ← moduleOf c p | return Json.mkObj [("parsed", .bool false)]
    let code := Code.ofModule m (jStr j "kernel")
    return Json.mkObj [("parsed", .bool true), ("atomics", jOptBool (atomicsOf m m.functions)),
      ("kernel_atomics", jOptBool code.atomics), ("tensor_ops", .bool code.tensorOps),
      ("types", .arr (code.types.map fun (i, k, n) => Json.arr #[jsonNat i, jOpt fkJson k, jsonNat n]).toArray),
      ("bytes", jNatArr code.bytes), ("store_kind", jOpt fkJson code.storeKind)]
  | .str "stage_d" => wrap (stageD c j)
  | .str "triage" => wrap (triageJ j)
  | .str "fill" => wrap (fillJ j)
  | .str "live" => wrap (pure (liveJ j))
  | _ => return none

end AIRLean.Verdict.Requests
