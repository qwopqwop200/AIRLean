import Lean.Data.Json
import AIRLean.IR.Parse
import AIRLean.Overflow.Analyze
import AIRLean.Overflow.Inline
import AIRLean.Overflow.RunNI
import AIRLean.Overflow.AccumBoundsDefs
import AIRLean.Overflow.Search
import AIRLean.Verdict.Seal
import AIRLean.JsonUtil
import Cmd.JsonRpc

namespace AIRLean.Cmd.OverflowCheck

/-! `lake exe airlean-bin overflowcheck`: JSON decider for 32-bit index overflow analysis,
accumulator bounds (`accum_check`), and MAYWRAP symbolic search (`AIRLean.Overflow`, `AIRLean.OvfSearch`). -/

open Lean (Json JsonNumber toJson)
open AIRLean.Overflow AIRLean.IR AIRLean.JsonUtil AIRLean.Cmd.JsonRpc

def avJson : AV → Json
  | some I => Json.arr #[toJson I.lo, toJson I.hi]
  | none => Json.null

def natOf (ctx : String) (v : Json) : Except String Nat :=
  match v.getInt? with
  | .ok i => if i < 0 then throw s!"{ctx}: expected non-negative integer, got {i}" else pure i.toNat
  | .error e => throw s!"{ctx}: {e}"

private def optField {α : Type} (j : Json) (k : String) (d : α) (p : Json → Except String α) : Except String α :=
  match j.getObjVal? k with | .error _ | .ok .null => pure d | .ok v => p v

def optNat (j : Json) (k : String) (d : Nat) : Except String Nat := optField j k d (natOf k)

def optBool (j : Json) (k : String) (d : Bool) : Except String Bool :=
  optField j k d fun v => v.getBool?.mapError (s!"{k}: {·}")

def natArr (j : Json) (k : String) (d : Array Nat) : Except String (Array Nat) :=
  optField j k d fun v => do
    let a ← v.getArr?.mapError (s!"{k}: {·}")
    if a.size != 3 then throw s!"{k}: expected array of length 3, got {a.size}"
    a.mapM (natOf k)

private def parseTupleMap {K V : Type} [BEq K] [Hashable K] (j : Json) (k : String)
    (arity : Nat) (shape : String) (dec : Array Json → Except String (K × V)) :
    Except String (Std.HashMap K V) :=
  optField j k {} fun v => do
    let arr ← v.getArr?.mapError (s!"{k}: {·}")
    let mut acc : Std.HashMap K V := {}
    for r in arr do
      let es ← r.getArr?.mapError (s!"{k} entry: {·}")
      if es.size != arity then throw s!"{k} entry: expected {arity} elements {shape}, got {es.size}"
      let (key, val) ← dec es
      acc := acc.insert key val
    return acc

def parseRec (j : Json) (k : String := "rec") : Except String (Std.HashMap (Nat × Nat × Nat) Int) :=
  parseTupleMap j k 4 "[param, offset, bits, value]" fun es => do
    pure ((← natOf s!"{k}[0]" es[0]!, ← natOf s!"{k}[1]" es[1]!, ← natOf s!"{k}[2]" es[2]!),
          ← es[3]!.getInt?.mapError (s!"{k}[3]: {·}"))

def parseFc (j : Json) (k : String := "fc") : Except String (Std.HashMap String (Option Int)) :=
  parseTupleMap j k 2 "[global, value]" fun es => do
    let g ← es[0]!.getStr?.mapError (s!"{k}[0]: {·}")
    let val ← match es[1]! with | .null => pure none | x => some <$> x.getInt?.mapError (s!"{k}[1]: {·}")
    pure (g, val)

/-- Builtin values a partial witness leaves out, consistent with `freeAssumes`. -/
def complete (w : Std.HashMap String Int) : Std.HashMap String Int := Id.run do
  let mut w := w
  for ax in axes do
    let g (k : String) := w.get? s!"{k}.{ax}"
    let tptg := (g "tptg").getD 1
    let tid? := g "tid"
    let lid := (g "lid").getD ((tid?.map (· % tptg)).getD 0)
    let tgid := (g "tgid").getD ((tid?.map (· / tptg)).getD 0)
    let tid := tid?.getD (tgid * tptg + lid)
    for (k, v) in [("tptg", tptg), ("lid", lid), ("tgid", tgid), ("tid", tid),
                   ("tgpg", (g "tgpg").getD (tgid + 1)), ("tpg", (g "tpg").getD (tid + 1))] do
      if !(w.contains s!"{k}.{ax}") then w := w.insert s!"{k}.{ax}" v
  return w

def picker (l : Lowered) (w : Std.HashMap String Int) : Nat → Int := Id.run do
  let mut m : Std.HashMap Nat Int := {}
  for b in l.prog.blocks do
    for i in b.ins do
      if let .havoc d lo hi := i then m := m.insert d (if lo ≤ 0 ∧ 0 ≤ hi then 0 else lo)
  for (r, k) in l.keyOf do
    if let some v := w.get? k then m := m.insert r v
  return fun r => m.getD r 0

/-- Corner threads of a recorded launch. -/
def corners (tptg tgpg : Array Nat) : List (Std.HashMap String Int) := Id.run do
  let mut out : List (Std.HashMap String Int) := [{}]
  for ax in [0:3] do
    let a := axes[ax]!
    let gs := [0, (tgpg.getD ax 1 : Int) - 1].eraseDups
    let ls := [0, (tptg.getD ax 1 : Int) - 1].eraseDups
    out := out.flatMap fun m => gs.flatMap fun g => ls.map fun l =>
      (m.insert s!"tgid.{a}" g).insert s!"lid.{a}" l
  return out

/-- The `.ll` bytes of a request. -/
def airBytes (j : Json) : IO (Except String ByteArray) := do
  match j.getObjVal? "text", j.getObjVal? "air" with
  | .ok (.str t), _ => return .ok t.toUTF8
  | _, .ok (.str p) => try return .ok (← IO.FS.readBinFile p) catch e => return .error s!"cannot read {p}: {e}"
  | _, _ => return .error "no air or text"

def accumSpecJson (kindLabel : String) (spec : IntAccumSpec) : Json :=
  let (vStr, tierStr, reason) := match classifyAccum spec with
    | .safe => ("safe", "SAFE", Json.null)
    | .suspect r => ("suspect", "SUSPECT", Json.str r)
    | .unknown => ("unknown", "UNKNOWN", Json.null)
  let (wStep, wEnd) := (accumWitness spec).elim (Json.null, Json.null) fun (st, ev) => (toJson st, toJson ev)
  Json.mkObj [
    ("kind", Json.str kindLabel), ("init", toJson spec.initVal), ("trip_count", toJson spec.tripCount),
    ("max_step", toJson spec.maxStep), ("step_lo", toJson spec.stepLo), ("step_hi", toJson spec.stepHi),
    ("bound", toJson (accumBound spec)), ("safe", Json.bool (accumSafeSigned32B spec)),
    ("exceeds", Json.bool (accumExceedsSigned32B spec)), ("verdict", Json.str vStr),
    ("tier", Json.str tierStr), ("definite", Json.bool false), ("reason", reason),
    ("witness_step", wStep), ("witness_end", wEnd)]

def detectedAccumJson (d : DetectedAccum) : Json :=
  (accumSpecJson d.kind.label d.spec) |>.setObjVal! "phi" (Json.str d.phi) |>.setObjVal! "line" (toJson d.line)

private def accumKindAliases : List (String × AccumStepKind) :=
  [("i8_mul_i8", .i8MulI8), ("i8*i8->i32", .i8MulI8), ("u8_mul_u8", .u8MulU8), ("u8*u8->i32", .u8MulU8),
   ("i8_mul_u8", .i8MulU8), ("i8*u8->i32", .i8MulU8), ("i16_mul_i16", .i16MulI16),
   ("i16*i16->i32", .i16MulI16), ("i32_sum", .i32Sum), ("i32->i32", .i32Sum)]

def handleAccumCheck (j : Json) : Except String Json := do
  let _ ← j.getObj?
  let tripCount ← natOf "trip_count" (← j.getObjVal? "trip_count")
  let initVal ← optField j "init" (0 : Int) Json.getInt?
  let kindStr := jStr j "kind" "custom"
  let (label, spec) ← match accumKindAliases.lookup kindStr with
    | some k => pure (k.label, IntAccumSpec.ofKind k tripCount initVal)
    | none => match kindStr with
      | "bounded" =>
        let m ← natOf "max_step" (← j.getObjVal? "max_step")
        pure ((AccumStepKind.bounded m).label, IntAccumSpec.ofKind (.bounded m) tripCount initVal)
      | "custom" =>
        let m ← natOf "max_step" (← j.getObjVal? "max_step")
        let lo ← optField j "step_lo" (-(m : Int)) Json.getInt?
        let hi ← optField j "step_hi" (m : Int) Json.getInt?
        if !(lo ≤ hi && lo.natAbs ≤ m && hi.natAbs ≤ m) then
          throw s!"invalid accum step range [{lo}, {hi}] for max_step {m}"
        pure ("custom", { initVal, tripCount, maxStep := m, stepLo := lo, stepHi := hi })
      | other => throw s!"unknown accum_check kind: {other}"
  return accumSpecJson label spec

def handleCore (j : Json) (m : Module) : Except String Json := do
  let kname ← (← j.getObjVal? "kernel").getStr?
  let recorded ← optBool j "recorded" false
  let tptg ← natArr j "tptg" #[1, 1, 1]; let tgpg ← natArr j "tgpg" #[1, 1, 1]
  let ctx : Ctx := { recorded, recv := ← parseRec j, fc := ← parseFc j, tptg, tgpg, tpg := ← natArr j "tpg" #[1, 1, 1] }
  let cap : Int := ← optNat j "cap" (2 ^ 36)
  let fuel ← optNat j "fuel" 300000
  let l ← lowerKernel m kname ctx
  let r := verdicts l
  let accSlices := accSliceRegs l
  let dataArr := l.data.foldl (fun (a : Array Bool) d => a.setIfInBounds d true) (Array.replicate l.prog.nregs false)
  let witnesses : List (Std.HashMap String Int) :=
    if recorded then corners tptg tgpg
    else (jArr j "witness").map fun w =>
      complete (match w.getObj? with
        | .ok kv => kv.toArray.foldl (fun (m : Std.HashMap String Int) (k, v) =>
            match v.getInt? with | .ok i => m.insert k i | .error _ => m) {}
        | .error _ => {})
  let mut best : Std.HashMap Nat (GuardedFinding × Nat) := {}
  let mut stops : Array Json := #[]
  for (w, wi) in witnesses.zipIdx do
    let (found, stop) := runGuarded l.prog (picker l w) (fun d => dataArr.getD d false)
      l.demandedGuards accSlices fuel l.prog.init (Array.replicate l.prog.nregs false) #[]
    stops := stops.push (Json.mkObj [("stop", Json.str stop), ("found", Json.arr (found.map fun x =>
      Json.mkObj [("id", toJson x.finding.id), ("ir", toJson x.finding.ir), ("ex", toJson x.finding.ex),
                  ("tainted", Json.bool x.finding.tainted), ("demanded_reasons", toJson x.demandedReasons)]))])
    for gf in found do
      let fnd := gf.finding
      let size := ((l.accs[fnd.id]?).map (·.size)).getD 1
      let rank (x : GuardedFinding) : Nat :=
        let inCap := !x.finding.tainted && 0 ≤ x.finding.ex && x.finding.ex + size ≤ cap
        if inCap && x.demandedReasons.isEmpty then 2 else if inCap then 1 else 0
      match best.get? fnd.id with
      | some (old, _) => if rank gf > rank old then best := best.insert fnd.id (gf, wi)
      | none => best := best.insert fnd.id (gf, wi)
  let accs := r.accs.map fun v =>
    let (wrap, undecidedReasons, isDef) := match best.get? v.info.id with
      | some (gf, wi) =>
        let fnd := gf.finding
        let wj := Json.mkObj [("ir", toJson fnd.ir), ("ex", toJson fnd.ex),
            ("tainted", Json.bool fnd.tainted), ("run", toJson wi),
            ("demanded_reasons", toJson gf.demandedReasons),
            ("undecided", Json.bool (!gf.demandedReasons.isEmpty)),
            ("thread", Json.mkObj ((witnesses.getD wi {}).toList.map fun (k, (x : Int)) => (k, toJson x)))]
        (wj, gf.demandedReasons, recorded && definiteWrap cap v.info.size v.flags fnd gf.demandedReasons)
      | none => (Json.null, [], false)
    Json.mkObj [("id", toJson v.info.id), ("line", toJson v.info.line),
      ("kind", Json.str v.info.kind), ("arg", toJson v.info.arg), ("size", toJson v.info.size),
      ("verdict", Json.str (if v.clean then "clean" else "maywrap")),
      ("fits64", Json.bool v.fits64), ("off", avJson v.off),
      ("points", toJson v.points), ("flags", toJson v.flags),
      ("undecided_reasons", toJson undecidedReasons), ("wrap", wrap), ("definite", Json.bool isDef)]
  let accumChecks : Array Json := (m.function? kname).elim #[] fun fn => (detectIntAccums m fn).map detectedAccumJson
  let dump ← optBool j "dump" false
  let prog := if dump then (l.prog.blocks.zipIdx.map fun (b, bi) =>
      Json.mkObj [("ins", Json.arr ((b.ins.zip ((l.lines.getD bi #[]).zip (l.flags.getD bi #[]))).map
        fun (i, ln, fl) => Json.str s!"{ln} {fl} {repr i}")),
        ("term", Json.str s!"{b.term.map fun (c, e) => s!"{repr c} -> {e.tgt} {repr e.moves}"}")]).toList
    else []
  return Json.mkObj <| [("kernel", Json.str kname), ("checked", Json.bool r.checked),
    ("iters", toJson r.iters), ("nregs", toJson l.prog.nregs), ("blocks", toJson l.prog.blocks.size),
    ("accesses", Json.arr accs), ("accum_checks", Json.arr accumChecks), ("runs", Json.arr stops)]
    ++ (if dump then [("prog", Json.arr prog.toArray)] else [])

def handle (j : Json) (m : Module) : Except String Json := do
  handleCore j (inlineCalls m (← (← j.getObjVal? "kernel").getStr?))

private def defaultCadical : IO String := do
  if let some p ← IO.getEnv "AIRLEAN_CADICAL" then if !p.isEmpty then return p
  if let some dir := (← IO.appPath).parent then
    let sib := dir / "cadical"; if ← sib.pathExists then return sib.toString
  if let some sr ← IO.getEnv "LEAN_SYSROOT" then
    let p : System.FilePath := sr / "bin" / "cadical"; if ← p.pathExists then return p.toString
  return "cadical"

/-- The whole analysis of one kernel (`search` requests). -/
def searchKernel (j : Json) (m : Module) (sj : Json) : IO Json := do
  let t0 ← IO.monoMsNow
  let (kname, cap, conflicts, kernelWork, minWork, budgetMs, retries, recv, fcv, leanFirst, launch) ← IO.ofExcept do
    let _ ← sj.getObj?
    let kname ← (j.getObjVal? "kernel").bind (·.getStr?)
    let cap ← optNat j "cap" (2 ^ 36)
    let _ ← optNat j "fuel" 300000
    let conflicts ← optNat sj "conflicts" 50000
    let kernelWork ← optNat sj "kernel_work" 150000000000
    let minWork ← optNat sj "min_work" 20000000000
    let budgetMs ← optNat sj "budget_ms" 600000
    let retries ← optNat sj "retries" 2
    let recv ← parseRec sj
    let fcMap ← parseFc j
    let fcv : Std.HashMap String Int := fcMap.fold (fun acc g ov => ov.elim acc (acc.insert g ·)) {}
    let leanFirst ← optBool sj "lean_clean" true
    let launch ← optField sj "launch" none fun l => do
      let _ ← l.getObj?; let _ ← parseRec l
      for k in ["tptg", "tgpg", "tpg"] do let _ ← natArr l k #[1, 1, 1]
      pure (some l)
    pure (kname, cap, conflicts, kernelWork, minWork, budgetMs, retries, recv, fcv, leanFirst, launch)
  let m := inlineCalls m kname
  let (leanErr, clean) := if !leanFirst then (some "not asked", {}) else match handleCore j m with
    | .error e => (some e, ({} : Std.HashSet (Nat × String)))
    | .ok a =>
      let err := jStr? a "error"
      if !jBool a "checked" then (err, {}) else
      let accs := jArr a "accesses"
      let key (x : Json) : Nat × String := (jNat x "line", jStr x "kind")
      let bad : Std.HashSet (Nat × String) :=
        accs.foldl (fun s x => if jStr x "verdict" != "clean" then s.insert (key x) else s) {}
      (err, accs.foldl (fun s x => if jStr x "verdict" == "clean" && !bad.contains (key x) then s.insert (key x) else s) {})
  let mut definite : Array Json := #[]
  let mut leanErr := leanErr
  if let some l := launch then
    let rj := ["rec", "tptg", "tgpg", "tpg"].foldl (fun r k =>
      match l.getObjVal? k with | .ok v => r.setObjVal! k v | .error _ => r) (j.setObjVal! "recorded" (Json.bool true))
    match handleCore rj m with
    | .ok a => definite := ((jArr a "accesses").filter fun x => jBool x "definite").toArray
    | .error e =>
      leanErr := match leanErr with
        | none | some "not asked" => some e
        | some prev => some (if prev == e then prev else s!"{prev}; launch: {e}")
  let defSet : Std.HashSet (Nat × String) := definite.foldl (fun s x => s.insert (jNat x "line", jStr x "kind")) {}
  let trace ← match jStr? sj "trace" with | some p => some <$> IO.FS.Handle.mk p .append | none => pure none
  let cfg : AIRLean.OvfSearch.Cfg' := {
    cap, conflicts, kernelWork, minWork, budgetMs, retries,
    cadical := jStr sj "cadical" (← defaultCadical), trace, recorded := recv, fcValues := fcv }
  try
    let r ← AIRLean.OvfSearch.analyzeKernel m kname cfg clean defSet t0
    return (r.setObjVal! "lean_error" (toJson leanErr)).setObjVal! "lean_definite" (Json.arr definite)
  catch e =>
    return Json.mkObj [("kernel", Json.str kname), ("tool_error", Json.str (toString e))]

def answer (last : IO.Ref (Option (ByteArray × Module))) (j : Json) : IO Json := do
  let pureReply : Except String Json → Json | .ok a => a | .error e => bareErrJson e
  try
    if let some ac := jGet? j "accum_check" then
      if ac != .null then return pureReply (handleAccumCheck ac)
    let b ← IO.ofExcept (← airBytes j)
    let m ← match ← last.get with
      | some (b', m) => if b' == b then pure m else parse b
      | none => parse b
    if let some sj := jGet? j "search" then
      if sj != .null then return ← searchKernel j m sj
    return pureReply (handle j m)
  catch e => return bareErrJson (toString e)
where
  parse (b : ByteArray) : IO Module := do
    last.set none
    match AIRLean.IR.Parse.parseModule b with
    | .ok m => last.set (some (b, m)); pure m
    | .error e => throw (IO.userError s!"parse error at line {e.line}: {e.msg}")

def sealAnswer (ans : Json) : IO Unit := do
  let kname := jStr ans "kernel"
  for key in ["accesses", "lean_definite"] do
    for acc in jArr ans key do
      if jBool? acc "definite" == some true then
        AIRLean.Verdict.Seal.appendRecord
          { decider := "overflowcheck", source := "overflow", kind := "integer-overflow",
            tier := AIRLean.Verdict.Seal.DEFINITE, kernel := kname,
            line := AIRLean.Verdict.Seal.optNat (acc.getObjValD "line") }

def main : IO Unit := do
  let last ← IO.mkRef (none : Option (ByteArray × Module))
  runJsonLoopUnitIO (lax := false) (onParseErr := bareErrJson) fun j => do
    let ans ← answer last j; sealAnswer ans; pure ans

end AIRLean.Cmd.OverflowCheck
