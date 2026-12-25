import Lean.Data.Json
import AIRLean.IR.Parse
import AIRLean.Overflow.Analyze
import AIRLean.Overflow.Inline
import AIRLean.Overflow.RunNI
import AIRLean.Overflow.AccumBounds
import AIRLean.Overflow.Search
import AIRLean.Verdict.Seal

namespace AIRLean.Cmd.OverflowCheck

/-!
`lake exe airlean-bin overflowcheck`: JSON decider exposing the 32-bit index overflow analysis of
`AIRLean.Overflow` for the Lean-native pipeline. One JSON request per input line, one JSON answer
per output line.

Request: `air` (the path of a `.ll` file) or `text` (the `.ll` text), parsed by the Lean parser
(`AIRLean.IR.Parse`; the last module parsed is kept while the bytes are the same), `kernel`, and
optionally `recorded` (analyse the
recorded launch: `rec` = `[[param, offset, bits, raw value], ...]` of the constant buffers,
`tptg`, `tgpg`, `tpg`), `fc` (`[[global, value or null], ...]`: function constants), `cap`
(largest buffer, bytes), `fuel` (steps per thread run) and `witness` (a list of
`{leaf key: value}` to run as threads).

With `search` (`cadical`, `conflicts`, `kernel_work`, `min_work`, `budget_ms`, `retries`, and
optionally `rec` (recorded constant-buffer values, shown in triggers), `launch` =
`{rec, tptg, tgpg, tpg}`, `trace` (a file the queries are appended to) and `lean_clean: false`
(search every access)), the whole analysis of the kernel: the free-size check above, the
recorded launch's check if `launch` is given, then the MAYWRAP search (`AIRLean.OvfSearch`) of
the accesses neither proves clean nor DEFINITE. Answer: the search's (`reports`, `accesses`,
`narrow_accesses`, `unknown`, `undecided`, `searched`, `lean_clean`, `error`, `work`) with
`lean_error` and `lean_definite`; `tool_error` if CaDiCaL failed.

Answer: `checked` (the invariant and the clean set passed `checkProg` / `cleanOK`; without it no
access is clean), and per access `verdict` `clean` (theorem `acc_exact`) or `maywrap`, the
offset interval, the `sext`/`zext` lines that may not fit (`points`), the `nsw`/`nuw` flags on the
offset's computation, and `wrap`: a thread run (`run_sound`) where the 64-bit offset the IR uses
is not the exact one. For a recorded launch the threads at the corners of the grid are run, and
`definite` says whether the wrap is a DEFINITE overflow (`definiteWrap`, `definite_sound`).
-/

open Lean (Json JsonNumber toJson)
open AIRLean.Overflow AIRLean.IR

def jint (i : Int) : Json := toJson i

def avJson : AV → Json
  | some I => Json.arr #[jint I.lo, jint I.hi]
  | none => Json.null

def getA (j : Json) (k : String) : Array Json := ((j.getObjVal? k).toOption.bind (·.getArr?.toOption)).getD #[]

def natOf (ctx : String) (v : Json) : Except String Nat :=
  match v.getInt? with
  | .ok i => if i < 0 then throw s!"{ctx}: expected non-negative integer, got {i}" else pure i.toNat
  | .error e => throw s!"{ctx}: {e}"

def optNat (j : Json) (k : String) (d : Nat) : Except String Nat :=
  match j.getObjVal? k with
  | .error _ | .ok .null => pure d
  | .ok v => natOf k v

def optBool (j : Json) (k : String) (d : Bool) : Except String Bool :=
  match j.getObjVal? k with
  | .error _ | .ok .null => pure d
  | .ok v => match v.getBool? with
    | .ok b => pure b
    | .error e => throw s!"{k}: {e}"

def natArr (j : Json) (k : String) (d : Array Nat) : Except String (Array Nat) := do
  match j.getObjVal? k with
  | .error _ | .ok .null => return d
  | .ok v =>
    let a ← match v.getArr? with
      | .ok a => pure a
      | .error e => throw s!"{k}: {e}"
    if a.size != 3 then throw s!"{k}: expected array of length 3, got {a.size}"
    a.mapM (natOf k)

def parseRec (j : Json) (k : String := "rec") : Except String (Std.HashMap (Nat × Nat × Nat) Int) := do
  match j.getObjVal? k with
  | .error _ | .ok .null => return {}
  | .ok v =>
    let arr ← match v.getArr? with
      | .ok a => pure a
      | .error e => throw s!"{k}: {e}"
    let mut recv : Std.HashMap (Nat × Nat × Nat) Int := {}
    for r in arr do
      let es ← match r.getArr? with
        | .ok a => pure a
        | .error e => throw s!"{k} entry: {e}"
      if es.size != 4 then
        throw s!"{k} entry: expected 4 elements [param, offset, bits, value], got {es.size}"
      let p ← natOf s!"{k}[0]" es[0]!
      let o ← natOf s!"{k}[1]" es[1]!
      let b ← natOf s!"{k}[2]" es[2]!
      let val ← match es[3]!.getInt? with
        | .ok i => pure i
        | .error e => throw s!"{k}[3]: {e}"
      recv := recv.insert (p, o, b) val
    return recv

def parseFc (j : Json) (k : String := "fc") : Except String (Std.HashMap String (Option Int)) := do
  match j.getObjVal? k with
  | .error _ | .ok .null => return {}
  | .ok v =>
    let arr ← match v.getArr? with
      | .ok a => pure a
      | .error e => throw s!"{k}: {e}"
    let mut fc : Std.HashMap String (Option Int) := {}
    for r in arr do
      let es ← match r.getArr? with
        | .ok a => pure a
        | .error e => throw s!"{k} entry: {e}"
      if es.size != 2 then
        throw s!"{k} entry: expected 2 elements [global, value], got {es.size}"
      let g ← match es[0]!.getStr? with
        | .ok s => pure s
        | .error e => throw s!"{k}[0]: {e}"
      let val ← match es[1]! with
        | .null => pure none
        | x => match x.getInt? with
          | .ok i => pure (some i)
          | .error e => throw s!"{k}[1]: {e}"
      fc := fc.insert g val
    return fc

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

/-- The havoc value of each register for one thread: witness values by key, else a default in
the register's range. -/
def picker (l : Lowered) (w : Std.HashMap String Int) : Nat → Int := Id.run do
  let mut m : Std.HashMap Nat Int := {}
  for b in l.prog.blocks do
    for i in b.ins do
      if let .havoc d lo hi := i then
        m := m.insert d (if lo ≤ 0 ∧ 0 ≤ hi then 0 else lo)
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
  | _, .ok (.str p) => try return .ok (← IO.FS.readBinFile p)
      catch e => return .error s!"cannot read {p}: {e}"
  | _, _ => return .error "no air or text"

def accumSpecJson (kindLabel : String) (spec : IntAccumSpec) : Json :=
  let v := classifyAccum spec
  let safe := accumSafeSigned32B spec
  let exceeds := accumExceedsSigned32B spec
  let (vStr, tierStr, reason) := match v with
    | .safe => ("safe", "SAFE", Json.null)
    | .suspect r => ("suspect", "SUSPECT", Json.str r)
    | .unknown => ("unknown", "UNKNOWN", Json.null)
  let (wStep, wEnd) := match accumWitness spec with
    | some (st, ev) => (jint st, jint ev)
    | none => (Json.null, Json.null)
  Json.mkObj [
    ("kind", Json.str kindLabel),
    ("init", jint spec.initVal),
    ("trip_count", toJson spec.tripCount),
    ("max_step", toJson spec.maxStep),
    ("step_lo", jint spec.stepLo),
    ("step_hi", jint spec.stepHi),
    ("bound", toJson (accumBound spec)),
    ("safe", Json.bool safe),
    ("exceeds", Json.bool exceeds),
    ("verdict", Json.str vStr),
    ("tier", Json.str tierStr),
    ("definite", Json.bool false),
    ("reason", reason),
    ("witness_step", wStep),
    ("witness_end", wEnd)
  ]

def detectedAccumJson (d : DetectedAccum) : Json :=
  (accumSpecJson d.kind.label d.spec)
    |>.setObjVal! "phi" (Json.str d.phi)
    |>.setObjVal! "line" (toJson d.line)

def handleAccumCheck (j : Json) : Except String Json := do
  let _ ← j.getObj?
  let tripCount ← natOf "trip_count" (← j.getObjVal? "trip_count")
  let initVal : Int ← match j.getObjVal? "init" with
    | .error _ | .ok .null => pure 0
    | .ok v => v.getInt?
  let kindStr := ((j.getObjVal? "kind").toOption.bind (·.getStr?.toOption)).getD "custom"
  let (label, spec) ← match kindStr with
    | "i8_mul_i8" | "i8*i8->i32" =>
      pure (AccumStepKind.i8MulI8.label, IntAccumSpec.ofKind .i8MulI8 tripCount initVal)
    | "u8_mul_u8" | "u8*u8->i32" =>
      pure (AccumStepKind.u8MulU8.label, IntAccumSpec.ofKind .u8MulU8 tripCount initVal)
    | "i8_mul_u8" | "i8*u8->i32" =>
      pure (AccumStepKind.i8MulU8.label, IntAccumSpec.ofKind .i8MulU8 tripCount initVal)
    | "i16_mul_i16" | "i16*i16->i32" =>
      pure (AccumStepKind.i16MulI16.label, IntAccumSpec.ofKind .i16MulI16 tripCount initVal)
    | "i32_sum" | "i32->i32" =>
      pure (AccumStepKind.i32Sum.label, IntAccumSpec.ofKind .i32Sum tripCount initVal)
    | "bounded" =>
      let m ← natOf "max_step" (← j.getObjVal? "max_step")
      pure ((AccumStepKind.bounded m).label, IntAccumSpec.ofKind (.bounded m) tripCount initVal)
    | "custom" =>
      let m ← natOf "max_step" (← j.getObjVal? "max_step")
      let lo : Int ← match j.getObjVal? "step_lo" with
        | .error _ | .ok .null => pure (-(m : Int))
        | .ok v => v.getInt?
      let hi : Int ← match j.getObjVal? "step_hi" with
        | .error _ | .ok .null => pure (m : Int)
        | .ok v => v.getInt?
      if !(lo ≤ hi && lo.natAbs ≤ m && hi.natAbs ≤ m) then
        throw s!"invalid accum step range [{lo}, {hi}] for max_step {m}"
      pure ("custom", { initVal, tripCount, maxStep := m, stepLo := lo, stepHi := hi })
    | other => throw s!"unknown accum_check kind: {other}"
  return accumSpecJson label spec

def handleCore (j : Json) (m : Module) : Except String Json := do
  let kname ← (← j.getObjVal? "kernel").getStr?
  let recorded ← optBool j "recorded" false
  let recv ← parseRec j
  let fc ← parseFc j
  let tptg ← natArr j "tptg" #[1, 1, 1]
  let tgpg ← natArr j "tgpg" #[1, 1, 1]
  let tpg ← natArr j "tpg" #[1, 1, 1]
  let ctx : Ctx := { recorded, recv, fc, tptg, tgpg, tpg }
  let capNat ← optNat j "cap" (2 ^ 36)
  let cap : Int := capNat
  let fuel ← optNat j "fuel" 300000
  let l ← lowerKernel m kname ctx
  let r := verdicts l
  let accSlices := accSliceRegs l
  let dataArr := l.data.foldl (fun (a : Array Bool) d => a.setIfInBounds d true)
    (Array.replicate l.prog.nregs false)
  let data := fun d => dataArr.getD d false
  let witnesses : List (Std.HashMap String Int) :=
    if recorded then corners tptg tgpg
    else (getA j "witness").toList.map fun w =>
      complete (match w.getObj? with
        | .ok kv => kv.toArray.foldl (fun (m : Std.HashMap String Int) (k, v) =>
            match v.getInt? with
            | .ok i => m.insert k i
            | .error _ => m) {}
        | .error _ => {})
  -- the best finding per access: untainted, in-buffer, and unguarded (no DemandedBits FP) first
  let mut best : Std.HashMap Nat (GuardedFinding × Nat) := {}
  let mut stops : Array Json := #[]
  for (w, wi) in witnesses.zipIdx do
    let (found, stop) := runGuarded l.prog (picker l w) data l.demandedGuards accSlices fuel
      l.prog.init (Array.replicate l.prog.nregs false) #[]
    stops := stops.push (Json.mkObj [("stop", Json.str stop), ("found", Json.arr (found.map fun x =>
      Json.mkObj [("id", toJson x.finding.id), ("ir", jint x.finding.ir), ("ex", jint x.finding.ex),
                  ("tainted", Json.bool x.finding.tainted),
                  ("demanded_reasons", toJson x.demandedReasons)]))])
    for gf in found do
      let fnd := gf.finding
      let size := ((l.accs[fnd.id]?).map (·.size)).getD 1
      let rank (x : GuardedFinding) : Nat :=
        let inCap := !x.finding.tainted && 0 ≤ x.finding.ex && x.finding.ex + size ≤ cap
        if inCap && x.demandedReasons.isEmpty then 2
        else if inCap then 1
        else 0
      match best.get? fnd.id with
      | some (old, _) => if rank gf > rank old then best := best.insert fnd.id (gf, wi)
      | none => best := best.insert fnd.id (gf, wi)
  let accs := r.accs.map fun v =>
    let (wrap, undecidedReasons, isDef) := match best.get? v.info.id with
      | some (gf, wi) =>
        let fnd := gf.finding
        let wj := Json.mkObj [("ir", jint fnd.ir), ("ex", jint fnd.ex),
            ("tainted", Json.bool fnd.tainted), ("run", toJson wi),
            ("demanded_reasons", toJson gf.demandedReasons),
            ("undecided", Json.bool (!gf.demandedReasons.isEmpty)),
            ("thread", Json.mkObj ((witnesses.getD wi {}).toList.map fun (k, x) => (k, jint x)))]
        (wj, gf.demandedReasons, recorded && definiteWrap cap v.info.size v.flags fnd gf.demandedReasons)
      | none => (Json.null, [], false)
    Json.mkObj [("id", toJson v.info.id), ("line", toJson v.info.line),
      ("kind", Json.str v.info.kind), ("arg", toJson v.info.arg), ("size", toJson v.info.size),
      ("verdict", Json.str (if v.clean then "clean" else "maywrap")),
      ("fits64", Json.bool v.fits64), ("off", avJson v.off),
      ("points", toJson v.points), ("flags", toJson v.flags),
      ("undecided_reasons", toJson undecidedReasons), ("wrap", wrap),
      ("definite", Json.bool isDef)]
  let accumChecks : Array Json := match m.function? kname with
    | some fn => (detectIntAccums m fn).map detectedAccumJson
    | none => #[]
  let dump ← optBool j "dump" false
  let prog := if dump then (l.prog.blocks.zipIdx.map fun (b, bi) =>
      Json.mkObj [("ins", Json.arr ((b.ins.zip ((l.lines.getD bi #[]).zip (l.flags.getD bi #[]))).map
        fun (i, ln, fl) => Json.str s!"{ln} {fl} {repr i}")),
        ("term", Json.str s!"{b.term.map fun (c, e) => s!"{repr c} -> {e.tgt} {repr e.moves}"}")]).toList
    else []
  return Json.mkObj <| [("kernel", Json.str kname), ("checked", Json.bool r.checked),
    ("iters", toJson r.iters), ("nregs", toJson l.prog.nregs),
    ("blocks", toJson l.prog.blocks.size), ("accesses", Json.arr accs),
    ("accum_checks", Json.arr accumChecks), ("runs", Json.arr stops)]
    ++ (if dump then [("prog", Json.arr prog.toArray)] else [])

def handle (j : Json) (m : Module) : Except String Json := do
  let kname ← (← j.getObjVal? "kernel").getStr?
  handleCore j (inlineCalls m kname)

private def defaultCadical : IO String := do
  if let some p ← IO.getEnv "AIRLEAN_CADICAL" then
    if !p.isEmpty then return p
  if let some dir := (← IO.appPath).parent then
    let sib := dir / "cadical"
    if ← sib.pathExists then return sib.toString
  if let some sr ← IO.getEnv "LEAN_SYSROOT" then
    let p : System.FilePath := sr / "bin" / "cadical"
    if ← p.pathExists then return p.toString
  return "cadical"

/-- The whole analysis of one kernel (`search` requests). -/
def searchKernel (j : Json) (m : Module) (sj : Json) : IO Json := do
  let t0 ← IO.monoMsNow
  let _ ← IO.ofExcept sj.getObj?
  let kname ← IO.ofExcept ((j.getObjVal? "kernel").bind (·.getStr?))
  let cap ← IO.ofExcept (optNat j "cap" (2 ^ 36))
  let _ ← IO.ofExcept (optNat j "fuel" 300000)
  let conflicts ← IO.ofExcept (optNat sj "conflicts" 50000)
  let kernelWork ← IO.ofExcept (optNat sj "kernel_work" 150000000000)
  let minWork ← IO.ofExcept (optNat sj "min_work" 20000000000)
  let budgetMs ← IO.ofExcept (optNat sj "budget_ms" 600000)
  let retries ← IO.ofExcept (optNat sj "retries" 2)
  let recv ← IO.ofExcept (parseRec sj)
  let fcMap ← IO.ofExcept (parseFc j)
  let fcv : Std.HashMap String Int := fcMap.fold (fun acc g ov =>
    match ov with
    | some v => acc.insert g v
    | none => acc) {}
  let leanFirst ← IO.ofExcept (optBool sj "lean_clean" true)
  let launch ← match sj.getObjVal? "launch" with
    | .error _ | .ok .null => pure none
    | .ok l =>
      let _ ← IO.ofExcept l.getObj?
      let _ ← IO.ofExcept (parseRec l)
      let _ ← IO.ofExcept (natArr l "tptg" #[1, 1, 1])
      let _ ← IO.ofExcept (natArr l "tgpg" #[1, 1, 1])
      let _ ← IO.ofExcept (natArr l "tpg" #[1, 1, 1])
      pure (some l)
  let m := inlineCalls m kname
  -- Lean first: accesses it proves clean need no search
  let (leanErr, clean) := if !leanFirst then (some "not asked", {}) else match handleCore j m with
    | .error e => (some e, ({} : Std.HashSet (Nat × String)))
    | .ok a =>
      let err := (a.getObjVal? "error").toOption.bind (·.getStr?.toOption)
      let checked := ((a.getObjVal? "checked").toOption.bind (·.getBool?.toOption)).getD false
      if !checked then (err, {}) else
      let accs := getA a "accesses"
      let key (x : Json) : Nat × String :=
        (((x.getObjVal? "line").toOption.bind (·.getNat?.toOption)).getD 0,
         ((x.getObjVal? "kind").toOption.bind (·.getStr?.toOption)).getD "")
      let verdict (x : Json) := ((x.getObjVal? "verdict").toOption.bind (·.getStr?.toOption)).getD ""
      let bad : Std.HashSet (Nat × String) :=
        accs.foldl (fun s x => if verdict x != "clean" then s.insert (key x) else s) {}
      (err, accs.foldl (fun s x => if verdict x == "clean" && !bad.contains (key x) then
        s.insert (key x) else s) {})
  -- with a recorded launch: a wrap in one of its threads is DEFINITE
  let mut definite : Array Json := #[]
  let mut leanErr := leanErr
  if let some l := launch then
    let rj := ["rec", "tptg", "tgpg", "tpg"].foldl (fun r k =>
      match l.getObjVal? k with
      | .ok v => r.setObjVal! k v
      | .error _ => r) (j.setObjVal! "recorded" (Json.bool true))
    match handleCore rj m with
    | .ok a =>
      definite := (getA a "accesses").filter fun x =>
        ((x.getObjVal? "definite").toOption.bind (·.getBool?.toOption)).getD false
    | .error e =>
      leanErr := match leanErr with
        | none | some "not asked" => some e
        | some prev => if prev == e then some prev else some s!"{prev}; launch: {e}"
  let defSet : Std.HashSet (Nat × String) := definite.foldl (fun s x =>
    s.insert (((x.getObjVal? "line").toOption.bind (·.getNat?.toOption)).getD 0,
              ((x.getObjVal? "kind").toOption.bind (·.getStr?.toOption)).getD "")) {}
  let trace ← match (sj.getObjVal? "trace").toOption.bind (·.getStr?.toOption) with
    | some p => some <$> IO.FS.Handle.mk p .append
    | none => pure none
  let defaultCad ← defaultCadical
  let cfg : AIRLean.OvfSearch.Cfg' := {
    cap := cap
    conflicts := conflicts
    kernelWork := kernelWork
    minWork := minWork
    budgetMs := budgetMs
    retries := retries
    cadical := ((sj.getObjVal? "cadical").toOption.bind (·.getStr?.toOption)).getD defaultCad
    trace := trace
    recorded := recv
    fcValues := fcv }
  try
    let r ← AIRLean.OvfSearch.analyzeKernel m kname cfg clean defSet t0
    return (r.setObjVal! "lean_error" (toJson leanErr)).setObjVal! "lean_definite" (Json.arr definite)
  catch e =>
    return Json.mkObj [("kernel", Json.str kname), ("tool_error", Json.str (toString e))]

/-- The answer to one request line; `last`: the bytes and parse of the previous module. A module
the parser rejects is an `error` answer (cannot check), as a malformed request is. -/
def answer (last : IO.Ref (Option (ByteArray × Module))) (line : String) : IO Json := do
  let err (e : String) := Json.mkObj [("error", Json.str e)]
  try
    let j ← IO.ofExcept (Json.parse line)
    if let .ok ac := j.getObjVal? "accum_check" then
      if ac != .null then
        return match handleAccumCheck ac with
          | .ok a => a
          | .error e => err e
    let b ← IO.ofExcept (← airBytes j)
    let m ← match ← last.get with
      | some (b', m) => if b' == b then pure m else parse b
      | none => parse b
    if let .ok sj := j.getObjVal? "search" then
      if sj != .null then
        return ← searchKernel j m sj
    return match handle j m with
      | .ok a => a
      | .error e => err e
  catch e => return err (toString e)
where
  parse (b : ByteArray) : IO Module := do
    last.set none
    match AIRLean.IR.Parse.parseModule b with
    | .ok m => last.set (some (b, m)); pure m
    | .error e => throw (IO.userError s!"parse error at line {e.line}: {e.msg}")

def sealAnswer (ans : Json) : IO Unit := do
  let kname := (ans.getObjValAs? String "kernel").toOption.getD ""
  let sealList (key : String) : IO Unit := do
    for acc in (ans.getObjValD key).getArr?.toOption.getD #[] do
      if (acc.getObjValAs? Bool "definite").toOption == some true then
        let ln := AIRLean.Verdict.Seal.optNat (acc.getObjValD "line")
        AIRLean.Verdict.Seal.appendRecord
          { decider := "overflowcheck", source := "overflow", kind := "integer-overflow",
            tier := AIRLean.Verdict.Seal.DEFINITE, kernel := kname, line := ln }
  sealList "accesses"
  sealList "lean_definite"

partial def loop (last : IO.Ref (Option (ByteArray × Module))) (stdin : IO.FS.Stream)
    (stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  if line.trimAscii.isEmpty then loop last stdin stdout else
  let ans ← answer last line
  sealAnswer ans
  stdout.putStrLn ans.compress
  stdout.flush
  loop last stdin stdout

def main : IO Unit := do
  loop (← IO.mkRef none) (← IO.getStdin) (← IO.getStdout)

end AIRLean.Cmd.OverflowCheck
