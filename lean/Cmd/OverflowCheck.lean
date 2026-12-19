import Lean.Data.Json
import AIRLean.IR.Parse
import AIRLean.Overflow.Analyze
import AIRLean.Overflow.Inline
import AIRLean.Overflow.RunNI
import AIRLean.Overflow.Search
import AIRLean.Verdict.Seal

namespace AIRLean.Cmd.OverflowCheck

/-!
`lake exe airlean-bin overflowcheck`: the 32-bit index overflow analysis for
`airlean/checks/overflow.py`. One JSON request per input line, one JSON answer per output line.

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

def getI (j : Json) (k : String) : Option Int := (j.getObjVal? k).toOption.bind (·.getInt?.toOption)
def getA (j : Json) (k : String) : Array Json := ((j.getObjVal? k).toOption.bind (·.getArr?.toOption)).getD #[]

def natArr (j : Json) (k : String) (d : Array Nat) : Array Nat :=
  let a := getA j k
  if a.size == 3 then a.map fun x => (x.getNat?.toOption).getD 1 else d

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

def handleCore (j : Json) (m : Module) : Except String Json := do
  let kname ← (← j.getObjVal? "kernel").getStr?
  let recorded := ((j.getObjVal? "recorded").toOption.bind (·.getBool?.toOption)).getD false
  let mut recv : Std.HashMap (Nat × Nat × Nat) Int := {}
  for r in getA j "rec" do
    match (r.getArrVal? 0).toOption.bind (·.getNat?.toOption),
          (r.getArrVal? 1).toOption.bind (·.getNat?.toOption),
          (r.getArrVal? 2).toOption.bind (·.getNat?.toOption),
          (r.getArrVal? 3).toOption.bind (·.getInt?.toOption) with
    | some p, some o, some b, some v => recv := recv.insert (p, o, b) v
    | _, _, _, _ => pure ()
  let mut fc : Std.HashMap String (Option Int) := {}
  for r in getA j "fc" do
    if let some g := (r.getArrVal? 0).toOption.bind (·.getStr?.toOption) then
      fc := fc.insert g ((r.getArrVal? 1).toOption.bind (·.getInt?.toOption))
  let tptg := natArr j "tptg" #[1, 1, 1]
  let tgpg := natArr j "tgpg" #[1, 1, 1]
  let ctx : Ctx := { recorded, recv, fc, tptg, tgpg, tpg := natArr j "tpg" #[1, 1, 1] }
  let cap := (getI j "cap").getD (2 ^ 36)
  let fuel := ((getI j "fuel").getD 300000).toNat
  let l ← lowerKernel m kname ctx
  let r := verdicts l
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
  -- the best finding per access: untainted and inside the buffer first
  let mut best : Std.HashMap Nat (Finding × Nat) := {}
  let mut stops : Array Json := #[]
  for (w, wi) in witnesses.zipIdx do
    let (found, stop) := run l.prog (picker l w) data fuel l.prog.init
      (Array.replicate l.prog.nregs false) #[]
    stops := stops.push (Json.mkObj [("stop", Json.str stop), ("found", Json.arr (found.map fun x =>
      Json.mkObj [("id", toJson x.id), ("ir", jint x.ir), ("ex", jint x.ex),
                  ("tainted", Json.bool x.tainted)]))])
    for fnd in found do
      let size := ((l.accs[fnd.id]?).map (·.size)).getD 1
      let good (x : Finding) := !x.tainted && 0 ≤ x.ex && x.ex + size ≤ cap
      match best.get? fnd.id with
      | some (old, _) => if !good old && good fnd then best := best.insert fnd.id (fnd, wi)
      | none => best := best.insert fnd.id (fnd, wi)
  let accs := r.accs.map fun v =>
    let wrap := match best.get? v.info.id with
      | some (fnd, wi) => Json.mkObj [("ir", jint fnd.ir), ("ex", jint fnd.ex),
          ("tainted", Json.bool fnd.tainted), ("run", toJson wi),
          ("thread", Json.mkObj ((witnesses.getD wi {}).toList.map fun (k, x) => (k, jint x)))]
      | none => Json.null
    Json.mkObj [("id", toJson v.info.id), ("line", toJson v.info.line),
      ("kind", Json.str v.info.kind), ("arg", toJson v.info.arg), ("size", toJson v.info.size),
      ("verdict", Json.str (if v.clean then "clean" else "maywrap")),
      ("fits64", Json.bool v.fits64), ("off", avJson v.off),
      ("points", toJson v.points), ("flags", toJson v.flags), ("wrap", wrap),
      ("definite", Json.bool (recorded && match best.get? v.info.id with
        | some (fnd, _) => definiteWrap cap v.info.size v.flags fnd
        | none => false))]
  let dump := ((j.getObjVal? "dump").toOption.bind (·.getBool?.toOption)).getD false
  let prog := if dump then (l.prog.blocks.zipIdx.map fun (b, bi) =>
      Json.mkObj [("ins", Json.arr ((b.ins.zip ((l.lines.getD bi #[]).zip (l.flags.getD bi #[]))).map
        fun (i, ln, fl) => Json.str s!"{ln} {fl} {repr i}")),
        ("term", Json.str s!"{b.term.map fun (c, e) => s!"{repr c} -> {e.tgt} {repr e.moves}"}")]).toList
    else []
  return Json.mkObj <| [("kernel", Json.str kname), ("checked", Json.bool r.checked),
    ("iters", toJson r.iters), ("nregs", toJson l.prog.nregs),
    ("blocks", toJson l.prog.blocks.size), ("accesses", Json.arr accs), ("runs", Json.arr stops)]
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
  let num (k : String) (d : Nat) : Nat := ((getI sj k).map Int.toNat).getD d
  let kname := ((j.getObjVal? "kernel").toOption.bind (·.getStr?.toOption)).getD ""
  let m := inlineCalls m kname
  -- Lean first: accesses it proves clean need no search
  let leanFirst := ((sj.getObjVal? "lean_clean").toOption.bind (·.getBool?.toOption)).getD true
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
  let launch := (sj.getObjVal? "launch").toOption.filter (· != Json.null)
  let mut definite : Array Json := #[]
  let mut recv : Std.HashMap (Nat × Nat × Nat) Int := {}
  if let some l := launch then
    let rj := ["rec", "tptg", "tgpg", "tpg"].foldl (fun r k =>
      match l.getObjVal? k with
      | .ok v => r.setObjVal! k v
      | .error _ => r) (j.setObjVal! "recorded" (Json.bool true))
    if let .ok a := handleCore rj m then
      definite := (getA a "accesses").filter fun x =>
        ((x.getObjVal? "definite").toOption.bind (·.getBool?.toOption)).getD false
  -- recorded constant-buffer values, shown beside the trigger values
  for r in getA sj "rec" do
    match (r.getArrVal? 0).toOption.bind (·.getNat?.toOption),
          (r.getArrVal? 1).toOption.bind (·.getNat?.toOption),
          (r.getArrVal? 2).toOption.bind (·.getNat?.toOption),
          (r.getArrVal? 3).toOption.bind (·.getInt?.toOption) with
    | some p, some o, some b, some v => recv := recv.insert (p, o, b) v
    | _, _, _, _ => pure ()
  let defSet : Std.HashSet (Nat × String) := definite.foldl (fun s x =>
    s.insert (((x.getObjVal? "line").toOption.bind (·.getNat?.toOption)).getD 0,
              ((x.getObjVal? "kind").toOption.bind (·.getStr?.toOption)).getD "")) {}
  let mut fcv : Std.HashMap String Int := {}
  for r in getA j "fc" do
    if let (some g, some v) := ((r.getArrVal? 0).toOption.bind (·.getStr?.toOption),
        (r.getArrVal? 1).toOption.bind (·.getInt?.toOption)) then
      fcv := fcv.insert g v
  let trace ← match (sj.getObjVal? "trace").toOption.bind (·.getStr?.toOption) with
    | some p => some <$> IO.FS.Handle.mk p .append
    | none => pure none
  let defaultCad ← defaultCadical
  let cfg : AIRLean.OvfSearch.Cfg' := {
    cap := ((getI j "cap").map Int.toNat).getD (2 ^ 36)
    conflicts := num "conflicts" 50000
    kernelWork := num "kernel_work" 150000000000
    minWork := num "min_work" 20000000000
    budgetMs := num "budget_ms" 600000
    retries := num "retries" 2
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
    let b ← IO.ofExcept (← airBytes j)
    let m ← match ← last.get with
      | some (b', m) => if b' == b then pure m else parse b
      | none => parse b
    if let .ok sj := j.getObjVal? "search" then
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
