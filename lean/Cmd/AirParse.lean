import AIRLean.IR.Parse
import AIRLean.IR.Kernel
import AIRLean.IR.Print
import AIRLean.IR.WF
import AIRLean.IR.FromJson
import AIRLean.IR.ParseJson
import AIRLean.JsonUtil
import Cmd.JsonRpc

namespace AIRLean.Cmd.AirParse

/-! `lake exe airlean-test airparse [--json | --count | --roundtrip | --print | --wf | --kernel]`:
batch Lean AIR parser driver reading one path (or `PATH<TAB>KERNEL`/`PATH<TAB>JSON`) per stdin line. -/

open AIRLean.IR AIRLean.JsonUtil AIRLean.Cmd.JsonRpc

def noLines (m : Module) : Module :=
  { m with
    globals := m.globals.map ({ · with line := 0 })
    functions := m.functions.map fun f => { f with
      line := 0
      blocks := f.blocks.map fun b => { b with instrs := b.instrs.map ({ · with line := 0 }) } } }

def lines (emit : {μ : Type → Type} → [Monad μ] → (Array String → μ Unit) → μ Unit) : Array String :=
  (emit (μ := StateM (Array String)) fun ls => modify (· ++ ls)).run #[] |>.2

def roundtrip (m : Module) : String :=
  let text := lines (Print.module m)
  match Parse.parseModule ("\n".intercalate text.toList ++ "\n").toUTF8 with
  | .error e => s!"reparse error {e.line}: {e.msg}: {text[e.line - 1]?.getD ""}"
  | .ok m2 =>
    let (d1, d2) := (lines (Dump.module (noLines m)), lines (Dump.module (noLines m2)))
    match (List.range (max d1.size d2.size)).find? fun k => d1[k]? != d2[k]? with
    | none => "roundtrip ok"
    | some k => s!"roundtrip differs: {d1[k]?.getD "<none>"} | {d2[k]?.getD "<none>"}"

def valSummary : Value → Lean.Json
  | .int (.int bits) v => Lean.Json.mkObj [("k", .str "int"), ("bits", .num bits), ("val", .str (toString v))]
  | .float (.float fk) bits => Lean.Json.mkObj [("k", .str "float"), ("kind", .str (Dump.fkind fk)), ("bits", .str (toString bits))]
  | _ => Lean.Json.mkObj [("k", .str "other")]

def opSummary : Op → String × List Value
  | .bin op a b => (Dump.binop op, [a, b])
  | .fneg a => ("fneg", [a]) | .freeze a => ("freeze", [a])
  | .icmp _ a b => ("icmp", [a, b]) | .fcmp _ a b => ("fcmp", [a, b])
  | .select c t f => ("select", [c, t, f]) | .cast op v _ => (Dump.castop op, [v])
  | .phi _ => ("phi", []) | .gep _ base idx => ("getelementptr", base :: idx)
  | .load _ ptr _ => ("load", [ptr]) | .store v ptr _ => ("store", [v, ptr])
  | .alloca _ _ _ => ("alloca", []) | .call _ _ args _ => ("call", args)
  | .br _ | .condbr _ _ _ => ("br", []) | .switch _ _ _ => ("switch", [])
  | .ret v => ("ret", v.toList) | .unreachable => ("unreachable", [])
  | .extractelement v idx => ("extractelement", [v, idx])
  | .insertelement v elt idx => ("insertelement", [v, elt, idx])
  | .shufflevector a b _ => ("shufflevector", [a, b])
  | .extractvalue a _ => ("extractvalue", [a]) | .insertvalue a elt _ => ("insertvalue", [a, elt])
  | .atomicrmw _ ptr v _ => ("atomicrmw", [ptr, v])
  | .cmpxchg ptr cmp new _ _ _ => ("cmpxchg", [ptr, cmp, new])
  | .fence _ => ("fence", [])

def opPred : Op → Option String
  | .icmp p _ _ => some (Dump.icmp p) | .fcmp p _ _ => some (Dump.fcmp p) | _ => none

def moduleJson (m : Module) : Lean.Json :=
  let fns := m.functions.filter (!·.blocks.isEmpty) |>.map fun f =>
    let blks := f.blocks.map fun b =>
      let ins := b.instrs.map fun i =>
        let (op, args) := opSummary i.op
        Lean.Json.mkObj ([("line", .num i.line), ("op", .str op), ("args", jArrMap args valSummary),
          ("flags", jStrArr i.flags)] ++ jOptField "pred" .str (opPred i.op))
      Lean.Json.mkObj [("label", .str b.label), ("instrs", .arr ins)]
    Lean.Json.mkObj [("name", .str f.name), ("blocks", .arr blks)]
  jOk [("functions", .arr fns.toArray)]

private def readModule (path : String) (kernel : Bool := false) : IO (Except Parse.Err Module) := do
  try
    if kernel then
      match path.splitOn "\t" with
      | [file, k] => pure (Kernel.parseKernel (← IO.FS.readBinFile file) k)
      | _ => pure (.error ⟨0, "expected PATH<TAB>KERNEL with --kernel"⟩)
    else pure (Parse.parseModule (← IO.FS.readBinFile path))
  catch e => pure (.error ⟨0, s!"cannot read: {e}"⟩)

def jsonLine (line : String) : IO String := do
  match line.splitOn "\t" with
  | [path, jpath] =>
    match ← readModule path with
    | .error e => return s!"{path} error {e.line}: {e.msg}"
    | .ok m =>
      let py ← try pure (Lean.Json.parse (← IO.FS.readFile jpath) >>= FromJson.module)
        catch e => pure (.error s!"cannot read: {e}")
      return match py with
        | .error e => s!"{path} json: {e}"
        | .ok p => match ParseJson.diff m p with | none => s!"{path} same" | some d => s!"{path} differ: {d}"
  | _ =>
    match ← readModule line with
    | .error e => return (Lean.Json.mkObj [("ok", .bool false), ("line", .num e.line), ("error", .str e.msg)]).compress
    | .ok m => return (moduleJson m).compress

def main (args : List String) : IO UInt32 := do
  let validFlags : List String := ["--json", "--count", "--roundtrip", "--print", "--wf", "--kernel"]
  for a in args do
    unless validFlags.contains a do
      IO.eprintln s!"airparse: unknown argument: {a}"
      IO.eprintln "usage: airparse [--json | --count | --roundtrip | --print | --wf | --kernel]"
      return 2
  let (doJson, count, rt, doPrint, doWf, kernel) :=
    (args.contains "--json", args.contains "--count", args.contains "--roundtrip",
     args.contains "--print", args.contains "--wf", args.contains "--kernel")
  let stdin ← IO.getStdin
  let out ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let path := (line.dropEndWhile fun c => c == '\n' || c == '\r').toString
    if path.isEmpty then continue
    if doJson then
      out.putStrLn (← jsonLine path); out.flush; continue
    let r ← readModule path kernel
    if doPrint then
      match r with
      | .ok m => Print.module m fun ls => ls.forM out.putStrLn
      | .error e => IO.eprintln s!"{path} error {e.line}: {e.msg}"; return 1
      out.flush; continue
    if count then
      match r with
      | .ok m =>
        let n := m.functions.foldl (fun a f => a + f.blocks.foldl (· + ·.instrs.size) 0) 0
        out.putStrLn s!"{path} ok {m.functions.length} {n}"
      | .error e => out.putStrLn s!"{path} error {e.line}: {e.msg}"
    else
      out.putStrLn s!"== {path}"
      match r with
      | .ok m =>
        if doWf then
          let errs := WF.wfModule m
          if errs.isEmpty then out.putStrLn "wf ok" else errs.forM out.putStrLn
        else if rt then out.putStrLn (roundtrip m)
        else Dump.module m fun ls => ls.forM out.putStrLn
        if kernel then out.putStrLn s!"ptrtoint_const {Kernel.ptrtointConst m}"
      | .error e => out.putStrLn s!"error {e.line}: {e.msg}"
      out.putStrLn "== end"
    out.flush
  return 0

end AIRLean.Cmd.AirParse
