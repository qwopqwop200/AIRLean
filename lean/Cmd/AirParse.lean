import AIRLean.IR.Parse
import AIRLean.IR.Kernel
import AIRLean.IR.Print
import AIRLean.IR.WF
import AIRLean.IR.FromJson
import AIRLean.IR.ParseJson

namespace AIRLean.Cmd.AirParse

/-!
`lake exe airlean-test airparse [--count | --roundtrip | --kernel]`: parse `.ll` files with the Lean AIR parser
(`AIRLean.IR.Parse.parseModule`), in batch. With `--kernel`, each input line is
`PATH<TAB>KERNEL`, the module is what the kernel uses (`AIRLean.IR.Kernel.parseKernel`) and a
last line says whether it holds a constant `ptrtoint` (`ptrtoint_const true`, `Kernel.ptrtointConst`).

Input: one path per line on stdin. Output per path: `== PATH`, then the module's canonical text
(`AIRLean.IR.Dump.module`, the same text `tests/air_dump.py` writes for the Python parser) or
one line `error LINE: MESSAGE`, then `== end`. With `--count`, one line per path instead:
`PATH ok FUNCTIONS INSTRUCTIONS` or `PATH error LINE: MESSAGE`. With `--roundtrip`, the module
is printed back to `.ll` text (`AIRLean.IR.Print`) and parsed again; the line between the `==`
lines is `roundtrip ok` when both parses give the same canonical text up to line numbers, else
the first differing line of each, or the error of either parse.
-/

open AIRLean.IR

/-- `m` with every line number 0 (they differ in the printed text). -/
def noLines (m : Module) : Module :=
  { m with
    globals := m.globals.map ({ · with line := 0 })
    functions := m.functions.map fun f => { f with
      line := 0
      blocks := f.blocks.map fun b => { b with instrs := b.instrs.map ({ · with line := 0 }) } } }

def lines (emit : {μ : Type → Type} → [Monad μ] → (Array String → μ Unit) → μ Unit) :
    Array String :=
  (emit (μ := StateM (Array String)) fun ls => modify (· ++ ls)).run #[] |>.2

def roundtrip (m : Module) : String :=
  let text := lines (Print.module m)
  let b := ("\n".intercalate text.toList ++ "\n").toUTF8
  match Parse.parseModule b with
  | .error e => s!"reparse error {e.line}: {e.msg}: {text[e.line - 1]?.getD ""}"
  | .ok m2 =>
    let d1 := lines (Dump.module (noLines m))
    let d2 := lines (Dump.module (noLines m2))
    match (List.range (max d1.size d2.size)).find? fun k => d1[k]? != d2[k]? with
    | none => "roundtrip ok"
    | some k => s!"roundtrip differs: {d1[k]?.getD "<none>"} | {d2[k]?.getD "<none>"}"

def valSummary : Value → Lean.Json
  | .int (.int bits) v =>
    Lean.Json.mkObj [("k", .str "int"), ("bits", .num bits), ("val", .str (toString v))]
  | .float (.float fk) bits =>
    Lean.Json.mkObj [("k", .str "float"), ("kind", .str (Dump.fkind fk)), ("bits", .str (toString bits))]
  | _ => Lean.Json.mkObj [("k", .str "other")]

def opSummary : Op → String × List Value
  | .bin op a b => (Dump.binop op, [a, b])
  | .fneg a => ("fneg", [a])
  | .freeze a => ("freeze", [a])
  | .icmp _ a b => ("icmp", [a, b])
  | .fcmp _ a b => ("fcmp", [a, b])
  | .select c t f => ("select", [c, t, f])
  | .cast op v _ => (Dump.castop op, [v])
  | .phi _ => ("phi", [])
  | .gep _ base idx => ("getelementptr", base :: idx)
  | .load _ ptr _ => ("load", [ptr])
  | .store v ptr _ => ("store", [v, ptr])
  | .alloca _ _ _ => ("alloca", [])
  | .call _ _ args _ => ("call", args)
  | .br _ => ("br", [])
  | .condbr _ _ _ => ("br", [])
  | .switch _ _ _ => ("switch", [])
  | .ret v => ("ret", match v with | some x => [x] | none => [])
  | .unreachable => ("unreachable", [])
  | .extractelement v idx => ("extractelement", [v, idx])
  | .insertelement v elt idx => ("insertelement", [v, elt, idx])
  | .shufflevector a b _ => ("shufflevector", [a, b])
  | .extractvalue a _ => ("extractvalue", [a])
  | .insertvalue a elt _ => ("insertvalue", [a, elt])
  | .atomicrmw _ ptr v _ => ("atomicrmw", [ptr, v])
  | .cmpxchg ptr cmp new _ _ _ => ("cmpxchg", [ptr, cmp, new])
  | .fence _ => ("fence", [])

def opPred : Op → Option String
  | .icmp p _ _ => some (Dump.icmp p)
  | .fcmp p _ _ => some (Dump.fcmp p)
  | _ => none

def moduleJson (m : Module) : Lean.Json :=
  let fns := m.functions.filter (!·.blocks.isEmpty) |>.map fun f =>
    let blks := f.blocks.map fun b =>
      let ins := b.instrs.map fun i =>
        let (op, args) := opSummary i.op
        let fields := [
          ("line", .num i.line),
          ("op", .str op),
          ("args", .arr (args.map valSummary).toArray),
          ("flags", .arr (i.flags.map .str).toArray)
        ] ++ match opPred i.op with
          | some p => [("pred", .str p)]
          | none => []
        Lean.Json.mkObj fields
      Lean.Json.mkObj [("label", .str b.label), ("instrs", .arr ins)]
    Lean.Json.mkObj [("name", .str f.name), ("blocks", .arr blks)]
  Lean.Json.mkObj [("ok", .bool true), ("functions", .arr fns.toArray)]

def jsonLine (line : String) : IO String := do
  match line.splitOn "\t" with
  | [path, jpath] =>
    let r ← try pure (Parse.parseModule (← IO.FS.readBinFile path))
      catch e => pure (.error ⟨0, s!"cannot read: {e}"⟩)
    match r with
    | .error e => return s!"{path} error {e.line}: {e.msg}"
    | .ok m =>
      let py ← try pure (Lean.Json.parse (← IO.FS.readFile jpath) >>= FromJson.module)
        catch e => pure (.error s!"cannot read: {e}")
      match py with
      | .error e => return s!"{path} json: {e}"
      | .ok p => return match ParseJson.diff m p with
        | none => s!"{path} same"
        | some d => s!"{path} differ: {d}"
  | _ =>
    let path := line
    let r ← try pure (Parse.parseModule (← IO.FS.readBinFile path))
      catch e => pure (.error ⟨0, s!"cannot read: {e}"⟩)
    match r with
    | .error e =>
      return (Lean.Json.mkObj [("ok", .bool false), ("line", .num e.line), ("error", .str e.msg)]).compress
    | .ok m => return (moduleJson m).compress

def main (args : List String) : IO UInt32 := do
  let validFlags : List String := ["--json", "--count", "--roundtrip", "--print", "--wf", "--kernel"]
  for a in args do
    unless validFlags.contains a do
      IO.eprintln s!"airparse: unknown argument: {a}"
      IO.eprintln "usage: airparse [--json | --count | --roundtrip | --print | --wf | --kernel]"
      return 2
  if args.contains "--json" then
    let stdin ← IO.getStdin
    let out ← IO.getStdout
    repeat
      let line ← stdin.getLine
      if line.isEmpty then break
      let line := (line.dropEndWhile fun c => c == '\n' || c == '\r').toString
      if line.isEmpty then continue
      out.putStrLn (← jsonLine line)
      out.flush
    return 0
  let count := args.contains "--count"
  let rt := args.contains "--roundtrip"
  let doPrint := args.contains "--print"
  let doWf := args.contains "--wf"
  let kernel := args.contains "--kernel"
  let stdin ← IO.getStdin
  let out ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let path := (line.dropEndWhile fun c => c == '\n' || c == '\r').toString
    if path.isEmpty then continue
    let r ← try
        if kernel then
          match path.splitOn "\t" with
          | [file, k] => pure (Kernel.parseKernel (← IO.FS.readBinFile file) k)
          | _ => pure (.error ⟨0, "expected PATH<TAB>KERNEL with --kernel"⟩)
        else
          pure (Parse.parseModule (← IO.FS.readBinFile path))
      catch e => pure (.error ⟨0, s!"cannot read: {e}"⟩)
    if doPrint then
      match r with
      | .ok m => Print.module m fun ls => ls.forM out.putStrLn
      | .error e =>
        IO.eprintln s!"{path} error {e.line}: {e.msg}"
        return 1
      out.flush
      continue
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
        if args.contains "--kernel" then out.putStrLn s!"ptrtoint_const {Kernel.ptrtointConst m}"
      | .error e => out.putStrLn s!"error {e.line}: {e.msg}"
      out.putStrLn "== end"
    out.flush
  return 0

end AIRLean.Cmd.AirParse
