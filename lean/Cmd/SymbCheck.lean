import AIRLean.Symb.Solve
import AIRLean.Symb.SymEval
import AIRLean.IR.Parse
import AIRLean.Verdict.Seal
import Lean.Data.Json

namespace AIRLean.Cmd.SymbCheck

/-!
`lake exe airlean-bin symbcheck [--air] [--cadical PATH] [--timeout SECONDS] [--conflicts N] [--plain] [--no-trim]`:
decides
bit-vector formulas (`AIRLean.Symb.Formula`) read from stdin, one query after another, one
answer line per query.

Input: one node per line, numbered from 0 in each query; `#` starts a comment.

    var W NAME               an input of width W
    const W V                a constant
    OP W X Y                 add sub mul udiv urem sdiv srem smod and or xor shl lshr ashr
    neg W X | not W X
    zext W X | sext W X      X's width to W (W at least X's width)
    extract W LO X           bits LO .. LO + W - 1 of X
    concat W X Y             X the high bits
    ite W C X Y              C of width 1
    eq|ult|ule|slt|sle 1 X Y
    goal X                   ends the query: is X (width 1) 1 for every value of the inputs?

An operand is a node number `N` or an immediate `#V` read at the width the operation reads it
(for a comparison, the other operand's width). The parser checks every width (the operand
widths are those of the nodes they name) and answers `error` otherwise.

Answers: `valid` (CaDiCaL found the negation unsatisfiable and Lean's verified LRAT checker
accepted its proof: `AIRLean.Symb.Prog.holds_of_check_divFacts`), `invalid NAME=V ...` (a model of the
negation on which the formula, evaluated in Lean, is false), `unknown REASON` (time limit, or a
proof or model that did not check), `error MESSAGE`. `--conflicts N` stops CaDiCaL after N
conflicts (`unknown limit`): a limit that, unlike the time limit, gives the same answer on a busy
machine. `valid` is followed by the milliseconds
spent bit-blasting, in CaDiCaL and in the LRAT check and the CNF and proof sizes, `invalid` and
`unknown limit` by the CNF size (`clauses=N`: the search counts its work by it); every answer
ends with ` ms=T`, the time of the whole query.

The facts about quotients of products are added first (`Prog.withDivFacts`: `x * y / m < y`
when `x < m` and the product does not wrap), then the formula is simplified (`Prog.simp`,
`Prog.encodeS`); `--plain` bit-blasts it as it is (`Prog.encode`, `holds_of_check`). The proof is trimmed (unused steps dropped, Lean's
`LRAT.trim`, untrusted) before the check; `--no-trim` checks it whole.

`--air`: each input line is instead one JSON object, a claim about one thread of a launch, and
the formula is built from the AIR by the symbolic evaluator (`AIRLean.Symb.SymEval.formula`):

    air, kernel, ftz           the AIR file (Lean's parser), the kernel, subnormals flushed
    allocs                     shared allocations: id, size, file (their bytes, or null) and
                               known ([lo, hi) ranges of bytes known for the whole launch)
    globals                    name -> address (the interpreter's address encoding)
    args                       per kernel parameter: a number (pointer address or integer), or
                               the builtin's name
    dispatch, grid, threadgroup_size, threadgroups_per_grid, tg, lid
                               the launch (as in docs/developer.md) and the witness thread
    kind, line, fuel           the fault (oob-read, oob-write, div-by-zero or int-overflow), its line, steps

The answer is that of the formula (`valid` means: for every value of the unknown data the thread
reaches the fault, `AIRLean.Symb.SymEval.concrete_sound_of_check_opt` /
`AIRLean.Symb.SymEval.concrete_sound_of_opt_imm`), or `unsupported REASON`
when the evaluator cannot build it.
-/

open AIRLean.Symb Std.Tactic.BVDecide Std.Sat
open Lean (Json)

structure Query where
  nodes : Array Node := #[]
  names : Array String := #[]   -- per node; the input's name for `var`
  widths : Array Nat := #[]

def nat (s : String) : Except String Nat :=
  match s.toNat? with
  | some n => pure n
  | none => throw s!"not a number: {s}"

def parseArg (q : Query) (s : String) : Except String Arg := do
  if s.startsWith "#" then return .imm (← nat (s.drop 1).toString)
  let i ← nat s
  unless i < q.nodes.size do throw s!"operand {i} is not an earlier node"
  return .node i

/-- The width of an operand that is a node. -/
def Query.width? (q : Query) : Arg → Option Nat
  | .node i => q.widths[i]?
  | .imm _ => none

/-- Check that operand `a` read at width `w` has width `w`. -/
def Query.expect (q : Query) (a : Arg) (w : Nat) : Except String Unit := do
  match a, q.width? a with
  | _, some v => unless v == w do throw s!"operand of width {v} read at width {w}"
  | .imm v, none => unless v == 0 || v.log2 < w do throw s!"immediate {v} does not fit in {w} bits"
  | _, _ => pure ()

def Query.node (q : Query) (k : String) (ws : String) (args : List String) :
    Except String Node := do
  let w ← nat ws
  unless 0 < w do throw "width 0"
  let arg := parseArg q
  let bin : Except String Node := do
    let [x, y] := args | throw s!"{k} takes two operands"
    let (x, y) := (← arg x, ← arg y)
    q.expect x w; q.expect y w
    let op ← match k with
      | "add" => pure Op.add | "sub" => pure .sub | "mul" => pure .mul | "udiv" => pure .udiv
      | "urem" => pure .urem | "sdiv" => pure .sdiv | "srem" => pure .srem | "smod" => pure .smod
      | "and" => pure .and | "or" => pure .or | "xor" => pure .xor
      | "shl" => pure .shl | "lshr" => pure .lshr | "ashr" => pure .ashr
      | _ => throw s!"unknown operation {k}"
    return { op, w, a := x, b := y }
  let opnd (x : Arg) : Except String Nat := do
    let some v := q.width? x | throw s!"{k} needs a node operand"
    return v
  match k, args with
  | "var", [_] => return { op := .var, w }
  | "const", [v] => do
    let v ← nat v
    unless v == 0 || v.log2 < w do throw s!"constant {v} does not fit in {w} bits"
    return { op := .const v, w }
  | "neg", [x] | "not", [x] => do
    let x ← arg x
    q.expect x w
    return { op := if k == "neg" then .neg else .not, w, a := x }
  | "zext", [x] | "sext", [x] => do
    let x ← arg x
    let aw ← opnd x
    unless aw ≤ w do throw s!"{k} to {w} bits of a {aw}-bit operand"
    return { op := if k == "zext" then .zext else .sext, w, aw, a := x }
  | "extract", [lo, x] => do
    let (lo, x) := (← nat lo, ← arg x)
    let aw ← opnd x
    unless lo + w ≤ aw do throw s!"extract of bits {lo}+{w} from {aw} bits"
    return { op := .extract lo, w, aw, a := x }
  | "concat", [x, y] => do
    let (x, y) := (← arg x, ← arg y)
    let aw ← opnd x
    unless aw < w do throw "concat: result not wider than its first operand"
    q.expect y (w - aw)
    return { op := .concat, w, aw, a := x, b := y }
  | "ite", [c, x, y] => do
    let (c, x, y) := (← arg c, ← arg x, ← arg y)
    q.expect c 1; q.expect x w; q.expect y w
    return { op := .ite, w, a := x, b := y, c }
  | "eq", [x, y] | "ult", [x, y] | "ule", [x, y] | "slt", [x, y] | "sle", [x, y] => do
    unless w == 1 do throw s!"{k} has width 1"
    let (x, y) := (← arg x, ← arg y)
    let some aw := (q.width? x).orElse (fun _ => q.width? y) | throw s!"{k} of two immediates"
    q.expect x aw; q.expect y aw
    let op := match k with
      | "eq" => Op.eq | "ult" => .ult | "ule" => .ule | "slt" => .slt | _ => .sle
    return { op, w := 1, aw, a := x, b := y }
  | _, _ => bin

/-! ## Solving (`AIRLean.Symb.solve`) -/

/-- The answer line (without its time) to the query `q` with goal `goal`. -/
def answerLine (o : Opts) (q : Query) (goal : Arg) : IO String := do
  return match ← AIRLean.Symb.solve o { nodes := q.nodes, goal } with
    | .valid info _ => s!"valid {info}"
    | .invalid model n =>
      " ".intercalate ("invalid" :: (model.toList.map fun (k, v) => s!"{q.names[k]!}={v}")
        ++ [s!"clauses={n}"])
    | .unknown reason _ => s!"unknown {reason}"
    | .error e => s!"error {e}"

partial def loop (o : Opts) (stdin stdout : IO.FS.Stream) (q : Except String Query) :
    IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  let line := line.trimAscii.toString
  -- a line starting with `#` is a comment (no node line starts with an operand)
  let toks := if line.startsWith "#" then [] else (line.splitOn " ").filter (· ≠ "")
  match toks with
  | [] => loop o stdin stdout q
  | ["goal", g] =>
    let t0 ← IO.monoMsNow
    let ans ← match q with
      | .error e => pure s!"error {e}"
      | .ok q => match parseArg q g with
        | .error e => pure s!"error {e}"
        | .ok g =>
          match q.expect g 1 with
          | .error e => pure s!"error {e}"
          | .ok () => answerLine o q g
    let t1 ← IO.monoMsNow
    stdout.putStrLn s!"{ans} ms={t1 - t0}"
    stdout.flush
    loop o stdin stdout (.ok {})
  | k :: ws :: args =>
    let q := do
      let q ← q
      let n ← q.node k ws args
      let name := if k == "var" then args.headD "" else ""
      pure { q with nodes := q.nodes.push n, names := q.names.push name,
                    widths := q.widths.push n.w }
    loop o stdin stdout q
  | _ => loop o stdin stdout (.error s!"malformed line: {line}")

/-! ## Claims about a thread (`--air`) -/

namespace Air
open AIRLean.IR AIRLean.Sem AIRLean.Symb.SymEval

abbrev E := ExceptT String IO

def fld (j : Json) (k : String) : E Json := liftExcept (j.getObjVal? k)
def nat (j : Json) (k : String) : E Nat := do liftExcept ((← fld j k).getNat?)
def str (j : Json) (k : String) : E String := do liftExcept ((← fld j k).getStr?)
def arr (j : Json) (k : String) : E (Array Json) := do liftExcept ((← fld j k).getArr?)
def dim3 (j : Json) (k : String) : E Dim3 := do
  let a ← arr j k
  let n (i : Nat) : E Nat := liftExcept ((a[i]?.getD 1).getNat?)
  pure ⟨← n 0, ← n 1, ← n 2⟩

/-- A shared allocation: its size, bytes and the ranges of known bytes. -/
structure Alloc where
  size : Nat
  data : ByteArray := .empty
  known : Array (Nat × Nat) := #[]

/-- `[lo, hi)` lies in one known range (the ranges are maximal runs). -/
def Alloc.isKnown (a : Alloc) (lo hi : Nat) : Bool :=
  a.known.any fun (l, h) => l ≤ lo && hi ≤ h

def env (L : Layout) (ftz : Bool) (allocs : Std.HashMap Nat Alloc) : Env where
  size a := (allocs.get? a).map (·.size)
  bytes := Concrete.size L
  known t q := do
    let a ← allocs.get? q.alloc
    let n := Concrete.size L t
    if q.off < 0 || n = 0 then none
    let lo := q.off.toNat
    if !(a.isKnown lo (lo + n)) || a.data.size < lo + n then none
    ((Concrete.codec L ftz).dec t (a.data.extract lo (lo + n))).toOption
  fixed a := ((allocs.get? a).map (!·.known.isEmpty)).getD false
  layout := L

def kindOf (s : String) : E Kind :=
  match s with
  | "oob-read" => pure .read
  | "oob-write" => pure .write
  | "div-by-zero" => pure .div
  | "int-overflow" => pure .ovf
  | k => throw s!"unsupported finding kind {k}"

/-- The claim's formula and the input node of each oracle answer. -/
def build (q : Json) : E (Prog × Array Nat) := do
  let mod ← match Parse.parseModule (← IO.FS.readBinFile (← str q "air")) with
    | .ok m => pure m
    | .error e => throw s!"parse error at line {e.line}: {e.msg}"
  let kernel ← str q "kernel"
  let ftz ← liftExcept ((← fld q "ftz").getBool?)
  let L := Layout.ofModule mod
  let ops := Concrete.ops L ftz
  let some kfn := mod.function? kernel | throw s!"kernel {kernel} not defined"
  let mut allocs : Std.HashMap Nat Alloc := {}
  for a in ← arr q "allocs" do
    let data ← match (← fld a "file") with
      | .str path => IO.FS.readBinFile path
      | _ => pure .empty
    let known ← (← arr a "known").mapM fun r => do
      match ← liftExcept r.getArr? with
      | #[lo, hi] => pure (← liftExcept lo.getNat?, ← liftExcept hi.getNat?)
      | _ => throw "known range must be [lo, hi]"
    allocs := allocs.insert (← nat a "id") { size := ← nat a "size", data, known }
  let gs ← liftExcept ((← fld q "globals").getObj?)
  let gv (n : String) : Option Val :=
    match (gs.get? n).bind (·.getNat?.toOption), mod.globals.find? (·.name == n) with
    | some x, some g => some (.ptr g.as (Ptr.ofAddr (UInt64.ofNat x)))
    | _, _ => if (mod.function? n).isSome then some (.ptr 0 Ptr.null) else none
  let prog := { Eval.prepare ops mod gv with yieldShared := true }
  let some kfi := prog.find? kernel | throw "kernel not compiled"
  let T ← dim3 q "threadgroup_size"
  let grid ← dim3 q "grid"
  let threads := (← str q "dispatch") == "threads"
  let G : Dim3 := if threads then grid else ⟨grid.x * T.x, grid.y * T.y, grid.z * T.z⟩
  let c ← dim3 q "tg"
  let lid ← dim3 q "lid"
  if c.x * T.x ≥ G.x || c.y * T.y ≥ G.y || c.z * T.z ≥ G.z then
    throw "threadgroup index out of grid bounds"
  let tsz : Dim3 := if threads then
      ⟨min T.x (G.x - c.x * T.x), min T.y (G.y - c.y * T.y), min T.z (G.z - c.z * T.z)⟩
    else T
  let tgs ← dim3 q "threadgroups_per_grid"
  let ctx : ThreadCtx :=
    { tg := c, lid, tsz, dispatchTsz := T, tgs, grid := G,
      tidx := lid.x + tsz.x * (lid.y + tsz.y * lid.z) }
  let params := kfn.params.toArray
  let args ← arr q "args"
  let mut vs : Array Val := #[]
  for i in [0:params.size] do
    let ty := L.resolve params[i]!.ty
    let v ← match args[i]?, ty with
      | some (.str nm), _ => liftExcept ((ctx.builtin nm ty).mapError fun _ => s!"builtin {nm}")
      | some (.num n), .ptr _ as => do
        if n.exponent != 0 || n.mantissa < 0 || n.mantissa ≥ (2 : Int) ^ 64 then
          throw s!"invalid pointer argument {n}"
        pure (.ptr as (Ptr.ofAddr (UInt64.ofNat n.mantissa.toNat)))
      | some (.num n), .int w => do
        if n.exponent != 0 then throw s!"non-integer argument {n}"
        pure (.int w (AIRLean.Sem.Float.intBits w n.mantissa))
      | _, _ => liftExcept ((Eval.build mod Eval.zeroLeaf 32 ty).mapError fun _ => "argument")
    vs := vs.push v
  let t ← liftExcept ((Eval.start prog ctx kfi vs).mapError fun _ => "start")
  let tgt : Target := { kind := ← kindOf (← str q "kind"), line := ← nat q "line" }
  let pm : Concrete.Priv := { base := 2 ^ 23 }
  liftExcept (formula ops prog (env L ftz allocs) tgt (← nat q "fuel") t pm)

def answer (o : Opts) (line : String) : IO String := do
  let j ← match Json.parse line with
    | .ok j@(.obj _) => pure j
    | .ok _ => return "error request must be a JSON object"
    | .error e => return s!"error {e}"
  let r ← (build j).run
  match r with
  | .error e => return s!"unsupported {e}"
  | .ok (p, _) =>
    let q : Query :=
      { nodes := p.nodes, names := (Array.range p.nodes.size).map (s!"n{·}"),
        widths := p.nodes.map (·.w) }
    let ans ← answerLine o q p.goal
    if ans.startsWith "valid" then
      let kernel := (j.getObjValAs? String "kernel").toOption.getD ""
      let kind := (j.getObjValAs? String "kind").toOption.getD ""
      let ln := AIRLean.Verdict.Seal.optNat (j.getObjValD "line")
      AIRLean.Verdict.Seal.appendRecord
        { decider := "symbcheck", source := "symb", kind, tier := "definite", kernel, line := ln }
    return ans

end Air

partial def airLoop (o : Opts) (stdin stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  let line := line.trimAscii.toString
  unless line.isEmpty do
    let t0 ← IO.monoMsNow
    let ans ← try Air.answer o line catch e => pure s!"error {e}"
    let t1 ← IO.monoMsNow
    stdout.putStrLn s!"{ans} ms={t1 - t0}"
    stdout.flush
  airLoop o stdin stdout

def main (args : List String) : IO UInt32 := do
  let sysroot ← IO.getEnv "LEAN_SYSROOT"
  let rec opts : List String → Opts → Bool → Except String (Opts × Bool)
    | "--cadical" :: p :: r, o, air =>
      if p.isEmpty || p.startsWith "--" then .error "missing value for --cadical"
      else opts r { o with cadical := p } air
    | "--timeout" :: t :: r, o, air =>
      match t.toNat? with
      | some n => opts r { o with timeout := n } air
      | none => .error s!"invalid --timeout: {t}"
    | "--conflicts" :: n :: r, o, air =>
      match n.toNat? with
      | some c => opts r { o with conflicts := some c } air
      | none => .error s!"invalid --conflicts: {n}"
    | "--plain" :: r, o, air => opts r { o with plain := true } air
    | "--no-trim" :: r, o, air => opts r { o with trim := false } air
    | "--air" :: r, o, _ => opts r o true
    | a :: _, _, _ => .error s!"unknown or incomplete option: {a}"
    | [], o, air => .ok (o, air)
  let (o, useAir) ← match opts args { cadical := (sysroot.map (· ++ "/bin/cadical")).getD "cadical", timeout := 60 } false with
    | .ok p => pure p
    | .error e =>
      IO.eprintln s!"symbcheck: {e}\nusage: symbcheck [--air] [--cadical PATH] [--timeout SECONDS] [--conflicts N] [--plain] [--no-trim]"
      return 2
  if useAir then airLoop o (← IO.getStdin) (← IO.getStdout)
  else loop o (← IO.getStdin) (← IO.getStdout) (.ok {})
  return 0

end AIRLean.Cmd.SymbCheck
