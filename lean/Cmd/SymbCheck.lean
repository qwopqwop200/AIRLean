import AIRLean.Symb.Solve
import AIRLean.Symb.SymEval
import AIRLean.IR.Parse
import AIRLean.Verdict.Seal
import Lean.Data.Json
import AIRLean.JsonUtil
import Cmd.JsonRpc

namespace AIRLean.Cmd.SymbCheck

/-! `lake exe airlean-bin symbcheck [--air] [--cadical PATH] [--timeout SECONDS] [--conflicts N]
[--plain] [--no-trim]`: decides bit-vector formulas (`AIRLean.Symb.Formula`) or thread claims
(`--air`, `AIRLean.Symb.SymEval`) via CaDiCaL + Lean's verified LRAT checker. -/

open AIRLean.Symb Std.Tactic.BVDecide Std.Sat AIRLean.JsonUtil AIRLean.Cmd.JsonRpc
open Lean (Json)

structure Query where
  nodes : Array Node := #[]
  names : Array String := #[]
  widths : Array Nat := #[]

def nat (s : String) : Except String Nat :=
  match s.toNat? with | some n => pure n | none => throw s!"not a number: {s}"

def parseArg (q : Query) (s : String) : Except String Arg := do
  if s.startsWith "#" then return .imm (← nat (s.drop 1).toString)
  let i ← nat s
  unless i < q.nodes.size do throw s!"operand {i} is not an earlier node"
  return .node i

def Query.width? (q : Query) : Arg → Option Nat
  | .node i => q.widths[i]?
  | .imm _ => none

def Query.expect (q : Query) (a : Arg) (w : Nat) : Except String Unit := do
  match a, q.width? a with
  | _, some v => unless v == w do throw s!"operand of width {v} read at width {w}"
  | .imm v, none => unless v == 0 || v.log2 < w do throw s!"immediate {v} does not fit in {w} bits"
  | _, _ => pure ()

private def binOps : List (String × Op) :=
  [("add", .add), ("sub", .sub), ("mul", .mul), ("udiv", .udiv), ("urem", .urem),
   ("sdiv", .sdiv), ("srem", .srem), ("smod", .smod), ("and", .and), ("or", .or),
   ("xor", .xor), ("shl", .shl), ("lshr", .lshr), ("ashr", .ashr)]

private def cmpOps : List (String × Op) :=
  [("eq", .eq), ("ult", .ult), ("ule", .ule), ("slt", .slt), ("sle", .sle)]

def Query.node (q : Query) (k : String) (ws : String) (args : List String) : Except String Node := do
  let w ← nat ws
  unless 0 < w do throw "width 0"
  let arg := parseArg q
  let opnd (x : Arg) : Except String Nat := do
    let some v := q.width? x | throw s!"{k} needs a node operand"
    return v
  match k, args with
  | "var", [_] => return { op := .var, w }
  | "const", [v] =>
    let v ← nat v
    unless v == 0 || v.log2 < w do throw s!"constant {v} does not fit in {w} bits"
    return { op := .const v, w }
  | "neg", [x] | "not", [x] =>
    let x ← arg x; q.expect x w
    return { op := if k == "neg" then .neg else .not, w, a := x }
  | "zext", [x] | "sext", [x] =>
    let x ← arg x; let aw ← opnd x
    unless aw ≤ w do throw s!"{k} to {w} bits of a {aw}-bit operand"
    return { op := if k == "zext" then .zext else .sext, w, aw, a := x }
  | "extract", [lo, x] =>
    let (lo, x) := (← nat lo, ← arg x); let aw ← opnd x
    unless lo + w ≤ aw do throw s!"extract of bits {lo}+{w} from {aw} bits"
    return { op := .extract lo, w, aw, a := x }
  | "concat", [x, y] =>
    let (x, y) := (← arg x, ← arg y); let aw ← opnd x
    unless aw < w do throw "concat: result not wider than its first operand"
    q.expect y (w - aw)
    return { op := .concat, w, aw, a := x, b := y }
  | "ite", [c, x, y] =>
    let (c, x, y) := (← arg c, ← arg x, ← arg y)
    q.expect c 1; q.expect x w; q.expect y w
    return { op := .ite, w, a := x, b := y, c }
  | _, [x, y] =>
    if let some op := cmpOps.lookup k then
      unless w == 1 do throw s!"{k} has width 1"
      let (x, y) := (← arg x, ← arg y)
      let some aw := (q.width? x).orElse (fun _ => q.width? y) | throw s!"{k} of two immediates"
      q.expect x aw; q.expect y aw
      return { op, w := 1, aw, a := x, b := y }
    let (x, y) := (← arg x, ← arg y)
    q.expect x w; q.expect y w
    let some op := binOps.lookup k | throw s!"unknown operation {k}"
    return { op, w, a := x, b := y }
  | _, _ => throw s!"{k} takes two operands"

/-! ## Solving (`AIRLean.Symb.solve`) -/

def answerLine (o : Opts) (q : Query) (goal : Arg) : IO String := do
  return match ← AIRLean.Symb.solve o { nodes := q.nodes, goal } with
    | .valid info _ => s!"valid {info}"
    | .invalid model n =>
      " ".intercalate ("invalid" :: (model.toList.map fun (k, v) => s!"{q.names[k]!}={v}") ++ [s!"clauses={n}"])
    | .unknown reason _ => s!"unknown {reason}"
    | .error e => s!"error {e}"

def loop (o : Opts) : IO Unit := do
  let qRef ← IO.mkRef (.ok {} : Except String Query)
  runLinesUnitIO fun line => do
    let toks := if line.startsWith "#" then [] else (line.splitOn " ").filter (· ≠ "")
    match toks with
    | [] => pure none
    | ["goal", g] =>
      let t0 ← IO.monoMsNow
      let q ← qRef.get
      let ans ← match q with
        | .error e => pure s!"error {e}"
        | .ok q => match parseArg q g with
          | .error e => pure s!"error {e}"
          | .ok g =>
          match q.expect g 1 with
          | .error e => pure s!"error {e}"
          | .ok () => answerLine o q g
      let t1 ← IO.monoMsNow
      qRef.set (.ok {})
      pure (some s!"{ans} ms={t1 - t0}")
    | k :: ws :: args =>
      qRef.modify fun q => do
        let q ← q
        let n ← q.node k ws args
        let name := if k == "var" then args.headD "" else ""
        pure { q with nodes := q.nodes.push n, names := q.names.push name, widths := q.widths.push n.w }
      pure none
    | _ => qRef.set (.error s!"malformed line: {line}"); pure none

/-! ## Claims about a thread (`--air`) -/

namespace Air
open AIRLean.IR AIRLean.Sem AIRLean.Symb.SymEval

abbrev E := ExceptT String IO

def get {α : Type} (j : Json) (k : String) (f : Json → Except String α) : E α :=
  liftExcept ((j.getObjVal? k).bind f)
def fld (j : Json) (k : String) : E Json := liftExcept (j.getObjVal? k)
def nat (j : Json) (k : String) : E Nat := get j k Json.getNat?
def str (j : Json) (k : String) : E String := get j k Json.getStr?
def arr (j : Json) (k : String) : E (Array Json) := get j k Json.getArr?
def dim3 (j : Json) (k : String) : E Dim3 := do
  let a ← arr j k
  let n (i : Nat) : E Nat := liftExcept ((a[i]?.getD 1).getNat?)
  pure ⟨← n 0, ← n 1, ← n 2⟩

structure Alloc where
  size : Nat
  data : ByteArray := .empty
  known : Array (Nat × Nat) := #[]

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

def kindOf : String → E Kind
  | "oob-read" => pure .read | "oob-write" => pure .write
  | "div-by-zero" => pure .div | "int-overflow" => pure .ovf
  | k => throw s!"unsupported finding kind {k}"

def build (q : Json) : E (Prog × Array Nat) := do
  let mod ← match Parse.parseModule (← IO.FS.readBinFile (← str q "air")) with
    | .ok m => pure m
    | .error e => throw s!"parse error at line {e.line}: {e.msg}"
  let kernel ← str q "kernel"
  let ftz ← get q "ftz" Json.getBool?
  let L := Layout.ofModule mod
  let ops := Concrete.ops L ftz
  let some kfn := mod.function? kernel | throw s!"kernel {kernel} not defined"
  let mut allocs : Std.HashMap Nat Alloc := {}
  for a in ← arr q "allocs" do
    let data ← match ← fld a "file" with | .str path => IO.FS.readBinFile path | _ => pure .empty
    let known ← (← arr a "known").mapM fun r => do
      match ← liftExcept r.getArr? with
      | #[lo, hi] => pure (← liftExcept lo.getNat?, ← liftExcept hi.getNat?)
      | _ => throw "known range must be [lo, hi]"
    allocs := allocs.insert (← nat a "id") { size := ← nat a "size", data, known }
  let gs ← get q "globals" Json.getObj?
  let gv (n : String) : Option Val :=
    match (gs.get? n).bind (·.getNat?.toOption), mod.globals.find? (·.name == n) with
    | some x, some g => some (.ptr g.as (Ptr.ofAddr (UInt64.ofNat x)))
    | _, _ => if (mod.function? n).isSome then some (.ptr 0 Ptr.null) else none
  let prog := { Eval.prepare ops mod gv with yieldShared := true }
  let some kfi := prog.find? kernel | throw "kernel not compiled"
  let T ← dim3 q "threadgroup_size"; let grid ← dim3 q "grid"
  let threads := (← str q "dispatch") == "threads"
  let G : Dim3 := if threads then grid else ⟨grid.x * T.x, grid.y * T.y, grid.z * T.z⟩
  let c ← dim3 q "tg"; let lid ← dim3 q "lid"
  if c.x * T.x ≥ G.x || c.y * T.y ≥ G.y || c.z * T.z ≥ G.z then
    throw "threadgroup index out of grid bounds"
  let tsz : Dim3 := if threads then
      ⟨min T.x (G.x - c.x * T.x), min T.y (G.y - c.y * T.y), min T.z (G.z - c.z * T.z)⟩
    else T
  let ctx : ThreadCtx :=
    { tg := c, lid, tsz, dispatchTsz := T, tgs := ← dim3 q "threadgroups_per_grid", grid := G,
      tidx := lid.x + tsz.x * (lid.y + tsz.y * lid.z) }
  let params := kfn.params.toArray; let args ← arr q "args"
  let vs : Array Val ← (Array.range params.size).mapM fun i => do
    let ty := L.resolve params[i]!.ty
    match (args[i]? : Option Json), ty with
    | some (.str nm), _ => liftExcept ((ctx.builtin nm ty).mapError fun _ => s!"builtin {nm}")
    | some (.num n), .ptr _ as =>
      if n.exponent != 0 || n.mantissa < 0 || n.mantissa ≥ (2 : Int) ^ 64 then
        throw s!"invalid pointer argument {n}"
      pure (.ptr as (Ptr.ofAddr (UInt64.ofNat n.mantissa.toNat)))
    | some (.num n), .int w =>
      if n.exponent != 0 then throw s!"non-integer argument {n}"
      pure (.int w (AIRLean.Sem.Float.intBits w n.mantissa))
    | _, _ => liftExcept ((Eval.build mod Eval.zeroLeaf 32 ty).mapError fun _ => "argument")
  let t ← liftExcept ((Eval.start prog ctx kfi vs).mapError fun _ => "start")
  let tgt : Target := { kind := ← kindOf (← str q "kind"), line := ← nat q "line" }
  liftExcept (formula ops prog (env L ftz allocs) tgt (← nat q "fuel") t ({ base := 2 ^ 23 } : Concrete.Priv))

def answer (o : Opts) (line : String) : IO String := do
  let j ← match Json.parse line with
    | .ok j@(.obj _) => pure j
    | .ok _ => return "error request must be a JSON object"
    | .error e => return s!"error {e}"
  match ← (build j).run with
  | .error e => return s!"unsupported {e}"
  | .ok (p, _) =>
    let q : Query :=
      { nodes := p.nodes, names := (Array.range p.nodes.size).map (s!"n{·}"), widths := p.nodes.map (·.w) }
    let ans ← answerLine o q p.goal
    if ans.startsWith "valid" then
      AIRLean.Verdict.Seal.appendRecord
        { decider := "symbcheck", source := "symb", kind := jStr j "kind", tier := "definite",
          kernel := jStr j "kernel", line := AIRLean.Verdict.Seal.optNat (j.getObjValD "line") }
    return ans

end Air

def airLoop (o : Opts) : IO Unit :=
  runLinesUnitIO fun line => do
    let t0 ← IO.monoMsNow
    let ans ← try Air.answer o line catch e => pure s!"error {e}"
    pure (some s!"{ans} ms={(← IO.monoMsNow) - t0}")

def main (args : List String) : IO UInt32 := do
  let sysroot ← IO.getEnv "LEAN_SYSROOT"
  let reqNat (flag s : String) := match s.toNat? with | some n => .ok n | none => .error s!"invalid {flag}: {s}"
  let rec opts : List String → Opts → Bool → Except String (Opts × Bool)
    | "--cadical" :: p :: r, o, air =>
      if p.isEmpty || p.startsWith "--" then .error "missing value for --cadical"
      else opts r { o with cadical := p } air
    | "--timeout" :: t :: r, o, air => do opts r { o with timeout := ← reqNat "--timeout" t } air
    | "--conflicts" :: n :: r, o, air => do opts r { o with conflicts := some (← reqNat "--conflicts" n) } air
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
  if useAir then airLoop o else loop o
  return 0

end AIRLean.Cmd.SymbCheck
