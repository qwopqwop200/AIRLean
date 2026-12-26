import AIRLean.Symb.Enum
import Cmd.JsonRpc

namespace AIRLean.Cmd.SymbEnum

/-! `lake exe airlean-test symbenum [--cadical PATH] [--check-tables] [--ext]`: replays
`AIRLean.Symb.Search.Solver` calls for differential testing. -/

open AIRLean.Symb AIRLean.Symb.Search AIRLean.Cmd.JsonRpc

private def binOpTable : List (String × Op) :=
  [("add", .add), ("sub", .sub), ("mul", .mul), ("udiv", .udiv), ("urem", .urem),
   ("sdiv", .sdiv), ("srem", .srem), ("smod", .smod), ("and", .and), ("or", .or),
   ("xor", .xor), ("shl", .shl), ("lshr", .lshr), ("ashr", .ashr),
   ("eq", .eq), ("ult", .ult), ("ule", .ule), ("slt", .slt), ("sle", .sle)]

def binOp (s : String) : Option Op := binOpTable.lookup s

private def parseNat (errPrefix s : String) : Except String Nat :=
  match s.toNat? with | some n => pure n | none => throw s!"{errPrefix}: {s}"

private def parseTerm (natErr : String) (oobErr : String → Nat → String)
    (ts : Array Tm) (s : String) : Except String Tm := do
  let i ← parseNat natErr s
  match ts[i]? with | some t => pure t | none => throw (oobErr s i)

/-- The term of a node line (operands: earlier terms). -/
def term (ts : Array Tm) (k : String) (w : Nat) (args : List String) : Except String (TM Tm) := do
  unless 0 < w do throw "width 0"
  let num := parseNat "not a number"
  let arg := parseTerm "not a number" (fun _ i => s!"operand {i} is not an earlier node") ts
  match k, args with
  | "var", hi :: name => return var (" ".intercalate name) w (some (← num hi))
  | "const", [v] => return pure (Tm.c (← num v) w)
  | "neg", [x] | "not", [x] =>
    let x ← arg x
    unless x.w == w do throw s!"{k} operand width {x.w} != {w}"
    return mk { op := if k == "neg" then .neg else .not, w, a := x.a }
  | "zext", [x] | "sext", [x] =>
    let x ← arg x
    unless x.w ≤ w do throw s!"{k} to {w} bits of a {x.w}-bit operand"
    return mk { op := if k == "zext" then .zext else .sext, w, aw := x.w, a := x.a }
  | "extract", [lo, x] =>
    let (lo, x) := (← num lo, ← arg x)
    unless lo + w ≤ x.w do throw s!"extract of bits {lo}+{w} from {x.w} bits"
    return mk { op := .extract lo, w, aw := x.w, a := x.a }
  | "concat", [x, y] =>
    let (x, y) := (← arg x, ← arg y)
    unless x.w + y.w == w do throw s!"concat widths {x.w}+{y.w} != {w}"
    return mk { op := .concat, w, aw := x.w, a := x.a, b := y.a }
  | "ite", [c, x, y] =>
    let (c, x, y) := (← arg c, ← arg x, ← arg y)
    unless c.w == 1 do throw s!"ite condition width {c.w} != 1"
    unless x.w == w && y.w == w do throw s!"ite branch widths {x.w}, {y.w} != {w}"
    return mk { op := .ite, w, a := x.a, b := y.a, c := c.a }
  | _, [x, y] =>
    let some op := binOp k | throw s!"unknown operation {k}"
    let (x, y) := (← arg x, ← arg y)
    if isCmp op then
      unless w == 1 do throw s!"{k} has width 1"
      unless x.w == y.w do throw s!"{k} operand widths {x.w} != {y.w}"
    else
      unless x.w == w && y.w == w do throw s!"{k} operand widths {x.w}, {y.w} != {w}"
    return mk { op, w, aw := if isCmp op then x.w else 0, a := x.a, b := y.a }
  | _, _ => throw s!"malformed node {k}"

structure St where
  tab : Tab := {}
  terms : Array Tm := #[]
  /-- input node -> its node line -/
  line : Std.HashMap Nat Nat := {}
  solver : Solver

def main (args : List String) : IO UInt32 := do
  let sysroot ← IO.getEnv "LEAN_SYSROOT"
  let rec parseOpts : List String → Bool → Bool → Option String → Except String (Bool × Bool × Option String)
    | [], ct, ext, cad => .ok (ct, ext, cad)
    | "--check-tables" :: rest, _, ext, cad => parseOpts rest true ext cad
    | "--ext" :: rest, ct, _, cad => parseOpts rest ct true cad
    | "--cadical" :: p :: rest, ct, ext, cad =>
      if cad.isSome then .error "duplicate option: --cadical"
      else if p.isEmpty || p.startsWith "--" then .error "missing value for --cadical"
      else parseOpts rest ct ext (some p)
    | a :: _, _, _, _ => .error s!"unknown or incomplete option: {a}"
  let (checkTables, ext, cad?) ← match parseOpts args false false none with
    | .ok r => pure r
    | .error e =>
      IO.eprintln s!"symbenum: {e}\nusage: symbenum [--cadical PATH] [--check-tables] [--ext]"
      return 2
  let opts : Opts := { cadical := cad?.getD ((sysroot.map (· ++ "/bin/cadical")).getD "cadical"), timeout := 60 }
  let mkSolver (conflicts : Nat := CONFLICTS) : Solver :=
    { opts, conflicts, checkTables, extBounds := ext, useSatCache := ext }
  let stRef ← IO.mkRef ({ solver := mkSolver CONFLICTS } : St)
  runLinesIO fun line => do
    if line.startsWith "=" || line.startsWith "#" then return none
    let st ← stRef.get
    let reqNat (s : String) : IO Nat := IO.ofExcept (parseNat "bad nat" s)
    let reqBoolTerm (cmd s : String) : IO Tm := do
      let t ← IO.ofExcept (parseTerm "bad nat" (fun raw _ => s!"term index out of bounds: {raw}") st.terms s)
      unless t.w == 1 do throw (IO.userError s!"{cmd} expects width 1, got {t.w}")
      pure t
    match (line.splitOn " ").filter (· ≠ "") with
    | [] => pure none
    | ["conflicts", n] => stRef.set { solver := mkSolver (← reqNat n) }; pure none
    | ["push", x] => stRef.set { st with solver := st.solver.push (← reqBoolTerm "push" x) }; pure none
    | ["pop", k] => stRef.set { st with solver := st.solver.pop (← reqNat k) }; pure none
    | ["check", x] =>
      let s := st.solver
      let tgt ← if x == "-" then pure none else some <$> reqBoolTerm "check" x
      let t0 ← IO.monoNanosNow
      let (r, m, s') ← s.check st.tab tgt
      let t1 ← IO.monoNanosNow
      let r := match r with | .sat => "sat" | .unsat => "unsat" | .unknown => "unknown"
      let vals := ((m.toArray.filter (·.2 != 0)).map fun (v, x) => (st.line.getD v 0, x)).qsort (·.1 < ·.1)
      let extra := if ext then [s!"cachehits={s'.satCacheHits - s.satCacheHits}"] else []
      stRef.set { st with solver := s' }
      pure (some (" ".intercalate ([r, s!"work={s'.work - s.work}",
        s!"symbwork={s'.symbWork - s.symbWork}", s!"enum={s'.enumerated - s.enumerated}",
        s!"symb={s'.symbcheck - s.symbcheck}", s!"ns={t1 - t0}"] ++ extra ++
        vals.toList.map fun (k, x) => s!"{k}={x}")))
    | k :: w :: rest =>
      let b ← IO.ofExcept (term st.terms k (← reqNat w) rest)
      let (x, tab) := b.run st.tab
      let line := if k == "var" then st.line.insert (x.node?.getD 0) st.terms.size else st.line
      stRef.set { st with tab, terms := st.terms.push x, line }
      pure none
    | _ => throw (IO.userError s!"malformed line: {line}")

end AIRLean.Cmd.SymbEnum
