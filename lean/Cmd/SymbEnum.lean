import AIRLean.Symb.Enum

namespace AIRLean.Cmd.SymbEnum

/-!
`lake exe airlean-test symbenum [--cadical PATH] [--check-tables]`: replays the solver calls of Python's search
(`airlean/symb/solver.py`) on `AIRLean.Symb.Search.Solver` (`Symb/Enum.lean`), for the
differential test `tests/lean/test_lean_symb_enum.py`. Input on stdin, one item per line:

    conflicts N              a new solver (and term table) with this conflict limit
    var W HI NAME            an input of width W, largest value HI
    const W V                a constant
    OP W X ...               a node as in symbcheck's queries (SymbCheck.lean), operands by
                             number (the node lines of this solver, from 0); `ite W C X Y`
    push X | pop K | check X | check -

With `--check-tables` every join is also evaluated row by row, and on tables wherever they are
no larger than the rows (`Solver.checkTables`); a difference panics. Lines starting with `=` or
`#` are skipped. Each `check` prints
`sat|unsat|unknown work=W symbwork=S enum=E symb=B ns=T K=V ...`: the work it added (and the
part symbcheck queries took), whether it enumerated or asked symbcheck, its time, and the
nonzero values of the model by the node number of each input.
-/

open AIRLean.Symb AIRLean.Symb.Search

def binOp : String → Option Op
  | "add" => some .add | "sub" => some .sub | "mul" => some .mul | "udiv" => some .udiv
  | "urem" => some .urem | "sdiv" => some .sdiv | "srem" => some .srem | "smod" => some .smod
  | "and" => some .and | "or" => some .or | "xor" => some .xor | "shl" => some .shl
  | "lshr" => some .lshr | "ashr" => some .ashr | "eq" => some .eq | "ult" => some .ult
  | "ule" => some .ule | "slt" => some .slt | "sle" => some .sle
  | _ => none

/-- The term of a node line (operands: earlier terms). -/
def term (ts : Array Tm) (k : String) (w : Nat) (args : List String) : Except String (TM Tm) := do
  let num (s : String) : Except String Nat := match s.toNat? with
    | some n => pure n
    | none => throw s!"not a number: {s}"
  let arg (s : String) : Except String Tm := do
    let i ← num s
    match ts[i]? with
    | some t => pure t
    | none => throw s!"operand {i} is not an earlier node"
  match k, args with
  | "var", hi :: name => return var (" ".intercalate name) w (some (← num hi))
  | "const", [v] => return pure (Tm.c (← num v) w)
  | "not", [x] => let x ← arg x; return mk { op := .not, w := 1, a := x.a }
  | "zext", [x] => let x ← arg x; return mk { op := .zext, w, aw := x.w, a := x.a }
  | "sext", [x] => let x ← arg x; return mk { op := .sext, w, aw := x.w, a := x.a }
  | "extract", [lo, x] =>
    let x ← arg x; return mk { op := .extract (← num lo), w, aw := x.w, a := x.a }
  | "concat", [x, y] =>
    let (x, y) := (← arg x, ← arg y); return mk { op := .concat, w, aw := x.w, a := x.a, b := y.a }
  | "ite", [c, x, y] =>
    let (c, x, y) := (← arg c, ← arg x, ← arg y)
    return mk { op := .ite, w, a := x.a, b := y.a, c := c.a }
  | _, [x, y] =>
    let some op := binOp k | throw s!"unknown operation {k}"
    let (x, y) := (← arg x, ← arg y)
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
  let cadical := cad?.getD ((sysroot.map (· ++ "/bin/cadical")).getD "cadical")
  let opts : Opts := { cadical, timeout := 60 }
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mkSolver (conflicts : Nat := CONFLICTS) : Solver :=
    { opts, conflicts, checkTables, extBounds := ext, useSatCache := ext }
  let mut st : St := { solver := mkSolver CONFLICTS }
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    if line.startsWith "=" || line.startsWith "#" then continue
    let reqNat (s : String) : IO Nat :=
      match s.toNat? with
      | some n => pure n
      | none => throw (IO.userError s!"bad nat: {s}")
    let reqTerm (s : String) : IO Tm := do
      let idx ← reqNat s
      match st.terms[idx]? with
      | some t => pure t
      | none => throw (IO.userError s!"term index out of bounds: {s}")
    match (line.trimAscii.toString.splitOn " ").filter (· ≠ "") with
    | [] => pure ()
    | ["conflicts", n] => st := { solver := mkSolver (← reqNat n) }
    | ["push", x] => st := { st with solver := st.solver.push (← reqTerm x) }
    | ["pop", k] => st := { st with solver := st.solver.pop (← reqNat k) }
    | ["check", x] =>
      let s := st.solver
      let tgt ← if x == "-" then pure none else some <$> reqTerm x
      let t0 ← IO.monoNanosNow
      let (r, m, s') ← s.check st.tab tgt
      let t1 ← IO.monoNanosNow
      let r := match r with | .sat => "sat" | .unsat => "unsat" | .unknown => "unknown"
      let vals := (m.toArray.filter (·.2 != 0)).map (fun (v, x) => (st.line.getD v 0, x))
      let vals := (vals.qsort (·.1 < ·.1)).toList.map fun (k, x) => s!"{k}={x}"
      let extra := if ext then [s!"cachehits={s'.satCacheHits - s.satCacheHits}"] else []
      stdout.putStrLn (" ".intercalate ([r, s!"work={s'.work - s.work}",
        s!"symbwork={s'.symbWork - s.symbWork}", s!"enum={s'.enumerated - s.enumerated}",
        s!"symb={s'.symbcheck - s.symbcheck}", s!"ns={t1 - t0}"] ++ extra ++ vals))
      stdout.flush
      st := { st with solver := s' }
    | k :: w :: rest =>
      let width ← reqNat w
      match term st.terms k width rest with
      | .error e => throw (IO.userError e)
      | .ok b =>
        let (x, tab) := b.run st.tab
        let line := if k == "var" then st.line.insert (x.node?.getD 0) st.terms.size else st.line
        st := { st with tab, terms := st.terms.push x, line }
    | _ => throw (IO.userError s!"malformed line: {line}")
  return 0

end AIRLean.Cmd.SymbEnum
