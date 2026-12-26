import AIRLean.Symb.Enum
import Cmd.JsonRpc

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

open AIRLean.Symb AIRLean.Symb.Search AIRLean.Cmd.JsonRpc

def binOp : String → Option Op
  | "add" => some .add | "sub" => some .sub | "mul" => some .mul | "udiv" => some .udiv
  | "urem" => some .urem | "sdiv" => some .sdiv | "srem" => some .srem | "smod" => some .smod
  | "and" => some .and | "or" => some .or | "xor" => some .xor | "shl" => some .shl
  | "lshr" => some .lshr | "ashr" => some .ashr | "eq" => some .eq | "ult" => some .ult
  | "ule" => some .ule | "slt" => some .slt | "sle" => some .sle
  | _ => none

/-- The term of a node line (operands: earlier terms). -/
def term (ts : Array Tm) (k : String) (w : Nat) (args : List String) : Except String (TM Tm) := do
  unless 0 < w do throw "width 0"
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
  | "neg", [x] =>
    let x ← arg x
    unless x.w == w do throw s!"neg operand width {x.w} != {w}"
    return mk { op := .neg, w, a := x.a }
  | "not", [x] =>
    let x ← arg x
    unless x.w == w do throw s!"not operand width {x.w} != {w}"
    return mk { op := .not, w, a := x.a }
  | "zext", [x] =>
    let x ← arg x
    unless x.w ≤ w do throw s!"zext to {w} bits of a {x.w}-bit operand"
    return mk { op := .zext, w, aw := x.w, a := x.a }
  | "sext", [x] =>
    let x ← arg x
    unless x.w ≤ w do throw s!"sext to {w} bits of a {x.w}-bit operand"
    return mk { op := .sext, w, aw := x.w, a := x.a }
  | "extract", [lo, x] =>
    let lo ← num lo
    let x ← arg x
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
  let cadical := cad?.getD ((sysroot.map (· ++ "/bin/cadical")).getD "cadical")
  let opts : Opts := { cadical, timeout := 60 }
  let mkSolver (conflicts : Nat := CONFLICTS) : Solver :=
    { opts, conflicts, checkTables, extBounds := ext, useSatCache := ext }
  let stRef ← IO.mkRef ({ solver := mkSolver CONFLICTS } : St)
  runLinesIO fun line => do
    if line.startsWith "=" || line.startsWith "#" then return none
    let st ← stRef.get
    let reqNat (s : String) : IO Nat :=
      match s.toNat? with
      | some n => pure n
      | none => throw (IO.userError s!"bad nat: {s}")
    let reqTerm (s : String) : IO Tm := do
      let idx ← reqNat s
      match st.terms[idx]? with
      | some t => pure t
      | none => throw (IO.userError s!"term index out of bounds: {s}")
    match (line.splitOn " ").filter (· ≠ "") with
    | [] => pure none
    | ["conflicts", n] => stRef.set { solver := mkSolver (← reqNat n) }; pure none
    | ["push", x] =>
      let t ← reqTerm x
      unless t.w == 1 do throw (IO.userError s!"push expects width 1, got {t.w}")
      stRef.set { st with solver := st.solver.push t }
      pure none
    | ["pop", k] => stRef.set { st with solver := st.solver.pop (← reqNat k) }; pure none
    | ["check", x] =>
      let s := st.solver
      let tgt ← if x == "-" then pure none else do
        let t ← reqTerm x
        unless t.w == 1 do throw (IO.userError s!"check expects width 1, got {t.w}")
        pure (some t)
      let t0 ← IO.monoNanosNow
      let (r, m, s') ← s.check st.tab tgt
      let t1 ← IO.monoNanosNow
      let r := match r with | .sat => "sat" | .unsat => "unsat" | .unknown => "unknown"
      let vals := (m.toArray.filter (·.2 != 0)).map (fun (v, x) => (st.line.getD v 0, x))
      let vals := (vals.qsort (·.1 < ·.1)).toList.map fun (k, x) => s!"{k}={x}"
      let extra := if ext then [s!"cachehits={s'.satCacheHits - s.satCacheHits}"] else []
      stRef.set { st with solver := s' }
      pure (some (" ".intercalate ([r, s!"work={s'.work - s.work}",
        s!"symbwork={s'.symbWork - s.symbWork}", s!"enum={s'.enumerated - s.enumerated}",
        s!"symb={s'.symbcheck - s.symbcheck}", s!"ns={t1 - t0}"] ++ extra ++ vals)))
    | k :: w :: rest =>
      let width ← reqNat w
      match term st.terms k width rest with
      | .error e => throw (IO.userError e)
      | .ok b =>
        let (x, tab) := b.run st.tab
        let line := if k == "var" then st.line.insert (x.node?.getD 0) st.terms.size else st.line
        stRef.set { st with tab, terms := st.terms.push x, line }
        pure none
    | _ => throw (IO.userError s!"malformed line: {line}")

end AIRLean.Cmd.SymbEnum
