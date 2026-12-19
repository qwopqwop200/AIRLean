import AIRLean.Symb.Simp
import AIRLean.Symb.DivFact
import Std.Tactic.BVDecide.LRAT.Parser
import Std.Sat.CNF.Dimacs
import Lean.Meta.Tactic.BVDecide.LRAT.Trim

/-!
# Deciding a formula with a checked proof

`solve` decides whether the goal of a `Prog` holds for every environment, as `lake exe
symbcheck` answers (`lean/Cmd/SymbCheck.lean`, docs/lean.md "Bit-vector validity with a checked proof"):
the quotient facts are added (`Prog.withDivFacts`), the formula is simplified and bit-blasted
(`Prog.cnfS`; `plain`: `Prog.cnf` of the formula as it is), CaDiCaL solves the CNF, and

* `valid` only when `Prog.wf` holds and Lean's verified LRAT checker accepts CaDiCaL's proof for
  that CNF (`Prog.holds_of_check_divFacts`; `Prog.holds_of_check` with `plain`);
* `invalid` only with a model on which Lean's evaluation falsifies the goal (`Prog.goalBit`);
* `unknown` when CaDiCaL stops at a limit or its proof or model does not check.

CaDiCaL (the toolchain's, a subprocess) and the trimming of its proof are untrusted.
-/

namespace AIRLean.Symb
open Std.Tactic.BVDecide Std.Sat

structure Opts where
  cadical : String
  timeout : Nat
  conflicts : Option Nat := none
  plain : Bool := false
  trim : Bool := true

/-- An answer, with the size of the CNF where the solver reached it (`clauses`, 0 when there is
none). -/
inductive Answer where
  /-- The goal holds for every environment; `info`: times and sizes (`blast=.. sat=.. check=..
  clauses=.. proof=..`). -/
  | valid (info : String) (clauses : Nat)
  /-- The goal is false for the `var` nodes' values `model` (node, value). -/
  | invalid (model : Array (Nat × Nat)) (clauses : Nat)
  /-- `reason`: `limit clauses=N`, `proof rejected ...` or `model does not falsify the goal`. -/
  | unknown (reason : String) (clauses : Nat)
  | error (msg : String)
  deriving Inhabited

def Answer.clauses : Answer → Nat
  | .valid _ c | .invalid _ c | .unknown _ c => c
  | .error _ => 0

/-- Lean's LRAT checker on CaDiCaL's proof (binary or text), trimmed first if `trim`. -/
def checkProof (cnf : CNF Nat) (proof : ByteArray) (trim : Bool) : Bool :=
  match LRAT.parseLRATProof proof with
  | .ok steps =>
    let steps := if trim then (Lean.Meta.Tactic.BVDecide.LRAT.trim steps).toOption.getD steps else steps
    LRAT.check steps cnf
  | .error _ => false

def solve (o : Opts) (p : Prog) : IO Answer := do
  unless p.wf do return .error "not well formed"
  let t0 ← IO.monoMsNow
  -- with the facts about quotients of products (`Prog.holds_of_withDivFacts`)
  let pd := p.withDivFacts
  let cnf := if o.plain then p.cnf else pd.cnfS
  let n := cnf.clauses.size
  let (h, cnfPath) ← IO.FS.createTempFile
  h.putStr cnf.dimacs
  h.flush
  let t1 ← IO.monoMsNow
  let (h2, lratPath) ← IO.FS.createTempFile
  h2.flush
  try
    let limit := match o.conflicts with
      | some n => #["-c", toString n]
      | none => #[]
    let out ← IO.Process.output { cmd := o.cadical, args := #[cnfPath.toString,
      lratPath.toString, "--lrat", "--binary=true", "-q", "-t", toString o.timeout, "--shrink=0"]
      ++ limit }
    let t2 ← IO.monoMsNow
    let times := s!"blast={t1 - t0} sat={t2 - t1}"
    match out.exitCode with
    | 20 =>
      let proof ← IO.FS.readBinFile lratPath
      -- `holds_of_check_divFacts` (`holds_of_check` with --plain): `p.wf` and this check give
      -- the goal for every environment
      let ok ← IO.lazyPure fun _ => checkProof cnf proof o.trim
      let t3 ← IO.monoMsNow
      let times := s!"{times} check={t3 - t2} clauses={n} proof={proof.size}"
      return if ok then .valid times n else .unknown s!"proof rejected {times}" n
    | 10 =>
      let env := modelVars p.nodes (if o.plain then p.encode else pd.encodeS pd.simp).bitblast
        (parseModel out.stdout)
      if p.goalBit env then return .unknown "model does not falsify the goal" 0
      let model := (Array.range p.nodes.size).filterMap fun k =>
        match p.nodes[k]!.op with
        | .var => some (k, env k)
        | _ => none
      return .invalid model n
    | 0 => return .unknown s!"limit clauses={n}" n
    | c => return .error s!"cadical exit {c}: {out.stderr.take 200}"
  finally
    IO.FS.removeFile cnfPath
    IO.FS.removeFile lratPath

end AIRLean.Symb
