import AIRLean.Symb.SimpDefs
import AIRLean.Symb.DivFactDefs
import AIRLean.Prove.PruneDefs
import Std.Tactic.BVDecide.LRAT.Parser
import Std.Sat.CNF.Dimacs
import Lean.Meta.Tactic.BVDecide.LRAT.Trim

/-!
# Deciding a formula with a checked proof

`solve` decides whether the goal of a `Prog` holds for every environment, as `lake exe airlean-bin
symbcheck` answers (`lean/Cmd/SymbCheck.lean`, docs/lean.md "Bit-vector validity and prove mode"):
the formula is simplified (`Prog.simpProg`), pruned to the cone of influence of the goal
(`Prove.prune`), augmented with quotient facts (`Prog.withDivFacts`), simplified and bit-blasted
(`Prog.cnfOf`; `plain`: `Prog.cnf` of the formula as it is), CaDiCaL solves the CNF, and

* `valid` only when `Prog.wf` holds and either simplification reduces the goal directly to
  constant `1` (`Prog.holds_of_opt_imm`) or Lean's verified LRAT checker accepts CaDiCaL's proof
  for that CNF (`Prog.holds_of_check_opt`; `Prog.holds_of_check` with `plain`);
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

/-- Simplified, COI-pruned, div-fact-augmented program (`plain = false`), plus the old node index
of each pruned node (for remapping SAT models back to `p`). -/
def Prog.optProg (p : Prog) : Prog × Array Nat :=
  let ps := p.simpProg
  let (pp, old) := AIRLean.Prove.prune ps.nodes ps.goal
  (pp.withDivFacts, old)

/-- Lean's LRAT checker on CaDiCaL's proof (binary or text), trimmed first if `trim`. -/
def checkProof (cnf : CNF Nat) (proof : ByteArray) (trim : Bool) : Bool :=
  match LRAT.parseLRATProof proof with
  | .ok steps =>
    let steps := if trim then (Lean.Meta.Tactic.BVDecide.LRAT.trim steps).toOption.getD steps else steps
    LRAT.check steps cnf
  | .error _ => false

/-- Veil narrow LRAT-verified fallback ladder: when `trim` is enabled and trimmed LRAT replay
(`checkProof cnf proof true`) fails, immediately retry untrimmed LRAT replay
(`checkProof cnf proof false`) on the same proof buffer. Both paths perform a full
Lean-verified `LRAT.check` against `cnf`. -/
def checkProofWithFallback (cnf : CNF Nat) (proof : ByteArray) (trim : Bool) : Bool :=
  if checkProof cnf proof trim then true
  else if trim then checkProof cnf proof false
  else false

def solve (o : Opts) (p : Prog) : IO Answer := do
  unless p.wf do return .error "not well formed"
  let t0 ← IO.monoMsNow
  -- simplify → COI prune → `withDivFacts` → simplify (`Prog.holds_of_check_opt`)
  let (pd, old, stPd, cnf) ←
    if o.plain then
      pure (p, #[], ({} : SState), p.cnf)
    else
      let (pd, old) := p.optProg
      let stPd := pd.simp
      match pd.goal.rep stPd.reps with
      | .imm v =>
        if v % 2 == 1 then
          return .valid "blast=0 sat=0 check=0 clauses=0 proof=0" 0
        else
          pure (pd, old, stPd, pd.cnfOf stPd)
      | .node _ =>
        pure (pd, old, stPd, pd.cnfOf stPd)
  let n := cnf.clauses.size
  let rmQuiet (path : System.FilePath) : IO Unit :=
    try IO.FS.removeFile path catch _ => pure ()
  let (h, cnfPath) ← IO.FS.createTempFile
  try
    h.putStr cnf.dimacs
    h.flush
    let t1 ← IO.monoMsNow
    let (h2, lratPath) ← IO.FS.createTempFile
    try
      h2.flush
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
        -- `holds_of_checkProofWithFallback_opt` (`holds_of_checkProofWithFallback` with --plain):
        -- `p.wf` and this check give the goal for every environment; if trimmed LRAT replay fails,
        -- immediately retry untrimmed LRAT replay on the same proof buffer.
        let ok ← IO.lazyPure fun _ => checkProofWithFallback cnf proof o.trim
        let t3 ← IO.monoMsNow
        let times := s!"{times} check={t3 - t2} clauses={n} proof={proof.size}"
        return if ok then .valid times n else .unknown s!"proof rejected {times}" n
      | 10 =>
        let env : Nat → Nat :=
          if o.plain then
            modelVars p.nodes p.encode.bitblast (parseModel out.stdout)
          else
            let envPd := modelVars pd.nodes (pd.encodeS stPd).bitblast (parseModel out.stdout)
            let origVals : Std.HashMap Nat Nat := Id.run do
              let mut m : Std.HashMap Nat Nat := {}
              for j' in [0:old.size] do
                let k := old[j']!
                if k < p.nodes.size then
                  if let .var := p.nodes[k]!.op then
                    m := m.insert k (envPd j')
              return m
            fun k => origVals.getD k 0
        if p.goalBit env then return .unknown "model does not falsify the goal" 0
        let model := (Array.range p.nodes.size).filterMap fun k =>
          match p.nodes[k]!.op with
          | .var => some (k, env k)
          | _ => none
        return .invalid model n
      | 0 => return .unknown s!"limit clauses={n}" n
      | c => return .error s!"cadical exit {c}: {out.stderr.take 200}"
    finally
      rmQuiet lratPath
  finally
    rmQuiet cnfPath

end AIRLean.Symb
