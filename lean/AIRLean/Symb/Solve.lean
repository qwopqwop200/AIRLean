import AIRLean.Symb.Simp
import AIRLean.Symb.DivFact
import AIRLean.Prove.Prune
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

theorem Prog.prune_wf (p : Prog) (hwf : p.wf = true) :
    (AIRLean.Prove.prune p.nodes p.goal).1.wf = true :=
  AIRLean.Prove.prune_wf p.nodes p.goal
    (fun k hk => let h := p.wf_node hwf k hk; ⟨h.1, h.2.1, h.2.2.1⟩)
    (p.wf_goal hwf)
    (fun k hk => (p.wf_node hwf k hk).2.2.2)

theorem Prog.holds_of_prune (p : Prog) (hwf : p.wf = true)
    (hall : ∀ env, (AIRLean.Prove.prune p.nodes p.goal).1.holds env) : ∀ env, p.holds env := by
  intro env
  exact AIRLean.Prove.prune_sound p.nodes p.goal (getA (p.vals env))
    (fun k hk => let h := p.wf_node hwf k hk; ⟨h.1, h.2.1, h.2.2.1⟩)
    (p.wf_goal hwf)
    (fun k hk => p.width_eq hwf env k hk)
    (fun k hk hnv => by
      rw [p.vals_eq hwf env k hk, AIRLean.Prove.Node.sem_env _ hnv k k env (fun _ => 0)])
    hall

theorem Prog.optProg_sound (p : Prog) (hwf : p.wf = true) :
    p.optProg.1.wf = true ∧ ((∀ env, p.optProg.1.holds env) → ∀ env, p.holds env) := by
  unfold Prog.optProg
  have h1 := p.simpProg_wf hwf
  have h2 := p.simpProg.prune_wf h1
  obtain ⟨h3, hdiv⟩ := (AIRLean.Prove.prune p.simpProg.nodes p.simpProg.goal).1.holds_of_withDivFacts h2
  refine ⟨h3, fun hall env => ?_⟩
  exact p.holds_of_simpProg hwf env
    (p.simpProg.holds_of_prune h1 (fun env' => hdiv env' (hall env')) env)

/-- Soundness of `solve`'s constant-true short-circuit on `optProg`. -/
theorem Prog.holds_of_opt_imm (p : Prog) (hwf : p.wf = true) {v : Nat}
    (hrep : p.optProg.1.goal.rep p.optProg.1.simp.reps = .imm v)
    (hv : (v % 2 == 1) = true) : ∀ env, p.holds env := by
  obtain ⟨hw, hh⟩ := p.optProg_sound hwf
  exact hh (holds_of_simp_imm p.optProg.1 hw hrep hv)

/-- Soundness of `solve`'s LRAT check on `optProg` (simplify → COI prune → `withDivFacts` →
simplify → bit-blast). -/
theorem Prog.holds_of_check_opt (p : Prog) (hwf : p.wf = true) (proof : Array LRAT.IntAction)
    (h : LRAT.check proof p.optProg.1.cnfS = true) : ∀ env, p.holds env := by
  obtain ⟨hw, hh⟩ := p.optProg_sound hwf
  exact hh (holds_of_check_simp p.optProg.1 hw proof h)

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

/-- `checkProof` returning `true` witnesses a Lean-verified `LRAT.check` proof for `cnf`. -/
theorem exists_lrat_of_checkProof (cnf : CNF Nat) (proof : ByteArray) (trim : Bool)
    (h : checkProof cnf proof trim = true) :
    ∃ steps : Array LRAT.IntAction, LRAT.check steps cnf = true := by
  unfold checkProof at h
  cases hp : LRAT.parseLRATProof proof with
  | error _ => rw [hp] at h; cases h
  | ok steps =>
    rw [hp] at h
    exact ⟨if trim then (Lean.Meta.Tactic.BVDecide.LRAT.trim steps).toOption.getD steps else steps, h⟩

/-- `checkProofWithFallback` returning `true` witnesses a Lean-verified `LRAT.check` proof for
`cnf` whether the trimmed or untrimmed replay pass accepted it. -/
theorem exists_lrat_of_checkProofWithFallback (cnf : CNF Nat) (proof : ByteArray) (trim : Bool)
    (h : checkProofWithFallback cnf proof trim = true) :
    ∃ steps : Array LRAT.IntAction, LRAT.check steps cnf = true := by
  unfold checkProofWithFallback at h
  split at h
  · rename_i h1; exact exists_lrat_of_checkProof cnf proof trim h1
  · split at h
    · exact exists_lrat_of_checkProof cnf proof false h
    · cases h

/-- End-to-end soundness of `checkProofWithFallback` on `optProg`. -/
theorem Prog.holds_of_checkProofWithFallback_opt (p : Prog) (hwf : p.wf = true)
    (proof : ByteArray) (trim : Bool)
    (h : checkProofWithFallback p.optProg.1.cnfS proof trim = true) : ∀ env, p.holds env := by
  obtain ⟨steps, hchk⟩ := exists_lrat_of_checkProofWithFallback _ proof trim h
  exact p.holds_of_check_opt hwf steps hchk

/-- End-to-end soundness of `checkProofWithFallback` on plain `p.cnf`. -/
theorem Prog.holds_of_checkProofWithFallback (p : Prog) (hwf : p.wf = true)
    (proof : ByteArray) (trim : Bool)
    (h : checkProofWithFallback p.cnf proof trim = true) : ∀ env, p.holds env := by
  obtain ⟨steps, hchk⟩ := exists_lrat_of_checkProofWithFallback _ proof trim h
  exact holds_of_check p hwf steps hchk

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
