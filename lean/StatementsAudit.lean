import Lean
import AIRLean
import AirleanBin

/-!
# Statements & `Cmd` TCB Audit (`lean/StatementsAudit.lean`)

Runnable via `cd lean && lake env lean StatementsAudit.lean` (not imported into the `AIRLean`
runtime library).

Verifies two TCB invariants beyond `AxiomAudit.lean`:

1. **Executable / `Cmd` TCB audit**: inspects every constant defined in `Cmd.*` and `AirleanBin`
   in the compiled environment and verifies:
   * transitive axioms are strictly a subset of `{propext, Classical.choice, Quot.sound}`
     (no `sorryAx`, no compiler-trusting axioms, no custom axioms);
   * no `Cmd.*` or `AirleanBin` constant carries an FFI external attribute or a `csimp` rewrite;
   * no `Cmd.*` or `AirleanBin` constant has a custom runtime replacement or unchecked definition
     (only Lean's own compiler-generated `_unsafe_rec` pair for `partial def` CLI I/O loops is
     permitted, and even those are still audited for transitive axioms).
2. **Headline soundness statement audit**: inspects the elaborated `Prop` types (`forallTelescope`)
   of AIRLean's curated headline soundness theorems (documented in `docs/audit/statements.toml`)
   and verifies that each theorem exists as a `.thmInfo` in `Prop`, uses only the three standard
   axioms, has a non-trivial conclusion (not `True`, not reflexive `x = x`), has no contradictory
   or vacuous hypotheses (`False`, `¬ True`, `true = false`, `false = true`, `x ≠ x`, or direct
   `P` / `¬ P` pairs), and does not trivially restate a hypothesis as its conclusion.
-/

open Lean Meta Elab Command

namespace StatementsAudit

def allowed : NameSet :=
  NameSet.empty |>.insert ``propext |>.insert ``Classical.choice |>.insert ``Quot.sound

structure AuditState where
  memo : Std.HashMap Name NameSet := {}
  index : Std.HashMap Name Nat := {}
  onStack : Std.HashSet Name := {}
  stack : Array Name := #[]
  acc : Std.HashMap Name NameSet := {}
  nextIdx : Nat := 0

/-- Tarjan SCC traversal computing the transitive axioms of every constant reachable from `n`. -/
private partial def visitScc (env : Environment) (n : Name) : StateM AuditState Nat := do
  let st ← get
  let idx := st.nextIdx
  set { st with
    nextIdx := idx + 1
    index := st.index.insert n idx
    onStack := st.onStack.insert n
    stack := st.stack.push n }
  let uses (e : Expr) : NameSet := e.getUsedConstantsAsSet
  let deps : NameSet := match env.find? n with
    | some (.axiomInfo _) => {}
    | some (.defnInfo v) => (uses v.type).append (uses v.value)
    | some (.thmInfo v) => (uses v.type).append (uses v.value)
    | some (.opaqueInfo v) => (uses v.type).append (uses v.value)
    | some (.inductInfo v) => v.ctors.foldl (·.insert ·) (uses v.type)
    | some (.recInfo rv) => rv.rules.foldl (fun acc r => acc.append (uses r.rhs)) (uses rv.type)
    | some ci => uses ci.type
    | none => {}
  let mut s : NameSet :=
    if (env.find? n matches some (.axiomInfo _)) then NameSet.empty.insert n else {}
  let mut low := idx
  for m in deps do
    let st ← get
    if let some ms := st.memo[m]? then
      s := s.append ms
    else if st.onStack.contains m then
      low := min low (st.index.getD m idx)
    else
      let mLow ← visitScc env m
      low := min low mLow
      if let some ms := (← get).memo[m]? then
        s := s.append ms
  modify fun st => { st with acc := st.acc.insert n s }
  if low == idx then
    let mut st ← get
    let mut sccAxioms : NameSet := {}
    let mut members : Array Name := #[]
    while !st.stack.isEmpty do
      let u := st.stack.back!
      let uAx := st.acc.getD u {}
      st := { st with
        stack := st.stack.pop
        onStack := st.onStack.erase u
        acc := st.acc.erase u }
      sccAxioms := sccAxioms.append uAx
      members := members.push u
      if u == n then break
    let mut memo := st.memo
    for u in members do
      memo := memo.insert u sccAxioms
    set { st with memo }
  return low

def axiomsOf (env : Environment) (n : Name) : StateM AuditState NameSet := do
  if let some s := (← get).memo[n]? then return s
  discard (visitScc env n)
  return (← get).memo.getD n {}

def badAxioms (s : NameSet) : List Name :=
  s.toList.filter (!allowed.contains ·)

/-- True iff `mod` is `AirleanBin`, `Cmd`, or a `Cmd.*` module. -/
def isCmdModule (mod : Name) : Bool :=
  mod == `AirleanBin || mod == `Cmd || (`Cmd).isPrefixOf mod

/-- True iff `mod` is `AIRLean` or an `AIRLean.*` core library module. -/
def isCoreModule (mod : Name) : Bool :=
  mod == `AIRLean || (`AIRLean).isPrefixOf mod

/-- True iff constant `n` belongs to a `Cmd.*`/`AirleanBin` module. -/
def isCmdConst (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => isCmdModule env.header.moduleNames[idx.toNat]!
  | none => false

/-- True iff constant `n` belongs to `IO`/`EIO`/`BaseIO`/`IO.RealWorld`. -/
def isIoConst (n : Name) : Bool :=
  n == ``IO || n == ``EIO || n == ``BaseIO || n == ``IO.RealWorld ||
  (`IO).isPrefixOf n

/-- True iff constant `n` belongs to `IO`/`EIO`/`BaseIO`/`IO.RealWorld` or a `Cmd.*`/`AirleanBin`
module (forbidden inside the transitive closure of any `AIRLean.*` core theorem). -/
def isUntrustedRuntimeConst (env : Environment) (n : Name) : Bool :=
  isCmdConst env n || isIoConst n

/-- True iff `n` is a Lean compiler-generated auxiliary lemma on a runtime I/O driver struct or
definition (`*.mk.inj`, `*.mk.injEq`, `*.mk.sizeOf_spec`, `*._proof_*`). These are still checked
against `Cmd.*`/`AirleanBin`, while all user-written theorems and all `#audit_statements` /
`Trust.citedTheorems` entries are additionally checked against `IO`. -/
def isCompilerAuxTheorem (n : Name) : Bool :=
  match n with
  | .str (.str _ "mk") "inj"
  | .str (.str _ "mk") "injEq"
  | .str (.str _ "mk") "sizeOf_spec" => true
  | .str _ s => s.startsWith "_proof_"
  | _ => false

/-- Convert a dotted constant string (e.g. `"AIRLean.Prove.prove_sound"`) to a `Lean.Name`. -/
def parseDottedName (s : String) : Name :=
  (s.splitOn ".").foldl (fun acc part => Name.str acc part) Name.anonymous

structure ClosureState where
  memo : Std.HashMap Name (Option Name) := {}
  visiting : Std.HashSet Name := {}

/-- One-way `TrustedClosure` DFS: returns `some badConst` iff `n` transitively references a
`Cmd.*`/`AirleanBin` or `IO` constant, else `none` (memoized across the environment). -/
private partial def findUntrustedDep (env : Environment) (n : Name) :
    StateM ClosureState (Option Name) := do
  if isUntrustedRuntimeConst env n then
    return some n
  let st ← get
  if let some res := st.memo[n]? then
    return res
  if st.visiting.contains n then
    return none
  set { st with visiting := st.visiting.insert n }
  let uses (e : Expr) : NameSet := e.getUsedConstantsAsSet
  let deps : NameSet := match env.find? n with
    | some (.axiomInfo _) => {}
    | some (.defnInfo v) => (uses v.type).append (uses v.value)
    | some (.thmInfo v) => (uses v.type).append (uses v.value)
    | some (.opaqueInfo v) => (uses v.type).append (uses v.value)
    | some (.inductInfo v) => v.ctors.foldl (·.insert ·) (uses v.type)
    | some (.recInfo rv) => rv.rules.foldl (fun acc r => acc.append (uses r.rhs)) (uses rv.type)
    | some ci => uses ci.type
    | none => {}
  let mut found : Option Name := none
  for m in deps do
    if let some bad ← findUntrustedDep env m then
      found := some bad
      break
  modify fun st => { st with
    visiting := st.visiting.erase n
    memo := st.memo.insert n found }
  return found

/-- True iff `n` is the compiler-generated `_unsafe_rec` helper paired with a `partial def`
constant `base` in `env`. -/
def isPartialDefHelper (env : Environment) (n : Name) : Bool :=
  match n with
  | .str base "_unsafe_rec" =>
    Lean.Compiler.getImplementedBy? env base == some n
  | _ => false

/-- True iff `target` is the compiler-generated `_unsafe_rec` target of `partial def` `n`. -/
def isPartialDefTarget (n target : Name) : Bool :=
  target == .str n "_unsafe_rec"

/-- Collect top-level conjuncts of `e` (bounded recursion). -/
def splitConjuncts (fuel : Nat) (e : Expr) : List Expr :=
  match fuel with
  | 0 => [e]
  | fuel + 1 =>
    match e.and? with
    | some (a, b) => splitConjuncts fuel a ++ splitConjuncts fuel b
    | none => [e]

/-- Unwrap `Not p` or `p → False` to `some p`. -/
def negatedOf? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``Not 1 then
    some e.appArg!
  else
    match e with
    | .forallE _ dom body _ =>
      if !body.hasLooseBVars && body.isConstOf ``False then some dom else none
    | _ => none

/-- True when `e` is a trivially contradictory `Bool` equality (`true = false` or `false = true`). -/
def isContradictoryBoolEq (e : Expr) : Bool :=
  match e.eq? with
  | some (ty, l, r) =>
    ty.isConstOf ``Bool &&
      ((l.isConstOf ``Bool.true && r.isConstOf ``Bool.false) ||
       (l.isConstOf ``Bool.false && r.isConstOf ``Bool.true))
  | none => false

/-- True when `e` is a reflexive equality `x = x`. -/
def isReflexiveEq (e : Expr) : Bool :=
  match e.eq? with
  | some (_, l, r) => l == r
  | none => false

/-- True when `e` is a reflexive disequality `x ≠ x`. -/
def isReflexiveNe (e : Expr) : Bool :=
  match e.ne? with
  | some (_, l, r) => l == r
  | none => false

/-- Inspect the elaborated `Prop` statement of headline theorem `n` for non-vacuity and
non-triviality using `forallTelescope`. Returns a list of audit errors (empty = clean). -/
def checkStatement (n : Name) : MetaM (List String) := do
  let env ← getEnv
  let some ci := env.find? n | return [s!"{n}: missing constant"]
  let .thmInfo _ := ci | return [s!"{n}: expected a theorem declaration"]
  unless ← isProp ci.type do
    return [s!"{n}: statement is not a Prop"]
  forallTelescope ci.type fun xs body => do
    let mut errs : List String := []
    if xs.isEmpty then
      errs := errs ++ [s!"{n}: headline soundness theorem has zero binders/hypotheses"]
    if body.isConstOf ``True then
      errs := errs ++ [s!"{n}: trivial conclusion `True`"]
    if isReflexiveEq body then
      errs := errs ++ [s!"{n}: reflexive conclusion `x = x`"]
    let mut propHyps : Array Expr := #[]
    for x in xs do
      let d ← x.fvarId!.getDecl
      let ty := d.type
      if ← isProp ty then
        propHyps := propHyps.push ty
        if ty.isConstOf ``False then
          errs := errs ++ [s!"{n}: contradictory hypothesis `False` ({d.userName})"]
        if let some inner := negatedOf? ty then
          if inner.isConstOf ``True then
            errs := errs ++ [s!"{n}: contradictory hypothesis `¬ True` ({d.userName})"]
        if isContradictoryBoolEq ty then
          errs := errs ++ [s!"{n}: contradictory Bool equality hypothesis ({d.userName})"]
        if isReflexiveNe ty then
          errs := errs ++ [s!"{n}: contradictory reflexive disequality hypothesis ({d.userName})"]
        if ty == body then
          errs := errs ++ [s!"{n}: conclusion trivially restates hypothesis `{d.userName}`"]
    -- Check that not all top-level conjuncts of `body` are verbatim hypotheses.
    let conjs := splitConjuncts 32 body
    if conjs.length > 1 && conjs.all (fun c => propHyps.any (· == c)) then
      errs := errs ++ [s!"{n}: every conjunct of conclusion is verbatim in hypotheses"]
    -- Check that no pair of hypotheses directly contradicts each other (`P` and `¬ P`).
    for h1 in propHyps do
      if let some inner := negatedOf? h1 then
        if propHyps.any (· == inner) then
          errs := errs ++ [s!"{n}: directly contradictory hypothesis pair (`P` and `¬ P`)"]
    return errs

elab "#audit_statements " ids:ident* : command => do
  let env ← getEnv
  let mut st : AuditState := {}
  let mut errs : Array String := #[]
  -- 1. Audit every headline soundness theorem: existence, axioms, and elaborated Prop structure.
  let mut seenTheorems : NameSet := {}
  for id in ids do
    let n := id.getId
    if seenTheorems.contains n then
      errs := errs.push s!"{n}: duplicate entry in #audit_statements"
      continue
    seenTheorems := seenTheorems.insert n
    unless env.contains n do
      errs := errs.push s!"{n}: no such constant"
      continue
    let (s, st') := (axiomsOf env n).run st
    st := st'
    if !(badAxioms s).isEmpty then
      errs := errs.push s!"{n}: depends on forbidden axioms {badAxioms s}"
    let stmtErrs ← liftTermElabM (checkStatement n)
    for e in stmtErrs do
      errs := errs.push e
  -- 2. Audit every constant defined in `Cmd.*` and `AirleanBin`.
  let csimpState := Lean.Compiler.CSimp.ext.getState env
  let mut cmdChecked := 0
  for (n, ci) in env.constants.map₁ do
    let some idx := env.getModuleIdxFor? n | continue
    unless isCmdModule env.header.moduleNames[idx.toNat]! do continue
    if Lean.isExtern env n then
      errs := errs.push s!"{n}: Cmd constant has FFI external attribute"
    if csimpState.map.contains n || csimpState.thmNames.contains n then
      errs := errs.push s!"{n}: Cmd constant has runtime rewrite attribute"
    if let some target := Lean.Compiler.getImplementedBy? env n then
      unless isPartialDefTarget n target do
        errs := errs.push s!"{n}: Cmd constant has custom runtime replacement -> {target}"
    if ci.isUnsafe then
      unless isPartialDefHelper env n do
        errs := errs.push s!"{n}: Cmd constant is marked unchecked"
    let (s, st') := (axiomsOf env n).run st
    st := st'
    cmdChecked := cmdChecked + 1
    if !(badAxioms s).isEmpty then
      errs := errs.push s!"{n}: Cmd constant depends on forbidden axioms {badAxioms s}"
  -- 3. One-way TrustedClosure check: NO `AIRLean.*` core theorem may transitively depend on
  --    `Cmd.*`/`AirleanBin`, and NO user-written `AIRLean.*` core theorem may depend on `IO`.
  let mut closureSt : ClosureState := {}
  let mut coreTheoremsChecked := 0
  for (n, ci) in env.constants.map₁ do
    let .thmInfo _ := ci | continue
    let some idx := env.getModuleIdxFor? n | continue
    unless isCoreModule env.header.moduleNames[idx.toNat]! do continue
    let (bad?, closureSt') := (findUntrustedDep env n).run closureSt
    closureSt := closureSt'
    coreTheoremsChecked := coreTheoremsChecked + 1
    if let some bad := bad? then
      if isCmdConst env bad || !isCompilerAuxTheorem n then
        errs := errs.push s!"{n}: TrustedClosure violation — core theorem transitively depends on `{bad}`"
  if coreTheoremsChecked == 0 then
    errs := errs.push "TrustedClosure: no AIRLean.* core theorems found in environment"
  -- 4. Verify every entry in `AIRLean.Verdict.Trust.citedTheorems` exists as a theorem in Prop,
  --    uses only the 3 standard axioms, and satisfies TrustedClosure.
  let cited := AIRLean.Verdict.Trust.citedTheorems
  for thmStr in cited do
    let n := parseDottedName thmStr
    match env.find? n with
    | none =>
      errs := errs.push s!"Trust.citedTheorems: `{thmStr}` does not exist in environment"
    | some (.thmInfo ci) =>
      let isP ← liftTermElabM (isProp ci.type)
      unless isP do
        errs := errs.push s!"Trust.citedTheorems: `{thmStr}` is not in Prop"
      let (s, st') := (axiomsOf env n).run st
      st := st'
      if !(badAxioms s).isEmpty then
        errs := errs.push s!"Trust.citedTheorems: `{thmStr}` depends on forbidden axioms {badAxioms s}"
      let (bad?, closureSt') := (findUntrustedDep env n).run closureSt
      closureSt := closureSt'
      if let some bad := bad? then
        errs := errs.push s!"Trust.citedTheorems: `{thmStr}` violates TrustedClosure via `{bad}`"
    | some _ =>
      errs := errs.push s!"Trust.citedTheorems: `{thmStr}` is not a theorem declaration"
  if cmdChecked == 0 then
    errs := errs.push "no Cmd or AirleanBin constants found in environment"
  if errs.isEmpty then
    logInfo m!"statements audit: {ids.size} headline theorems, {cited.length} Trust.citedTheorems, {coreTheoremsChecked} core theorems (TrustedClosure), and {cmdChecked} Cmd constants verified"
  else
    throwError m!"statements audit: {errs.size} failure(s):\n{"\n".intercalate (errs.toList.take 50)}"

end StatementsAudit

#audit_statements
  -- Verdict & seal soundness
  AIRLean.Verdict.decide_confirmed
  AIRLean.Verdict.violation_rule
  AIRLean.Verdict.hwGate_tested
  AIRLean.Verdict.hwGate_untested_measured
  AIRLean.Verdict.StageD.found_confirmed
  AIRLean.Verdict.triage_confirmed
  AIRLean.Verdict.Lint.findings_sound
  AIRLean.Verdict.Seal.verifySeals_ok
  AIRLean.Verdict.Seal.verifySeals_empty_rejects
  AIRLean.Verdict.Seal.verifySeals_confirmed_needs_confirmed
  -- Check.Replay soundness
  AIRLean.Check.Replay.judge_confirmed
  AIRLean.Check.Replay.judgeRace_confirmed
  AIRLean.Check.Replay.judgeRaceScoped_confirmed
  AIRLean.Check.Replay.judgeRaceSync_confirmed
  AIRLean.Check.Replay.judgeBarrier_confirmed
  AIRLean.Check.Replay.judgeSimdBarrier_confirmed
  AIRLean.Check.Replay.judgeTexRace_confirmed
  AIRLean.Check.Replay.judgeMisaligned_confirmed
  AIRLean.Check.Replay.judgeTensorScope_confirmed
  AIRLean.Check.Replay.judgeTensorUniform_confirmed
  AIRLean.Check.Replay.judgeStale_confirmed
  AIRLean.Check.Replay.judgeNonResident_confirmed
  AIRLean.Check.Replay.proveCycleReplay_confirmed
  -- Check.Race soundness
  AIRLean.Check.Race.judge_confirmed
  AIRLean.Check.Race.judgeScoped_confirmed
  AIRLean.Check.Race.racy_unordered
  -- Check.SyncRace soundness
  AIRLean.Check.SyncRace.judgeSync_confirmed
  AIRLean.Check.SyncRace.judgeSync_sound
  AIRLean.Check.SyncRace.checkCutB_sound
  -- ApiRules soundness
  AIRLean.ApiRules.definite_sound
  AIRLean.ApiRules.concurrent_sound
  AIRLean.ApiRules.uafRows_sound
  AIRLean.ApiRules.validationRows_sound
  AIRLean.ApiRules.aliasable_definite_requires_exact_overlap
  -- Overflow soundness
  AIRLean.Overflow.run_sound
  AIRLean.Overflow.definite_sound
  AIRLean.Overflow.definiteWrap_guarded_sound
  -- Prove.Sound & Prove.EquivSound
  AIRLean.Prove.prove_sound
  AIRLean.Prove.prove_sound_sliced
  AIRLean.Prove.prove_sound_order_indep
  AIRLean.Prove.prove_sound_grid
  AIRLean.Prove.prove_sound_terminates_grid
  AIRLean.Prove.proveEquiv_sound
  AIRLean.Prove.proveEquiv_sound_sliced
  -- Rec.DeciderCert & Rec.Cert soundness
  AIRLean.Rec.DeciderCert.checkFuzz_verified
  AIRLean.Rec.DeciderCert.checkFuzzWithSeal_sound
  AIRLean.Rec.DeciderCert.checkObserved_verified
  AIRLean.Rec.DeciderCert.checkApiPure_verified
  AIRLean.Rec.DeciderCert.checkHazard_verified
  AIRLean.Rec.DeciderCert.checkOverflowPure_verified
  AIRLean.Rec.Cert.inputBindingOk_sound
  AIRLean.Rec.Cert.tierFieldOk_v2_sound
  AIRLean.Rec.Cert.metallibBitcodeRequiredOk_v2_sound
  -- Top-level pipeline corollaries
  AIRLean.Verdict.Corollaries.confirmed_or_definite_has_authorized_seal
  AIRLean.Verdict.Corollaries.violated_assumption_never_strong
  AIRLean.Verdict.Corollaries.untested_hw_caps_measured_only
  AIRLean.Verdict.Corollaries.proved_kernel_terminates_and_ensures
  AIRLean.Verdict.Corollaries.proved_equiv_terminates_and_agrees
  AIRLean.Verdict.OptGate.decide_accept_implies_safe
  AIRLean.Verdict.OptGate.decide_strict_accept_requires_proved
  AIRLean.Verdict.OptGate.decide_safety_bug_rejects
  AIRLean.Verdict.OptGate.decide_equiv_refuted_rejects
  -- Hazard, CmdOrder, Symb, Monitor headline soundness
  AIRLean.HazardRules.race_definite
  AIRLean.CmdOrder.definite_sound
  AIRLean.Symb.SymEval.concrete_sound_of_check_opt
  AIRLean.Sem.Monitor.finding_definite_holds
