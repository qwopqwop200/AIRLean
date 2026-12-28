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

def badAxiomsArr (axs : Array Name) : List Name :=
  axs.foldl (fun acc a => if allowed.contains a then acc else a :: acc) [] |>.reverse

/-- True iff `mod` is `AirleanBin`, `Cmd`, or a `Cmd.*` module. -/
def isCmdModule (mod : Name) : Bool :=
  mod == `AirleanBin || mod == `Cmd || (`Cmd).isPrefixOf mod

/-- True iff `mod` is `AIRLean` or an `AIRLean.*` core library module. -/
def isCoreModule (mod : Name) : Bool :=
  mod == `AIRLean || (`AIRLean).isPrefixOf mod

/-- True iff constant `n` belongs to a `Cmd.*`/`AirleanBin` module. -/
def isCmdConst (env : Environment) (isCmdMod : Array Bool) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => isCmdMod[idx.toNat]!
  | none => false

/-- True iff constant `n` belongs to `IO`/`EIO`/`BaseIO`/`IO.RealWorld`. -/
def isIoConst (n : Name) : Bool :=
  n == ``IO || n == ``EIO || n == ``BaseIO || n == ``IO.RealWorld ||
  (`IO).isPrefixOf n

/-- True iff constant `n` belongs to `IO`/`EIO`/`BaseIO`/`IO.RealWorld` or a `Cmd.*`/`AirleanBin`
module (forbidden inside the transitive closure of any `AIRLean.*` core theorem). -/
def isUntrustedRuntimeConst (env : Environment) (isCmdMod : Array Bool) (n : Name) : Bool :=
  isCmdConst env isCmdMod n || isIoConst n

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
  clean : Std.HashSet Name := {}
  bad : Std.HashMap Name Name := {}
  visiting : Std.HashSet Name := {}

/-- One-way `TrustedClosure` DFS: returns `some badConst` iff `n` transitively references a
`Cmd.*`/`AirleanBin` or `IO` constant, else `none` (memoized across the environment using native
`Expr.getUsedConstants` without RBTree allocations). -/
private partial def findUntrustedDep (env : Environment) (isCmdMod : Array Bool) (n : Name) :
    StateM ClosureState (Option Name) := do
  if isUntrustedRuntimeConst env isCmdMod n then
    return some n
  let st ← get
  if st.clean.contains n then
    return none
  if let some b := st.bad[n]? then
    return some b
  if st.visiting.contains n then
    return none
  set { st with visiting := st.visiting.insert n }
  let checkExpr (e : Expr) : StateM ClosureState (Option Name) := do
    let mut found : Option Name := none
    for m in e.getUsedConstants do
      let st ← get
      if st.clean.contains m then
        continue
      if let some b := st.bad[m]? then
        found := some b
        break
      if isUntrustedRuntimeConst env isCmdMod m then
        found := some m
        break
      if let some b ← findUntrustedDep env isCmdMod m then
        found := some b
        break
    return found
  let found : Option Name ← match env.find? n with
    | some (.axiomInfo _) => pure none
    | some (.defnInfo v) => do
      match ← checkExpr v.type with
      | some b => pure (some b)
      | none => checkExpr v.value
    | some (.thmInfo v) => do
      match ← checkExpr v.type with
      | some b => pure (some b)
      | none => checkExpr v.value
    | some (.opaqueInfo v) => do
      match ← checkExpr v.type with
      | some b => pure (some b)
      | none => checkExpr v.value
    | some (.inductInfo v) => do
      match ← checkExpr v.type with
      | some b => pure (some b)
      | none =>
        let mut res : Option Name := none
        for c in v.ctors do
          if let some b ← findUntrustedDep env isCmdMod c then
            res := some b
            break
        pure res
    | some (.recInfo rv) => do
      match ← checkExpr rv.type with
      | some b => pure (some b)
      | none =>
        let mut res : Option Name := none
        for r in rv.rules do
          if let some b ← checkExpr r.rhs then
            res := some b
            break
        pure res
    | some ci => checkExpr ci.type
    | none => pure none
  modify fun st =>
    let st' := { st with visiting := st.visiting.erase n }
    match found with
    | none => { st' with clean := st'.clean.insert n }
    | some b => { st' with bad := st'.bad.insert n b }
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

/-- True when `body` is an equality `lhs = rhs` that becomes syntactically identical (`lhs' == rhs'`)
solely by substituting free-variable equality hypotheses `x = y` from `xs` without unfolding any
definitions (i.e., a pure congruence tautology provable for any function via `congrArg` / `subst; rfl`). -/
def isPureCongruenceTautology (xs : Array Expr) (body : Expr) : MetaM Bool := do
  let some (_, lhs0, rhs0) := body.eq? | return false
  if lhs0 == rhs0 then return true
  let mut eqs : Array (FVarId × Expr) := #[]
  for x in xs do
    let d ← x.fvarId!.getDecl
    if let some (_, a, b) := d.type.eq? then
      if a.isFVar && b.isFVar then
        let fa := a.fvarId!; let fb := b.fvarId!
        if fa != fb then
          if fa.name.quickLt fb.name then eqs := eqs.push (fb, a)
          else eqs := eqs.push (fa, b)
      else if a.isFVar && !b.containsFVar a.fvarId! then
        eqs := eqs.push (a.fvarId!, b)
      else if b.isFVar && !a.containsFVar b.fvarId! then
        eqs := eqs.push (b.fvarId!, a)
  if eqs.isEmpty then return false
  let step (e : Expr) : Expr :=
    eqs.foldl (fun acc (fid, repl) =>
      acc.replace fun sub => if sub.isFVar && sub.fvarId! == fid then some repl else none) e
  let mut lhs := lhs0
  let mut rhs := rhs0
  for _ in [:16] do
    let lhs' := step lhs
    let rhs' := step rhs
    if lhs' == rhs' then return true
    if lhs' == lhs && rhs' == rhs then break
    lhs := lhs'; rhs := rhs'
  return lhs == rhs

/-- Lightweight structural non-vacuity and non-tautology check run across EVERY user-written
`AIRLean.*` and `Cmd.*` theorem in the environment (catches `congrArg`/`subst; rfl` determinism
tautologies, `True` conclusions, reflexive `x = x` conclusions, and contradictory hypotheses). -/
def checkUserTheoremNonVacuous (n : Name) : MetaM (List String) := do
  let env ← getEnv
  let some (.thmInfo ci) := env.find? n | return []
  forallTelescope ci.type fun xs body => do
    let mut errs : List String := []
    if body.isConstOf ``True then
      errs := errs ++ [s!"{n}: trivial conclusion `True`"]
    if isReflexiveEq body then
      errs := errs ++ [s!"{n}: reflexive conclusion `x = x`"]
    if ← isPureCongruenceTautology xs body then
      errs := errs ++ [s!"{n}: pure congruence tautology (provable for any function via congrArg/subst)"]
    let mut propHyps : Array Expr := #[]
    for x in xs do
      let d ← x.fvarId!.getDecl
      let ty := d.type
      if ← isProp ty then
        propHyps := propHyps.push ty
        if ty.isConstOf ``False then
          errs := errs ++ [s!"{n}: contradictory hypothesis `False`"]
        if let some inner := negatedOf? ty then
          if inner.isConstOf ``True then
            errs := errs ++ [s!"{n}: contradictory hypothesis `¬ True`"]
        if isContradictoryBoolEq ty then
          errs := errs ++ [s!"{n}: contradictory Bool equality hypothesis"]
        if isReflexiveNe ty then
          errs := errs ++ [s!"{n}: contradictory reflexive disequality hypothesis"]
        if ty == body then
          errs := errs ++ [s!"{n}: conclusion trivially restates a hypothesis"]
    for h1 in propHyps do
      if let some inner := negatedOf? h1 then
        if propHyps.any (· == inner) then
          errs := errs ++ [s!"{n}: directly contradictory hypothesis pair (`P` and `¬ P`)"]
    return errs

/-- The only permitted `regularInitAttr` (`initialize`) declarations in `AIRLean.*` are the 4 pure
runtime `IO.Ref` caches (which `TrustedClosure` below proves are unreachable from any user-written
`AIRLean.*` theorem). `Cmd.*` and `AirleanBin` permit zero `regularInitAttr` entries. -/
def allowedRuntimeInitCaches : NameSet :=
  NameSet.empty
    |>.insert `AIRLean.Symb.Search.dumped
    |>.insert `LeanEval.airCache
    |>.insert `LeanEval.prepCache
    |>.insert `AIRLean.Verdict.AirInfo.cache

/-- Audit the 6 Lean 4 codegen-hook `PersistentEnvExtension`s across all modules matching `modPred`:
`exportAttr.ext`, `regularInitAttr.ext`, `builtinInitAttr.ext`, `Compiler.LCNF.passManagerExt`,
`Compiler.LCNF.Simp.ConstantFold.folderExt`, and `Compiler.LCNF.postponedCompileDeclsExt`. -/
def auditCodegenHooks (env : Environment) (modPred : Name → Bool)
    (allowRuntimeInit : Bool := false) : Array String := Id.run do
  let mut errs : Array String := #[]
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless modPred mod do continue
    for (decl, _) in Lean.exportAttr.ext.getModuleEntries env i do
      errs := errs.push s!"{decl} (in {mod}): has export attribute"
    for (decl, _) in Lean.regularInitAttr.ext.getModuleEntries env i do
      let isAllowedCache : Bool :=
        if allowRuntimeInit && allowedRuntimeInitCaches.contains decl then
          match env.find? decl with
          | some ci => ci.type.getAppFn.constName? == some ``IO.Ref
          | none => false
        else
          false
      unless isAllowedCache do
        errs := errs.push s!"{decl} (in {mod}): has unapproved init attribute"
    for (decl, _) in Lean.builtinInitAttr.ext.getModuleEntries env i do
      errs := errs.push s!"{decl} (in {mod}): has builtin_init attribute"
    for decl in Lean.Compiler.LCNF.passManagerExt.getModuleEntries env i do
      errs := errs.push s!"{decl} (in {mod}): registers LCNF compiler pass"
    for entry in Lean.Compiler.LCNF.Simp.ConstantFold.folderExt.getModuleEntries env i do
      errs := errs.push s!"{entry.declName} (in {mod}): registers LCNF constant folder"
    for entry in Lean.Compiler.LCNF.postponedCompileDeclsExt.getModuleEntries env i do
      if entry.declNames.isEmpty then
        errs := errs.push s!"{mod}: has postponed LCNF compilation entry"
      else
        for decl in entry.declNames do
          errs := errs.push s!"{decl} (in {mod}): has postponed LCNF compilation entry"
  return errs

/-- Semantic conclusion predicates that AIRLean's checkers establish and therefore MUST NEVER appear
as the head constant of a `Prop` hypothesis in any headline soundness theorem. Kept in lockstep
with `[policy] checker_internal_heads` in `docs/audit/statements.toml`. -/
def checkerInternalHeadNames : List String :=
  [ "AIRLean.ApiRules.UseAfterFree"
  , "AIRLean.Check.Race.HB"
  , "AIRLean.Check.SyncRace.OverHb"
  , "AIRLean.Check.SyncRace.SyncDataRace"
  , "AIRLean.CmdOrder.M4Ord"
  , "AIRLean.CmdOrder.Plus"
  , "AIRLean.Overflow.Found"
  , "AIRLean.Prove.Ensures"
  , "AIRLean.Prove.EquivComparedEq"
  , "AIRLean.Prove.RunIn"
  , "AIRLean.Sem.Monitor.Basis.Holds"
  , "AIRLean.Verdict.Lint.Holds"
  ]

def checkerInternalHeads : NameSet :=
  checkerInternalHeadNames.foldl (fun acc s => acc.insert (parseDottedName s)) NameSet.empty

/-- Explicit allowlist of `(theoremName, hypName)` pairs permitted to hand a single top-level
conjunct of the conclusion through unchanged (`passthrough = true` in `docs/audit/statements.toml`).
Currently empty: no headline soundness theorem passes a hypothesis through as a conclusion conjunct. -/
def passthroughAllowed : List (Name × String) := []

def binderKind : BinderInfo → String
  | .default => "explicit"
  | .implicit => "implicit"
  | .strictImplicit => "strict-implicit"
  | .instImplicit => "instance"

/-- Pretty-print an expression with `pp.fullNames = true` on a single wide line. -/
def renderFull (e : Expr) : MetaM String := do
  let f ← withOptions (fun o => o.setBool `pp.fullNames true) <| ppExpr e
  return f.pretty 100000

/-- True iff `t` is a Boolean check `b = Bool.true` with `b : Bool`. -/
def isBoolCheck (t : Expr) : Bool :=
  match t.eq? with
  | some (ty, _, rhs) => ty.isConstOf ``Bool && rhs.isConstOf ``Bool.true
  | none => false

/-- Emit the elaborated statement contract for theorem `n` as structured JSON (checked against
`docs/audit/statements.toml` during Lean audit checks). -/
def describeStatement (n : Name) : MetaM Json := do
  let some ci := (← getEnv).find? n
    | return Json.mkObj [("name", toJson n.toString), ("missing", true)]
  forallTelescope ci.type fun xs body => do
    let mut binders := #[]
    for x in xs do
      let d ← x.fvarId!.getDecl
      let head := match d.type.getAppFn.constName? with
        | some c => toJson c.toString
        | none => Json.null
      binders := binders.push <| Json.mkObj
        [ ("name", toJson d.userName.eraseMacroScopes.toString)
        , ("binder", toJson (binderKind d.binderInfo))
        , ("prop", toJson (← isProp d.type))
        , ("bool_check", toJson (isBoolCheck d.type))
        , ("head", head)
        , ("type", toJson (← renderFull d.type))
        ]
    let conjs ← (splitConjuncts 32 body).mapM renderFull
    return Json.mkObj
      [ ("name", toJson n.toString)
      , ("binders", Json.arr binders)
      , ("conclusion", toJson (← renderFull body))
      , ("conjuncts", Json.arr (conjs.map toJson).toArray)
      ]

/-- Inspect the elaborated `Prop` statement of headline theorem `n` for non-vacuity,
non-triviality, checker-internal head denylist, and single-conjunct passthrough using
`forallTelescope`. Returns a list of audit errors (empty = clean). -/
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
    if ← isPureCongruenceTautology xs body then
      errs := errs ++ [s!"{n}: pure congruence tautology (provable for any function via congrArg/subst)"]
    let conjs := splitConjuncts 32 body
    let mut propHyps : Array Expr := #[]
    for x in xs do
      let d ← x.fvarId!.getDecl
      let ty := d.type
      let hypName := d.userName.eraseMacroScopes.toString
      if ← isProp ty then
        propHyps := propHyps.push ty
        if ty.isConstOf ``False then
          errs := errs ++ [s!"{n}: contradictory hypothesis `False` ({hypName})"]
        if let some inner := negatedOf? ty then
          if inner.isConstOf ``True then
            errs := errs ++ [s!"{n}: contradictory hypothesis `¬ True` ({hypName})"]
        if isContradictoryBoolEq ty then
          errs := errs ++ [s!"{n}: contradictory Bool equality hypothesis ({hypName})"]
        if isReflexiveNe ty then
          errs := errs ++ [s!"{n}: contradictory reflexive disequality hypothesis ({hypName})"]
        if let some head := ty.getAppFn.constName? then
          if checkerInternalHeads.contains head then
            errs := errs ++ [s!"{n}: hypothesis `{hypName}` is headed by checker-internal constant `{head}`"]
        if ty == body then
          errs := errs ++ [s!"{n}: conclusion trivially restates hypothesis `{hypName}`"]
        else if conjs.length > 1 && conjs.any (· == ty) then
          unless passthroughAllowed.contains (n, hypName) do
            errs := errs ++ [s!"{n}: hypothesis `{hypName}` equals a conclusion conjunct without passthrough allowlist"]
    -- Check that not all top-level conjuncts of `body` are verbatim hypotheses.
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
  let isCmdMod : Array Bool := env.header.moduleNames.map isCmdModule
  let isCoreMod : Array Bool := env.header.moduleNames.map isCoreModule
  let dumpJson := (← IO.getEnv "AIRLEAN_DUMP_STATEMENT_CONTRACTS") == some "1"
  let mut errs : Array String := #[]
  if dumpJson then
    let policyJson := Json.mkObj
      [ ("checker_internal_heads", Json.arr (checkerInternalHeadNames.map toJson).toArray)
      , ("passthrough_allowed", Json.arr (passthroughAllowed.map (fun (n, h) =>
          Json.mkObj [("theorem", toJson n.toString), ("hypothesis", toJson h)])).toArray)
      ]
    IO.println s!"STATEMENT_POLICY_JSON: {policyJson.compress}"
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
    let axs ← Lean.collectAxioms n
    let bad := badAxiomsArr axs
    if !bad.isEmpty then
      errs := errs.push s!"{n}: depends on forbidden axioms {bad}"
    let stmtErrs ← liftTermElabM (checkStatement n)
    for e in stmtErrs do
      errs := errs.push e
    if dumpJson then
      let stmtJson ← liftTermElabM (describeStatement n)
      IO.println s!"STATEMENT_CONTRACT_JSON: {stmtJson.compress}"
  -- 2. Audit every constant defined in `Cmd.*` and `AirleanBin`, plus all 6 codegen-hook
  --    `PersistentEnvExtension`s across `AIRLean.*`, `Cmd.*`, and `AirleanBin`.
  let csimpState := Lean.Compiler.CSimp.ext.getState env
  let mut cmdChecked : Nat := 0
  for (n, ci) in env.constants.map₁ do
    let some idx := env.getModuleIdxFor? n | continue
    unless isCmdMod[idx.toNat]! do continue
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
    let axs ← Lean.collectAxioms n
    cmdChecked := cmdChecked + 1
    let bad := badAxiomsArr axs
    if !bad.isEmpty then
      errs := errs.push s!"{n}: Cmd constant depends on forbidden axioms {bad}"
  for e in auditCodegenHooks env isCoreModule (allowRuntimeInit := true) do
    errs := errs.push e
  for e in auditCodegenHooks env isCmdModule (allowRuntimeInit := false) do
    errs := errs.push e
  -- 3. One-way TrustedClosure check + repo-wide non-vacuity/non-tautology sweep across ALL
  --    user-written `AIRLean.*` and `Cmd.*` theorems.
  let mut closureSt : ClosureState := {}
  let mut coreTheoremsChecked : Nat := 0
  let mut userTheoremsVacuityChecked : Nat := 0
  for (n, ci) in env.constants.map₁ do
    let .thmInfo _ := ci | continue
    let some idx := env.getModuleIdxFor? n | continue
    let isCore := isCoreMod[idx.toNat]!
    let isCmd := isCmdMod[idx.toNat]!
    if isCore then
      let (bad?, closureSt') := (findUntrustedDep env isCmdMod n).run closureSt
      closureSt := closureSt'
      coreTheoremsChecked := coreTheoremsChecked + 1
      if let some bad := bad? then
        if isCmdConst env isCmdMod bad || !isCompilerAuxTheorem n then
          errs := errs.push s!"{n}: TrustedClosure violation — core theorem transitively depends on `{bad}`"
    if (isCore || isCmd) && !isCompilerAuxTheorem n then
      userTheoremsVacuityChecked := userTheoremsVacuityChecked + 1
      let vErrs ← liftTermElabM (checkUserTheoremNonVacuous n)
      for e in vErrs do
        errs := errs.push e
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
      let axs ← Lean.collectAxioms n
      let bad := badAxiomsArr axs
      if !bad.isEmpty then
        errs := errs.push s!"Trust.citedTheorems: `{thmStr}` depends on forbidden axioms {bad}"
      let (bad?, closureSt') := (findUntrustedDep env isCmdMod n).run closureSt
      closureSt := closureSt'
      if let some bad := bad? then
        errs := errs.push s!"Trust.citedTheorems: `{thmStr}` violates TrustedClosure via `{bad}`"
    | some _ =>
      errs := errs.push s!"Trust.citedTheorems: `{thmStr}` is not a theorem declaration"
  if cmdChecked == 0 then
    errs := errs.push "no Cmd or AirleanBin constants found in environment"
  if errs.isEmpty then
    logInfo m!"statements audit: {ids.size} headline theorems, {cited.length} Trust.citedTheorems, {coreTheoremsChecked} core theorems (TrustedClosure), {userTheoremsVacuityChecked} user theorems (non-vacuity/non-tautology), and {cmdChecked} Cmd constants verified"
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
  AIRLean.Verdict.OptGate.decide_spec_digest_mismatch_rejects
  AIRLean.Verdict.OptGate.badge_ok_implies_accepted_clean
  AIRLean.Verdict.ReportLint.verifyOptReceipt_ok_badge_implies_clean
  AIRLean.Verdict.DiffCheck.decideDiffExit_added_strong_exits_one
  AIRLean.IR.Metallib.parseMetallib_slices_in_bounds
  AIRLean.IR.Bitcode.decodeBitcode_magic_ok
  AIRLean.Prove.FpCert.checkFpErrorCert_sound
  AIRLean.Prove.RelSimCheck.checkParamNCert_sound
  AIRLean.Prove.UniversalSafety.checkUniversalSafetyB_sound
  AIRLean.Prove.VerifiedRewrites.checkRewriteCertB_sound
  AIRLean.Prove.equiv_of_prefix_loopSummary_continuation
  -- Hazard, CmdOrder, Symb, Monitor headline soundness
  AIRLean.HazardRules.race_definite
  AIRLean.CmdOrder.definite_sound
  AIRLean.Symb.SymEval.concrete_sound_of_check_opt
  AIRLean.Sem.Monitor.finding_definite_holds
