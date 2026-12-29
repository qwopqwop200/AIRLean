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
  (`IO).isPrefixOf n || (`EIO).isPrefixOf n || (`BaseIO).isPrefixOf n

/-- True iff constant `n` belongs to `IO`/`EIO`/`BaseIO`/`IO.RealWorld` or a `Cmd.*`/`AirleanBin`
module (forbidden inside the transitive closure of any `AIRLean.*` core theorem). -/
def isUntrustedRuntimeConst (env : Environment) (isCmdMod : Array Bool) (n : Name) : Bool :=
  isCmdConst env isCmdMod n || isIoConst n

/-- True iff `n` is a compiler-generated struct `mk.inj`/`mk.injEq`/`mk.sizeOf_spec` lemma. -/
def isStructMkAuxTheorem (env : Environment) : Name → Bool
  | .str (.str sName "mk") "inj"
  | .str (.str sName "mk") "injEq"
  | .str (.str sName "mk") "sizeOf_spec" => Lean.isStructure env sName
  | _ => false

/-- True iff `n` is a Lean compiler-generated auxiliary lemma on a runtime I/O driver struct or
definition (structure `*.mk.inj`, `*.mk.injEq`, `*.mk.sizeOf_spec`, or internal numeric
`_proof_<digits>` / `_simp_<digits>`). Only `isStructMkAuxTheorem` and `isAllowedInitCacheProof`
are exempted from `IO`/`EIO`/`BaseIO` in `TrustedClosure`, and zero theorems are exempted from
`Cmd.*`/`AirleanBin`. -/
def isCompilerAuxTheorem (env : Environment) (n : Name) : Bool :=
  isStructMkAuxTheorem env n ||
    match n with
    | .str _ s =>
      n.isInternalDetail &&
        ((s.startsWith "_proof_" &&
            let tail := s.drop 7
            !tail.isEmpty && tail.all (fun c => c.isDigit || c == '_')) ||
         (s.startsWith "_simp_" &&
            let tail := s.drop 6
            !tail.isEmpty && tail.all (fun c => c.isDigit || c == '_')))
    | _ => false

/-- Convert a dotted constant string (e.g. `"AIRLean.Verdict.Seal.verifySeals_ok"`) to a `Lean.Name`. -/
def parseDottedName (s : String) : Name :=
  (s.splitOn ".").foldl (fun acc part => Name.str acc part) Name.anonymous

structure ClosureState where
  clean : Std.HashSet Name := {}
  bad : Std.HashMap Name Name := {}
  visiting : Std.HashSet Name := {}

private def mergeNameSets (a b : NameSet) : NameSet :=
  b.foldl (fun acc x => acc.insert x) a

/-- One-way `TrustedClosure` DFS: returns `(some badConst, _)` iff `n` transitively references a
`Cmd.*`/`AirleanBin` or `IO`/`EIO`/`BaseIO` constant, else `(none, unresolvedCycleAncestors)`.
A node is inserted into `st.clean` ONLY when no unresolved ancestor in `st.visiting` remains in
its cycle dependency set, preventing cycle-dependent false-clean memoization. -/
private partial def findUntrustedDep (env : Environment) (isCmdMod : Array Bool) (n : Name) :
    StateM ClosureState (Option Name × NameSet) := do
  if isUntrustedRuntimeConst env isCmdMod n then
    return (some n, NameSet.empty)
  let st ← get
  if st.clean.contains n then
    return (none, NameSet.empty)
  if let some b := st.bad[n]? then
    return (some b, NameSet.empty)
  if st.visiting.contains n then
    return (none, NameSet.empty.insert n)
  set { st with visiting := st.visiting.insert n }
  let checkExpr (e : Expr) (hit0 : NameSet) : StateM ClosureState (Option Name × NameSet) := do
    let mut found : Option Name := none
    let mut hit := hit0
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
      let (res, mHit) ← findUntrustedDep env isCmdMod m
      hit := mergeNameSets hit mHit
      if let some b := res then
        found := some b
        break
    return (found, hit)
  let (found, hit) ← match env.find? n with
    | some (.axiomInfo _) => pure (none, NameSet.empty)
    | some (.defnInfo v) => do
      let (r1, h1) ← checkExpr v.type NameSet.empty
      match r1 with
      | some b => pure (some b, h1)
      | none => checkExpr v.value h1
    | some (.thmInfo v) => do
      let (r1, h1) ← checkExpr v.type NameSet.empty
      match r1 with
      | some b => pure (some b, h1)
      | none => checkExpr v.value h1
    | some (.opaqueInfo v) => do
      let (r1, h1) ← checkExpr v.type NameSet.empty
      match r1 with
      | some b => pure (some b, h1)
      | none => checkExpr v.value h1
    | some (.inductInfo v) => do
      let (r1, h1) ← checkExpr v.type NameSet.empty
      match r1 with
      | some b => pure (some b, h1)
      | none =>
        let mut res : Option Name := none
        let mut hit := h1
        for c in v.ctors do
          let (rc, hc) ← findUntrustedDep env isCmdMod c
          hit := mergeNameSets hit hc
          if let some b := rc then
            res := some b
            break
        pure (res, hit)
    | some (.recInfo rv) => do
      let (r1, h1) ← checkExpr rv.type NameSet.empty
      match r1 with
      | some b => pure (some b, h1)
      | none =>
        let mut res : Option Name := none
        let mut hit := h1
        for r in rv.rules do
          let (rr, hr) ← checkExpr r.rhs hit
          hit := hr
          if let some b := rr then
            res := some b
            break
        pure (res, hit)
    | some ci => checkExpr ci.type NameSet.empty
    | none => pure (none, NameSet.empty)
  let hit' := hit.erase n
  modify fun st =>
    let st' := { st with visiting := st.visiting.erase n }
    match found with
    | some b => { st' with bad := st'.bad.insert n b }
    | none =>
      if hit'.isEmpty then { st' with clean := st'.clean.insert n }
      else st'
  return (found, hit')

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

/-- Unwrap `Not p`, `a ≠ b` (to `a = b`), or `p → False` to `some p`. -/
def negatedOf? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``Not 1 then
    some e.appArg!
  else if let some (ty, l, r) := e.ne? then
    some (mkApp3 (mkConst ``Eq e.getAppFn.constLevels!) ty l r)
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

/-- Structural congruence modulo explicit term equalities `eqs` (bounded recursion). -/
private def congrEqual (fuel : Nat) (eqs : List (Expr × Expr)) (l r : Expr) : Bool :=
  if l == r then true
  else if eqs.any (fun (a, b) => (a == l && b == r) || (a == r && b == l)) then true
  else match fuel with
  | 0 => false
  | fuel + 1 =>
    match l, r with
    | .mdata _ l', _ => congrEqual fuel eqs l' r
    | _, .mdata _ r' => congrEqual fuel eqs l r'
    | .app .., .app .. =>
      let lf := l.getAppFn; let rf := r.getAppFn
      let la := l.getAppArgs; let ra := r.getAppArgs
      lf == rf && la.size == ra.size &&
        (la.zip ra).all (fun (x, y) => congrEqual fuel eqs x y)
    | _, _ => false

/-- Check whether a single equality expression `eqExpr` is provable solely from `fvarEqs`
substitution and structural congruence over `termEqs`. -/
private def isEqPureCongruence (fvarEqs : Array (FVarId × Expr)) (termEqs : List (Expr × Expr))
    (eqExpr : Expr) : Bool :=
  match eqExpr.eq? with
  | none => false
  | some (_, lhs0, rhs0) =>
    if lhs0 == rhs0 then true
    else
      let step (e : Expr) : Expr :=
        fvarEqs.foldl (fun acc (fid, repl) =>
          acc.replace fun sub => if sub.isFVar && sub.fvarId! == fid then some repl else none) e
      let (lhs, rhs) := (List.range 16).foldl (fun (l, r) _ =>
        if l == r then (l, r)
        else
          let l' := step l; let r' := step r
          if l' == l && r' == r then (l, r) else (l', r')) (lhs0, rhs0)
      lhs == rhs || (!termEqs.isEmpty && congrEqual 8 termEqs lhs rhs)

/-- True when every non-`True` top-level conjunct of `body` is an equality `lhs = rhs` provable
solely by substituting equality hypotheses (including top-level conjuncts such as `a = b ∧ P`)
and applying structural congruence (`congrArg` / `subst; rfl`) without unfolding any definitions. -/
def isPureCongruenceTautology (xs : Array Expr) (body : Expr) : MetaM Bool := do
  let nonTrue := (splitConjuncts 32 body).filter (!·.isConstOf ``True)
  if nonTrue.isEmpty then return false
  let mut fvarEqs : Array (FVarId × Expr) := #[]
  let mut termEqs : List (Expr × Expr) := []
  for x in xs do
    let d ← x.fvarId!.getDecl
    for c in splitConjuncts 16 d.type do
      if let some (_, a, b) := c.eq? then
        if a.isFVar && b.isFVar then
          let fa := a.fvarId!; let fb := b.fvarId!
          if fa != fb then
            if fa.name.quickLt fb.name then fvarEqs := fvarEqs.push (fb, a)
            else fvarEqs := fvarEqs.push (fa, b)
        else if a.isFVar && !b.containsFVar a.fvarId! then
          fvarEqs := fvarEqs.push (a.fvarId!, b)
        else if b.isFVar && !a.containsFVar b.fvarId! then
          fvarEqs := fvarEqs.push (b.fvarId!, a)
        else if a != b then
          termEqs := (a, b) :: termEqs
  if fvarEqs.isEmpty && termEqs.isEmpty then return false
  return nonTrue.all (isEqPureCongruence fvarEqs termEqs)

/-- Structurally strip metadata and explicit transparent wrappers
(`id`, `Eq.mp`, `Eq.mpr`, `Eq.symm`, `Iff.mp`, `Iff.mpr`, `cast`, `congrArg`). -/
private def stripTransparent : Expr → Expr
  | .mdata _ b => stripTransparent b
  | .app f a =>
    if (Expr.app f a).isAppOfArity ``id 2 ||
       (Expr.app f a).isAppOfArity ``Eq.mp 4 ||
       (Expr.app f a).isAppOfArity ``Eq.mpr 4 ||
       (Expr.app f a).isAppOfArity ``Eq.symm 4 ||
       (Expr.app f a).isAppOfArity ``Iff.mp 4 ||
       (Expr.app f a).isAppOfArity ``Iff.mpr 4 ||
       (Expr.app f a).isAppOfArity ``cast 4 ||
       (Expr.app f a).isAppOfArity ``congrArg 6 then stripTransparent a
    else .app f a
  | e => e

/-- Peel arbitrary lambdas, let-bindings, metadata, transparent wrappers, single-fvar let aliases,
beta-redexes `(fun .. => ..) args`, and let-bound function calls `f args`, with cycle and depth
guards, running `k` inside the resulting local context so telescope free variables stay in scope. -/
private partial def withPeeled {α : Type} (seen : Std.HashSet FVarId) (e : Expr)
    (k : Expr → MetaM α) (fuel : Nat := 64) : MetaM α := do
  if fuel == 0 then return ← k e
  let e' := stripTransparent e
  match e' with
  | .lam .. | .letE .. =>
    lambdaLetTelescope e' fun _ body => withPeeled seen body k (fuel - 1)
  | .fvar fid =>
    if seen.contains fid then k e'
    else
      let d ← fid.getDecl
      match d.value? with
      | some v => withPeeled (seen.insert fid) v k (fuel - 1)
      | none => k e'
  | .app .. =>
    let fn := e'.getAppFn
    let args := e'.getAppArgs
    match fn with
    | .lam .. => withPeeled seen (fn.beta args) k (fuel - 1)
    | .letE n t v b nd =>
      withLetDecl n t v (fun fv => withPeeled seen (mkAppN (b.instantiate1 fv) args) k (fuel - 1)) nd
    | .fvar fid =>
      if seen.contains fid then k e'
      else
        let d ← fid.getDecl
        match d.value? with
        | some v => withPeeled (seen.insert fid) (mkAppN v args) k (fuel - 1)
        | none => k e'
    | _ => k e'
  | _ => k e'

private def isBareProjExpr (env : Environment) (e' : Expr) : Bool :=
  let fn := e'.getAppFn
  let args := e'.getAppArgs
  (match fn with
   | .proj _ _ s => s.isFVar
   | .const c _ => env.isProjectionFn c
   | _ => false) && args.all (·.isFVar)

private def isPropProjOnBinder (env : Environment) (e : Expr) : MetaM Bool :=
  withPeeled {} e fun e' => do
    if !isBareProjExpr env e' then return false
    try isProp (← inferType e') catch _ => pure false

/-- True when a proof term (after peeling arbitrarily deep lambdas, let-bindings, metadata,
transparent wrappers `id`/`Eq.mp`/`Eq.mpr`/`congrArg`, and let aliases) is merely a bare
structure projection applied only to local variables, or a 1-wrapper delegation whose `Prop`
arguments are exclusively `Prop`-valued struct field projections on binders. -/
def isTrivialStructProjProof (env : Environment) (proof : Expr) : MetaM Bool :=
  withPeeled {} proof fun body => do
    if isBareProjExpr env body then return true
    let fn := body.getAppFn
    let args := body.getAppArgs
    unless fn.isConst && !args.isEmpty do return false
    let allSimple ← args.allM fun a =>
      withPeeled {} a fun a' => pure (a'.isFVar || isBareProjExpr env a')
    unless allSimple do return false
    let mut propArgs : Array Expr := #[]
    for a in args do
      let ty ← try inferType a catch _ => continue
      if ← try isProp ty catch _ => pure false then
        propArgs := propArgs.push a
    if propArgs.isEmpty then return false
    propArgs.allM (isPropProjOnBinder env)

/-- Extract a literal natural number value from raw `.lit`, `OfNat.ofNat`, `Nat.zero`, or `Nat.succ`. -/
private def natLitVal? : Expr → Option Nat
  | .lit (.natVal n) => some n
  | .app (.app (.app (.const ``OfNat.ofNat _) _) (.lit (.natVal n))) _ => some n
  | .const ``Nat.zero _ => some 0
  | .app (.const ``Nat.succ _) a => (natLitVal? a).map (· + 1)
  | _ => none

/-- True when `e` is a reflexive `Iff` (`a ↔ a`). -/
private def isReflexiveIff (e : Expr) : Bool :=
  match e.iff? with
  | some (l, r) => l == r
  | none => false

/-- True when `e` is a reflexive `LE` (`x ≤ x`). -/
private def isReflexiveLe (e : Expr) : Bool :=
  let args := e.getAppArgs
  (e.isAppOfArity ``LE.le 4 && args[2]! == args[3]!) ||
  ((e.isAppOfArity ``Nat.le 2 || e.isAppOfArity ``Int.le 2) && args[0]! == args[1]!)

/-- True when `e` is a trivial conclusion (`True`, reflexive `x = x`, `a ↔ a`, `x ≤ x`,
conjunctions of trivial conclusions, or disjunctions containing a trivial conclusion such as
`True ∨ P` / `P ∨ True`). -/
private partial def isTrivialConclusion (e : Expr) : Bool :=
  match e with
  | .mdata _ b => isTrivialConclusion b
  | _ =>
    if e.isConstOf ``True || isReflexiveEq e || isReflexiveIff e || isReflexiveLe e then true
    else if let some (a, b) := e.and? then
      isTrivialConclusion a && isTrivialConclusion b
    else if e.isAppOfArity ``Or 2 then
      let args := e.getAppArgs
      isTrivialConclusion args[0]! || isTrivialConclusion args[1]!
    else false

/-- True when `e` is an `Option.none = Option.some _` or `Option.some _ = Option.none` equality. -/
private def isNoneSomeEq (e : Expr) : Bool :=
  match e.eq? with
  | some (_, l, r) =>
    (l.isAppOfArity ``Option.none 1 && r.isAppOfArity ``Option.some 2) ||
    (l.isAppOfArity ``Option.some 2 && r.isAppOfArity ``Option.none 1)
  | none => false

/-- Return an error label when hypothesis `e` is obviously vacuous/contradictory
(`False`, `¬ True`, `true = false`, `x ≠ x`, `0 = 1`, `none = some _`, `False ∧ P`, `P ∧ False`,
`∃ _, False`, etc.). -/
private partial def findVacuousHypReason (e : Expr) : Option String :=
  match e with
  | .mdata _ b => findVacuousHypReason b
  | _ =>
    if e.isConstOf ``False then some "contradictory hypothesis `False`"
    else if (negatedOf? e).any (·.isConstOf ``True) then some "contradictory hypothesis `¬ True`"
    else if isContradictoryBoolEq e then some "contradictory Bool equality hypothesis"
    else if isReflexiveNe e then some "contradictory reflexive disequality hypothesis"
    else if isNoneSomeEq e then some "contradictory `Option.none = Option.some` hypothesis"
    else if let some (a, b) := e.and? then
      (findVacuousHypReason a).orElse fun _ => findVacuousHypReason b
    else if e.isAppOfArity ``Exists 2 then
      match e.appArg! with
      | .lam _ _ body _ => findVacuousHypReason body
      | _ => none
    else match e.eq? with
      | some (_, l, r) =>
        match natLitVal? l, natLitVal? r with
        | some n1, some n2 => if n1 != n2 then some s!"contradictory Nat equality hypothesis ({n1} = {n2})" else none
        | _, _ => none
      | none => none

/-- Lightweight structural non-vacuity and non-tautology check run across EVERY user-written
`AIRLean.*` and `Cmd.*` theorem in the environment (catches `congrArg`/`subst; rfl` determinism
tautologies, `True` and compound trivial conclusions, reflexive `x = x` conclusions, 1-step struct
projection bodies, and contradictory/vacuous hypotheses). -/
def checkUserTheoremNonVacuous (n : Name) : MetaM (List String) := do
  let env ← getEnv
  let some (.thmInfo ci) := env.find? n | return []
  forallTelescope ci.type fun xs body => do
    let mut errs : List String := []
    if !env.isProjectionFn n && (← isTrivialStructProjProof env ci.value) then
      errs := errs ++ [s!"{n}: trivial 1-step structure projection proof"]
    if isTrivialConclusion body then
      errs := errs ++ [s!"{n}: trivial conclusion `{body}`"]
    if ← isPureCongruenceTautology xs body then
      errs := errs ++ [s!"{n}: pure congruence tautology (provable for any function via congrArg/subst)"]
    let mut propHyps : Array Expr := #[]
    for x in xs do
      let d ← x.fvarId!.getDecl
      let ty := d.type
      if ← isProp ty then
        propHyps := propHyps.push ty
        if let some why := findVacuousHypReason ty then
          errs := errs ++ [s!"{n}: {why}"]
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

/-- True iff `n` is the compiler-generated `_proof_<digits>` lemma of one of the 4 approved
runtime `IO.Ref` caches in `allowedRuntimeInitCaches`. -/
def isAllowedInitCacheProof : Name → Bool
  | .str parent s =>
    allowedRuntimeInitCaches.contains parent && s.startsWith "_proof_" &&
      let tail := s.drop 7
      !tail.isEmpty && tail.all (fun c => c.isDigit || c == '_')
  | _ => false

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
  , "AIRLean.Hazard.RaytraceCheck.RtSpecViolation"
  , "AIRLean.Hazard.RenderPassCheck.RenderSpecViolation"
  , "AIRLean.Overflow.Found"
  , "AIRLean.Sem.MeshCheck.MeshFindingHolds"
  , "AIRLean.Sem.Monitor.Basis.Holds"
  , "AIRLean.Sem.QuadUniform.QuadFindingHolds"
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

/-- Recurse through `And`, `Or`, `Eq`, `Iff`, `Not`, `Exists`, `Subtype`, `PSigma`, `Nonempty`,
`let`, and `∀` (checking binder types and non-dependent / trivial-binder `∀` bodies without
false-flagging genuine loop invariants such as `∀ f, f ∈ found → Found p f`). -/
private partial def findCheckerInternalHead (ty : Expr) : Option Name :=
  match ty with
  | .mdata _ b => findCheckerInternalHead b
  | .letE _ t v b _ =>
    (findCheckerInternalHead t).orElse fun _ =>
      (findCheckerInternalHead v).orElse fun _ => findCheckerInternalHead b
  | .forallE _ dom body _ =>
    (findCheckerInternalHead dom).orElse fun _ =>
      if !body.hasLooseBVars then
        findCheckerInternalHead body
      else none
  | _ =>
    if let some (a, b) := ty.and? then
      (findCheckerInternalHead a).orElse fun _ => findCheckerInternalHead b
    else if ty.isAppOfArity ``Or 2 then
      let args := ty.getAppArgs
      (findCheckerInternalHead args[0]!).orElse fun _ => findCheckerInternalHead args[1]!
    else if let some (_, a, b) := ty.eq? then
      (findCheckerInternalHead a).orElse fun _ => findCheckerInternalHead b
    else if let some (a, b) := ty.iff? then
      (findCheckerInternalHead a).orElse fun _ => findCheckerInternalHead b
    else if let some a := negatedOf? ty then
      findCheckerInternalHead a
    else if ty.isAppOfArity ``Exists 2 || ty.isAppOfArity ``Subtype 2 || ty.isAppOfArity ``PSigma 2 then
      match ty.appArg! with
      | .lam _ _ body _ => findCheckerInternalHead body
      | _ => none
    else if ty.isAppOfArity ``Nonempty 1 then
      findCheckerInternalHead ty.appArg!
    else
      match ty.getAppFn.constName? with
      | some head => if checkerInternalHeads.contains head then some head else none
      | none => none

/-- Inspect the elaborated `Prop` statement of headline theorem `n` for non-vacuity,
non-triviality, checker-internal head denylist, and single-conjunct passthrough using
`forallTelescope`. Returns a list of audit errors (empty = clean). -/
def checkStatement (n : Name) : MetaM (List String) := do
  let env ← getEnv
  let some ci := env.find? n | return [s!"{n}: missing constant"]
  let .thmInfo ci := ci | return [s!"{n}: expected a theorem declaration"]
  unless ← isProp ci.type do
    return [s!"{n}: statement is not a Prop"]
  forallTelescope ci.type fun xs body => do
    let mut errs : List String := []
    if !env.isProjectionFn n && (← isTrivialStructProjProof env ci.value) then
      errs := errs ++ [s!"{n}: trivial 1-step structure projection proof"]
    if xs.isEmpty then
      errs := errs ++ [s!"{n}: headline soundness theorem has zero binders/hypotheses"]
    if isTrivialConclusion body then
      errs := errs ++ [s!"{n}: trivial conclusion `{body}`"]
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
        if let some why := findVacuousHypReason ty then
          errs := errs ++ [s!"{n}: {why} ({hypName})"]
        if let some head := findCheckerInternalHead ty then
          errs := errs ++ [s!"{n}: hypothesis `{hypName}` contains checker-internal constant `{head}`"]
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
      let ((bad?, _), closureSt') := (findUntrustedDep env isCmdMod n).run closureSt
      closureSt := closureSt'
      coreTheoremsChecked := coreTheoremsChecked + 1
      if let some bad := bad? then
        if isCmdConst env isCmdMod bad ||
            !(isStructMkAuxTheorem env n || isAllowedInitCacheProof n) then
          errs := errs.push s!"{n}: TrustedClosure violation — core theorem transitively depends on `{bad}`"
    if (isCore || isCmd) && !isCompilerAuxTheorem env n then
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
      let ((bad?, _), closureSt') := (findUntrustedDep env isCmdMod n).run closureSt
      closureSt := closureSt'
      if let some bad := bad? then
        errs := errs.push s!"Trust.citedTheorems: `{thmStr}` violates TrustedClosure via `{bad}`"
      let stmtErrs ← liftTermElabM (checkStatement n)
      for e in stmtErrs do
        errs := errs.push s!"Trust.citedTheorems: {e}"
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
  AIRLean.Verdict.DiffCheck.decideDiffExit_added_strong_exits_one
  AIRLean.IR.Metallib.parseMetallib_slices_in_bounds
  AIRLean.IR.Bitcode.decodeBitcode_magic_ok
  -- Hazard, CmdOrder, Symb, Monitor headline soundness
  AIRLean.HazardRules.race_definite
  AIRLean.CmdOrder.definite_sound
  AIRLean.Symb.SymEval.concrete_sound_of_check_opt
  AIRLean.Sem.FinderBridgeSound.mrun_findings_sound
  -- Render pass, Quad uniformity, Mesh shader, and Raytracing spec soundness
  AIRLean.Hazard.RenderPassCheck.checkRenderPasses_sound
  AIRLean.Sem.QuadUniform.findings_sound
  AIRLean.Sem.MeshCheck.findings_sound
  AIRLean.Hazard.RaytraceCheck.checkRaytrace_sound
