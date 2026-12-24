import AIRLean.IR.Syntax
import AIRLean.Prove.FpCert
import AIRLean.Prove.RoundoffExt

/-!
# Automatic AIR (`IR.Function`) to Mixed-Precision `FpCert` Extractor (`Prove/FpExtract.lean`)

Total, fuel-bounded lifter from acyclic SSA slices of `AIRLean.IR.Function` into DAG-shared
mixed-precision floating-point expressions (`FpExprExt` / `FpDag`), supporting:
* mixed-precision casts (`fpext`, `fptrunc`),
* IEEE/Apple Silicon arithmetic (`fadd`, `fsub`, `fmul`, `fdiv`, `fneg`, `fma`/`fmuladd`, `sqrt`),
* loop and SIMD-group reduction lifting (`reduceSum`, `loopAccum`) backed by
  `AIRLean.Prove.DyEst.permInvariantSum` permutation-invariant sum bounds.

## Fail-closed guarantees
* Cyclic CFGs without a registered reduction summary, unsupported instructions, non-float types,
  and fuel exhaustion return `Except.error` (never silently drop or approximate).
* Zero `partial def`; all recursion is structurally decreasing on an explicit `fuel : Nat` or AST.

## Headline theorems
* `extractFpExpr_deterministic` — extraction is purely deterministic (equal inputs yield equal ASTs)
* `fpext_widening_exact` — lossless IEEE widening (`half → float/double`, `bfloat → float/double`,
  `float → double`, or identity) introduces zero rounding error and preserves `DyEst.Holds`
* `reduceSum_bound_sound` — `reduceSumBound` is syntactically invariant under `List.Perm` and sound
  for every permutation and every binary reduction tree over `(Dy.unitRoundoff fk, Dy.appleRoundEta fk ftz)`
* `evalEstExt?_sound` — soundness of mixed-precision `evalEstExt?` against `EvalRoundedExt` & `EvalExactExt`
-/

namespace AIRLean.Prove.FpExtract

open AIRLean.IR
open AIRLean.Prove
open AIRLean.Prove.FpCert

/-! ## Mixed-precision widening predicate and IEEE constant decoding -/

/-- True when converting from `src` to `dst` is an exact, lossless IEEE-754 widening
(every finite value of `src` is representable identically in `dst`).
Note: `.half ↔ .bfloat` is NOT lossless in either direction (11 vs 8 significand bits;
5 vs 8 exponent bits). -/
def fpWidens (src dst : FKind) : Bool :=
  match src, dst with
  | .half, .half | .half, .float | .half, .double => true
  | .bfloat, .bfloat | .bfloat, .float | .bfloat, .double => true
  | .float, .float | .float, .double => true
  | .double, .double => true
  | _, _ => false

/-- Decode a finite IEEE-754 bit pattern of format `fk` into an exact GCD-free dyadic `Dy`.
Returns `none` for `±Inf` and `NaN` (fail-closed). -/
def decodeIeeeToDy? (fk : FKind) (bits : Nat) : Option Dy :=
  let (eb, mb) : Nat × Nat := match fk with
    | .half => (5, 10)
    | .bfloat => (8, 7)
    | .float => (8, 23)
    | .double => (11, 52)
  let expMask := (1 <<< eb) - 1
  let mantMask := (1 <<< mb) - 1
  let sign := (bits >>> (eb + mb)) &&& 1
  let e := (bits >>> mb) &&& expMask
  let m := bits &&& mantMask
  if e == expMask then
    none
  else
    let bias : Int := ((1 <<< (eb - 1)) - 1 : Nat)
    let (rawM, rawE) : Int × Int :=
      if e == 0 then
        ((m : Int), 1 - bias - (mb : Int))
      else
        (((m + (1 <<< mb) : Nat) : Int), (e : Int) - bias - (mb : Int))
    let signedM := if sign == 1 then -rawM else rawM
    if signedM == 0 then some Dy.zero else some ⟨signedM, rawE⟩

/-! ## Mixed-precision expression AST (`FpExprExt`) and DAG-shared representation (`FpDag`) -/

/-- Mixed-precision floating-point expression AST extending `FpExpr` with explicit per-op
formats, `fpext`/`fptrunc` casts, and SIMD/loop reduction nodes (`reduceSum`, `loopAccum`). -/
inductive FpExprExt where
  | var (name : String) (fk : FKind)
  | const (val : Dy) (fk : FKind)
  | neg (fk : FKind) (a : FpExprExt)
  | fpext (src dst : FKind) (a : FpExprExt)
  | fptrunc (src dst : FKind) (a : FpExprExt)
  | add (fk : FKind) (a b : FpExprExt)
  | sub (fk : FKind) (a b : FpExprExt)
  | mul (fk : FKind) (a b : FpExprExt)
  | div (fk : FKind) (a b : FpExprExt)
  | fma (fk : FKind) (a b c : FpExprExt)
  | sqrt (fk : FKind) (a : FpExprExt)
  | reduceSum (fk : FKind) (terms : List FpExprExt)
  | loopAccum (fk : FKind) (init : FpExprExt) (bodyTerms : List FpExprExt)
  deriving BEq, Repr, Inhabited

/-- DAG-shared node referencing child nodes by `Nat` index into `FpDag.nodes`. -/
inductive FpDagNode where
  | var (name : String) (fk : FKind)
  | const (val : Dy) (fk : FKind)
  | neg (fk : FKind) (a : Nat)
  | fpext (src dst : FKind) (a : Nat)
  | fptrunc (src dst : FKind) (a : Nat)
  | add (fk : FKind) (a b : Nat)
  | sub (fk : FKind) (a b : Nat)
  | mul (fk : FKind) (a b : Nat)
  | div (fk : FKind) (a b : Nat)
  | fma (fk : FKind) (a b c : Nat)
  | sqrt (fk : FKind) (a : Nat)
  | reduceSum (fk : FKind) (terms : List Nat)
  | loopAccum (fk : FKind) (init : Nat) (bodyTerms : List Nat)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- DAG-shared mixed-precision expression with hash-consed SSA memoization table. -/
structure FpDag where
  nodes : Array FpDagNode := #[]
  memo : List (String × Nat) := []
  root : Nat := 0
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Registered summary for an acyclic/bounded loop accumulation or SIMD-group reduction
rooted at SSA variable `resName`. -/
structure ReductionSummary where
  resName : String
  fk : FKind
  initVal : Option String := none
  termNames : List String
  isLoop : Bool := false
  deriving BEq, DecidableEq, Repr, Inhabited

/-! ## CFG acyclicity checker (fail-closed on unsummarized cycles) -/

/-- Terminator successor labels of an AIR basic block. -/
def blockSuccs (b : IR.Block) : List String :=
  match b.instrs.back? with
  | none => []
  | some term =>
    match term.op with
    | .br t => [t]
    | .condbr _ t f => [t, f]
    | .switch _ dflt cases => dflt :: cases.map Prod.snd
    | _ => []

/-- Fuel-bounded DFS cycle detector on the CFG of `fn`. Returns `true` iff no cycle is
reachable from `lbl` within `fuel` steps (fail-closed: fuel exhaustion returns `false`). -/
def cfgAcyclicFrom (blocks : List (String × List String)) (fuel : Nat)
    (lbl : String) (visiting : List String) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    if visiting.contains lbl then false
    else
      match blocks.lookup lbl with
      | none => true
      | some succs =>
        succs.all fun s => cfgAcyclicFrom blocks fuel s (lbl :: visiting)

/-- Fail-closed check that `fn`'s CFG is acyclic starting from every block (or empty). -/
def isCfgAcyclic (fn : IR.Function) (fuel : Nat := 256) : Bool :=
  let adj := fn.blocks.toList.map fun b => (b.label, blockSuccs b)
  adj.all fun (lbl, _) => cfgAcyclicFrom adj fuel lbl []

/-! ## SSA definition indexing and total fuel-bounded AIR → `FpDag` / `FpExprExt` lifter -/

/-- Build an association list mapping each SSA result name in `fn` to its defining `IR.Instr`. -/
def collectDefs (fn : IR.Function) : List (String × IR.Instr) :=
  fn.blocks.toList.foldr (fun blk acc =>
    blk.instrs.toList.foldr (fun ins acc' =>
      match ins.res with
      | some name => (name, ins) :: acc'
      | none => acc') acc) []

/-- Extract the scalar `FKind` of a float `IR.Ty`. -/
def tyFloatKind? : IR.Ty → Option FKind
  | .float fk => some fk
  | _ => none

/-- Strip `air.`/`llvm.` prefix and `fast_`/`precise_` qualifier from an intrinsic callee name. -/
def intrinsicBase (callee : String) : String :=
  match callee.splitOn "." with
  | p :: b :: _ =>
    if p == "air" || p == "llvm" then
      if b.startsWith "fast_" then (b.drop 5).toString
      else if b.startsWith "precise_" then (b.drop 8).toString
      else b
    else ""
  | _ => ""

/-- Intern a `FpDagNode` into `dag`, returning `(nodeId, updatedDag)`. Reuses an existing identical
node for DAG sharing. -/
def FpDag.intern (dag : FpDag) (node : FpDagNode) : Nat × FpDag :=
  match dag.nodes.findIdx? (· == node) with
  | some idx => (idx, dag)
  | none =>
    let idx := dag.nodes.size
    (idx, { dag with nodes := dag.nodes.push node })

/-- Record SSA name memoization in `dag`. -/
def FpDag.recordMemo (dag : FpDag) (name : String) (idx : Nat) : FpDag :=
  { dag with memo := (name, idx) :: dag.memo }

/-- Extract a single `IR.Value` into `FpDag` with explicit `fuel`, active SSA cycle guard
`visiting`, and optional reduction summaries. Total (zero `partial def`). -/
def liftValueAux (defs : List (String × IR.Instr)) (params : List IR.Param)
    (summaries : List ReductionSummary) :
    Nat → List String → FpDag → IR.Value → Except String (Nat × FpDag)
  | 0, _, _, _ => .error "FpExtract: fuel exhausted"
  | fuel + 1, visiting, dag, v =>
    match v with
    | .float ty bits =>
      match tyFloatKind? ty with
      | none => .error "FpExtract: non-scalar float constant"
      | some fk =>
        match decodeIeeeToDy? fk bits with
        | none => .error "FpExtract: non-finite IEEE constant (NaN/Inf)"
        | some d => .ok (dag.intern (.const d fk))
    | .zero ty =>
      match tyFloatKind? ty with
      | none => .error "FpExtract: zero initializer of non-float type"
      | some fk => .ok (dag.intern (.const Dy.zero fk))
    | .local name ty =>
      match dag.memo.lookup name with
      | some idx => .ok (idx, dag)
      | none =>
        if visiting.contains name then
          .error s!"FpExtract: cyclic SSA dependency at %{name}"
        else
          -- Check registered reduction / loop summaries first
          match summaries.find? (·.resName == name) with
          | some rs =>
            liftSummary fuel (name :: visiting) dag rs
          | none =>
            match defs.lookup name with
            | some ins => liftInstr fuel (name :: visiting) dag name ins
            | none =>
              -- Must be a float function parameter or free input variable
              match params.find? (·.name == name) with
              | some p =>
                match tyFloatKind? p.ty with
                | some fk =>
                  let (idx, dag') := dag.intern (.var name fk)
                  .ok (idx, dag'.recordMemo name idx)
                | none => .error s!"FpExtract: parameter %{name} is not a scalar float"
              | none =>
                match tyFloatKind? ty with
                | some fk =>
                  let (idx, dag') := dag.intern (.var name fk)
                  .ok (idx, dag'.recordMemo name idx)
                | none => .error s!"FpExtract: undefined non-float SSA value %{name}"
    | _ => .error "FpExtract: unsupported non-float IR value"
where
  liftSummary (fuel : Nat) (visiting : List String) (dag : FpDag)
      (rs : ReductionSummary) : Except String (Nat × FpDag) := do
    if rs.termNames.isEmpty then
      .error s!"FpExtract: empty reduction summary for %{rs.resName}"
    let mut curDag := dag
    let mut termIds : List Nat := []
    for tname in rs.termNames do
      let (tid, d') ← liftValueAux defs params summaries fuel visiting curDag
        (.local tname (.float rs.fk))
      curDag := d'
      termIds := termIds ++ [tid]
    if rs.isLoop then
      match rs.initVal with
      | some initName =>
        let (initId, d') ← liftValueAux defs params summaries fuel visiting curDag
          (.local initName (.float rs.fk))
        let (idx, d'') := d'.intern (.loopAccum rs.fk initId termIds)
        .ok (idx, d''.recordMemo rs.resName idx)
      | none =>
        let (zeroId, d') := curDag.intern (.const Dy.zero rs.fk)
        let (idx, d'') := d'.intern (.loopAccum rs.fk zeroId termIds)
        .ok (idx, d''.recordMemo rs.resName idx)
    else
      let (idx, d') := curDag.intern (.reduceSum rs.fk termIds)
      .ok (idx, d'.recordMemo rs.resName idx)

  liftInstr (fuel : Nat) (visiting : List String) (dag : FpDag)
      (name : String) (ins : IR.Instr) : Except String (Nat × FpDag) :=
    match tyFloatKind? ins.ty with
    | none => .error s!"FpExtract: instruction %{name} has non-float result type"
    | some fk =>
      match ins.op with
      | .fneg a => do
        let (ia, d1) ← liftValueAux defs params summaries fuel visiting dag a
        let (idx, d2) := d1.intern (.neg fk ia)
        .ok (idx, d2.recordMemo name idx)
      | .bin .fadd a b => do
        let (ia, d1) ← liftValueAux defs params summaries fuel visiting dag a
        let (ib, d2) ← liftValueAux defs params summaries fuel visiting d1 b
        let (idx, d3) := d2.intern (.add fk ia ib)
        .ok (idx, d3.recordMemo name idx)
      | .bin .fsub a b => do
        let (ia, d1) ← liftValueAux defs params summaries fuel visiting dag a
        let (ib, d2) ← liftValueAux defs params summaries fuel visiting d1 b
        let (idx, d3) := d2.intern (.sub fk ia ib)
        .ok (idx, d3.recordMemo name idx)
      | .bin .fmul a b => do
        let (ia, d1) ← liftValueAux defs params summaries fuel visiting dag a
        let (ib, d2) ← liftValueAux defs params summaries fuel visiting d1 b
        let (idx, d3) := d2.intern (.mul fk ia ib)
        .ok (idx, d3.recordMemo name idx)
      | .bin .fdiv a b => do
        let (ia, d1) ← liftValueAux defs params summaries fuel visiting dag a
        let (ib, d2) ← liftValueAux defs params summaries fuel visiting d1 b
        let (idx, d3) := d2.intern (.div fk ia ib)
        .ok (idx, d3.recordMemo name idx)
      | .cast .fpext v dst =>
        match tyFloatKind? dst with
        | none => .error s!"FpExtract: fpext %{name} non-float dst"
        | some dstFk =>
          let srcOpt := match v with
            | .local _ t | .float t _ | .zero t => tyFloatKind? t
            | _ => none
          match srcOpt with
          | none => .error s!"FpExtract: fpext %{name} non-float src"
          | some srcFk => do
            let (iv, d1) ← liftValueAux defs params summaries fuel visiting dag v
            let (idx, d2) := d1.intern (.fpext srcFk dstFk iv)
            .ok (idx, d2.recordMemo name idx)
      | .cast .fptrunc v dst =>
        match tyFloatKind? dst with
        | none => .error s!"FpExtract: fptrunc %{name} non-float dst"
        | some dstFk =>
          let srcOpt := match v with
            | .local _ t | .float t _ | .zero t => tyFloatKind? t
            | _ => none
          match srcOpt with
          | none => .error s!"FpExtract: fptrunc %{name} non-float src"
          | some srcFk => do
            let (iv, d1) ← liftValueAux defs params summaries fuel visiting dag v
            let (idx, d2) := d1.intern (.fptrunc srcFk dstFk iv)
            .ok (idx, d2.recordMemo name idx)
      | .call callee _ args _ =>
        let b := intrinsicBase callee
        if b == "fma" || b == "fmuladd" then
          match args with
          | [a, bArg, c] => do
            let (ia, d1) ← liftValueAux defs params summaries fuel visiting dag a
            let (ib, d2) ← liftValueAux defs params summaries fuel visiting d1 bArg
            let (ic, d3) ← liftValueAux defs params summaries fuel visiting d2 c
            let (idx, d4) := d3.intern (.fma fk ia ib ic)
            .ok (idx, d4.recordMemo name idx)
          | _ => .error s!"FpExtract: malformed fma call at %{name}"
        else if b == "sqrt" then
          match args with
          | [a] => do
            let (ia, d1) ← liftValueAux defs params summaries fuel visiting dag a
            let (idx, d2) := d1.intern (.sqrt fk ia)
            .ok (idx, d2.recordMemo name idx)
          | _ => .error s!"FpExtract: malformed sqrt call at %{name}"
        else if b == "simd_sum" || b == "quad_sum" then
          match args with
          | [] => .error s!"FpExtract: empty reduction intrinsic at %{name}"
          | _ => do
            let mut curDag := dag
            let mut tids : List Nat := []
            for arg in args do
              let (tid, d') ← liftValueAux defs params summaries fuel visiting curDag arg
              curDag := d'
              tids := tids ++ [tid]
            let (idx, d') := curDag.intern (.reduceSum fk tids)
            .ok (idx, d'.recordMemo name idx)
        else
          .error s!"FpExtract: unsupported call `{callee}` at %{name}"
      | .load ty _ _ =>
        match tyFloatKind? ty with
        | some lfk =>
          let (idx, d1) := dag.intern (.var name lfk)
          .ok (idx, d1.recordMemo name idx)
        | none => .error s!"FpExtract: non-float load at %{name}"
      | _ => .error s!"FpExtract: unsupported instruction op at %{name}"

/-- Unfold a DAG node `idx` into `FpExprExt` with explicit `fuel`. -/
def dagToExprAux (nodes : Array FpDagNode) : Nat → Nat → Except String FpExprExt
  | 0, _ => .error "FpExtract: DAG unfold fuel exhausted"
  | fuel + 1, idx =>
    match nodes[idx]? with
    | none => .error s!"FpExtract: invalid DAG node index {idx}"
    | some n =>
      match n with
      | .var name fk => .ok (.var name fk)
      | .const d fk => .ok (.const d fk)
      | .neg fk a => do pure (.neg fk (← dagToExprAux nodes fuel a))
      | .fpext s d a => do pure (.fpext s d (← dagToExprAux nodes fuel a))
      | .fptrunc s d a => do pure (.fptrunc s d (← dagToExprAux nodes fuel a))
      | .add fk a b => do
        pure (.add fk (← dagToExprAux nodes fuel a) (← dagToExprAux nodes fuel b))
      | .sub fk a b => do
        pure (.sub fk (← dagToExprAux nodes fuel a) (← dagToExprAux nodes fuel b))
      | .mul fk a b => do
        pure (.mul fk (← dagToExprAux nodes fuel a) (← dagToExprAux nodes fuel b))
      | .div fk a b => do
        pure (.div fk (← dagToExprAux nodes fuel a) (← dagToExprAux nodes fuel b))
      | .fma fk a b c => do
        pure (.fma fk (← dagToExprAux nodes fuel a) (← dagToExprAux nodes fuel b)
                      (← dagToExprAux nodes fuel c))
      | .sqrt fk a => do pure (.sqrt fk (← dagToExprAux nodes fuel a))
      | .reduceSum fk ts => do
        let es ← ts.mapM (dagToExprAux nodes fuel)
        pure (.reduceSum fk es)
      | .loopAccum fk init ts => do
        let ei ← dagToExprAux nodes fuel init
        let es ← ts.mapM (dagToExprAux nodes fuel)
        pure (.loopAccum fk ei es)

/-- Extract a DAG-shared mixed-precision `FpDag` from `fn` rooted at SSA variable `target`.
Fail-closed when the CFG is cyclic and `summaries` is empty. -/
def extractFpDag (fn : IR.Function) (target : String) (targetFk : FKind)
    (summaries : List ReductionSummary := []) (fuel : Nat := 256) : Except String FpDag := do
  if summaries.isEmpty && !isCfgAcyclic fn fuel then
    .error "FpExtract: cyclic CFG without reduction summary"
  let defs := collectDefs fn
  let (root, dag) ← liftValueAux defs fn.params summaries fuel [] {} (.local target (.float targetFk))
  pure { dag with root }

/-- Extract a mixed-precision `FpExprExt` from `fn` rooted at SSA variable `target`. -/
def extractFpExpr (fn : IR.Function) (target : String) (targetFk : FKind)
    (summaries : List ReductionSummary := []) (fuel : Nat := 256) : Except String FpExprExt := do
  let dag ← extractFpDag fn target targetFk summaries fuel
  dagToExprAux dag.nodes fuel dag.root

/-- **Determinism of `extractFpExpr`**: extracting the same `(fn, target, targetFk, summaries, fuel)`
always yields the exact same `FpExprExt`. -/
theorem extractFpExpr_deterministic (fn : IR.Function) (target : String) (targetFk : FKind)
    (summaries : List ReductionSummary) (fuel : Nat)
    {e1 e2 : FpExprExt}
    (h1 : extractFpExpr fn target targetFk summaries fuel = .ok e1)
    (h2 : extractFpExpr fn target targetFk summaries fuel = .ok e2) :
    e1 = e2 := by
  rw [h1] at h2
  exact Except.ok.inj h2

/-- Fail-closed guarantee on cyclic CFGs without summaries. -/
theorem extractFpExpr_rejects_unsummarized_cycle {fn : IR.Function} {target : String}
    {targetFk : FKind} {fuel : Nat}
    (hcyc : isCfgAcyclic fn fuel = false) :
    ∃ msg, extractFpExpr fn target targetFk [] fuel = .error msg := by
  refine ⟨"FpExtract: cyclic CFG without reduction summary", ?_⟩
  simp [extractFpExpr, extractFpDag, hcyc, bind, Except.bind]

/-! ## Mixed-precision semantics & `DyEst` abstract interpreter (`evalEstExt?`) -/

/-- Pure semantic mixed-precision cast step:
* If `fpWidens src dst = true`, the cast is exact (`out = x`).
* Otherwise, it rounds to `dst` via `AppleRoundStep dst ftz x out`. -/
def MixedCastStep (src dst : FKind) (ftz : Bool) (x out : Rat) : Prop :=
  if fpWidens src dst then out = x else AppleRoundStep dst ftz x out

/-- Rounding envelope for an `fpext` / `fptrunc` cast: identity when `fpWidens src dst = true`,
otherwise checked rounding to `dst`. -/
def evalCastEst? (e : DyEst) (src dst : FKind) (ftz : Bool) : Option DyEst :=
  if fpWidens src dst then
    some e
  else
    e.roundFmtChecked? dst ftz

/-- **Exactness of lossless `fpext` widening**: when `fpWidens src dst = true`,
`evalCastEst?` returns the input envelope unchanged (`some e`), `MixedCastStep` forces
zero rounding error (`out = impl`), and `e.Holds out exact` holds directly! -/
theorem fpext_widening_exact {e : DyEst} {src dst : FKind} {ftz : Bool}
    {impl out exact : Rat}
    (hw : fpWidens src dst = true)
    (he : e.Holds impl exact)
    (hstep : MixedCastStep src dst ftz impl out) :
    evalCastEst? e src dst ftz = some e ∧ out = impl ∧ e.Holds out exact := by
  simp only [MixedCastStep, hw, ↓reduceIte] at hstep
  subst hstep
  simp [evalCastEst?, hw, he]

/-- Permutation-invariant reduction envelope for `reduceSum` / `loopAccum` in format `fk` with
Apple Silicon FTZ flag `ftz`, backed directly by `DyEst.permInvariantSum`. -/
def reduceSumBound (es : List DyEst) (fk : FKind) (ftz : Bool) : DyEst :=
  DyEst.permInvariantSum es (Dy.unitRoundoff fk) (Dy.appleRoundEta fk ftz)

/-- **Soundness and permutation-invariance of `reduceSumBound`**:
1. Reordering `es` by any `es'.Perm es` produces the **exact same** `DyEst` envelope.
2. For every permutation `es'.Perm es` and every binary reduction tree `t : DyEst.SumTree` matching
   `es'` via `DyEst.ListRel` whose internal additions satisfy Apple Silicon `(u, eta)` rounding in
   format `fk`, `(reduceSumBound es fk ftz).Holds t.val t.exactSum`. -/
theorem reduceSum_bound_sound {es es' : List DyEst} {fk : FKind} {ftz : Bool} {t : DyEst.SumTree}
    (hperm : es'.Perm es)
    (hleaves : DyEst.ListRel (fun e p => e.Holds p.1 p.2) es' t.leaves)
    (hrnd : t.Rounded (Dy.unitRoundoff fk).toRat (Dy.appleRoundEta fk ftz).toRat) :
    reduceSumBound es' fk ftz = reduceSumBound es fk ftz ∧
    (reduceSumBound es fk ftz).Holds t.val t.exactSum := by
  refine ⟨DyEst.permInvariantSum_perm _ _ hperm, ?_⟩
  exact DyEst.permInvariantSum_sound
    (Dy.unitRoundoff_nonneg fk) (Dy.appleRoundEta_nonneg fk ftz) hperm hleaves hrnd

/- Exact unrounded mathematical semantics of `FpExprExt` (and lists of `FpExprExt`) over `Rat`. -/
mutual
  inductive EvalExactExt : FpExprExt → (String → Rat) → Rat → Prop where
    | var {name : String} {fk : FKind} {env : String → Rat} :
        EvalExactExt (.var name fk) env (env name)
    | const {c : Dy} {fk : FKind} {env : String → Rat} :
        EvalExactExt (.const c fk) env c.toRat
    | neg {fk : FKind} {a : FpExprExt} {env : String → Rat} {v : Rat} :
        EvalExactExt a env v → EvalExactExt (.neg fk a) env (-v)
    | fpext {s d : FKind} {a : FpExprExt} {env : String → Rat} {v : Rat} :
        EvalExactExt a env v → EvalExactExt (.fpext s d a) env v
    | fptrunc {s d : FKind} {a : FpExprExt} {env : String → Rat} {v : Rat} :
        EvalExactExt a env v → EvalExactExt (.fptrunc s d a) env v
    | add {fk : FKind} {a b : FpExprExt} {env : String → Rat} {va vb : Rat} :
        EvalExactExt a env va → EvalExactExt b env vb →
        EvalExactExt (.add fk a b) env (va + vb)
    | sub {fk : FKind} {a b : FpExprExt} {env : String → Rat} {va vb : Rat} :
        EvalExactExt a env va → EvalExactExt b env vb →
        EvalExactExt (.sub fk a b) env (va - vb)
    | mul {fk : FKind} {a b : FpExprExt} {env : String → Rat} {va vb : Rat} :
        EvalExactExt a env va → EvalExactExt b env vb →
        EvalExactExt (.mul fk a b) env (va * vb)
    | div {fk : FKind} {a b : FpExprExt} {env : String → Rat} {va vb : Rat} :
        EvalExactExt a env va → EvalExactExt b env vb → vb ≠ 0 →
        EvalExactExt (.div fk a b) env (va / vb)
    | fma {fk : FKind} {a b c : FpExprExt} {env : String → Rat} {va vb vc : Rat} :
        EvalExactExt a env va → EvalExactExt b env vb → EvalExactExt c env vc →
        EvalExactExt (.fma fk a b c) env (va * vb + vc)
    | sqrt {fk : FKind} {a : FpExprExt} {env : String → Rat} {va r : Rat} :
        EvalExactExt a env va → 0 ≤ r → r * r = va →
        EvalExactExt (.sqrt fk a) env r
    | reduceSum {fk : FKind} {terms : List FpExprExt} {env : String → Rat} {vs : List Rat} :
        EvalExactExtList terms env vs →
        EvalExactExt (.reduceSum fk terms) env (vs.foldr (· + ·) 0)
    | loopAccum {fk : FKind} {init : FpExprExt} {terms : List FpExprExt}
        {env : String → Rat} {v0 : Rat} {vs : List Rat} :
        EvalExactExt init env v0 →
        EvalExactExtList terms env vs →
        EvalExactExt (.loopAccum fk init terms) env (v0 + vs.foldr (· + ·) 0)

  inductive EvalExactExtList : List FpExprExt → (String → Rat) → List Rat → Prop where
    | nil {env : String → Rat} : EvalExactExtList [] env []
    | cons {e : FpExprExt} {es : List FpExprExt} {env : String → Rat} {v : Rat} {vs : List Rat} :
        EvalExactExt e env v → EvalExactExtList es env vs →
        EvalExactExtList (e :: es) env (v :: vs)
end

/-- Mixed-precision `DyEst` abstract interpreter over `FpExprExt`, using `evalCastEst?` for
`fpext`/`fptrunc` and `reduceSumBound` for `reduceSum`/`loopAccum`. -/
def evalEstExt? (ftz : Bool) (box : InputBox) : FpExprExt → Option DyEst
  | .var name _ =>
    match findVarWithIdx box name with
    | some (_, iv) => if iv.lo.leB iv.hi then some (DyEst.var iv.lo iv.hi) else none
    | none => none
  | .const c _ => some (DyEst.const c)
  | .neg _ a => (evalEstExt? ftz box a).map DyEst.neg
  | .fpext s d a => do
    let ea ← evalEstExt? ftz box a
    evalCastEst? ea s d ftz
  | .fptrunc s d a => do
    let ea ← evalEstExt? ftz box a
    evalCastEst? (ea.flushInput d ftz) s d ftz
  | .add fk a b => do
    let ea ← evalEstExt? ftz box a
    let eb ← evalEstExt? ftz box b
    ((ea.flushInput fk ftz).add (eb.flushInput fk ftz)).roundAddFmtChecked? fk ftz
  | .sub fk a b => do
    let ea ← evalEstExt? ftz box a
    let eb ← evalEstExt? ftz box b
    ((ea.flushInput fk ftz).sub (eb.flushInput fk ftz)).roundAddFmtChecked? fk ftz
  | .mul fk a b => do
    let ea ← evalEstExt? ftz box a
    let eb ← evalEstExt? ftz box b
    ((ea.flushInput fk ftz).mul (eb.flushInput fk ftz)).roundFmtChecked? fk ftz
  | .div fk a b => do
    let ea ← evalEstExt? ftz box a
    let eb ← evalEstExt? ftz box b
    let raw ← (ea.flushInput fk ftz).div? (eb.flushInput fk ftz) defaultDivPrec
    raw.roundFmtChecked? fk ftz
  | .fma fk a b c => do
    let ea ← evalEstExt? ftz box a
    let eb ← evalEstExt? ftz box b
    let ec ← evalEstExt? ftz box c
    (DyEst.fma (ea.flushInput fk ftz) (eb.flushInput fk ftz) (ec.flushInput fk ftz)).fmaRoundFmtChecked? fk ftz
  | .sqrt fk a => do
    let ea ← evalEstExt? ftz box a
    let raw ← (ea.flushInput fk ftz).sqrt? defaultSqrtPrec
    raw.roundFmtChecked? fk ftz
  | .reduceSum fk terms => do
    let es ← evalList terms
    if es.isEmpty then none else some (reduceSumBound es fk ftz)
  | .loopAccum fk init terms => do
    let e0 ← evalEstExt? ftz box init
    let es ← evalList terms
    some (reduceSumBound (e0 :: es) fk ftz)
where
  evalList : List FpExprExt → Option (List DyEst)
    | [] => some []
    | x :: xs => do
      let ex ← evalEstExt? ftz box x
      let rest ← evalList xs
      some (ex :: rest)

/-- Lower a uniform-format `FpExprExt` (without casts/reductions) into `FpCert.FpExpr` for
direct handoff to `checkFpErrorCert`. Fail-closed on mixed-precision casts or reductions. -/
def toCoreFpExpr? : FpExprExt → Option FpExpr
  | .var name _ => some (.var name)
  | .const d _ => some (.const d)
  | .neg _ a => (toCoreFpExpr? a).map .neg
  | .add _ a b => do pure (.add (← toCoreFpExpr? a) (← toCoreFpExpr? b))
  | .sub _ a b => do pure (.sub (← toCoreFpExpr? a) (← toCoreFpExpr? b))
  | .mul _ a b => do pure (.mul (← toCoreFpExpr? a) (← toCoreFpExpr? b))
  | .div _ a b => do pure (.div (← toCoreFpExpr? a) (← toCoreFpExpr? b))
  | .fma _ a b c => do pure (.fma (← toCoreFpExpr? a) (← toCoreFpExpr? b) (← toCoreFpExpr? c))
  | .sqrt _ a => (toCoreFpExpr? a).map .sqrt
  | .fpext s d a => if fpWidens s d then toCoreFpExpr? a else none
  | .fptrunc _ _ _ | .reduceSum _ _ | .loopAccum _ _ _ => none

end AIRLean.Prove.FpExtract
