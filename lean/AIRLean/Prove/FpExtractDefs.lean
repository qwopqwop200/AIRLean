import AIRLean.IR.Syntax
import AIRLean.Prove.FpCertDefs
import AIRLean.Prove.RoundoffExtDefs

/-!
# Automatic AIR (`IR.Function`) to Mixed-Precision `FpCert` Extractor (`Prove/FpExtractDefs.lean`)
-/

namespace AIRLean.Prove.FpExtract
open AIRLean.IR AIRLean.Prove AIRLean.Prove.FpCert

/-- True when converting `src → dst` is lossless IEEE-754 widening (`.half ↔ .bfloat` is NOT). -/
def fpWidens (src dst : FKind) : Bool :=
  match src, dst with
  | .half, .half | .half, .float | .half, .double
  | .bfloat, .bfloat | .bfloat, .float | .bfloat, .double
  | .float, .float | .float, .double | .double, .double => true
  | _, _ => false

/-- Decode a finite IEEE-754 bit pattern of format `fk` into an exact dyadic `Dy` (`none` on NaN/Inf). -/
def decodeIeeeToDy? (fk : FKind) (bits : Nat) : Option Dy :=
  let (eb, mb) : Nat × Nat := match fk with
    | .half => (5, 10) | .bfloat => (8, 7) | .float => (8, 23) | .double => (11, 52)
  let expMask := (1 <<< eb) - 1
  let e := (bits >>> mb) &&& expMask
  if e == expMask then none
  else
    let sign := (bits >>> (eb + mb)) &&& 1
    let m := bits &&& ((1 <<< mb) - 1)
    let bias : Int := ((1 <<< (eb - 1)) - 1 : Nat)
    let (rawM, rawE) : Int × Int :=
      if e == 0 then ((m : Int), 1 - bias - (mb : Int))
      else (((m + (1 <<< mb) : Nat) : Int), (e : Int) - bias - (mb : Int))
    let signedM := if sign == 1 then -rawM else rawM
    if signedM == 0 then some Dy.zero else some ⟨signedM, rawE⟩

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

structure FpDag where
  nodes : Array FpDagNode := #[]
  memo : List (String × Nat) := []
  root : Nat := 0
  deriving BEq, DecidableEq, Repr, Inhabited

structure ReductionSummary where
  resName : String
  fk : FKind
  initVal : Option String := none
  termNames : List String
  isLoop : Bool := false
  deriving BEq, DecidableEq, Repr, Inhabited

def blockSuccs (b : IR.Block) : List String :=
  match b.instrs.back? with
  | some { op := .br t, .. } => [t]
  | some { op := .condbr _ t f, .. } => [t, f]
  | some { op := .switch _ dflt cases, .. } => dflt :: cases.map Prod.snd
  | _ => []

def cfgAcyclicFrom (blocks : List (String × List String)) (fuel : Nat)
    (lbl : String) (visiting : List String) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    if visiting.contains lbl then false
    else match blocks.lookup lbl with
      | none => true
      | some succs => succs.all fun s => cfgAcyclicFrom blocks fuel s (lbl :: visiting)

def isCfgAcyclic (fn : IR.Function) (fuel : Nat := 256) : Bool :=
  let adj := fn.blocks.toList.map fun b => (b.label, blockSuccs b)
  adj.all fun (lbl, _) => cfgAcyclicFrom adj fuel lbl []

def collectDefs (fn : IR.Function) : List (String × IR.Instr) :=
  fn.blocks.toList.foldr (fun blk acc =>
    blk.instrs.toList.foldr (fun ins acc' =>
      match ins.res with | some name => (name, ins) :: acc' | none => acc') acc) []

def tyFloatKind? : IR.Ty → Option FKind | .float fk => some fk | _ => none

def intrinsicBase (callee : String) : String :=
  match callee.splitOn "." with
  | p :: b :: _ =>
    if p == "air" || p == "llvm" then
      if b.startsWith "fast_" then (b.drop 5).toString
      else if b.startsWith "precise_" then (b.drop 8).toString
      else b
    else ""
  | _ => ""

def FpDag.intern (dag : FpDag) (node : FpDagNode) : Nat × FpDag :=
  match dag.nodes.findIdx? (· == node) with
  | some idx => (idx, dag)
  | none => (dag.nodes.size, { dag with nodes := dag.nodes.push node })

def FpDag.recordMemo (dag : FpDag) (name : String) (idx : Nat) : FpDag :=
  { dag with memo := (name, idx) :: dag.memo }

private def internMemo (dag : FpDag) (name : String) (node : FpDagNode) : Except String (Nat × FpDag) :=
  let (idx, d') := dag.intern node
  .ok (idx, d'.recordMemo name idx)

def liftValueAux (defs : List (String × IR.Instr)) (params : List IR.Param)
    (summaries : List ReductionSummary) :
    Nat → List String → FpDag → IR.Value → Except String (Nat × FpDag)
  | 0, _, _, _ => .error "FpExtract: fuel exhausted"
  | fuel + 1, visiting, dag, v =>
    match v with
    | .float ty bits =>
      match tyFloatKind? ty with
      | none => .error "FpExtract: non-scalar float constant"
      | some fk => match decodeIeeeToDy? fk bits with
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
        if visiting.contains name then .error s!"FpExtract: cyclic SSA dependency at %{name}"
        else match summaries.find? (·.resName == name) with
          | some rs => liftSummary fuel (name :: visiting) dag rs
          | none => match defs.lookup name with
            | some ins => liftInstr fuel (name :: visiting) dag name ins
            | none => match params.find? (·.name == name) with
              | some p => match tyFloatKind? p.ty with
                | some fk => internMemo dag name (.var name fk)
                | none => .error s!"FpExtract: parameter %{name} is not a scalar float"
              | none => match tyFloatKind? ty with
                | some fk => internMemo dag name (.var name fk)
                | none => .error s!"FpExtract: undefined non-float SSA value %{name}"
    | _ => .error "FpExtract: unsupported non-float IR value"
where
  liftList (fuel : Nat) (visiting : List String) (dag : FpDag) (vs : List IR.Value) :
      Except String (List Nat × FpDag) := do
    let mut curDag := dag; let mut ids : List Nat := []
    for v in vs do
      let (id, d') ← liftValueAux defs params summaries fuel visiting curDag v
      curDag := d'; ids := ids ++ [id]
    .ok (ids, curDag)

  liftSummary (fuel : Nat) (visiting : List String) (dag : FpDag)
      (rs : ReductionSummary) : Except String (Nat × FpDag) := do
    if rs.termNames.isEmpty then .error s!"FpExtract: empty reduction summary for %{rs.resName}"
    let (termIds, curDag) ← liftList fuel visiting dag (rs.termNames.map (.local · (.float rs.fk)))
    if rs.isLoop then
      let (initId, d') ← match rs.initVal with
        | some initName => liftValueAux defs params summaries fuel visiting curDag (.local initName (.float rs.fk))
        | none => .ok (curDag.intern (.const Dy.zero rs.fk))
      internMemo d' rs.resName (.loopAccum rs.fk initId termIds)
    else internMemo curDag rs.resName (.reduceSum rs.fk termIds)

  liftInstr (fuel : Nat) (visiting : List String) (dag : FpDag)
      (name : String) (ins : IR.Instr) : Except String (Nat × FpDag) :=
    let lift1 d v := liftValueAux defs params summaries fuel visiting d v
    match tyFloatKind? ins.ty with
    | none => .error s!"FpExtract: instruction %{name} has non-float result type"
    | some fk =>
      match ins.op with
      | .fneg a => do let (ia, d1) ← lift1 dag a; internMemo d1 name (.neg fk ia)
      | .bin op a b =>
        let ctor? : Option (Nat → Nat → FpDagNode) := match op with
          | .fadd => some (.add fk) | .fsub => some (.sub fk)
          | .fmul => some (.mul fk) | .fdiv => some (.div fk) | _ => none
        match ctor? with
        | none => .error s!"FpExtract: unsupported instruction op at %{name}"
        | some ctor => do
          let (ia, d1) ← lift1 dag a; let (ib, d2) ← lift1 d1 b
          internMemo d2 name (ctor ia ib)
      | .cast op v dst =>
        let castInfo? : Option (String × (FKind → FKind → Nat → FpDagNode)) := match op with
          | .fpext => some ("fpext", .fpext) | .fptrunc => some ("fptrunc", .fptrunc) | _ => none
        match castInfo? with
        | none => .error s!"FpExtract: unsupported instruction op at %{name}"
        | some (lbl, ctor) => match tyFloatKind? dst with
          | none => .error s!"FpExtract: {lbl} %{name} non-float dst"
          | some dstFk =>
            let srcOpt := match v with | .local _ t | .float t _ | .zero t => tyFloatKind? t | _ => none
            match srcOpt with
            | none => .error s!"FpExtract: {lbl} %{name} non-float src"
            | some srcFk => do let (iv, d1) ← lift1 dag v; internMemo d1 name (ctor srcFk dstFk iv)
      | .call callee _ args _ =>
        let b := intrinsicBase callee
        if b == "fma" || b == "fmuladd" then
          match args with
          | [a, bArg, c] => do
            let (ia, d1) ← lift1 dag a; let (ib, d2) ← lift1 d1 bArg; let (ic, d3) ← lift1 d2 c
            internMemo d3 name (.fma fk ia ib ic)
          | _ => .error s!"FpExtract: malformed fma call at %{name}"
        else if b == "sqrt" then
          match args with
          | [a] => do let (ia, d1) ← lift1 dag a; internMemo d1 name (.sqrt fk ia)
          | _ => .error s!"FpExtract: malformed sqrt call at %{name}"
        else if b == "simd_sum" || b == "quad_sum" then
          match args with
          | [] => .error s!"FpExtract: empty reduction intrinsic at %{name}"
          | _ => do let (tids, curDag) ← liftList fuel visiting dag args; internMemo curDag name (.reduceSum fk tids)
        else .error s!"FpExtract: unsupported call `{callee}` at %{name}"
      | .load ty _ _ => match tyFloatKind? ty with
        | some lfk => internMemo dag name (.var name lfk)
        | none => .error s!"FpExtract: non-float load at %{name}"
      | _ => .error s!"FpExtract: unsupported instruction op at %{name}"

def dagToExprAux (nodes : Array FpDagNode) : Nat → Nat → Except String FpExprExt
  | 0, _ => .error "FpExtract: DAG unfold fuel exhausted"
  | fuel + 1, idx =>
    let rec1 := dagToExprAux nodes fuel
    match nodes[idx]? with
    | none => .error s!"FpExtract: invalid DAG node index {idx}"
    | some n => match n with
      | .var name fk => .ok (.var name fk)
      | .const d fk => .ok (.const d fk)
      | .neg fk a => do pure (.neg fk (← rec1 a))
      | .fpext s d a => do pure (.fpext s d (← rec1 a))
      | .fptrunc s d a => do pure (.fptrunc s d (← rec1 a))
      | .add fk a b => do pure (.add fk (← rec1 a) (← rec1 b))
      | .sub fk a b => do pure (.sub fk (← rec1 a) (← rec1 b))
      | .mul fk a b => do pure (.mul fk (← rec1 a) (← rec1 b))
      | .div fk a b => do pure (.div fk (← rec1 a) (← rec1 b))
      | .fma fk a b c => do pure (.fma fk (← rec1 a) (← rec1 b) (← rec1 c))
      | .sqrt fk a => do pure (.sqrt fk (← rec1 a))
      | .reduceSum fk ts => do pure (.reduceSum fk (← ts.mapM rec1))
      | .loopAccum fk init ts => do pure (.loopAccum fk (← rec1 init) (← ts.mapM rec1))

def extractFpDag (fn : IR.Function) (target : String) (targetFk : FKind)
    (summaries : List ReductionSummary := []) (fuel : Nat := 256) : Except String FpDag := do
  if summaries.isEmpty && !isCfgAcyclic fn fuel then
    .error "FpExtract: cyclic CFG without reduction summary"
  let (root, dag) ← liftValueAux (collectDefs fn) fn.params summaries fuel [] {} (.local target (.float targetFk))
  pure { dag with root }

def extractFpExpr (fn : IR.Function) (target : String) (targetFk : FKind)
    (summaries : List ReductionSummary := []) (fuel : Nat := 256) : Except String FpExprExt := do
  let dag ← extractFpDag fn target targetFk summaries fuel
  dagToExprAux dag.nodes fuel dag.root

def evalCastEst? (e : DyEst) (src dst : FKind) (ftz : Bool) : Option DyEst :=
  if fpWidens src dst then some e else e.roundFmtChecked? dst ftz

def reduceSumBound (es : List DyEst) (fk : FKind) (ftz : Bool) : DyEst :=
  DyEst.permInvariantSum es (Dy.unitRoundoff fk) (Dy.appleRoundEta fk ftz)

def evalEstExt? (ftz : Bool) (box : InputBox) : FpExprExt → Option DyEst
  | .var name _ =>
    match findVarWithIdx box name with
    | some (_, iv) => if iv.lo.leB iv.hi then some (DyEst.var iv.lo iv.hi) else none
    | none => none
  | .const c _ => some (DyEst.const c)
  | .neg _ a => (evalEstExt? ftz box a).map DyEst.neg
  | .fpext s d a => do evalCastEst? (← evalEstExt? ftz box a) s d ftz
  | .fptrunc s d a => do evalCastEst? ((← evalEstExt? ftz box a).flushInput d ftz) s d ftz
  | .add fk a b => do
    let ea ← evalEstExt? ftz box a; let eb ← evalEstExt? ftz box b
    ((ea.flushInput fk ftz).add (eb.flushInput fk ftz)).roundAddFmtChecked? fk ftz
  | .sub fk a b => do
    let ea ← evalEstExt? ftz box a; let eb ← evalEstExt? ftz box b
    ((ea.flushInput fk ftz).sub (eb.flushInput fk ftz)).roundAddFmtChecked? fk ftz
  | .mul fk a b => do
    let ea ← evalEstExt? ftz box a; let eb ← evalEstExt? ftz box b
    ((ea.flushInput fk ftz).mul (eb.flushInput fk ftz)).roundFmtChecked? fk ftz
  | .div fk a b => do
    let ea ← evalEstExt? ftz box a; let eb ← evalEstExt? ftz box b
    let raw ← (ea.flushInput fk ftz).div? (eb.flushInput fk ftz) defaultDivPrec
    raw.roundFmtChecked? fk ftz
  | .fma fk a b c => do
    let ea ← evalEstExt? ftz box a; let eb ← evalEstExt? ftz box b; let ec ← evalEstExt? ftz box c
    (DyEst.fma (ea.flushInput fk ftz) (eb.flushInput fk ftz) (ec.flushInput fk ftz)).fmaRoundFmtChecked? fk ftz
  | .sqrt fk a => do
    let ea ← evalEstExt? ftz box a
    let raw ← (ea.flushInput fk ftz).sqrt? defaultSqrtPrec
    raw.roundFmtChecked? fk ftz
  | .reduceSum fk terms => do
    let es ← evalList terms
    if es.isEmpty then none else some (reduceSumBound es fk ftz)
  | .loopAccum fk init terms => do
    let e0 ← evalEstExt? ftz box init; let es ← evalList terms
    some (reduceSumBound (e0 :: es) fk ftz)
where
  evalList : List FpExprExt → Option (List DyEst)
    | [] => some []
    | x :: xs => do some ((← evalEstExt? ftz box x) :: (← evalList xs))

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
