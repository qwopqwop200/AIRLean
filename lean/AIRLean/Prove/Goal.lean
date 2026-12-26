import AIRLean.Prove.Launch
import AIRLean.Prove.PruneDefs
import AIRLean.Symb.DivFactDefs

/-!
# The goal of a prove run

The spec is elaborated first, on a DAG of its own (`specPart`): its `require`s read the bytes
before the launch (fixed bytes as constants, the others as input nodes, `Dag.inputByte`), its
`ensure`s also the bytes after the launch (output nodes, `Dag.outByte`). This DAG and its
conditions are the spec's meaning (`Prove.Sound`: `Requires`, `Ensures`). The launch is then
evaluated symbolically on the same DAG (`symLaunch`), the spec's DAG is copied with each output
node replaced by the symbolic final byte of its location (`copySpec`), and the goal is

  `requires → obligations ∧ ensures'`

with `ensures'` the copies of the `ensure`s. `proveOK` is the
check behind a `proved` answer: the DAG passes `Dag.wfB`, the pruned formula is well formed, and
it is valid by its constant goal or by Lean's LRAT checker on the given proof.
-/

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem
open AIRLean.Sem.Group (Loc)

/-- The spec's `require`s on a DAG, and the size of the DAG after them. -/
def reqsPart (c : Ctx) : DM (Array Arg × Nat) := do
  let E : Env := { c.env with
    allocOf := c.allocOf
    byte := fun _ l => c.initByte l }
  let reqs ← c.spec.requires.toList.mapM (elabCond { E with final := false })
  let nReq := (← get).nodes.size
  pure (reqs.toArray, nReq)

/-- The spec on a DAG: the `require`s, the size of the DAG after them, the `ensure`s. -/
def specPart (c : Ctx) : DM (Array Arg × Nat × Array Arg) := do
  let (reqs, nReq) ← reqsPart c
  let E : Env := { c.env with
    allocOf := c.allocOf
    byte := fun fin l => if fin then dm (·.outByte l) else c.initByte l }
  let ens ← c.spec.ensures.toList.mapM (elabCond { E with final := true })
  pure (reqs, nReq, ens.toArray)

/-- The byte at `l` after the symbolic run. -/
def finalByte (c : Ctx) (res : GRes) (l : Loc) : DM Arg :=
  match res.mem.get? l with
  | some a => pure a
  | none => c.initByte l

/-- An operand of the spec's DAG in the copy (`map` holds the copies of the earlier nodes). -/
def mapArg (map : Array Arg) : Arg → Arg
  | .node i => map.getD i (.imm 0)
  | .imm v => .imm v

/-- Node `n` of the spec's DAG with its operands `a`, `b`, `c` copied, rebuilt with the smart
constructor of its operation (so that hash-consing and the rewrites meet the kernel's nodes). -/
def copyNode (n : Node) (a b c : Arg) : DM Arg :=
  match n.op with
  | .extract lo => dm (·.extract n.aw lo n.w a)
  | .concat => dm (·.concat n.aw n.w a b)
  | .zext => dm (·.zext n.aw n.w a)
  | .sext => dm (·.sext n.aw n.w a)
  | .ite => dm (·.ite n.w c a b)
  | .eq => if n.w == 1 then dm (·.eq n.aw a b) else dm (·.node { n with a, b, c })
  | .and => if n.w == 1 then dm (·.and1 a b) else dm (·.bin .and n.w a b)
  | .or => if n.w == 1 then dm (·.or1 a b) else dm (·.bin .or n.w a b)
  | .add | .sub | .mul | .xor | .shl | .lshr | .ashr => dm (·.bin n.op n.w a b)
  | _ => dm (·.node { n with a, b, c })

/-- The spec's DAG `ds` copied into the current one, its output nodes replaced by the final bytes
`fin`: the copy of each node, by number. Input and opaque nodes are kept (opaque ones rebuilt on
copied operands), as are `var` nodes of no kind. -/
def copySpec (ds : Dag) (fin : Loc → DM Arg) : DM (Array Arg) :=
  (List.range ds.nodes.size).foldlM (fun map k => do
    let n := ds.nodes[k]!
    let r ← match ds.outputs.get? k with
      | some l => fin l
      | none =>
        if n.op == .var then
          match ds.opq.get? k with
          | some o => dm (·.opaque o (mapArg map n.a) (mapArg map n.b) (mapArg map n.c))
          | none => pure (.node k)
        else copyNode n (mapArg map n.a) (mapArg map n.b) (mapArg map n.c)
    pure (map.push r)) #[]

/-! ## Typing of the spec's DAG -/

/-- The widths at which a node reads its operands `a`, `b`, `c` (0: not read). -/
def rdW (n : Node) : Nat × Nat × Nat :=
  match n.op with
  | .zext | .sext | .extract _ => (n.aw, 0, 0)
  | .concat => (n.aw, n.w - n.aw, 0)
  | .eq | .ult | .ule | .slt | .sle => (n.aw, n.aw, 0)
  | .ite => (n.w, n.w, 1)
  | .neg | .not => (n.w, 0, 0)
  | .var | .const _ => (0, 0, 0)
  | _ => (n.w, n.w, 0)

/-- Operand `x` names an earlier node of width at least `w` (or is an immediate). -/
def Dag.rdOK (d : Dag) (x : Arg) (w : Nat) : Bool :=
  match x with
  | .node j =>
    match d.nodes[j]? with
    | some n => decide (w ≤ n.w)
    | none => false
  | .imm _ => true

/-- Every node reads its node operands at most at their widths. -/
def Dag.typedB (d : Dag) : Bool :=
  (List.range d.nodes.size).all fun k =>
    let n := d.nodes[k]!
    match d.opq.get? k with
    | some o => d.rdOK n.a (o.argWidth 0) && d.rdOK n.b (o.argWidth 1) && d.rdOK n.c (o.argWidth 2)
    | none => d.rdOK n.a (rdW n).1 && d.rdOK n.b (rdW n).2.1 && d.rdOK n.c (rdW n).2.2

structure Sym where
  dag : Dag
  res : GRes
  reqs : Array Arg
  ens : Array Arg
  goal : Arg
  /-- Per-obligation and per-ensure goals (`requires → g_k`), for parallel per-goal slicing. -/
  sliceGoals : Array Arg
  /-- Human-readable label for each slice (`"obligation[k]: ..."` or `"ensure[k]: ..."`). -/
  sliceLabels : Array String := #[]
  /-- The DAG after the spec, and its size after the `require`s. -/
  specDag : Dag
  nReq : Nat

def symGoalM (c : Ctx) : DM Sym := do
  let (reqs, nReq, ens) ← specPart c
  let specDag ← get
  unless specDag.outputs.toList.all (fun (_, l) => !c.isTg l) do
    throw "spec: output reads threadgroup memory"
  let res ← symLaunch c
  let map ← copySpec specDag (finalByte c res)
  let pre ← dm (·.all reqs.toList)
  let oblList := res.obls.toList.map (·.1)
  let ensList := ens.toList.map (mapArg map)
  let obl ← dm (·.all oblList)
  let post ← dm (·.all ensList)
  let concl ← dm (·.and1 obl post)
  let goal ← dm (·.imp pre concl)
  let sliceGoals ← (oblList ++ ensList).mapM (fun g => dm (·.imp pre g))
  let oblLabels := (List.range res.obls.size).map fun i => s!"obligation[{i}]: {res.obls[i]!.2}"
  let ensLabels := (List.range c.spec.ensures.size).map fun i => s!"ensure[{i}]: {c.spec.ensures[i]!.text}"
  pure { dag := default, res, reqs, ens, goal, sliceGoals := sliceGoals.toArray,
         sliceLabels := (oblLabels ++ ensLabels).toArray, specDag, nReq }

/-- The symbolic evaluation of the launch and the goal. -/
def symGoal (c : Ctx) : Except String Sym :=
  match (symGoalM c).run default with
  | .ok (s, d) => .ok { s with dag := d }
  | .error e => .error e

/-- The spec's DAG reads every node at most at its width, and each `ensure` is a node of width at
least 1 (or a constant): what makes the copies of its nodes (`copySpec`) have their values. -/
def specTyped (s : Sym) : Bool := s.specDag.typedB && s.ens.all (fun e => s.specDag.rdOK e 1)

/-- Check one pruned goal argument `g` using `Prog.withDivFacts`, `Prog.simp` constant
short-circuiting, and Lean's verified LRAT checker (or constant true). -/
def checkGoalArg (nodes : Array Node) (g : Arg)
    (proof : Array Std.Tactic.BVDecide.LRAT.IntAction) : Bool :=
  let (p, _) := prune nodes g
  p.wf && match p.goal with
    | .imm v => v % 2 == 1
    | .node _ =>
      let pf := p.withDivFacts
      let st := pf.simp
      match pf.goal.rep st.reps with
      | .imm v =>
        if proof.isEmpty then v % 2 == 1
        else Std.Tactic.BVDecide.LRAT.check proof (pf.cnfOf st)
      | .node _ => Std.Tactic.BVDecide.LRAT.check proof (pf.cnfOf st)

/-- Cheap structural checks shared by single-goal and sliced proofs (run once per `Sym`). -/
def proveHeaderOK (s : Sym) : Bool :=
  s.dag.wfB && s.dag.outputs.toList.all (fun (k, _) => s.nReq ≤ k) && specTyped s

/-- The DAG's checks, no output node among the `require`s' nodes, and the pruned formula valid (a
constant true goal, or an LRAT proof the verified checker accepts for its `withDivFacts` CNF). -/
def proveOKCore (s : Sym) (proof : Array Std.Tactic.BVDecide.LRAT.IntAction) : Bool :=
  s.dag.wfB && s.dag.outputs.toList.all (fun (k, _) => s.nReq ≤ k) &&
    checkGoalArg s.dag.nodes s.goal proof

/-- The check behind `proved`, on the result of `symGoal` (the hypothesis of `prove_sound`). -/
def proveOKSym (s : Sym) (proof : Array Std.Tactic.BVDecide.LRAT.IntAction) : Bool :=
  proveOKCore s proof && specTyped s

/-- Per-goal sliced check: each obligation and each `ensure` is independently checked under
`requires` via `checkGoalArg`. -/
def proveOKSlicedCore (s : Sym) (proofs : Array (Array Std.Tactic.BVDecide.LRAT.IntAction)) : Bool :=
  s.dag.wfB && s.dag.outputs.toList.all (fun (k, _) => s.nReq ≤ k) &&
    proofs.size == s.sliceGoals.size &&
    (List.range s.sliceGoals.size).all fun k =>
      checkGoalArg s.dag.nodes s.sliceGoals[k]! proofs[k]!

/-- The sliced check behind `proved` when solving per-goal slices in parallel. -/
def proveOKSliced (s : Sym) (proofs : Array (Array Std.Tactic.BVDecide.LRAT.IntAction)) : Bool :=
  proveOKSlicedCore s proofs && specTyped s

end AIRLean.Prove
