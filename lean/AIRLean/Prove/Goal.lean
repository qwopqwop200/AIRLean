import AIRLean.Prove.Launch
import AIRLean.Prove.PruneDefs
import AIRLean.Symb.DivFactDefs

/-! Goal construction (`symGoal`) and proof checking (`proveOKSym`, `proveOKSliced`). -/

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem
open AIRLean.Sem.Group (Loc)

def reqsPart (c : Ctx) : DM (Array Arg × Nat) := do
  let E : Env := { c.env with allocOf := c.allocOf, byte := fun _ l => c.initByte l }
  let reqs ← c.spec.requires.toList.mapM (elabCond { E with final := false })
  pure (reqs.toArray, (← get).nodes.size)

def specPart (c : Ctx) : DM (Array Arg × Nat × Array Arg) := do
  let (reqs, nReq) ← reqsPart c
  let E : Env := { c.env with allocOf := c.allocOf, byte := fun fin l => if fin then dm (·.outByte l) else c.initByte l }
  let ens ← c.spec.ensures.toList.mapM (elabCond { E with final := true })
  pure (reqs, nReq, ens.toArray)

def finalByte (c : Ctx) (res : GRes) (l : Loc) : DM Arg :=
  match res.mem.get? l with | some a => pure a | none => c.initByte l

def mapArg (map : Array Arg) : Arg → Arg
  | .node i => map.getD i (.imm 0)
  | .imm v => .imm v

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

def rdW (n : Node) : Nat × Nat × Nat :=
  match n.op with
  | .zext | .sext | .extract _ => (n.aw, 0, 0)
  | .concat => (n.aw, n.w - n.aw, 0)
  | .eq | .ult | .ule | .slt | .sle => (n.aw, n.aw, 0)
  | .ite => (n.w, n.w, 1)
  | .neg | .not => (n.w, 0, 0)
  | .var | .const _ => (0, 0, 0)
  | _ => (n.w, n.w, 0)

def Dag.rdOK (d : Dag) (x : Arg) (w : Nat) : Bool :=
  match x with
  | .node j => match d.nodes[j]? with | some n => decide (w ≤ n.w) | none => false
  | .imm _ => true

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
  sliceGoals : Array Arg
  sliceLabels : Array String := #[]
  specDag : Dag
  nReq : Nat

def symGoalM (c : Ctx) : DM Sym := do
  let (reqs, nReq, ens) ← specPart c
  let specDag ← get
  unless specDag.outputs.toList.all (fun (_, l) => !c.isTg l) do throw "spec: output reads threadgroup memory"
  let res ← symLaunch c
  let map ← copySpec specDag (finalByte c res)
  let pre ← dm (·.all reqs.toList)
  let oblList := res.obls.toList.map (·.1)
  let ensList := ens.toList.map (mapArg map)
  let concl ← dm (·.and1 (← dm (·.all oblList)) (← dm (·.all ensList)))
  let goal ← dm (·.imp pre concl)
  let sliceGoals ← (oblList ++ ensList).mapM (fun g => dm (·.imp pre g))
  let oblLabels := (List.range res.obls.size).map fun i => s!"obligation[{i}]: {res.obls[i]!.2}"
  let ensLabels := (List.range c.spec.ensures.size).map fun i => s!"ensure[{i}]: {c.spec.ensures[i]!.text}"
  pure { dag := default, res, reqs, ens, goal, sliceGoals := sliceGoals.toArray,
         sliceLabels := (oblLabels ++ ensLabels).toArray, specDag, nReq }

def symGoal (c : Ctx) : Except String Sym :=
  match (symGoalM c).run default with
  | .ok (s, d) => .ok { s with dag := d }
  | .error e => .error e

def specTyped (s : Sym) : Bool := s.specDag.typedB && s.ens.all (fun e => s.specDag.rdOK e 1)

def checkGoalArg (nodes : Array Node) (g : Arg) (proof : Array Std.Tactic.BVDecide.LRAT.IntAction) : Bool :=
  let (p, _) := prune nodes g
  p.wf && match p.goal with
    | .imm v => v % 2 == 1
    | .node _ =>
      let pf := p.withDivFacts; let st := pf.simp
      match pf.goal.rep st.reps with
      | .imm v => if proof.isEmpty then v % 2 == 1 else Std.Tactic.BVDecide.LRAT.check proof (pf.cnfOf st)
      | .node _ => Std.Tactic.BVDecide.LRAT.check proof (pf.cnfOf st)

def proveHeaderOK (s : Sym) : Bool :=
  s.dag.wfB && s.dag.outputs.toList.all (fun (k, _) => s.nReq ≤ k) && specTyped s

def proveOKCore (s : Sym) (proof : Array Std.Tactic.BVDecide.LRAT.IntAction) : Bool :=
  s.dag.wfB && s.dag.outputs.toList.all (fun (k, _) => s.nReq ≤ k) && checkGoalArg s.dag.nodes s.goal proof

def proveOKSym (s : Sym) (proof : Array Std.Tactic.BVDecide.LRAT.IntAction) : Bool :=
  proveOKCore s proof && specTyped s

def proveOKSlicedCore (s : Sym) (proofs : Array (Array Std.Tactic.BVDecide.LRAT.IntAction)) : Bool :=
  s.dag.wfB && s.dag.outputs.toList.all (fun (k, _) => s.nReq ≤ k) && proofs.size == s.sliceGoals.size &&
    (List.range s.sliceGoals.size).all fun k => checkGoalArg s.dag.nodes s.sliceGoals[k]! proofs[k]!

def proveOKSliced (s : Sym) (proofs : Array (Array Std.Tactic.BVDecide.LRAT.IntAction)) : Bool :=
  proveOKSlicedCore s proofs && specTyped s

end AIRLean.Prove
