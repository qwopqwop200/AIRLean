/-! Formal Quad-Uniformity & Helper-Lane Derivative Verifier (`AIRLean.Sem.QuadUniform`). -/

namespace AIRLean.Sem.QuadUniform

inductive QuadFlow where
  | uniform | nonUniform | afterDiscard
  deriving Repr, DecidableEq, BEq, Inhabited

def QuadFlow.rank : QuadFlow → Nat
  | .uniform => 0 | .nonUniform => 1 | .afterDiscard => 2

def QuadFlow.le (a b : QuadFlow) : Bool := a.rank ≤ b.rank
def QuadFlow.join (a b : QuadFlow) : QuadFlow := if a.rank ≥ b.rank then a else b

inductive DerivOp where
  | dfdx | dfdy | fwidth | sampleImplicitLod
  deriving Repr, DecidableEq, BEq

inductive QuadInstr where
  | other | discardFragment
  | deriv (op : DerivOp) (line : Nat)
  | sampleExplicitLod (line : Nat)
  deriving Repr, DecidableEq, BEq

inductive QuadTerm where
  | ret | br (target : Nat)
  | condBr (condUniform : Bool) (provablyNonUniform : Bool) (tBlk fBlk : Nat) (ipdom? : Option Nat := none)
  deriving Repr, DecidableEq, BEq

structure QuadBlock where
  id : Nat
  instrs : List QuadInstr
  term : QuadTerm
  deriving Repr, DecidableEq

structure QuadCFG where
  entry : Nat := 0
  blocks : List QuadBlock
  deriving Repr, DecidableEq

inductive QuadTier where
  | safe | suspect | definite
  deriving Repr, DecidableEq, BEq

structure FlowState where
  flow : QuadFlow := .uniform
  provable : Bool := true
  deriving Repr, DecidableEq, BEq, Inhabited

def FlowState.join (a b : FlowState) : FlowState :=
  if a.flow == b.flow then
    { flow := a.flow, provable := if a.flow == .uniform then true else a.provable && b.provable }
  else if a.flow.rank > b.flow.rank then a else b

def classifyDeriv (st : FlowState) : QuadTier :=
  if st.flow == .uniform then .safe else if st.provable then .definite else .suspect

structure QuadFinding where
  blockId : Nat
  line : Nat
  op : DerivOp
  flow : QuadFlow
  tier : QuadTier
  deriving Repr, DecidableEq, BEq

def stepInstr (blockId : Nat) (st : FlowState) : QuadInstr → FlowState × Option QuadFinding
  | .other | .sampleExplicitLod _ => (st, none)
  | .discardFragment => ({ flow := .afterDiscard, provable := true }, none)
  | .deriv op line => match classifyDeriv st with
    | .safe => (st, none)
    | tier => (st, some { blockId, line, op, flow := st.flow, tier })

def evalBlockInstrs (blockId : Nat) (st : FlowState) (instrs : List QuadInstr) : FlowState × List QuadFinding :=
  instrs.foldl (fun (cur, fs) ins =>
    let (next, f?) := stepInstr blockId cur ins
    (next, match f? with | none => fs | some f => fs ++ [f])) (st, [])

def termEdges (exitSt : FlowState) : QuadTerm → List (Nat × FlowState)
  | .ret => []
  | .br tgt => [(tgt, exitSt)]
  | .condBr condUniform provablyNonUniform tBlk fBlk ipdom? =>
    let branchState (tgt : Nat) : FlowState :=
      if ipdom? == some tgt || condUniform then exitSt
      else FlowState.join exitSt { flow := .nonUniform, provable := provablyNonUniform }
    [(tBlk, branchState tBlk), (fBlk, branchState fBlk)]

def lookupFlow (env : List (Nat × FlowState)) (bid : Nat) : Option FlowState :=
  (env.find? (·.1 == bid)).map Prod.snd

def updateFlow (env : List (Nat × FlowState)) (bid : Nat) (st : FlowState) : List (Nat × FlowState) :=
  match env with
  | [] => [(bid, st)]
  | (k, v) :: rest => if k == bid then (k, FlowState.join v st) :: rest else (k, v) :: updateFlow rest bid st

def propagateOnce (cfg : QuadCFG) (env : List (Nat × FlowState)) : List (Nat × FlowState) :=
  cfg.blocks.foldl (fun acc blk => match lookupFlow acc blk.id with
    | none => acc
    | some inSt =>
      let (outSt, _) := evalBlockInstrs blk.id inSt blk.instrs
      (termEdges outSt blk.term).foldl (fun e (tgt, st) => updateFlow e tgt st) acc) env

def propagateLoop (cfg : QuadCFG) : Nat → List (Nat × FlowState) → List (Nat × FlowState)
  | 0, env => env
  | fuel + 1, env =>
    let env' := propagateOnce cfg env
    if env' == env then env else propagateLoop cfg fuel env'

def analyzeCFG (cfg : QuadCFG) : List QuadFinding :=
  let finalEnv := propagateLoop cfg (3 * cfg.blocks.length + 2) [(cfg.entry, { flow := .uniform, provable := true })]
  cfg.blocks.foldl (fun acc blk => match lookupFlow finalEnv blk.id with
    | none => acc | some inSt => acc ++ (evalBlockInstrs blk.id inSt blk.instrs).2) []

theorem quadFlow_join_comm (a b : QuadFlow) : QuadFlow.join a b = QuadFlow.join b a := by
  cases a <;> cases b <;> rfl

theorem quadFlow_join_assoc (a b c : QuadFlow) :
    QuadFlow.join (QuadFlow.join a b) c = QuadFlow.join a (QuadFlow.join b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem quadFlow_join_idem (a : QuadFlow) : QuadFlow.join a a = a := by cases a <;> rfl

theorem quadFlow_join_mono {a b c d : QuadFlow}
    (hab : QuadFlow.le a b = true) (hcd : QuadFlow.le c d = true) :
    QuadFlow.le (QuadFlow.join a c) (QuadFlow.join b d) = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [QuadFlow.le, QuadFlow.rank, QuadFlow.join]

theorem afterDiscard_deriv_definite_ub (blockId line : Nat) (op : DerivOp) :
    (stepInstr blockId { flow := .afterDiscard, provable := true } (.deriv op line)).2 =
      some { blockId, line, op, flow := .afterDiscard, tier := .definite } := rfl

theorem discard_then_deriv_definite_ub (blockId line : Nat) (st : FlowState) (op : DerivOp) :
    (evalBlockInstrs blockId st [.discardFragment, .deriv op line]).2 =
      [{ blockId, line, op, flow := .afterDiscard, tier := .definite }] := rfl

theorem uniform_deriv_safe (blockId line : Nat) (provable : Bool) (op : DerivOp) :
    classifyDeriv { flow := .uniform, provable := provable } = .safe ∧
    (stepInstr blockId { flow := .uniform, provable := provable } (.deriv op line)).2 = none :=
  ⟨rfl, rfl⟩

theorem explicitLod_always_safe (blockId line : Nat) (st : FlowState) :
    (stepInstr blockId st (.sampleExplicitLod line)).2 = none := rfl

end AIRLean.Sem.QuadUniform
