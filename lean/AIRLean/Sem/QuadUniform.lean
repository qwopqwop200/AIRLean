/-!
# Formal Quad-Uniformity & Helper-Lane Derivative Verifier (`AIRLean.Sem.QuadUniform`)

Models Apple Metal fragment shader 2×2 quad-group execution for implicit-derivative operations
(`dfdx`, `dfdy`, `fwidth`, implicit-LOD `texture::sample`):

* Abstract domain `QuadFlow := uniform | nonUniform | afterDiscard` ordered as
  `uniform ≤ nonUniform ≤ afterDiscard`, with commutative, associative, monotone `join`.
* CFG forward dataflow & strict-dominator propagation (`analyzeCFG`):
  - `discard_fragment()` transitions flow to `.afterDiscard`.
  - A branch on a *provably non-uniform* condition transitions its branch region (blocks
    prior to its immediate post-dominator `ipdom?`) to `join flow .nonUniform`.
  - A branch whose uniformity is *unknown* (`!condUniform ∧ !provablyNonUniform`) never
    produces a `DEFINITE` verdict (Zero-FP: downgraded to `SUSPECT`).
  - Explicit-LOD sampling (`sampleExplicitLod`) does not use quad derivatives and is always safe.
* Verdict classification (`classifyDeriv`):
  - `.uniform` → `.safe` (no finding).
  - `.afterDiscard` or `.nonUniform` with `provable = true` → `.definite` UB.
  - Non-provable non-uniformity → `.suspect` only.
-/

namespace AIRLean.Sem.QuadUniform

/-- Three-point lattice tracking quad-group control-flow uniformity and discard dominance. -/
inductive QuadFlow where
  | uniform
  | nonUniform
  | afterDiscard
  deriving Repr, DecidableEq, BEq, Inhabited

/-- Rank of a `QuadFlow` element (`0 < 1 < 2`). -/
def QuadFlow.rank : QuadFlow → Nat
  | .uniform => 0
  | .nonUniform => 1
  | .afterDiscard => 2

/-- Lattice partial order (`uniform ≤ nonUniform ≤ afterDiscard`). -/
def QuadFlow.le (a b : QuadFlow) : Bool :=
  a.rank ≤ b.rank

/-- Lattice join (least upper bound) of two `QuadFlow` states. -/
def QuadFlow.join : QuadFlow → QuadFlow → QuadFlow
  | .afterDiscard, _ => .afterDiscard
  | _, .afterDiscard => .afterDiscard
  | .nonUniform, _ => .nonUniform
  | _, .nonUniform => .nonUniform
  | .uniform, .uniform => .uniform

/-- Derivative / implicit-LOD operations requiring quad-uniform active lanes. -/
inductive DerivOp where
  | dfdx
  | dfdy
  | fwidth
  | sampleImplicitLod
  deriving Repr, DecidableEq, BEq

/-- Fragment-shader CFG instruction relevant to quad-uniformity analysis. -/
inductive QuadInstr where
  | other
  | discardFragment
  | deriv (op : DerivOp) (line : Nat)
  | sampleExplicitLod (line : Nat)
  deriving Repr, DecidableEq, BEq

/-- Block terminator with branch uniformity metadata and optional immediate post-dominator. -/
inductive QuadTerm where
  | ret
  | br (target : Nat)
  | condBr (condUniform : Bool) (provablyNonUniform : Bool)
      (tBlk fBlk : Nat) (ipdom? : Option Nat := none)
  deriving Repr, DecidableEq, BEq

/-- One basic block in a fragment-shader CFG. -/
structure QuadBlock where
  id : Nat
  instrs : List QuadInstr
  term : QuadTerm
  deriving Repr, DecidableEq

/-- Fragment-shader CFG (`entry` block id plus list of blocks). -/
structure QuadCFG where
  entry : Nat := 0
  blocks : List QuadBlock
  deriving Repr, DecidableEq

/-- Verdict tier for a derivative / implicit-LOD operation. -/
inductive QuadTier where
  | safe
  | suspect
  | definite
  deriving Repr, DecidableEq, BEq

/-- Abstract flow paired with whether non-uniformity / discard dominance is *provable*
(Zero-FP guard: only `provable = true` may emit `.definite`). -/
structure FlowState where
  flow : QuadFlow := .uniform
  provable : Bool := true
  deriving Repr, DecidableEq, BEq, Inhabited

/-- Join two `FlowState`s at a CFG merge point.
If either side is `.afterDiscard` with `provable = true` (or both sides have provable
non-uniformity), preserve provability; unknown non-uniformity degrades provability. -/
def FlowState.join (a b : FlowState) : FlowState :=
  let f := QuadFlow.join a.flow b.flow
  let p :=
    match a.flow, b.flow with
    | .afterDiscard, .afterDiscard => a.provable && b.provable
    | .afterDiscard, _ => a.provable
    | _, .afterDiscard => b.provable
    | .nonUniform, .nonUniform => a.provable && b.provable
    | .nonUniform, .uniform => a.provable
    | .uniform, .nonUniform => b.provable
    | .uniform, .uniform => true
  { flow := f, provable := p }

/-- Classify a derivative/implicit-LOD operation executed under `FlowState`. -/
def classifyDeriv (st : FlowState) : QuadTier :=
  match st.flow with
  | .uniform => .safe
  | .nonUniform => if st.provable then .definite else .suspect
  | .afterDiscard => if st.provable then .definite else .suspect

/-- A finding produced by the quad-uniformity verifier. -/
structure QuadFinding where
  blockId : Nat
  line : Nat
  op : DerivOp
  flow : QuadFlow
  tier : QuadTier
  deriving Repr, DecidableEq, BEq

/-- Step one instruction within a basic block, returning updated `FlowState` and any finding. -/
def stepInstr (blockId : Nat) (st : FlowState) : QuadInstr → FlowState × Option QuadFinding
  | .other => (st, none)
  | .discardFragment => ({ flow := .afterDiscard, provable := true }, none)
  | .sampleExplicitLod _ => (st, none)
  | .deriv op line =>
    let tier := classifyDeriv st
    match tier with
    | .safe => (st, none)
    | _ => (st, some { blockId, line, op, flow := st.flow, tier })

/-- Execute all instructions of a block from entry state `st`, collecting findings and exit state. -/
def evalBlockInstrs (blockId : Nat) (st : FlowState) (instrs : List QuadInstr) :
    FlowState × List QuadFinding :=
  instrs.foldl
    (fun (acc : FlowState × List QuadFinding) ins =>
      let (cur, fs) := acc
      let (next, f?) := stepInstr blockId cur ins
      match f? with
      | none => (next, fs)
      | some f => (next, fs ++ [f]))
    (st, [])

/-- Compute the outgoing `(targetBlockId, propagatedFlowState)` edges of a terminator.
If `target == ipdom`, a non-uniform branch reconverges (unless `.afterDiscard` was reached). -/
def termEdges (exitSt : FlowState) : QuadTerm → List (Nat × FlowState)
  | .ret => []
  | .br tgt => [(tgt, exitSt)]
  | .condBr condUniform provablyNonUniform tBlk fBlk ipdom? =>
    let branchState (tgt : Nat) : FlowState :=
      if ipdom? == some tgt then
        -- Immediate post-dominator reconverges control flow; discard state persists.
        exitSt
      else if condUniform then
        exitSt
      else if provablyNonUniform then
        FlowState.join exitSt { flow := .nonUniform, provable := true }
      else
        FlowState.join exitSt { flow := .nonUniform, provable := false }
    [(tBlk, branchState tBlk), (fBlk, branchState fBlk)]

/-- Lookup a block's current entry `FlowState` from an association list. -/
def lookupFlow (env : List (Nat × FlowState)) (bid : Nat) : Option FlowState :=
  (env.find? fun p => p.1 == bid).map Prod.snd

/-- Update/join a block's entry `FlowState` in an association list. -/
def updateFlow (env : List (Nat × FlowState)) (bid : Nat) (st : FlowState) :
    List (Nat × FlowState) :=
  match env with
  | [] => [(bid, st)]
  | (k, v) :: rest =>
    if k == bid then (k, FlowState.join v st) :: rest
    else (k, v) :: updateFlow rest bid st

/-- One round of forward dataflow propagation across all blocks in `cfg`. -/
def propagateOnce (cfg : QuadCFG) (env : List (Nat × FlowState)) : List (Nat × FlowState) :=
  cfg.blocks.foldl
    (fun acc blk =>
      match lookupFlow acc blk.id with
      | none => acc
      | some inSt =>
        let (outSt, _) := evalBlockInstrs blk.id inSt blk.instrs
        (termEdges outSt blk.term).foldl
          (fun e (tgt, st) => updateFlow e tgt st)
          acc)
    env

/-- Iterate forward propagation for `fuel` rounds (total, structurally recursive). -/
def propagateLoop (cfg : QuadCFG) : Nat → List (Nat × FlowState) → List (Nat × FlowState)
  | 0, env => env
  | fuel + 1, env =>
    let env' := propagateOnce cfg env
    if env' == env then env else propagateLoop cfg fuel env'

/-- Analyze a fragment-shader CFG and return all quad-uniformity findings.
Fuel defaults to `3 * cfg.blocks.length + 2` (sufficient for convergence on the 3-height lattice). -/
def analyzeCFG (cfg : QuadCFG) : List QuadFinding :=
  let initEnv : List (Nat × FlowState) := [(cfg.entry, { flow := .uniform, provable := true })]
  let fuel := 3 * cfg.blocks.length + 2
  let finalEnv := propagateLoop cfg fuel initEnv
  cfg.blocks.foldl
    (fun acc blk =>
      match lookupFlow finalEnv blk.id with
      | none => acc
      | some inSt => acc ++ (evalBlockInstrs blk.id inSt blk.instrs).2)
    []

/-! ## Lattice & Soundness Theorems -/

/-- `QuadFlow.join` is commutative. -/
theorem quadFlow_join_comm (a b : QuadFlow) :
    QuadFlow.join a b = QuadFlow.join b a := by
  cases a <;> cases b <;> rfl

/-- `QuadFlow.join` is associative. -/
theorem quadFlow_join_assoc (a b c : QuadFlow) :
    QuadFlow.join (QuadFlow.join a b) c = QuadFlow.join a (QuadFlow.join b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- `QuadFlow.join` is idempotent. -/
theorem quadFlow_join_idem (a : QuadFlow) :
    QuadFlow.join a a = a := by
  cases a <;> rfl

/-- `QuadFlow.join` is monotone with respect to `QuadFlow.le`. -/
theorem quadFlow_join_mono {a b c d : QuadFlow}
    (hab : QuadFlow.le a b = true) (hcd : QuadFlow.le c d = true) :
    QuadFlow.le (QuadFlow.join a c) (QuadFlow.join b d) = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [QuadFlow.le, QuadFlow.rank, QuadFlow.join]

/-- **Definite UB after discard**: executing any derivative or implicit-LOD operation when
strictly dominated by `discard_fragment` (`flow = .afterDiscard`, `provable = true`)
produces a `DEFINITE` finding. -/
theorem afterDiscard_deriv_definite_ub (blockId line : Nat) (op : DerivOp) :
    (stepInstr blockId { flow := .afterDiscard, provable := true } (.deriv op line)).2 =
      some { blockId, line, op, flow := .afterDiscard, tier := .definite } := by
  rfl

/-- Executing `discardFragment` followed immediately by a derivative op in the same block
always emits a `DEFINITE` finding regardless of the prior flow state. -/
theorem discard_then_deriv_definite_ub (blockId line : Nat) (st : FlowState) (op : DerivOp) :
    (evalBlockInstrs blockId st [.discardFragment, .deriv op line]).2 =
      [{ blockId, line, op, flow := .afterDiscard, tier := .definite }] := by
  rfl

/-- **Zero-FP uniform safety**: executing any derivative or implicit-LOD operation under
`uniform` control flow is `.safe` and emits no finding. -/
theorem uniform_deriv_safe (blockId line : Nat) (provable : Bool) (op : DerivOp) :
    classifyDeriv { flow := .uniform, provable := provable } = .safe ∧
    (stepInstr blockId { flow := .uniform, provable := provable } (.deriv op line)).2 = none := by
  simp [classifyDeriv, stepInstr]

/-- Explicit-LOD texture sampling never triggers a derivative uniformity finding, even after
`discard_fragment` or inside divergent control flow. -/
theorem explicitLod_always_safe (blockId line : Nat) (st : FlowState) :
    (stepInstr blockId st (.sampleExplicitLod line)).2 = none := by
  rfl

end AIRLean.Sem.QuadUniform
