import AIRLean.Symb.Formula

/-!
# Runtime Definitions for `AIRLean.Prove.Prune`

Lightweight two-pass formula pruning (`markArg`, `markArgs`, `needed`, `needGoal`, `renum`,
`keep`, `prune`) decoupled from `AIRLean.Symb.Simp` and the soundness/well-formedness proofs in
`AIRLean.Prove.Prune`.
-/

namespace AIRLean.Prove
open AIRLean.Symb

/-! ## The pruning -/

/-- Mark the node an operand names as needed. -/
def markArg (need : Array Bool) : Arg → Array Bool
  | .node i => need.setIfInBounds i true
  | .imm _ => need

/-- Mark the operands of node `j` when it is needed and is not a `var`. -/
def markArgs (nodes : Array Node) (need : Array Bool) (j : Nat) : Array Bool :=
  match nodes[j]? with
  | some nd =>
    if need.getD j false && nd.op != .var then markArg (markArg (markArg need nd.a) nd.b) nd.c
    else need
  | none => need

/-- Process nodes `m - 1` down to `0`. -/
def needed (nodes : Array Node) : Nat → Array Bool → Array Bool
  | 0, need => need
  | m + 1, need => needed nodes m (markArgs nodes need m)

/-- The goal's node, marked. -/
def needGoal (n : Nat) : Arg → Array Bool
  | .node g => (Array.replicate n false).setIfInBounds g true
  | .imm _ => Array.replicate n false

/-- An operand renumbered. -/
def renum (newOf : Array Nat) : Arg → Arg
  | .node i => .node (newOf.getD i 0)
  | a => a

/-- Copy node `j` when it is needed: state (new number of each old node, kept nodes, old number
of each kept node). -/
def keep (nodes : Array Node) (need : Array Bool) (s : Array Nat × Array Node × Array Nat)
    (j : Nat) : Array Nat × Array Node × Array Nat :=
  match nodes[j]? with
  | some nd =>
    if need.getD j false then
      let (newOf, ns, old) := s
      let nd' := if nd.op = .var then { op := .var, w := nd.w }
        else { nd with a := renum newOf nd.a, b := renum newOf nd.b, c := renum newOf nd.c }
      (newOf.setIfInBounds j ns.size, ns.push nd', old.push j)
    else s
  | none => s

/-- The nodes the goal depends on, renumbered (an opaque node's operands are not needed: it is
an unknown of the formula). Also the old number of each new node. -/
def prune (nodes : Array Node) (goal : Arg) : Prog × Array Nat :=
  let need := needed nodes nodes.size (needGoal nodes.size goal)
  let s := (List.range nodes.size).foldl (keep nodes need) (Array.replicate nodes.size 0, #[], #[])
  ({ nodes := s.2.1, goal := renum s.1 goal }, s.2.2)

end AIRLean.Prove
