import AIRLean.Symb.Formula

namespace AIRLean.Prove
open AIRLean.Symb

def markArg (need : Array Bool) : Arg → Array Bool
  | .node i => need.setIfInBounds i true | .imm _ => need

def markArgs (nodes : Array Node) (need : Array Bool) (j : Nat) : Array Bool :=
  match nodes[j]? with
  | some nd => if need.getD j false && nd.op != .var then markArg (markArg (markArg need nd.a) nd.b) nd.c else need
  | none => need

def needed (nodes : Array Node) : Nat → Array Bool → Array Bool
  | 0, need => need
  | m + 1, need => needed nodes m (markArgs nodes need m)

def needGoal (n : Nat) : Arg → Array Bool
  | .node g => (Array.replicate n false).setIfInBounds g true
  | .imm _ => Array.replicate n false

def renum (newOf : Array Nat) : Arg → Arg
  | .node i => .node (newOf.getD i 0) | a => a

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

def prune (nodes : Array Node) (goal : Arg) : Prog × Array Nat :=
  let need := needed nodes nodes.size (needGoal nodes.size goal)
  let s := (List.range nodes.size).foldl (keep nodes need) (Array.replicate nodes.size 0, #[], #[])
  ({ nodes := s.2.1, goal := renum s.1 goal }, s.2.2)

end AIRLean.Prove
