import AIRLean.IR.CFG

/-!
# Instructions in different arms of a branch (same-SIMD-group race message)
-/

namespace AIRLean.IR.Diverge
open AIRLean.IR

private def dfs (g : CFG.Graph) (start : Nat) (initSeen : Bool)
    (follow : Nat → Nat → Bool := fun _ _ => true) : Array Bool := Id.run do
  let n := g.size
  let mut seen := Array.replicate n false
  if initSeen && start < n then seen := seen.set! start true
  let mut work := #[start]
  while !work.isEmpty do
    let x := work.back!; work := work.pop
    for y in g[x]?.getD #[] do
      if y < n && !seen[y]! && follow x y then
        seen := seen.set! y true
        work := work.push y
  return seen

/-- Dominators of each block of graph `g` (entry 0); `none` if unreachable from entry. -/
def doms (g : CFG.Graph) : Array (Option (Array Bool)) := Id.run do
  let n := g.size
  if n == 0 then return #[]
  let seen := dfs g 0 true
  let mut pred : Array (Array Nat) := Array.replicate n #[]
  for x in [0:n] do
    for y in g[x]! do
      if y < n then pred := pred.modify y (·.push x)
  let mut dom : Array (Array Bool) := (Array.range n).map fun x =>
    if x == 0 then (Array.replicate n false).set! 0 true else seen
  let mut changed := true
  while changed do
    changed := false
    for x in [1:n] do
      if !seen[x]! then continue
      let ps := pred[x]!.filter (seen[·]!)
      let mut new := if ps.isEmpty then Array.replicate n false else seen
      for q in ps do
        new := (Array.range n).map fun i => new[i]! && dom[q]![i]!
      new := new.set! x true
      if new != dom[x]! then dom := dom.set! x new; changed := true
  return (Array.range n).map fun x => if seen[x]! then some dom[x]! else none

/-- Blocks reachable from `b` without a back edge (`CFunc.reach`). -/
def reach (g : CFG.Graph) (dom : Array (Option (Array Bool))) (b : Nat) : Array Bool :=
  dfs g b false fun x y => !((dom[x]?.join).bind (·[y]?)).getD false

/-- The function and block of the (non-phi) instruction at `line`. -/
def blockOf (mod : Module) (line : Nat) : Option (Function × Nat) :=
  mod.functions.findSome? fun f =>
    (List.range f.blocks.size).findSome? fun i =>
      if f.blocks[i]!.instrs.any fun ins => ins.line == line && !(ins.op matches .phi ..) then some (f, i)
      else none

/-- Are lines `l1` and `l2` in different blocks of one function, neither reaching the other without a back edge? -/
def divergentLines (mod : Module) (l1 l2 : Nat) : Bool := Id.run do
  let (some (f1, b1), some (f2, b2)) := (blockOf mod l1, blockOf mod l2) | return false
  if f1.name != f2.name || b1 == b2 then return false
  let some g := CFG.graph f1 | return false
  let dom := doms g
  return !(reach g dom b1)[b2]! && !(reach g dom b2)[b1]!

end AIRLean.IR.Diverge
