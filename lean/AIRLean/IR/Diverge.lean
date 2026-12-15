import AIRLean.IR.CFG

/-!
# Instructions in different arms of a branch (the message of a same-SIMD-group race)

`Machine.divergent_lines` (tests/sem_ref/machine.py): the instructions at two IR lines lie in blocks
of one function neither of which reaches the other without a back edge (an edge to a block that
dominates its source). The stage B finder's message of a same-SIMD-group race says which
(`Machine._same_sg_msg`); the tier does not depend on it. Dominators are the usual iterative
sets over the blocks reachable from the entry (`FnCompiler.compute_ipdom`); a block the entry does
not reach has none, so every edge from it is followed.
-/

namespace AIRLean.IR.Diverge
open AIRLean.IR

/-- The dominators of each block of graph `g` (entry 0) as membership arrays; `none` for a block
the entry does not reach. -/
def doms (g : CFG.Graph) : Array (Option (Array Bool)) := Id.run do
  let n := g.size
  if n == 0 then return #[]
  -- reachable blocks
  let mut seen := Array.replicate n false
  seen := seen.set! 0 true
  let mut work := #[0]
  while !work.isEmpty do
    let x := work.back!
    work := work.pop
    for y in g[x]! do
      if y < n && !seen[y]! then
        seen := seen.set! y true
        work := work.push y
  let mut pred : Array (Array Nat) := Array.replicate n #[]
  for x in [0:n] do
    for y in g[x]! do
      if y < n then pred := pred.modify y (·.push x)
  let all := seen
  let mut dom : Array (Array Bool) := (List.range n).toArray.map fun x =>
    if x == 0 then (Array.replicate n false).set! 0 true else all
  let mut changed := true
  while changed do
    changed := false
    for x in [1:n] do
      if !seen[x]! then continue
      let ps := pred[x]!.filter (seen[·]!)
      let mut new := if ps.isEmpty then Array.replicate n false else all
      for q in ps do
        new := (List.range n).toArray.map fun i => new[i]! && dom[q]![i]!
      new := new.set! x true
      if new != dom[x]! then
        dom := dom.set! x new
        changed := true
  return (List.range n).toArray.map fun x => if seen[x]! then some dom[x]! else none

/-- The blocks reachable from `b` without a back edge (`CFunc.reach`). -/
def reach (g : CFG.Graph) (dom : Array (Option (Array Bool))) (b : Nat) : Array Bool := Id.run do
  let n := g.size
  let mut r := Array.replicate n false
  let mut work := #[b]
  while !work.isEmpty do
    let x := work.back!
    work := work.pop
    for y in g[x]?.getD #[] do
      let back := match dom[x]?.join with
        | some dx => dx[y]?.getD false
        | none => false
      if y < n && !r[y]! && !back then
        r := r.set! y true
        work := work.push y
  return r

/-- The function and block of the (non-phi) instruction at `line`. -/
def blockOf (mod : Module) (line : Nat) : Option (Function × Nat) :=
  mod.functions.findSome? fun f =>
    (List.range f.blocks.size).findSome? fun i =>
      if f.blocks[i]!.instrs.any fun ins => ins.line == line && !(ins.op matches .phi ..) then some (f, i)
      else none

/-- `Machine.divergent_lines`: are lines `l1` and `l2` in different blocks of one function,
neither reaching the other without a back edge? -/
def divergentLines (mod : Module) (l1 l2 : Nat) : Bool := Id.run do
  let (some (f1, b1), some (f2, b2)) := (blockOf mod l1, blockOf mod l2) | return false
  if f1.name != f2.name || b1 == b2 then return false
  let some g := CFG.graph f1 | return false
  let dom := doms g
  return !(reach g dom b1)[b2]! && !(reach g dom b2)[b1]!

end AIRLean.IR.Diverge
