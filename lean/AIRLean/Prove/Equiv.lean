import AIRLean.Prove.Goal

/-!
# Bit-exact kernel equivalence checking (`proveEquiv`, V40b)

Given two contexts `c1` and `c2` sharing the same launch specification (grid, threadgroup,
device buffers, fixed bytes, and `require`s), `symEquiv` evaluates both kernels symbolically
on a **shared** hash-consed `Dag`, so equal subexpressions (including opaque float/MMA ops)
share identical node IDs by construction.

It then forms the bit-exact equivalence goal:

  `requires → obls(c1) ∧ obls(c2) ∧ ∀ l ∈ outLocs, finalByte(c1, l) = finalByte(c2, l)`

where `outLocs` is the union of all device bytes written by either kernel. Any device byte
neither kernel writes remains equal to the initial input byte `m0 l` in both executions.
-/

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem
open AIRLean.Sem.Group (Loc)

/-- The symbolic equivalence problem for two kernels `c1` and `c2`. -/
structure EquivSym where
  dag : Dag
  res1 : GRes
  res2 : GRes
  reqs : Array Arg
  outLocs : Array Loc
  goal : Arg
  /-- Per-obligation and per-output-byte equivalence goals (`requires → g_k`), for sliced solving. -/
  sliceGoals : Array Arg
  /-- Human-readable label for each slice. -/
  sliceLabels : Array String := #[]
  /-- The DAG right after elaborating `requires`. -/
  specDag : Dag
  nReq : Nat

/-- Collect all non-threadgroup locations present in either `res1.mem` or `res2.mem`,
deduplicated in deterministic order. -/
def equivLocs (isTg : Loc → Bool) (res1 res2 : GRes) : Array Loc :=
  let step (acc : Array Loc × Std.HashSet Loc) (l : Loc) : Array Loc × Std.HashSet Loc :=
    if isTg l || acc.2.contains l then acc else (acc.1.push l, acc.2.insert l)
  let s1 := res1.mem.toList.foldl (fun acc (l, _) => step acc l) (#[], {})
  let s2 := res2.mem.toList.foldl (fun acc (l, _) => step acc l) s1
  s2.1

/-- Check that two contexts share the same allocation layout: threadgroup allocations,
buffer-to-allocation bindings, and fixed/global allocation contents. -/
def equivLayoutOK (c1 c2 : Ctx) : Bool :=
  c1.setup.tgAllocs == c2.setup.tgAllocs &&
  c1.setup.bufAt.size == c2.setup.bufAt.size &&
  (List.range c1.setup.bufAt.size).all (fun i =>
    let (b1, as1, al1) := c1.setup.bufAt[i]!
    let (b2, as2, al2) := c2.setup.bufAt[i]!
    b1.name == b2.name && b1.slot == b2.slot && b1.count == b2.count && b1.ty == b2.ty &&
      b1.fixed.isSome == b2.fixed.isSome && as1 == as2 && al1 == al2) &&
  c1.setup.mem.allocs.size == c2.setup.mem.allocs.size &&
  (List.range c1.setup.mem.allocs.size).all fun i =>
    let a1 := c1.setup.mem.allocs[i]!
    let a2 := c2.setup.mem.allocs[i]!
    a1.kind == a2.kind && a1.as == a2.as && a1.live == a2.live &&
      a1.data.size == a2.data.size && a1.data.data == a2.data.data &&
      a1.state.data == a2.state.data

/-- Build the symbolic equivalence problem for two kernels sharing the same launch inputs. -/
def symEquivM (c1 c2 : Ctx) : DM EquivSym := do
  unless equivLayoutOK c1 c2 do
    throw "kernels have incompatible memory layouts (globals, threadgroup memory, or buffer bindings differ)"
  let (reqs, nReq, _) ← specPart c1
  let specDag ← get
  let res1 ← symLaunch c1
  let res2 ← symLaunch c2
  let outLocs := equivLocs c1.isTg res1 res2
  let eqs ← outLocs.toList.mapM fun l => do
    let b1 ← finalByte c1 res1 l
    let b2 ← finalByte c2 res2 l
    dm (·.eq 8 b1 b2)
  let pre ← dm (·.all reqs.toList)
  let obl1 := res1.obls.toList.map (·.1)
  let obl2 := res2.obls.toList.map (·.1)
  let oblList := obl1 ++ obl2
  let obl ← dm (·.all oblList)
  let post ← dm (·.all eqs)
  let concl ← dm (·.and1 obl post)
  let goal ← dm (·.imp pre concl)
  let sliceGoals ← (oblList ++ eqs).mapM (fun g => dm (·.imp pre g))
  let lbl1 := (List.range res1.obls.size).map fun i => s!"kernel1 obligation[{i}]: {res1.obls[i]!.2}"
  let lbl2 := (List.range res2.obls.size).map fun i => s!"kernel2 obligation[{i}]: {res2.obls[i]!.2}"
  let lblEq := (List.range outLocs.size).map fun i =>
    let l := outLocs[i]!
    s!"equiv[{i}]: alloc {l.alloc} byte {l.off}"
  pure { dag := default, res1, res2, reqs, outLocs, goal,
         sliceGoals := sliceGoals.toArray,
         sliceLabels := (lbl1 ++ lbl2 ++ lblEq).toArray,
         specDag, nReq }

/-- Run symbolic equivalence construction starting from an empty DAG. -/
def symEquiv (c1 c2 : Ctx) : Except String EquivSym :=
  match (symEquivM c1 c2).run default with
  | .ok (s, d) => .ok { s with dag := d }
  | .error e => .error e

/-- Structural validity header for `EquivSym`. -/
def proveEquivHeaderOK (s : EquivSym) : Bool :=
  s.dag.wfB

/-- Monolithic LRAT verification check for `EquivSym`. -/
def proveEquivOKSym (s : EquivSym) (proof : Array Std.Tactic.BVDecide.LRAT.IntAction) : Bool :=
  proveEquivHeaderOK s && checkGoalArg s.dag.nodes s.goal proof

/-- Sliced per-goal LRAT verification check for `EquivSym`. -/
def proveEquivOKSliced (s : EquivSym)
    (proofs : Array (Array Std.Tactic.BVDecide.LRAT.IntAction)) : Bool :=
  proveEquivHeaderOK s && proofs.size == s.sliceGoals.size &&
    (List.range s.sliceGoals.size).all fun k =>
      checkGoalArg s.dag.nodes s.sliceGoals[k]! proofs[k]!

end AIRLean.Prove
