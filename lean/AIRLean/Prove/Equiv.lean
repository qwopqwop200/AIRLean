import AIRLean.Prove.Goal
import AIRLean.Prove.RelSim

/-!
# Bit-exact kernel equivalence checking (`proveEquiv`, V40b / Wave 2D)

Given two contexts `c1` and `c2` sharing compatible spec buffer bindings (possibly with differing
threadgroup allocations `tgAllocs`, differing module globals, differing total allocation counts,
or differing buffer allocation IDs — e.g., a naive kernel vs a threadgroup-tiled kernel) and an
optional list of `uncompared` scratch buffer names, `symEquiv` evaluates both kernels symbolically
on a **shared** hash-consed `Dag` using canonical buffer input locations, so equal subexpressions
(including opaque float/MMA ops) share identical node IDs by construction.

It then forms the bit-exact equivalence goal:

  `requires → obls(c1) ∧ obls(c2) ∧ ∀ (l1, l2) ∈ outPairs, finalByte(c1, l1) = finalByte(c2, l2)`

where `outPairs` is the union of all compared spec-buffer byte locations written by either kernel.
Any compared spec-buffer byte neither kernel writes remains equal to the initial buffer byte in
both executions.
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
  /-- Canonical (`c1`-side) output locations compared between `c1` and `c2`. -/
  outLocs : Array Loc
  /-- Paired `(c1_loc, c2_loc)` output locations compared between `c1` and `c2`. -/
  outPairs : Array (Loc × Loc) := #[]
  /-- True when neither kernel wrote to any compared spec buffer (`outPairs.isEmpty`). -/
  emptyWrites : Bool := false
  /-- True when exactly one kernel performed any memory write (`res1.mem.isEmpty != res2.mem.isEmpty`). -/
  asymmetricEmptyWrites : Bool := false
  /-- First allocation ID strictly above all real allocations in both `c1` and `c2`. -/
  canonBase : Nat := firstId
  /-- Spec buffer names excluded from final-memory equivalence comparison. -/
  uncompared : List String := []
  goal : Arg
  /-- Per-obligation and per-output-byte equivalence goals (`requires → g_k`), for sliced solving. -/
  sliceGoals : Array Arg
  /-- Human-readable label for each slice. -/
  sliceLabels : Array String := #[]
  /-- The DAG right after elaborating `requires`. -/
  specDag : Dag
  nReq : Nat

/-- True when spec buffer `b` is included in final-memory equivalence comparison. -/
def comparedBuf (uncompared : List String) (b : Buf) : Bool :=
  !uncompared.contains b.name

/-- True when `f` produces pairwise distinct values across all elements of `xs`. -/
def distinctBy {α β : Type} [Inhabited α] [BEq β] (xs : Array α) (f : α → β) : Bool :=
  (List.range xs.size).all fun i =>
    (List.range xs.size).all fun j =>
      i == j || !(f xs[i]! == f xs[j]!)

/-- Look up `(Buf, as, alloc)` in `c.setup.bufAt` by buffer name. -/
def findBufByName (c : Ctx) (name : String) : Option (Buf × Nat × Nat) :=
  c.setup.bufAt.toList.find? (fun e => e.1.name == name)

/-- Look up `(Buf, as, alloc)` in `c.setup.bufAt` by allocation ID. -/
def findBufByAlloc (c : Ctx) (al : Nat) : Option (Buf × Nat × Nat) :=
  c.setup.bufAt.toList.find? (fun e => e.2.2 == al)

/-- Look up the 0-based index of buffer `name` in `c1.setup.bufAt`. -/
def findBufIdxByName (c1 : Ctx) (name : String) : Option Nat :=
  let rec go : List (Buf × Nat × Nat) → Nat → Option Nat
    | [], _ => none
    | e :: rest, i => if e.1.name == name then some i else go rest (i + 1)
  go c1.setup.bufAt.toList 0

/-- First allocation ID strictly above every real allocation in both `c1` and `c2`. -/
def equivCanonBase (c1 c2 : Ctx) : Nat :=
  firstId + max c1.setup.mem.allocs.size c2.setup.mem.allocs.size

/-- Canonical buffer index (0-based index in `c1.setup.bufAt`) for allocation `al` in context `c`. -/
def equivCanonIdx (c1 c : Ctx) (al : Nat) : Option Nat := do
  let (b, _, _) ← findBufByAlloc c al
  findBufIdxByName c1 b.name

/-- True when location `l` belongs to a compared (non-threadgroup, non-uncompared) spec buffer
of `c`. -/
def isComparedLoc (c : Ctx) (uncompared : List String) (l : Loc) : Bool :=
  if c.isTg l then false
  else match findBufByAlloc c l.alloc with
    | some (b, as, _) => comparedBuf uncompared b && l.space == as
    | none => false

/-- If `l1` lies in a compared spec buffer of `c1`, return the matching `(l1, l2)` pair where `l2`
has `c2`'s allocation ID for the same spec buffer and the same `space` and `off`. -/
def comparedPairOf1 (c1 c2 : Ctx) (uncompared : List String) (l1 : Loc) : Option (Loc × Loc) := do
  if c1.isTg l1 then none
  let (b1, as1, _) ← findBufByAlloc c1 l1.alloc
  if !comparedBuf uncompared b1 || l1.space != as1 then none
  let (_, as2, al2) ← findBufByName c2 b1.name
  if c2.setup.tgAllocs.contains al2 || as1 != as2 then none
  some (l1, { l1 with alloc := al2 })

/-- If `l2` lies in a compared spec buffer of `c2`, return the matching `(l1, l2)` pair where `l1`
has `c1`'s allocation ID for the same spec buffer and the same `space` and `off`. -/
def comparedPairOf2 (c1 c2 : Ctx) (uncompared : List String) (l2 : Loc) : Option (Loc × Loc) := do
  if c2.isTg l2 then none
  let (b2, as2, _) ← findBufByAlloc c2 l2.alloc
  if !comparedBuf uncompared b2 || l2.space != as2 then none
  let (_, as1, al1) ← findBufByName c1 b2.name
  if c1.setup.tgAllocs.contains al1 || as1 != as2 then none
  some ({ l2 with alloc := al1 }, l2)

/-- Collect all compared spec-buffer `(l1, l2)` location pairs present in either `res1.mem` or
`res2.mem`, deduplicated in deterministic order. -/
def equivPairs (c1 c2 : Ctx) (uncompared : List String) (res1 res2 : GRes) :
    Array (Loc × Loc) :=
  let step (acc : Array (Loc × Loc) × Std.HashSet (Loc × Loc)) (p : Option (Loc × Loc)) :
      Array (Loc × Loc) × Std.HashSet (Loc × Loc) :=
    match p with
    | none => acc
    | some pair =>
      if acc.2.contains pair then acc else (acc.1.push pair, acc.2.insert pair)
  let s1 := res1.mem.toList.foldl (fun acc (l1, _) => step acc (comparedPairOf1 c1 c2 uncompared l1)) (#[], {})
  let s2 := res2.mem.toList.foldl (fun acc (l2, _) => step acc (comparedPairOf2 c1 c2 uncompared l2)) s1
  s2.1

/-- Canonical (`c1`-side) compared spec-buffer locations written in either `res1.mem` or
`res2.mem`, deduplicated in deterministic order. -/
def equivLocs (c1 c2 : Ctx) (uncompared : List String := []) (res1 res2 : GRes) : Array Loc :=
  (equivPairs c1 c2 uncompared res1 res2).map Prod.fst

/-- Look up `(Buf, as, baseAlloc, byteOff)` in `c.setup.aliasAt` by aliased view buffer name. -/
def findAliasByName (c : Ctx) (name : String) : Option (Buf × Nat × Nat × Nat) :=
  c.setup.aliasAt.toList.find? (fun e => e.1.name == name)

/-- Check that `c1` and `c2` have matching aliased view bindings (`setup.aliasAt`): equal count,
distinct view names, identical slot/count/type/address-space/byte-offset, non-threadgroup backing
allocations strictly below `equivCanonBase c1 c2`, and identical canonical backing buffer index
(`equivCanonIdx`). -/
def equivAliasLayoutOK (c1 c2 : Ctx) : Bool :=
  let base := equivCanonBase c1 c2
  c1.setup.aliasAt.size == c2.setup.aliasAt.size &&
  distinctBy c1.setup.aliasAt (·.1.name) &&
  distinctBy c2.setup.aliasAt (·.1.name) &&
  (List.range c1.setup.aliasAt.size).all (fun i =>
    let (b1, as1, al1, off1) := c1.setup.aliasAt[i]!
    match findAliasByName c2 b1.name with
    | none => false
    | some (b2, as2, al2, off2) =>
      b1.slot == b2.slot && b1.count == b2.count && b1.ty == b2.ty &&
      as1 == as2 && off1 == off2 &&
      decide (al1 < base) && decide (al2 < base) &&
      !c1.setup.tgAllocs.contains al1 && !c2.setup.tgAllocs.contains al2 &&
      match equivCanonIdx c1 c1 al1, equivCanonIdx c1 c2 al2 with
      | some idx1, some idx2 => idx1 == idx2
      | _, _ => false) &&
  (List.range c2.setup.aliasAt.size).all fun j =>
    (findAliasByName c1 c2.setup.aliasAt[j]!.1.name).isSome

/-- Reverse backing-buffer coverage plus canonicalized `setup.aliasAt` compatibility. -/
def equivBufs2AndAliasOK (c1 c2 : Ctx) : Bool :=
  ((List.range c2.setup.bufAt.size).all fun j =>
    (findBufByName c1 c2.setup.bufAt[j]!.1.name).isSome) &&
  equivAliasLayoutOK c1 c2

/-- Check that two contexts share compatible spec buffer bindings (both backing `setup.bufAt`
and aliased views `setup.aliasAt`) and initial buffer contents. Threadgroup allocations
(`tgAllocs`), non-buffer module globals, total allocation counts, and buffer allocation IDs may
differ (e.g., naive vs threadgroup-tiled kernels). -/
def equivLayoutOK (c1 c2 : Ctx) : Bool :=
  let base := equivCanonBase c1 c2
  c1.setup.bufAt.size == c2.setup.bufAt.size &&
  distinctBy c1.setup.bufAt (·.1.name) &&
  distinctBy c1.setup.bufAt (·.2.2) &&
  distinctBy c2.setup.bufAt (·.1.name) &&
  distinctBy c2.setup.bufAt (·.2.2) &&
  c1.sizes.toList.all (fun (k, _) => decide (k.2 < base)) &&
  c2.sizes.toList.all (fun (k, _) => decide (k.2 < base)) &&
  (List.range c1.setup.bufAt.size).all (fun i =>
    let (b1, as1, al1) := c1.setup.bufAt[i]!
    match findBufByName c2 b1.name with
    | none => false
    | some (b2, as2, al2) =>
      b1.slot == b2.slot && b1.count == b2.count && b1.ty == b2.ty &&
      b1.fixed.isSome == b2.fixed.isSome && as1 == as2 &&
      !c1.setup.tgAllocs.contains al1 && !c2.setup.tgAllocs.contains al2 &&
      match c1.setup.mem.get? al1, c2.setup.mem.get? al2 with
      | some a1, some a2 =>
        a1.kind == a2.kind && a1.as == a2.as && a1.as == as1 &&
        a1.live == a2.live && a1.data.size == a2.data.size &&
        a1.data.data == a2.data.data && a1.state.data == a2.state.data
      | _, _ => false) &&
  equivBufs2AndAliasOK c1 c2

theorem equivLayoutOK_implies_aliasLayoutOK {c1 c2 : Ctx} (h : equivLayoutOK c1 c2 = true) :
    equivAliasLayoutOK c1 c2 = true := by
  unfold equivLayoutOK at h
  simp only [Bool.and_eq_true] at h
  have htail := h.2
  unfold equivBufs2AndAliasOK at htail
  simp only [Bool.and_eq_true] at htail
  exact htail.2

/-- Initial byte of `l` in context `c` during equivalence checking: fixed bytes (globals, constant
tables, fixed buffers) fold to constants; non-fixed spec buffers map to canonical input nodes
`{ space := l.space, alloc := base + idx, off := l.off }` so both kernels share identical input
DAG nodes even when their buffer allocation IDs differ. -/
def equivInitByte (c1 c : Ctx) (base : Nat) (l : Loc) : DM Arg := do
  if c.isTg l then throw "read of threadgroup memory before it is written"
  match c.fixedByte l with
  | some v => pure (.imm v)
  | none =>
    match equivCanonIdx c1 c l.alloc with
    | some idx => dm (·.inputByte { space := l.space, alloc := base + idx, off := l.off })
    | none => throw "read of unmapped non-fixed allocation in equivalence check"

/-- The byte at `l` after a symbolic run using custom initial byte lookup `init`. -/
def finalByteWith (init : Loc → DM Arg) (res : GRes) (l : Loc) : DM Arg :=
  match res.mem.get? l with
  | some a => pure a
  | none => init l

/-- Elaborate `c1.spec.requires` using canonical buffer input locations (`equivInitByte`). -/
def equivReqsPart (c1 : Ctx) (base : Nat) : DM (Array Arg × Nat) := do
  let E : Env := { c1.env with
    allocOf := c1.allocOf
    byte := fun _ l => equivInitByte c1 c1 base l }
  let reqs ← c1.spec.requires.toList.mapM (elabCond { E with final := false })
  let nReq := (← get).nodes.size
  pure (reqs.toArray, nReq)

/-- Threadgroups `g ..< g + n` evaluated sequentially with custom initial byte lookup `init`. -/
def groupsFromWith (c : Ctx) (L : Launch) (init : Loc → DM Arg) :
    Nat → Nat → GRes → Array Fp → DM (GRes × Array Fp)
  | 0, _, r, fps => pure (r, fps)
  | n + 1, g, r, fps => do
    let ths ← match c.groupThreads g with
      | .ok ths => pure ths
      | .error e => throw e
    let r' ← runFrom c.code L init L.maxIntervals 0 ths (dropTg c.isTg r.mem) r.obls {} false
    groupsFromWith c L init n (g + 1)
      { r' with intervals := r.intervals + r'.intervals, stuck := r.stuck || r'.stuck,
                usedColl := r.usedColl || r'.usedColl } (fps.push r'.fp)

/-- Symbolic launch evaluation parameterized by initial byte lookup `init` (generalizing
`symLaunch` so `symEquivM` can share canonical input DAG nodes across kernels with differing
allocation layouts). -/
def symLaunchWith (c : Ctx) (init : Loc → DM Arg) : DM GRes := do
  if c.cap = 0 then throw "no step budget"
  unless c.sizes.toList.all (·.2 ≤ 2 ^ 63) do throw "an allocation of 2^63 bytes or more"
  let L : Launch := { sizes := c.sizes, cap := c.cap, maxVisits := c.maxUnroll }
  if c.groups.size > 1 && (c.hasBarrier || !c.setup.tgAllocs.isEmpty) then
    let (res, fps) ← groupsFromWith c L init c.groups.size 0 { mem := {}, obls := #[], intervals := 0 } #[]
    let robs ← c.crossRaceCheck fps
    pure { res with obls := res.obls ++ robs }
  else
    let initThs ← match c.symThreads with
      | .ok ths => pure ths
      | .error e => throw e
    let res ← runGroup c.code L init initThs
    if c.groups.size != 1 && (res.intervals != 1 || res.usedColl) then
      throw "threadgroups that wait at barriers or collectives"
    pure res

/-- Build the symbolic equivalence problem for two kernels sharing the same spec buffers. -/
def symEquivM (c1 c2 : Ctx) (uncompared : List String := []) : DM EquivSym := do
  unless equivLayoutOK c1 c2 do
    throw "kernels have incompatible memory layouts (spec buffer bindings differ)"
  let base := equivCanonBase c1 c2
  let init1 := equivInitByte c1 c1 base
  let init2 := equivInitByte c1 c2 base
  let (reqs, nReq) ← equivReqsPart c1 base
  let specDag ← get
  let res1 ← symLaunchWith c1 init1
  let res2 ← symLaunchWith c2 init2
  let outPairs := equivPairs c1 c2 uncompared res1 res2
  let outLocs := outPairs.map Prod.fst
  let eqs ← outPairs.toList.mapM fun (l1, l2) => do
    let b1 ← finalByteWith init1 res1 l1
    let b2 ← finalByteWith init2 res2 l2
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
  let lblEq := (List.range outPairs.size).map fun i =>
    let (l1, _) := outPairs[i]!
    let bname := match findBufByAlloc c1 l1.alloc with
      | some (b, _, _) => b.name
      | none => s!"alloc {l1.alloc}"
    s!"equiv[{i}]: {bname} byte {l1.off}"
  pure { dag := default, res1, res2, reqs, outLocs, outPairs,
         emptyWrites := outPairs.isEmpty,
         asymmetricEmptyWrites := res1.mem.isEmpty != res2.mem.isEmpty,
         canonBase := base, uncompared, goal,
         sliceGoals := sliceGoals.toArray,
         sliceLabels := (lbl1 ++ lbl2 ++ lblEq).toArray,
         specDag, nReq }

/-- Run symbolic equivalence construction starting from an empty DAG. -/
def symEquiv (c1 c2 : Ctx) (uncompared : List String := []) : Except String EquivSym :=
  match (symEquivM c1 c2 uncompared).run default with
  | .ok (s, d) => .ok { s with dag := d }
  | .error e => .error e

/-- Structural validity header for `EquivSym`: DAG well-formedness and every input node uses a
canonical buffer allocation ID (`≥ s.canonBase`). -/
def proveEquivHeaderOK (s : EquivSym) : Bool :=
  s.dag.wfB && s.dag.inputs.toList.all (fun (_, l) => decide (s.canonBase ≤ l.alloc))

/-- Monolithic LRAT verification check for `EquivSym`. -/
def proveEquivOKSym (s : EquivSym) (proof : Array Std.Tactic.BVDecide.LRAT.IntAction) : Bool :=
  proveEquivHeaderOK s && checkGoalArg s.dag.nodes s.goal proof

/-- Sliced per-goal LRAT verification check for `EquivSym`. -/
def proveEquivOKSliced (s : EquivSym)
    (proofs : Array (Array Std.Tactic.BVDecide.LRAT.IntAction)) : Bool :=
  proveEquivHeaderOK s && proofs.size == s.sliceGoals.size &&
    (List.range s.sliceGoals.size).all fun k =>
      checkGoalArg s.dag.nodes s.sliceGoals[k]! proofs[k]!

/-- Loop/region summarization strategy used between bounded LRAT prefix and continuation segments. -/
inductive EquivRegionKind where
  | lratBounded
  | affineSemiring
  | affineChunks
  | pingPong
  | pingPongUnrolled2
  | iterBijection
  deriving Repr, BEq, DecidableEq

/-- Compositional equivalence plan pairing a bounded prefix `EquivSym`, an unbounded
`RelSim`/`LoopSummary` region strategy, and a bounded continuation `EquivSym`. -/
structure EquivSegmentPlan where
  prefixSym : EquivSym
  regionKind : EquivRegionKind
  contSym : EquivSym

/-- Check both bounded LRAT segments (`prefixSym` and `contSym`) of a compositional equivalence plan. -/
def proveEquivSegmentPlanOK (plan : EquivSegmentPlan)
    (prefixProof contProof : Array Std.Tactic.BVDecide.LRAT.IntAction) : Bool :=
  proveEquivOKSym plan.prefixSym prefixProof && proveEquivOKSym plan.contSym contProof

end AIRLean.Prove
