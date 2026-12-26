import AIRLean.Prove.Goal

/-! Bit-exact kernel equivalence checking (`proveEquiv`, V40b / Wave 2D). -/

namespace AIRLean.Prove
open AIRLean.Symb AIRLean.IR AIRLean.Sem
open AIRLean.Sem.Group (Loc)

structure EquivSym where
  dag : Dag
  res1 : GRes
  res2 : GRes
  reqs : Array Arg
  outLocs : Array Loc
  outPairs : Array (Loc × Loc) := #[]
  emptyWrites : Bool := false
  asymmetricEmptyWrites : Bool := false
  canonBase : Nat := firstId
  uncompared : List String := []
  goal : Arg
  sliceGoals : Array Arg
  sliceLabels : Array String := #[]
  specDag : Dag
  nReq : Nat

def comparedBuf (uncompared : List String) (b : Buf) : Bool := !uncompared.contains b.name

def distinctBy {α β : Type} [Inhabited α] [BEq β] (xs : Array α) (f : α → β) : Bool :=
  (List.range xs.size).all fun i => (List.range xs.size).all fun j => i == j || !(f xs[i]! == f xs[j]!)

def findBufByName (c : Ctx) (name : String) : Option (Buf × Nat × Nat) := c.setup.bufAt.toList.find? (·.1.name == name)
def findBufByAlloc (c : Ctx) (al : Nat) : Option (Buf × Nat × Nat) := c.setup.bufAt.toList.find? (·.2.2 == al)

def findBufIdxByName (c1 : Ctx) (name : String) : Option Nat :=
  let rec go : List (Buf × Nat × Nat) → Nat → Option Nat
    | [], _ => none
    | e :: rest, i => if e.1.name == name then some i else go rest (i + 1)
  go c1.setup.bufAt.toList 0

def equivCanonBase (c1 c2 : Ctx) : Nat := firstId + max c1.setup.mem.allocs.size c2.setup.mem.allocs.size

def equivCanonIdx (c1 c : Ctx) (al : Nat) : Option Nat := do
  let (b, _, _) ← findBufByAlloc c al; findBufIdxByName c1 b.name

def comparedPairOf (ca cb : Ctx) (uncompared : List String) (la : Loc) : Option (Loc × Loc) := do
  if ca.isTg la then none
  let (ba, asa, _) ← findBufByAlloc ca la.alloc
  if !comparedBuf uncompared ba || la.space != asa then none
  let (_, asb, alb) ← findBufByName cb ba.name
  if cb.setup.tgAllocs.contains alb || asa != asb then none
  some (la, { la with alloc := alb })

def comparedPairOf1 (c1 c2 : Ctx) (uncompared : List String) (l1 : Loc) : Option (Loc × Loc) :=
  comparedPairOf c1 c2 uncompared l1

def comparedPairOf2 (c1 c2 : Ctx) (uncompared : List String) (l2 : Loc) : Option (Loc × Loc) :=
  (comparedPairOf c2 c1 uncompared l2).map Prod.swap

def equivPairs (c1 c2 : Ctx) (uncompared : List String) (res1 res2 : GRes) : Array (Loc × Loc) :=
  let step (acc : Array (Loc × Loc) × Std.HashSet (Loc × Loc)) (p : Option (Loc × Loc)) :=
    match p with
    | none => acc
    | some pair => if acc.2.contains pair then acc else (acc.1.push pair, acc.2.insert pair)
  let s1 := res1.mem.toList.foldl (fun acc (l1, _) => step acc (comparedPairOf1 c1 c2 uncompared l1)) (#[], {})
  (res2.mem.toList.foldl (fun acc (l2, _) => step acc (comparedPairOf2 c1 c2 uncompared l2)) s1).1

def findAliasByName (c : Ctx) (name : String) : Option (Buf × Nat × Nat × Nat) := c.setup.aliasAt.toList.find? (·.1.name == name)

def equivAliasLayoutOK (c1 c2 : Ctx) : Bool :=
  let base := equivCanonBase c1 c2
  c1.setup.aliasAt.size == c2.setup.aliasAt.size &&
  distinctBy c1.setup.aliasAt (·.1.name) && distinctBy c2.setup.aliasAt (·.1.name) &&
  (List.range c1.setup.aliasAt.size).all (fun i =>
    let (b1, as1, al1, off1) := c1.setup.aliasAt[i]!
    match findAliasByName c2 b1.name with
    | none => false
    | some (b2, as2, al2, off2) =>
      b1.slot == b2.slot && b1.count == b2.count && b1.ty == b2.ty && as1 == as2 && off1 == off2 &&
      decide (al1 < base) && decide (al2 < base) && !c1.setup.tgAllocs.contains al1 && !c2.setup.tgAllocs.contains al2 &&
      match equivCanonIdx c1 c1 al1, equivCanonIdx c1 c2 al2 with | some idx1, some idx2 => idx1 == idx2 | _, _ => false) &&
  (List.range c2.setup.aliasAt.size).all fun j => (findAliasByName c1 c2.setup.aliasAt[j]!.1.name).isSome

def equivBufs2AndAliasOK (c1 c2 : Ctx) : Bool :=
  ((List.range c2.setup.bufAt.size).all fun j => (findBufByName c1 c2.setup.bufAt[j]!.1.name).isSome) && equivAliasLayoutOK c1 c2

def equivLayoutOK (c1 c2 : Ctx) : Bool :=
  let base := equivCanonBase c1 c2
  c1.setup.bufAt.size == c2.setup.bufAt.size &&
  distinctBy c1.setup.bufAt (·.1.name) && distinctBy c1.setup.bufAt (·.2.2) &&
  distinctBy c2.setup.bufAt (·.1.name) && distinctBy c2.setup.bufAt (·.2.2) &&
  c1.sizes.toList.all (fun (k, _) => decide (k.2 < base)) && c2.sizes.toList.all (fun (k, _) => decide (k.2 < base)) &&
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
        a1.kind == a2.kind && a1.as == a2.as && a1.as == as1 && a1.live == a2.live &&
        a1.data.size == a2.data.size && a1.data.data == a2.data.data && a1.state.data == a2.state.data
      | _, _ => false) &&
  equivBufs2AndAliasOK c1 c2

theorem equivLayoutOK_implies_aliasLayoutOK {c1 c2 : Ctx} (h : equivLayoutOK c1 c2 = true) :
    equivAliasLayoutOK c1 c2 = true := by
  simp only [equivLayoutOK, equivBufs2AndAliasOK, Bool.and_eq_true] at h; exact h.2.2

def equivInitByte (c1 c : Ctx) (base : Nat) (l : Loc) : DM Arg := do
  if c.isTg l then throw "read of threadgroup memory before it is written"
  match c.fixedByte l with
  | some v => pure (.imm v)
  | none => match equivCanonIdx c1 c l.alloc with
    | some idx => dm (·.inputByte { space := l.space, alloc := base + idx, off := l.off })
    | none => throw "read of unmapped non-fixed allocation in equivalence check"

def finalByteWith (init : Loc → DM Arg) (res : GRes) (l : Loc) : DM Arg :=
  match res.mem.get? l with | some a => pure a | none => init l

def equivReqsPart (c1 : Ctx) (base : Nat) : DM (Array Arg × Nat) := do
  let E : Env := { c1.env with allocOf := c1.allocOf, byte := fun _ l => equivInitByte c1 c1 base l }
  let reqs ← c1.spec.requires.toList.mapM (elabCond { E with final := false })
  pure (reqs.toArray, (← get).nodes.size)

def groupsFromWith (c : Ctx) (L : Launch) (init : Loc → DM Arg) : Nat → Nat → GRes → Array Fp → DM (GRes × Array Fp)
  | 0, _, r, fps => pure (r, fps)
  | n + 1, g, r, fps => do
    let ths ← match c.groupThreads g with | .ok ths => pure ths | .error e => throw e
    let r' ← runFrom c.code L init L.maxIntervals 0 ths (dropTg c.isTg r.mem) r.obls {} false
    groupsFromWith c L init n (g + 1)
      { r' with intervals := r.intervals + r'.intervals, stuck := r.stuck || r'.stuck, usedColl := r.usedColl || r'.usedColl } (fps.push r'.fp)

def symLaunchWith (c : Ctx) (init : Loc → DM Arg) : DM GRes := do
  if c.cap = 0 then throw "no step budget"
  unless c.sizes.toList.all (·.2 ≤ 2 ^ 63) do throw "an allocation of 2^63 bytes or more"
  let L : Launch := { sizes := c.sizes, cap := c.cap, maxVisits := c.maxUnroll }
  if c.groups.size > 1 && (c.hasBarrier || !c.setup.tgAllocs.isEmpty) then
    let (res, fps) ← groupsFromWith c L init c.groups.size 0 { mem := {}, obls := #[], intervals := 0 } #[]
    let robs ← c.crossRaceCheck fps
    pure { res with obls := res.obls ++ robs }
  else
    let initThs ← match c.symThreads with | .ok ths => pure ths | .error e => throw e
    let res ← runGroup c.code L init initThs
    if c.groups.size != 1 && (res.intervals != 1 || res.usedColl) then throw "threadgroups that wait at barriers or collectives"
    pure res

def symEquivM (c1 c2 : Ctx) (uncompared : List String := []) : DM EquivSym := do
  unless equivLayoutOK c1 c2 do throw "kernels have incompatible memory layouts (spec buffer bindings differ)"
  let base := equivCanonBase c1 c2
  let init1 := equivInitByte c1 c1 base; let init2 := equivInitByte c1 c2 base
  let (reqs, nReq) ← equivReqsPart c1 base
  let specDag ← get
  let res1 ← symLaunchWith c1 init1; let res2 ← symLaunchWith c2 init2
  let outPairs := equivPairs c1 c2 uncompared res1 res2
  let eqs ← outPairs.toList.mapM fun (l1, l2) => do dm (·.eq 8 (← finalByteWith init1 res1 l1) (← finalByteWith init2 res2 l2))
  let pre ← dm (·.all reqs.toList)
  let oblList := res1.obls.toList.map (·.1) ++ res2.obls.toList.map (·.1)
  let concl ← dm (·.and1 (← dm (·.all oblList)) (← dm (·.all eqs)))
  let goal ← dm (·.imp pre concl)
  let sliceGoals ← (oblList ++ eqs).mapM (fun g => dm (·.imp pre g))
  let lbl1 := (List.range res1.obls.size).map fun i => s!"kernel1 obligation[{i}]: {res1.obls[i]!.2}"
  let lbl2 := (List.range res2.obls.size).map fun i => s!"kernel2 obligation[{i}]: {res2.obls[i]!.2}"
  let lblEq := (List.range outPairs.size).map fun i =>
    let (l1, _) := outPairs[i]!
    let bname := match findBufByAlloc c1 l1.alloc with | some (b, _, _) => b.name | none => s!"alloc {l1.alloc}"
    s!"equiv[{i}]: {bname} byte {l1.off}"
  pure { dag := default, res1, res2, reqs, outLocs := outPairs.map Prod.fst, outPairs,
         emptyWrites := outPairs.isEmpty, asymmetricEmptyWrites := res1.mem.isEmpty != res2.mem.isEmpty,
         canonBase := base, uncompared, goal, sliceGoals := sliceGoals.toArray,
         sliceLabels := (lbl1 ++ lbl2 ++ lblEq).toArray, specDag, nReq }

def symEquiv (c1 c2 : Ctx) (uncompared : List String := []) : Except String EquivSym :=
  match (symEquivM c1 c2 uncompared).run default with
  | .ok (s, d) => .ok { s with dag := d }
  | .error e => .error e

def proveEquivHeaderOK (s : EquivSym) : Bool :=
  s.dag.wfB && s.dag.inputs.toList.all (fun (_, l) => decide (s.canonBase ≤ l.alloc))

def proveEquivOKSym (s : EquivSym) (proof : Array Std.Tactic.BVDecide.LRAT.IntAction) : Bool :=
  proveEquivHeaderOK s && checkGoalArg s.dag.nodes s.goal proof

def proveEquivOKSliced (s : EquivSym) (proofs : Array (Array Std.Tactic.BVDecide.LRAT.IntAction)) : Bool :=
  proveEquivHeaderOK s && proofs.size == s.sliceGoals.size &&
    (List.range s.sliceGoals.size).all fun k => checkGoalArg s.dag.nodes s.sliceGoals[k]! proofs[k]!

inductive EquivRegionKind where
  | lratBounded | affineSemiring | affineChunks | pingPong | pingPongUnrolled2 | iterBijection
  deriving Repr, BEq, DecidableEq

structure EquivSegmentPlan where
  prefixSym : EquivSym
  regionKind : EquivRegionKind
  contSym : EquivSym

end AIRLean.Prove
