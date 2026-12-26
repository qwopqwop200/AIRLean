import AIRLean.Prove.Run

/-! Runtime redundant-barrier checker (`RedundantBarrierDefs`). -/

namespace AIRLean.Prove.RedundantBarrier
open AIRLean.Sem
open AIRLean.Sem.Group (Loc)
open AIRLean.Symb (Arg)
open AIRLean.Prove (DM Dag TSum mergeCondMap raceCheck)

structure ThreadFp where
  reads : List Group.Loc := []
  writes : List Group.Loc := []
  regions : List (Nat × Nat) := []
  writeRegions : List (Nat × Nat) := []
  deriving BEq, Repr, Inhabited, DecidableEq

abbrev IntervalFp := Array ThreadFp

def mergeThreadFp (a b : ThreadFp) : ThreadFp :=
  { reads := a.reads ++ b.reads, writes := a.writes ++ b.writes, regions := a.regions ++ b.regions, writeRegions := a.writeRegions ++ b.writeRegions }

def mergeIntervalFp (e1 e2 : IntervalFp) : IntervalFp :=
  Array.ofFn fun (i : Fin (min e1.size e2.size)) =>
    mergeThreadFp (e1[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.min_le_left _ _))) (e2[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.min_le_right _ _)))

def writesDisjointFromB (a b : ThreadFp) : Bool :=
  (a.writes.all fun w =>
    !(b.reads.any (· == w)) && !(b.writes.any (· == w)) &&
    !(b.regions.any fun (sp, al) => sp == w.space && al == w.alloc) &&
    !(b.writeRegions.any fun (sp, al) => sp == w.space && al == w.alloc)) &&
  (a.writeRegions.all fun (sp, al) =>
    !(b.reads.any fun r => r.space == sp && r.alloc == al) &&
    !(b.writes.any fun w2 => w2.space == sp && w2.alloc == al) &&
    !(b.regions.any fun (sp2, al2) => sp2 == sp && al2 == al) &&
    !(b.writeRegions.any fun (sp2, al2) => sp2 == sp && al2 == al))

def pairDisjointB (a b : ThreadFp) : Bool := writesDisjointFromB a b && writesDisjointFromB b a

def intervalRaceFreeB (e : IntervalFp) : Bool :=
  (List.range e.size).all fun i =>
    (List.range (e.size - (i + 1))).all fun d =>
      let j := i + 1 + d
      if h : i < e.size ∧ j < e.size then pairDisjointB (e[i]'h.1) (e[j]'h.2) else true

def barrierRedundantB (e1 e2 : IntervalFp) : Bool := e1.size == e2.size && intervalRaceFreeB (mergeIntervalFp e1 e2)

def ThreadFp.filterSpace (inSpace : Nat → Bool) (fp : ThreadFp) : ThreadFp :=
  { reads := fp.reads.filter fun l => inSpace l.space, writes := fp.writes.filter fun l => inSpace l.space,
    regions := fp.regions.filter fun p => inSpace p.1, writeRegions := fp.writeRegions.filter fun p => inSpace p.1 }

def IntervalFp.filterSpace (inSpace : Nat → Bool) (e : IntervalFp) : IntervalFp := e.map (ThreadFp.filterSpace inSpace)

def memFlagsMatchSpace (memFlags space : Nat) : Bool := (space == 1 && (memFlags &&& 1) != 0) || (space == 3 && (memFlags &&& 2) != 0)

def barrierRedundantForSpaceB (inSpace : Nat → Bool) (e1 e2 : IntervalFp) : Bool :=
  barrierRedundantB (e1.filterSpace inSpace) (e2.filterSpace inSpace)

def mergeTSum (a b : TSum) : DM TSum := do
  let reads := b.reads.fold (·.insert ·) a.reads
  let wset := b.wset.fold (·.insert ·) a.wset
  let wcond ← mergeCondMap b.wset.toList b.wcond a.wcond
  let rcond ← mergeCondMap b.reads.toList b.rcond a.rcond
  pure { b with writes := a.writes ++ b.writes, reads, wset, wcond, rcond, regions := a.regions ++ b.regions, obls := a.obls ++ b.obls }

def barrierRedundantObls (ts1 ts2 : Array TSum) : DM (Array (Arg × String)) := do
  if ts1.size != ts2.size then throw s!"redundant-barrier check: interval thread count mismatch ({ts1.size} vs {ts2.size})"
  raceCheck (← (List.range ts1.size).foldlM (fun acc i => do pure (acc.push (← mergeTSum ts1[i]! ts2[i]!))) #[])

end AIRLean.Prove.RedundantBarrier
