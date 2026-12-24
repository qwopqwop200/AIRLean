import AIRLean.Prove.Run

/-!
# Runtime redundant-barrier checker (`Prove/RedundantBarrierDefs`)

Executable definitions for `AIRLean.Prove.RedundantBarrier`, decoupled from `Model.Epoch`
and `Model.Phases` so `VerifiedRewritesDefs` does not pull the phase-model proof stack into
`airlean-bin`.
-/

namespace AIRLean.Prove.RedundantBarrier
open AIRLean.Sem
open AIRLean.Sem.Group (Loc)
open AIRLean.Symb (Arg)
open AIRLean.Prove (DM Dag TSum mergeCondMap raceCheck)

/-- Per-thread concrete memory footprint within one barrier interval: byte-exact `reads` and
`writes`, plus allocations `(space, alloc)` accessed via dynamic/non-constant read offsets
(`regions`) or dynamic/non-constant write offsets (`writeRegions`, failing closed on any cross-thread
read, write, or region overlap in that allocation). -/
structure ThreadFp where
  reads : List Group.Loc := []
  writes : List Group.Loc := []
  regions : List (Nat × Nat) := []
  writeRegions : List (Nat × Nat) := []
  deriving BEq, Repr, Inhabited, DecidableEq

/-- Per-thread footprints for all threads in one barrier interval. -/
abbrev IntervalFp := Array ThreadFp

/-- Merge one thread's footprints across two consecutive barrier intervals. -/
def mergeThreadFp (a b : ThreadFp) : ThreadFp :=
  { reads := a.reads ++ b.reads
    writes := a.writes ++ b.writes
    regions := a.regions ++ b.regions
    writeRegions := a.writeRegions ++ b.writeRegions }

/-- Merge two consecutive barrier intervals pointwise per thread. -/
def mergeIntervalFp (e1 e2 : IntervalFp) : IntervalFp :=
  Array.ofFn fun (i : Fin (min e1.size e2.size)) =>
    mergeThreadFp
      (e1[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.min_le_left _ _)))
      (e2[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.min_le_right _ _)))

/-- One-sided conflict check: no byte written by `a` (directly in `a.writes` or dynamically in
`a.writeRegions`) is read, written, or covered by a dynamic read/write region of `b`. -/
def writesDisjointFromB (a b : ThreadFp) : Bool :=
  (a.writes.all fun w =>
    !(b.reads.any fun r => r == w) &&
    !(b.writes.any fun w2 => w2 == w) &&
    !(b.regions.any fun (sp, al) => sp == w.space && al == w.alloc) &&
    !(b.writeRegions.any fun (sp, al) => sp == w.space && al == w.alloc)) &&
  (a.writeRegions.all fun (sp, al) =>
    !(b.reads.any fun r => r.space == sp && r.alloc == al) &&
    !(b.writes.any fun w2 => w2.space == sp && w2.alloc == al) &&
    !(b.regions.any fun (sp2, al2) => sp2 == sp && al2 == al) &&
    !(b.writeRegions.any fun (sp2, al2) => sp2 == sp && al2 == al))

/-- Symmetric cross-thread disjointness check: no byte written by `a` (exact or dynamic
`writeRegions`) appears in `b.reads`, `b.writes`, `b.regions`, or `b.writeRegions`, and
symmetrically for `b` against `a`. -/
def pairDisjointB (a b : ThreadFp) : Bool :=
  writesDisjointFromB a b && writesDisjointFromB b a

/-- Every ordered pair of distinct threads `i < j < e.size` in interval `e` satisfies
`pairDisjointB e[i] e[j]`. -/
def intervalRaceFreeB (e : IntervalFp) : Bool :=
  (List.range e.size).all fun i =>
    (List.range (e.size - (i + 1))).all fun d =>
      let j := i + 1 + d
      if h : i < e.size ∧ j < e.size then
        pairDisjointB (e[i]'h.1) (e[j]'h.2)
      else
        true

/-- A barrier separating consecutive intervals `(e1, e2)` is redundant when both intervals have
the same thread count and their pointwise merged interval is race-free. -/
def barrierRedundantB (e1 e2 : IntervalFp) : Bool :=
  e1.size == e2.size && intervalRaceFreeB (mergeIntervalFp e1 e2)

/-- Filter a `ThreadFp` to accesses belonging to address spaces satisfying `inSpace`. -/
def ThreadFp.filterSpace (inSpace : Nat → Bool) (fp : ThreadFp) : ThreadFp :=
  { reads := fp.reads.filter fun l => inSpace l.space
    writes := fp.writes.filter fun l => inSpace l.space
    regions := fp.regions.filter fun p => inSpace p.1
    writeRegions := fp.writeRegions.filter fun p => inSpace p.1 }

/-- Filter an `IntervalFp` to accesses belonging to address spaces satisfying `inSpace`. -/
def IntervalFp.filterSpace (inSpace : Nat → Bool) (e : IntervalFp) : IntervalFp :=
  e.map (ThreadFp.filterSpace inSpace)

/-- Standard Metal `mem_flags` to AIR address-space predicate:
bit 0 (`mem_device = 1`) selects address space 1; bit 1 (`mem_threadgroup = 2`) selects address space 3. -/
def memFlagsMatchSpace (memFlags space : Nat) : Bool :=
  (space == 1 && (memFlags &&& 1) != 0) || (space == 3 && (memFlags &&& 2) != 0)

/-- Per-address-space redundant-barrier check: checks whether merging `(e1, e2)` is conflict-free
on all address spaces matching `inSpace` (e.g., `memFlagsMatchSpace 2` for `mem_threadgroup`,
`memFlagsMatchSpace 1` for `mem_device`, or `fun _ => true` for all spaces). -/
def barrierRedundantForSpaceB (inSpace : Nat → Bool) (e1 e2 : IntervalFp) : Bool :=
  barrierRedundantB (e1.filterSpace inSpace) (e2.filterSpace inSpace)

/-- Merge one thread's symbolic summaries across two consecutive barrier intervals:
unions `reads`, `wset`, `writes`, `regions`, and `obls`, and ORs per-byte symbolic guards
`rcond` and `wcond`. -/
def mergeTSum (a b : TSum) : DM TSum := do
  let reads := b.reads.fold (·.insert ·) a.reads
  let wset := b.wset.fold (·.insert ·) a.wset
  let wcond ← mergeCondMap b.wset.toList b.wcond a.wcond
  let rcond ← mergeCondMap b.reads.toList b.rcond a.rcond
  pure { b with
    writes := a.writes ++ b.writes
    reads, wset, wcond, rcond
    regions := a.regions ++ b.regions
    obls := a.obls ++ b.obls }

/-- Build symbolic `Dag` non-overlap obligations proving that the barrier separating two
consecutive intervals `(ts1, ts2)` is redundant. Merges each thread's symbolic summary
(`reads`/`wset`/`regions` unioned, `rcond`/`wcond` OR-ed) and delegates directly to
`Prove.raceCheck` (`Run.lean`). Fails closed (throws) on thread-count mismatch or any
unconditional cross-thread conflict in the merged interval. -/
def barrierRedundantObls (ts1 ts2 : Array TSum) : DM (Array (Arg × String)) := do
  if ts1.size != ts2.size then
    throw s!"redundant-barrier check: interval thread count mismatch ({ts1.size} vs {ts2.size})"
  let merged ← (List.range ts1.size).foldlM (fun acc i => do
    let m ← mergeTSum ts1[i]! ts2[i]!
    pure (acc.push m)) #[]
  raceCheck merged

end AIRLean.Prove.RedundantBarrier
