import AIRLean.Rec.Trace

/-!
# The launches of a recording and their grids

For the coverage block (`lean/Cmd/CoverageCheck.lean`): every dispatch line of a recording in file order (not the indirect commands not known to have
run, `icbRan`),
with its key (pid, epoch, seq), the number of threadgroups in its grid
(`Dispatch.threadgroups_per_grid`, multiplied as Python's _tg_total did) and whether the
recorder kept no snapshots of it (`skipped`, any value Python takes as true). The lines are read
without their snapshots; a recording with an indirect dispatch, whose grid may come from a GPU
copy (`airlean/record/reader.py` `apply_gpu_snapshots`), is read whole by `Recording.forDispatches` instead.
Nothing here is proved: `tests/lean/test_lean_rec_read.py` compares it with `iter_dispatches`.
-/

namespace AIRLean.Rec
open Lean

/-- One launch: key, threadgroups in its grid, recorded without snapshots. -/
abbrev Launch := (Nat × Nat × Nat) × Nat × Bool

/-- The threadgroups of a launch (`Dispatch.threadgroups_per_grid`, then Python's former _tg_total:
the product of the first three axes, missing ones 1). -/
def tgTotal (kind : String) (grid tpt : Array Nat) : Nat :=
  let tgs := if kind == "threadgroups" then grid
    else (grid.zip tpt).map fun (g, t) => if t == 0 then 0 else (g + t - 1) / t
  ((tgs.toList ++ [1, 1, 1]).take 3).foldl (· * ·) 1

/-- A dispatch line read without its bindings (`Recording.parseDispatch`'s defaults): whether
it may need `Recording.open` (unresolved indirect or encode-resolved indirect subject to
commit-time invalidation) and its launch. -/
def lineLaunch (w : String) (o : Json) : Except String (Bool × Launch) := do
  let origin ← strD w o "origin" ""
  if (get? o "kernel").isNone then throw s!"{w}: not a dispatch: no kernel"
  let _ ← asStr w "kernel" ((get? o "kernel").getD .null)
  let nats k := do if (get? o k).isSome then (← arrD w o k).mapM (asNat w k) else pure #[1, 1, 1]
  let kind ← strD w o "dispatch_kind" "threadgroups"
  let key := (← natD w o "pid" (pidOfOrigin origin), ← natD w o "epoch" 0, ← natD w o "seq" 0)
  let needsFull := kind == "indirect" || (origin.splitOn "indirect(").length > 1
  return (needsFull, key, tgTotal kind (← nats "grid") (← nats "threads_per_threadgroup"),
    truthy (field o "skipped"))

/-- The launches of recording `rec`, in file order. -/
def launches (rec : String) : IO (Array Launch) := do
  let notes ← IO.mkRef #[]
  let ranges ← readIcbRanges rec none notes
  let (ls, indirect) ← forLines rec notes (#[], false) fun (ls, ind) no _ _ o => do
    if !(← lift (icbRan ranges s!"{rec}:{no}" o)) then return (ls, ind)
    let (needsFull, l) ← lift (lineLaunch s!"{rec}:{no}" o)
    return (ls.push l, ind || needsFull)
  if !indirect then return ls
  let r ← Recording.open rec
  let ds ← r.forDispatches #[] fun acc _ _ d => return acc.push (d.key, tgTotal d.dispatchKind d.grid d.tpt)
  return (ds.zip ls).map fun ((k, n), l) => (k, n, l.2.2)

end AIRLean.Rec
