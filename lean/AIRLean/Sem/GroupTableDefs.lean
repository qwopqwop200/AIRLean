import AIRLean.Access.AccessGroup
import AIRLean.Sem.Group

/-!
# Runtime access-table helpers for the threadgroup scheduler (`GroupTableDefs`)

Lightweight executable definitions (`Row.toLine`, `tableExclB`) decoupled from the
`GroupSafe` / `GroupSpec` / `Model.Phases` proofs so `Check.Replay` does not pull
the phase-model proof stack into `airlean-bin`.
-/

namespace AIRLean.Sem.Group
open AIRLean.AccessSets

/-- A row as `accesscheck` reads it back. -/
def Row.toLine (r : Row) : Line :=
  { tg := r.tg, ep := r.epoch, space := r.loc.space, store := r.loc.alloc, off := r.loc.off,
    size := r.size, kind := r.kind, val := fun i => (r.val.data[i]?.getD 0).toNat,
    th := r.thread }

/-- `TableExcl` as the replay checks it: no byte of any barrier interval fails `exclB`, with the
table grouped as `accesscheck` groups it. -/
def tableExclB (log : Array Row) : Bool := (bad exclB (ivTable (log.toList.map Row.toLine))).isEmpty

end AIRLean.Sem.Group
