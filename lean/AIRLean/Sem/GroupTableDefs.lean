import AIRLean.Access.AccessGroup
import AIRLean.Sem.Group

/-!
# Runtime access-table helpers (`GroupTableDefs`)
-/

namespace AIRLean.Sem.Group
open AIRLean.AccessSets

def Row.toLine (r : Row) : Line :=
  { tg := r.tg, ep := r.epoch, space := r.loc.space, store := r.loc.alloc, off := r.loc.off,
    size := r.size, kind := r.kind, val := fun i => (r.val.data[i]?.getD 0).toNat, th := r.thread }

def tableExclB (log : Array Row) : Bool := (bad exclB (ivTable (log.toList.map Row.toLine))).isEmpty

end AIRLean.Sem.Group
