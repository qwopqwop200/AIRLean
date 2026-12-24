import AIRLean.IR.Syntax

/-!
# Runtime atomic memory-ordering predicates (`Check/RelaxedDefs`)

Lightweight `isRel` / `isAcq` predicates decoupled from the RC11 memory-model proofs in
`AIRLean.Check.Relaxed` so `Check.SyncRaceDefs` and `Check.Replay` do not pull `Check.Relaxed`
into `airlean-bin`.
-/

namespace AIRLean.Check.Relaxed

def isRel : IR.Ordering → Bool
  | .release | .acq_rel | .seq_cst => true
  | _ => false

def isAcq : IR.Ordering → Bool
  | .acquire | .acq_rel | .seq_cst => true
  | _ => false

end AIRLean.Check.Relaxed
