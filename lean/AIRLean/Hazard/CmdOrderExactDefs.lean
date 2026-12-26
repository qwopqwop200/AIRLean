import AIRLean.Hazard.CmdOrderFastDefs

/-!
# Runtime hash-set well-formedness check (`Hazard/CmdOrderExactDefs`)

Lightweight `nodupB` / `wfB` predicates decoupled from `AIRLean.Hazard.CmdOrderExact`
so `HazardPairsDefs` and `Cmd.HazardCheck` do not pull the completeness proofs into `airlean-bin`.
-/

namespace AIRLean.CmdOrder.Exact
open Std

/-- `l` has no repeated element (decided with a hash set). -/
def nodupB (l : List Nat) : Bool :=
  (l.foldl (fun (p : HashSet Nat × Bool) x => (p.1.insert x, p.2 && !p.1.contains x)) (∅, true)).2

/-- Command buffer and encoder ids are distinct (`Cmd.HazardCheck` verifies `wfB` before querying). -/
def wfB (t : Trace) : Bool := nodupB (t.cbs.map Prod.fst) && nodupB (t.encs.map Prod.fst)

end AIRLean.CmdOrder.Exact
