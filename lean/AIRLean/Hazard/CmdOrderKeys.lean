import AIRLean.Hazard.CmdOrderFastDefs

/-!
# Trace key-uniqueness checks (`CmdOrderKeys`)

Lightweight runtime key-uniqueness predicates shared by `Cmd.HazardCheck`, `HeapAlias`,
`Rec.DeciderCert`, `CmdOrderFastComplete`, and `CmdOrderExact` without pulling the
completeness proofs into `airlean-bin`.
-/

namespace AIRLean.CmdOrder

/-- Command buffer and encoder ids are not repeated (true of `hazard.Trace`'s dicts). -/
def KeysUnique (t : Trace) : Prop :=
  (t.cbs.map Prod.fst).Nodup ∧ (t.encs.map Prod.fst).Nodup

/-- Strictly increasing. -/
def ascB : List Nat → Bool
  | a :: b :: l => decide (a < b) && ascB (b :: l)
  | _ => true

/-- No id twice (sorting, so linear-logarithmic). -/
def nodupB (l : List Nat) : Bool := ascB (l.mergeSort fun a b => decide (a ≤ b))

/-- The check of `KeysUnique` `hazardcheck` makes. -/
def keysUniqueB (t : Trace) : Bool := nodupB (t.cbs.map Prod.fst) && nodupB (t.encs.map Prod.fst)

end AIRLean.CmdOrder
