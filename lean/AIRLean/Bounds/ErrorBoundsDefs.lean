/-!
# Runtime definitions for error-bound helpers (`Bounds/ErrorBoundsDefs`)

Lightweight executable definitions (`ab`, `sq`) decoupled from the error-model proofs in
`AIRLean.Bounds.ErrorBounds` so runtime consumers do not pull the summation/variance/softmax
proof stack into `airlean-bin`.
-/

namespace AIRLean.ErrorBounds

/-- Absolute value (core `Rat.abs` has few lemmas). -/
def ab (x : Rat) : Rat := if x < 0 then -x else x

/-- `Σ (x - c)²`. -/
def sq (c : Rat) (xs : List Rat) : Rat := (xs.map fun x => (x - c) * (x - c)).sum

end AIRLean.ErrorBounds
