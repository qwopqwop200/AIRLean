/-!
# Runtime block-aligned MMA bound (`FormatBoundsDefs`)

Lightweight definition of `AIRLean.FormatBounds.truncBlockDotB` decoupled from the
proof stack in `AIRLean.Bounds.FormatBounds` so `Fuzz.BoundsDefs` does not pull
`FormatBounds` / `KernelBounds` / `FuzzSound` into `airlean-bin`.
-/

namespace AIRLean.FormatBounds

/-- FTZ-safe error bound for a block-aligned truncating MMA dot product of length `K` and block
width `b`: `(K + 2 * ceil(K / b)) * 2 * u * S_hat + K * tau`. -/
def truncBlockDotB (K b : Nat) (u tau S_hat : Rat) : Rat :=
  ((K : Rat) + 2 * (((K + b - 1) / b : Nat) : Rat)) * (2 * u) * S_hat + (K : Rat) * tau

end AIRLean.FormatBounds
