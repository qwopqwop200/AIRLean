import AIRLean.Bounds.FormatBoundsDefs
import AIRLean.Fuzz.NumDefs

/-!
# Runtime fuzz error-bound definitions (`Fuzz/BoundsDefs`)

Executable definitions for `AIRLean.Fuzz.{dotB, sumB, meanB, addmmB, maskedB, qmmCoef, qmmB,
truncBlockDotB, elemLibBound}`, decoupled from `Bounds.FuzzSound`, `Bounds.KernelBounds`, and
`Bounds.FormatBounds` so `Cmd.FuzzCheck` does not pull their proof stacks into `airlean-bin`.
-/

namespace AIRLean.Fuzz
open AIRLean.ErrorBounds

/-- `FormatBounds.dot_any`: a dot product of length `K`, accumulator unit `u`. -/
def dotB (K : Nat) (u A : Rat) : Rat := ((K + 2) * u + ((K : Rat) - 1) * u * u) * A

/-- `ErrorBounds.sum_python`: a sum of `n` terms. -/
def sumB (n : Nat) (u A : Rat) : Rat := (n + 2) * u * A

/-- The mean of `n` terms: `mean_bound` (the sum and its division) and one more rounding. -/
def meanB (n : Nat) (u A : Rat) : Rat := ((n + 2) * u + ((n : Rat) - 1) * u * u) * A / n

/-- `KernelBounds.addmm_bound`: `α (A B) + β C` with the dot product within `E` of exact
(`dot_bound`), relative errors `k = (1 + u)³ - 1` on each side, the sum's and the output's
roundings; `s` bounds `|α (A B) + β C|`. -/
def addmmB (K : Nat) (u A al be c s : Rat) : Rat :=
  let k := (1 + u) ^ 3 - 1
  let E := (K * u + ((K : Rat) - 1) * u * u) * A
  let e := ab al * (E + k * (A + E)) + k * ab be * ab c
  let e := e + u * (s + e)
  e + u * (s + e)

/-- Masked products (`block_masked_mm`): leaf error `w = (1 + u)³ - 1` (`ErrorBounds.total`),
then the output mask's product and the output rounding (`round_out` twice). -/
def maskedB (K : Nat) (u A : Rat) : Rat :=
  let w := (1 + u) ^ 3 - 1
  let e := ((K : Rat) - 1) * u * (1 + w) + w
  let e := e + u * (1 + e)
  (e + u * (1 + e)) * A

/-- `affine_chunk` for a chunk of `m` terms sharing a scale (relative `g`),
`tree_abs` over the other chunks and `round_out` (`Bounds/Fuzz.lean`). -/
def qmmCoef (K m : Nat) (u : Rat) : Rat :=
  let g := ((m * u + ((m : Rat) - 1) * u * u) * (1 + u) + u) * (1 + u) + u
  let t := ((K : Rat) - m) * u * (1 + g) + g
  t + u * (1 + t)

/-- The largest `qmmCoef K m u` over the chunk lengths `1 ≤ m ≤ K`: the check does not take the
group layout from the fuzzer. -/
def qmmB (K : Nat) (u A : Rat) : Rat :=
  ((List.range K).foldl (fun acc m => max acc (qmmCoef K (m + 1) u)) (qmmCoef K 1 u)) * A

/-- FTZ-safe error bound for a block-aligned truncating MMA dot product of length `K` and block
width `b`: `(K + 2 * ceil(K / b)) * 2 * u * S_hat + K * tau`. -/
abbrev truncBlockDotB (K b : Nat) (u tau S_hat : Rat) : Rat :=
  FormatBounds.truncBlockDotB K b u tau S_hat

/-- Input-magnitude-aware library error envelope `LIB_f(z)` for transcendental and activation ops
(`exp`, `ex2`, `gelu`, `sigmoid`): accounts for argument-scaling error `O(u * |z| * |y|)` and an
FTZ-safe floor `max(tau, 2^-96)`. Returns `none` for ops without a specialized `LIB_f(z)` rule. -/
def elemLibBound (op : String) (u tau ulpY z yMag : Rat) : Option Rat :=
  let floor96 := max tau (pow2 (-96))
  match op with
  | "exp" => some (max (128 * ulpY) ((4 + 4 * ab z) * u * yMag) + floor96)
  | "ex2" => some (max (64 * ulpY) ((4 + 2 * ab z) * u * yMag) + floor96)
  | "gelu" => some (8 * u * ab z + 8 * u * yMag + tau)
  | "sigmoid" => some (max (16 * ulpY) ((4 + 4 * ab z) * u * yMag) + floor96)
  | _ => none

end AIRLean.Fuzz
