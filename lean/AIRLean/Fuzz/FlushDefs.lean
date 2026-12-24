import AIRLean.Fuzz.BoundsDefs

/-!
# Runtime underflow allowance definitions (`Fuzz/FlushDefs`)

Executable definitions (`powUp`, `gUp`, `gU`, `flushX`) decoupled from the underflow proof
stack in `AIRLean.Fuzz.Flush` so `Fuzz.Check` does not pull `Fuzz.Flush` / `Fuzz.Bounds`
proofs into `airlean-bin`.
-/

namespace AIRLean.Fuzz

/-- `b ^ n` rounded up at every step (to a multiple of `2^-64`): short numbers. -/
def powUp (b : Rat) (n : Nat) : Rat := Nat.repeat (fun g => up 64 (g * b)) n 1

/-- An upper bound of `(1 + 2u)^(n - 1)` in about `2 sqrt n` steps past `1024`: `(1 + 2u)^c`
with `c = 1024`, raised to `⌈(n - 1) / c⌉`. -/
def gUp (u : Rat) (n : Nat) : Rat :=
  if n - 1 ≤ 1024 then powUp (1 + 2 * u) (n - 1)
  else powUp (powUp (1 + 2 * u) 1024) ((n - 1) / 1024 + 1)

/-- `(1 + 2u)^(n - 1)`: the growth of the absolute part over `n` leaves. -/
def gU (u : Rat) (n : Nat) : Rat := (1 + 2 * u) ^ (n - 1)

/-- The absolute part of `totalU`: `(n - 1) u n ηl + (n - 1) η G + n ηl`. -/
def flushX (n : Nat) (u η ηl G : Rat) : Rat :=
  ((n : Rat) - 1) * u * n * ηl + ((n : Rat) - 1) * η * G + n * ηl

end AIRLean.Fuzz
