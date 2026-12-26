import AIRLean.Fuzz.BoundsDefs

/-!
# Runtime underflow allowance definitions (`Fuzz/FlushDefs`)
-/

namespace AIRLean.Fuzz

def powUp (b : Rat) (n : Nat) : Rat := Nat.repeat (fun g => up 64 (g * b)) n 1
def gUp (u : Rat) (n : Nat) : Rat :=
  if n - 1 ≤ 1024 then powUp (1 + 2 * u) (n - 1)
  else powUp (powUp (1 + 2 * u) 1024) ((n - 1) / 1024 + 1)

def gU (u : Rat) (n : Nat) : Rat := (1 + 2 * u) ^ (n - 1)
def flushX (n : Nat) (u η ηl G : Rat) : Rat :=
  ((n : Rat) - 1) * u * n * ηl + ((n : Rat) - 1) * η * G + n * ηl

end AIRLean.Fuzz
