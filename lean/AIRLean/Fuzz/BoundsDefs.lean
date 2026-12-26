import AIRLean.Bounds.FormatBoundsDefs
import AIRLean.Fuzz.NumDefs

/-!
# Runtime fuzz error-bound definitions (`Fuzz/BoundsDefs`)
-/

namespace AIRLean.Fuzz
open AIRLean.ErrorBounds

def dotB (K : Nat) (u A : Rat) : Rat := ((K + 2) * u + ((K : Rat) - 1) * u * u) * A
def sumB (n : Nat) (u A : Rat) : Rat := (n + 2) * u * A
def meanB (n : Nat) (u A : Rat) : Rat := ((n + 2) * u + ((n : Rat) - 1) * u * u) * A / n
def addmmB (K : Nat) (u A al be c s : Rat) : Rat :=
  let k := (1 + u) ^ 3 - 1; let E := (K * u + ((K : Rat) - 1) * u * u) * A
  let e := ab al * (E + k * (A + E)) + k * ab be * ab c
  let e := e + u * (s + e); e + u * (s + e)

def maskedB (K : Nat) (u A : Rat) : Rat :=
  let w := (1 + u) ^ 3 - 1; let e := ((K : Rat) - 1) * u * (1 + w) + w
  let e := e + u * (1 + e); (e + u * (1 + e)) * A

def qmmCoef (K m : Nat) (u : Rat) : Rat :=
  let g := ((m * u + ((m : Rat) - 1) * u * u) * (1 + u) + u) * (1 + u) + u
  let t := ((K : Rat) - m) * u * (1 + g) + g; t + u * (1 + t)

def qmmB (K : Nat) (u A : Rat) : Rat :=
  ((List.range K).foldl (fun acc m => max acc (qmmCoef K (m + 1) u)) (qmmCoef K 1 u)) * A

abbrev truncBlockDotB (K b : Nat) (u tau S_hat : Rat) : Rat := FormatBounds.truncBlockDotB K b u tau S_hat

def elemLibBound (op : String) (u tau ulpY z yMag : Rat) : Option Rat :=
  let f96 := max tau (pow2 (-96))
  match op with
  | "exp" => some (max (128 * ulpY) ((4 + 4 * ab z) * u * yMag) + f96)
  | "ex2" => some (max (64 * ulpY) ((4 + 2 * ab z) * u * yMag) + f96)
  | "gelu" => some (8 * u * ab z + 8 * u * yMag + tau)
  | "sigmoid" => some (max (16 * ulpY) ((4 + 4 * ab z) * u * yMag) + f96)
  | _ => none

end AIRLean.Fuzz
