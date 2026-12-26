/-!
# Runtime polynomial definitions over bit vectors (`Symb/PolyDefs.lean`)

Runtime definitions for `Mono`, `Poly`, evaluation (`Mono.eval`, `Poly.eval`), arithmetic
(`Poly.const`, `Poly.atom`, `Poly.neg`, `Poly.mul`), and normalisation (`Poly.combine`,
`Poly.norm`), decoupled from the soundness proofs in `AIRLean.Symb.Poly`.
-/

namespace AIRLean.Symb

abbrev Mono := Nat × List Nat
abbrev Poly := List Mono

def Mono.eval {w : Nat} (x : Nat → BitVec w) (m : Mono) : BitVec w :=
  BitVec.ofNat w m.1 * m.2.foldr (fun j a => x j * a) 1#w

def Poly.eval {w : Nat} (x : Nat → BitVec w) (p : Poly) : BitVec w :=
  p.foldr (fun m acc => m.eval x + acc) 0#w

def Poly.const (w c : Nat) : Poly := [(c % 2 ^ w, [])]

def Poly.atom (j : Nat) : Poly := [(1, [j])]

def Poly.neg (w : Nat) (p : Poly) : Poly := p.map fun m => (2 ^ w - m.1 % 2 ^ w, m.2)

def Poly.mul (p q : Poly) : Poly := p.flatMap fun m => q.map fun n => (m.1 * n.1, m.2 ++ n.2)

/-- Adds the coefficients of equal neighbouring monomials. -/
def Poly.combine (w : Nat) : Poly → Poly
  | [] => []
  | m :: ms =>
    match Poly.combine w ms with
    | n :: ns => if m.2 = n.2 then ((m.1 + n.1) % 2 ^ w, m.2) :: ns else m :: n :: ns
    | [] => [m]

def Poly.norm (w : Nat) (p : Poly) : Poly :=
  let p := p.map fun m => (m.1 % 2 ^ w, m.2.mergeSort)
  let p := p.mergeSort fun m n => decide (m.2 < n.2) || m.2 == n.2
  (Poly.combine w p).filter fun m => m.1 % 2 ^ w != 0

end AIRLean.Symb
