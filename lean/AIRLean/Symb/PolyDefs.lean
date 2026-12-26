/-!
# Runtime polynomial definitions over bit vectors (`Symb/PolyDefs.lean`)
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

def Poly.combine (w : Nat) : Poly → Poly
  | [] => []
  | m :: ms => match Poly.combine w ms with
    | n :: ns => if m.2 = n.2 then ((m.1 + n.1) % 2 ^ w, m.2) :: ns else m :: n :: ns
    | [] => [m]

def Poly.norm (w : Nat) (p : Poly) : Poly :=
  let p := (p.map fun m => (m.1 % 2 ^ w, m.2.mergeSort)).mergeSort fun m n => decide (m.2 < n.2) || m.2 == n.2
  (Poly.combine w p).filter fun m => m.1 % 2 ^ w != 0

end AIRLean.Symb
