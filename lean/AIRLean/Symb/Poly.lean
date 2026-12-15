/-!
# Polynomials over bit vectors

A polynomial at width `w` is a list of monomials `(c, [j1, ..., jn])`, the value
`c * x_j1 * ... * x_jn` in `BitVec w`, where `x_j` is the value of atom `j` (`Poly.eval`). The
simplifier (`Symb/Simp.lean`) gives each `add`, `sub`, `mul` and `neg` node the polynomial of
its operands and merges nodes with equal polynomials, so that identities such as
`(x + 1) * y = x * y + y`, which the bit-blasted SAT problem cannot do in reasonable time for
32-bit unknowns, are decided before bit-blasting.

`Poly.norm` sorts the atoms of each monomial and the monomials, adds the coefficients of equal
monomials and drops zero coefficients, so equal polynomials (in the commutative ring
`BitVec w`) get equal normal forms. Only that the operations keep the value is proved
(`eval_add`, `eval_neg`, `eval_mul`, `eval_norm`); canonicity is needed only to find equal nodes.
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

/-! ## The operations keep the value -/

section
variable {w : Nat} (x : Nat → BitVec w)

theorem mul_left_comm' (a b c : BitVec w) : a * (b * c) = b * (a * c) := by
  rw [← BitVec.mul_assoc, BitVec.mul_comm a b, BitVec.mul_assoc]

theorem add_left_comm' (a b c : BitVec w) : a + (b + c) = b + (a + c) := by
  rw [← BitVec.add_assoc, BitVec.add_comm a b, BitVec.add_assoc]

theorem ofNat_mod (c : Nat) : BitVec.ofNat w (c % 2 ^ w) = BitVec.ofNat w c := by
  apply BitVec.eq_of_toNat_eq; simp

theorem Poly.eval_nil : Poly.eval x [] = 0#w := rfl

theorem Poly.eval_cons (m : Mono) (p : Poly) : Poly.eval x (m :: p) = m.eval x + Poly.eval x p := rfl

theorem Poly.eval_append (p q : Poly) : Poly.eval x (p ++ q) = Poly.eval x p + Poly.eval x q := by
  induction p with
  | nil => simp [Poly.eval]
  | cons m p ih => rw [List.cons_append, eval_cons, eval_cons, ih, BitVec.add_assoc]

theorem Poly.eval_const (c : Nat) : Poly.eval x (Poly.const w c) = BitVec.ofNat w c := by
  simp [Poly.eval, Poly.const, Mono.eval, ofNat_mod]

theorem Poly.eval_atom (j : Nat) : Poly.eval x (Poly.atom j) = x j := by
  simp [Poly.eval, Poly.atom, Mono.eval]

theorem ofNat_neg_mod (c : Nat) : BitVec.ofNat w (2 ^ w - c % 2 ^ w) = -BitVec.ofNat w c := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_neg]

theorem Poly.eval_neg (p : Poly) : Poly.eval x (Poly.neg w p) = -Poly.eval x p := by
  induction p with
  | nil => simp [Poly.eval, Poly.neg]
  | cons m p ih =>
    simp only [Poly.neg, List.map_cons] at ih ⊢
    rw [eval_cons, eval_cons, ih, BitVec.neg_add]
    simp [Mono.eval, ofNat_neg_mod, BitVec.neg_mul, BitVec.sub_eq_add_neg]

theorem prod_append (a b : List Nat) :
    (a ++ b).foldr (fun j acc => x j * acc) 1#w =
      a.foldr (fun j acc => x j * acc) 1#w * b.foldr (fun j acc => x j * acc) 1#w := by
  induction a with
  | nil => simp
  | cons j a ih => simp [ih, BitVec.mul_assoc]

theorem Mono.eval_mul (m n : Mono) :
    Mono.eval x (m.1 * n.1, m.2 ++ n.2) = m.eval x * n.eval x := by
  simp only [Mono.eval, BitVec.ofNat_mul, prod_append]
  rw [BitVec.mul_assoc, BitVec.mul_assoc, mul_left_comm' (m.2.foldr (fun j a => x j * a) 1#w)]

theorem Poly.eval_map_mul (m : Mono) (q : Poly) :
    Poly.eval x (q.map fun n => (m.1 * n.1, m.2 ++ n.2)) = m.eval x * Poly.eval x q := by
  induction q with
  | nil => simp [Poly.eval]
  | cons n q ih => simp only [List.map_cons, eval_cons, Mono.eval_mul, ih, BitVec.mul_add]

theorem Poly.eval_mul (p q : Poly) : Poly.eval x (Poly.mul p q) = Poly.eval x p * Poly.eval x q := by
  induction p with
  | nil => simp [Poly.mul, Poly.eval]
  | cons m p ih =>
    simp only [Poly.mul, List.flatMap_cons] at ih ⊢
    rw [eval_append, ih, eval_cons, BitVec.add_mul, eval_map_mul]

theorem Poly.eval_combine (p : Poly) : Poly.eval x (Poly.combine w p) = Poly.eval x p := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    simp only [Poly.combine]
    split
    · next n ns h =>
      rw [h] at ih
      split
      · next he =>
        rw [eval_cons, eval_cons, ← ih, eval_cons, ← BitVec.add_assoc]
        congr 1
        simp only [Mono.eval, ofNat_mod, BitVec.ofNat_add, BitVec.add_mul, he]
      · rw [eval_cons x m p, ← ih]; rfl
    · next h => rw [h] at ih; rw [eval_cons, eval_cons, ← ih]

theorem Poly.eval_filter (p : Poly) :
    Poly.eval x (p.filter fun m => m.1 % 2 ^ w != 0) = Poly.eval x p := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    simp only [List.filter_cons]
    split
    · rw [eval_cons, eval_cons, ih]
    · next h =>
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h
      have : m.eval x = 0#w := by
        simp only [Mono.eval, ← ofNat_mod m.1, h]; simp
      rw [ih, eval_cons, this, BitVec.zero_add]

theorem Poly.eval_norm (p : Poly) : Poly.eval x (Poly.norm w p) = Poly.eval x p := by
  simp only [Poly.norm]
  rw [eval_filter, eval_combine, Poly.eval,
    (List.mergeSort_perm _ _).foldr_eq' (f := fun m acc => Mono.eval x m + acc)
      (fun a _ b _ z => add_left_comm' _ _ _)]
  induction p with
  | nil => rfl
  | cons m p ih =>
    simp only [List.map_cons, List.foldr_cons] at ih ⊢
    rw [ih]
    congr 1
    simp only [Mono.eval, ofNat_mod]
    rw [(List.mergeSort_perm _ _).foldr_eq' (f := fun j a => x j * a)
      (fun a _ b _ z => mul_left_comm' _ _ _)]

end

end AIRLean.Symb
