import AIRLean.Prove.IdealReal
import AIRLean.Prove.RealBridgeDefs

/-!
# Exponential-Field Normalization, `Dag → ExpRealExpr` Atom Abstraction, and Schwartz-Zippel Oracle (`RealBridge`)

Extends AIRLean's strictly opt-in `EquivTier.idealReal` tier (`AIRLean.Prove.IdealReal`) with:

1. **`ExpRealExpr` & `ExpPoly` (`ExpField` normalizer)**:
   * Extends algebraic `RealExpr` with `exp`, `exp2`, `rsqrtAtom`, and opaque non-algebraic atoms
     `atom (id : Nat)`.
   * Normalizes polynomials over variables, opaque atoms, `exp(...)`, `exp2(...)`, and `rsqrtAtom(...)`
     using the homomorphism laws `exp(0) = 1`, `exp(a) * exp(b) = exp(a + b)` (and identically for
     `exp2`), plus congruence of `rsqrtAtom` under canonical normalization.
   * Online softmax rescaling `exp(x - m1) * exp(m1 - m2)` and `exp(x - m2)` (as well as the
     Metal `exp2` variant) normalize to **identical** canonical `ExpPoly` forms.
   * Soundness (`expPolyEquivB_sound`) is proved axiom-free over `Rat` for **any** abstract
     exponential homomorphisms `E, E2 : (Rat, +, 0) → (Rat, *, 1)` and arbitrary `rsqrtFn : Rat → Rat`.
2. **`dagToExpReal` (`Dag → ExpRealExpr` non-algebraic atom abstraction)**:
   * Lifts `Prove.Dag` float subgraphs (`Opq.fbin .add/.sub/.mul`, `Opq.fneg`, `Opq.fma`,
     `Opq.mmaFma32`) into `ExpRealExpr`.
   * Abstracts non-algebraic `Opq` nodes (`fminmax`, `fsqrt`, `fabs`, `fdivide`, etc.) and shared
     memory loads via a canonical `AtomTable` keyed on `(op, canonical operand ExpPolys)`, ensuring
     structurally/algebraically identical non-algebraic subgraphs receive the **exact same** `atom id`.
3. **Schwartz-Zippel fast refutation oracle (`schwartzZippelRefuteB`, `schwartzZippelRefuteExpB`)**:
   * Deterministic multi-seed rational evaluation oracle refuting non-equivalent expressions in
     `O(|e1| + |e2|)` per seed without polynomial expansion.
   * `schwartzZippelRefuteB_sound`: any returned witness `some env` satisfies
     `e1.eval env ≠ e2.eval env` (and therefore `idealRealEquivB e1 e2 = false`).
4. **Tier separation**:
   * Re-affirms `realBridge_tier_ne_bitExact : EquivTier.idealReal ≠ EquivTier.bitExact`.

## Headline theorems
* `ExpPoly.eval_ofExpr` — `(ExpPoly.ofExpr e).eval env = e.eval env`.
* `expPolyEquivB_sound` — `expPolyEquivB e1 e2 = true → ∀ env : ExpEnv, e1.eval env = e2.eval env`.
* `onlineSoftmax_rescaling_sound` — `exp(x - m1) * exp(m1 - m2) = exp(x - m2)` for all `ExpEnv`.
* `AtomTable.intern_same` — interning equal `AtomKey`s returns the exact same `atom id`.
* `schwartzZippelRefuteB_sound` — `schwartzZippelRefuteB e1 e2 seeds = some env → e1.eval env ≠ e2.eval env`.
* `schwartzZippelRefuteB_implies_not_equiv` — refutation witness implies `idealRealEquivB e1 e2 = false`.
* `realBridge_tier_ne_bitExact` — `EquivTier.idealReal ≠ EquivTier.bitExact`.
-/


namespace AIRLean.Prove.RealBridge

open AIRLean.Prove
open AIRLean.Symb
open AIRLean.IR (FKind)
open AIRLean.Sem

/-- Re-affirm strict tier separation: all `RealBridge` algebraic/exponential reasoning belongs to
opt-in `EquivTier.idealReal` and is never conflated with IEEE-754 `EquivTier.bitExact`. -/
theorem realBridge_tier_ne_bitExact : EquivTier.idealReal ≠ EquivTier.bitExact :=
  idealReal_never_bitExact


/-! ## Extended algebraic + exponential + opaque-atom AST (`ExpRealExpr`) -/


/-! ## Canonical exponential-polynomial normalizer (`ExpPoly`) -/


theorem ratCmp_eq_iff {a b : Rat} (h : ratCmp a b = .eq) : a = b := by
  unfold ratCmp at h
  split at h
  · cases h
  · split at h
    · rename_i heq
      exact beq_iff_eq.mp heq
    · cases h


private theorem ord_match_eq {o k : Ordering} (h : (match o with | .eq => k | x => x) = .eq) :
    o = .eq ∧ k = .eq := by cases o <;> simp_all

/-- Total comparison on `List Nat` monomials (delegating to `IdealReal.monoCmp`). -/
private theorem natListCmp_eq_iff : ∀ (xs ys : List Nat), monoCmp xs ys = .eq → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [monoCmp] at h
  | x :: xs, y :: ys, h => by
    unfold monoCmp at h; obtain ⟨hc, hrest⟩ := ord_match_eq h
    have hxy : x = y := by
      simp only [Ord.compare, compareOfLessAndEq] at hc
      split at hc
      · cases hc
      · split at hc
        · assumption
        · cases hc
    rw [hxy, natListCmp_eq_iff xs ys hrest]

/- Equality characterization for structural `cmp`. -/
mutual
  theorem ExpPoly.cmp_eq_iff : ∀ (p q : ExpPoly), p.cmp q = .eq → p = q
    | .mk t1, .mk t2, h => congrArg ExpPoly.mk (ExpTerms.cmp_eq_iff t1 t2 (by simpa [ExpPoly.cmp] using h))

  theorem ExpTerms.cmp_eq_iff : ∀ (xs ys : ExpTerms), xs.cmp ys = .eq → xs = ys
    | .nil, .nil, _ => rfl
    | .nil, .cons .., h | .cons .., .nil, h => by simp [ExpTerms.cmp] at h
    | .cons m1 c1 r1, .cons m2 c2 r2, h => by
      unfold ExpTerms.cmp at h; obtain ⟨hm, h⟩ := ord_match_eq h; obtain ⟨hc, h⟩ := ord_match_eq h
      rw [ExpMono.cmp_eq_iff m1 m2 hm, ratCmp_eq_iff hc, ExpTerms.cmp_eq_iff r1 r2 h]

  theorem ExpMono.cmp_eq_iff : ∀ (m1 m2 : ExpMono), m1.cmp m2 = .eq → m1 = m2
    | .mk v1 a1 e1 e21 r1, .mk v2 a2 e2 e22 r2, h => by
      unfold ExpMono.cmp at h
      obtain ⟨hv, h⟩ := ord_match_eq h; obtain ⟨ha, h⟩ := ord_match_eq h
      obtain ⟨he, h⟩ := ord_match_eq h; obtain ⟨he2, h⟩ := ord_match_eq h
      rw [natListCmp_eq_iff v1 v2 hv, natListCmp_eq_iff a1 a2 ha,
          ExpPoly.cmp_eq_iff e1 e2 he, ExpPoly.cmp_eq_iff e21 e22 he2, ExpPolyList.cmp_eq_iff r1 r2 h]

  theorem ExpPolyList.cmp_eq_iff : ∀ (xs ys : ExpPolyList), xs.cmp ys = .eq → xs = ys
    | .nil, .nil, _ => rfl
    | .nil, .cons .., h | .cons .., .nil, h => by simp [ExpPolyList.cmp] at h
    | .cons p1 r1, .cons p2 r2, h => by
      unfold ExpPolyList.cmp at h; obtain ⟨hp, h⟩ := ord_match_eq h
      rw [ExpPoly.cmp_eq_iff p1 p2 hp, ExpPolyList.cmp_eq_iff r1 r2 h]
end


theorem ExpPoly.eq_of_beq {p q : ExpPoly} (h : (p == q) = true) : p = q := by
  have hcmp : p.cmp q = .eq := by
    change (p.cmp q == .eq) = true at h
    exact beq_iff_eq.mp h
  exact ExpPoly.cmp_eq_iff p q hcmp


/-- Reflexivity of `cmp` (needed for `AtomTable` lookup). -/
private theorem natListCmp_refl : ∀ (xs : List Nat), monoCmp xs xs = .eq
  | [] => rfl
  | x :: xs => by
    unfold monoCmp
    simp [natListCmp_refl xs]


private theorem ratCmp_refl (a : Rat) : ratCmp a a = .eq := by
  unfold ratCmp
  have hlt : ¬ (a < a) := by
    intro h
    exact Rat.lt_irrefl h
  simp [hlt]


mutual
  theorem ExpPoly.cmp_refl : ∀ (p : ExpPoly), p.cmp p = .eq
    | .mk ts => by simp only [ExpPoly.cmp]; exact ExpTerms.cmp_refl ts

  theorem ExpTerms.cmp_refl : ∀ (ts : ExpTerms), ts.cmp ts = .eq
    | .nil => by simp [ExpTerms.cmp]
    | .cons m c rest => by
      simp [ExpTerms.cmp, ExpMono.cmp_refl m, ratCmp_refl c, ExpTerms.cmp_refl rest]

  theorem ExpMono.cmp_refl : ∀ (m : ExpMono), m.cmp m = .eq
    | .mk vs as ea e2a rs => by
      simp [ExpMono.cmp, natListCmp_refl vs, natListCmp_refl as,
            ExpPoly.cmp_refl ea, ExpPoly.cmp_refl e2a, ExpPolyList.cmp_refl rs]

  theorem ExpPolyList.cmp_refl : ∀ (rs : ExpPolyList), rs.cmp rs = .eq
    | .nil => by simp [ExpPolyList.cmp]
    | .cons p rest => by
      simp [ExpPolyList.cmp, ExpPoly.cmp_refl p, ExpPolyList.cmp_refl rest]
end


theorem ExpPoly.beq_refl (p : ExpPoly) : (p == p) = true := by
  change (p.cmp p == .eq) = true
  rw [ExpPoly.cmp_refl p]
  rfl


/-! ## Generic commutative Q-algebra soundness for `ExpPoly` (unified for `Rat` and `Dual3`) -/

private structure ExpQAlg (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  sub : R → R → R
  mul : R → R → R
  ofRat : Rat → R
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  mul_comm : ∀ x y, mul x y = mul y x
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  zero_mul : ∀ x, mul zero x = zero
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  right_distrib : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)
  ofRat_zero : ofRat 0 = zero
  ofRat_one : ofRat 1 = one
  ofRat_add : ∀ a b, ofRat (a + b) = add (ofRat a) (ofRat b)
  ofRat_mul : ∀ a b, ofRat (a * b) = mul (ofRat a) (ofRat b)
  ofRat_neg : ∀ a, ofRat (-a) = neg (ofRat a)
  neg_zero : neg zero = zero
  neg_add : ∀ x y, neg (add x y) = add (neg x) (neg y)
  neg_mul : ∀ x y, mul (neg x) y = neg (mul x y)
  sub_eq : ∀ x y, sub x y = add x (neg y)

private structure GenExpEnv {R : Type} (A : ExpQAlg R) where
  varVal : Nat → R
  atomVal : Nat → R
  expFn : R → R
  exp2Fn : R → R
  rsqrtFn : R → R
  exp_zero : expFn A.zero = A.one
  exp_add : ∀ x y, expFn (A.add x y) = A.mul (expFn x) (expFn y)
  exp2_zero : exp2Fn A.zero = A.one
  exp2_add : ∀ x y, exp2Fn (A.add x y) = A.mul (exp2Fn x) (exp2Fn y)

private def evalMonoGen {R : Type} (A : ExpQAlg R) (ρ : Nat → R) : List Nat → R
  | [] => A.one
  | x :: xs => A.mul (ρ x) (evalMonoGen A ρ xs)

mutual
  private def evalPolyGen {R : Type} {A : ExpQAlg R} (env : GenExpEnv A) : ExpPoly → R
    | .mk ts => evalTermsGen env ts

  private def evalTermsGen {R : Type} {A : ExpQAlg R} (env : GenExpEnv A) : ExpTerms → R
    | .nil => A.zero
    | .cons m c rest => A.add (A.mul (A.ofRat c) (evalMonoEGen env m)) (evalTermsGen env rest)

  private def evalMonoEGen {R : Type} {A : ExpQAlg R} (env : GenExpEnv A) : ExpMono → R
    | .mk vs as ea e2a rs =>
      A.mul (A.mul (A.mul (A.mul (evalMonoGen A env.varVal vs) (evalMonoGen A env.atomVal as))
        (env.expFn (evalPolyGen env ea))) (env.exp2Fn (evalPolyGen env e2a))) (evalPolyListGen env rs)

  private def evalPolyListGen {R : Type} {A : ExpQAlg R} (env : GenExpEnv A) : ExpPolyList → R
    | .nil => A.one
    | .cons p rest => A.mul (env.rsqrtFn (evalPolyGen env p)) (evalPolyListGen env rest)
end

private def evalExprGen {R : Type} {A : ExpQAlg R} (env : GenExpEnv A) : ExpRealExpr → R
  | .const q => A.ofRat q
  | .var id => env.varVal id
  | .atom id => env.atomVal id
  | .rsqrtAtom a => env.rsqrtFn (evalExprGen env a)
  | .neg a => A.neg (evalExprGen env a)
  | .add a b => A.add (evalExprGen env a) (evalExprGen env b)
  | .sub a b => A.sub (evalExprGen env a) (evalExprGen env b)
  | .mul a b => A.mul (evalExprGen env a) (evalExprGen env b)
  | .fma a b c => A.add (A.mul (evalExprGen env a) (evalExprGen env b)) (evalExprGen env c)
  | .exp a => env.expFn (evalExprGen env a)
  | .exp2 a => env.exp2Fn (evalExprGen env a)
  | .foldSum xs => evalSum xs
  | .foldProd xs => evalProd xs
where
  evalSum : List ExpRealExpr → R
    | [] => A.zero
    | x :: xs => A.add (evalExprGen env x) (evalSum xs)
  evalProd : List ExpRealExpr → R
    | [] => A.one
    | x :: xs => A.mul (evalExprGen env x) (evalProd xs)

private theorem alg_add_swap {R : Type} (A : ExpQAlg R) (a b c d : R) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, ← A.add_assoc b c d, A.add_comm b c, A.add_assoc c b d, ← A.add_assoc]

private theorem alg_mul_swap {R : Type} (A : ExpQAlg R) (a b c d : R) :
    A.mul (A.mul a b) (A.mul c d) = A.mul (A.mul a c) (A.mul b d) := by
  rw [A.mul_assoc, ← A.mul_assoc b c d, A.mul_comm b c, A.mul_assoc c b d, ← A.mul_assoc]

private theorem evalMonoGen_mulMono {R : Type} (A : ExpQAlg R) (ρ : Nat → R) :
    ∀ (xs ys : List Nat), evalMonoGen A ρ (mulMono xs ys) = A.mul (evalMonoGen A ρ xs) (evalMonoGen A ρ ys)
  | [], ys => by simp [mulMono, evalMonoGen, A.one_mul]
  | x :: xs, [] => by simp [mulMono, evalMonoGen, A.mul_one]
  | x :: xs, y :: ys => by
    unfold mulMono; split
    · simp only [evalMonoGen, evalMonoGen_mulMono A ρ xs (y :: ys), A.mul_assoc]
    · simp only [evalMonoGen, evalMonoGen_mulMono A ρ (x :: xs) ys]
      rw [A.mul_comm (ρ y), A.mul_assoc, A.mul_comm (evalMonoGen A ρ ys) (ρ y)]

private theorem evalTermsGen_add {R : Type} {A : ExpQAlg R} (env : GenExpEnv A) :
    ∀ (xs ys : ExpTerms), evalTermsGen env (ExpTerms.add xs ys) = A.add (evalTermsGen env xs) (evalTermsGen env ys)
  | .nil, ys => by simp [ExpTerms.add, evalTermsGen, A.zero_add]
  | .cons _ _ _, .nil => by simp [ExpTerms.add, evalTermsGen, A.add_zero]
  | .cons m1 c1 xs, .cons m2 c2 ys => by
    unfold ExpTerms.add
    cases hcmp : m1.cmp m2 with
    | lt => simp only [evalTermsGen, evalTermsGen_add env xs (.cons m2 c2 ys), A.add_assoc]
    | gt =>
      simp only [evalTermsGen, evalTermsGen_add env (.cons m1 c1 xs) ys]
      rw [← A.add_assoc, A.add_comm (A.mul (A.ofRat c2) _), A.add_assoc]
    | eq =>
      obtain rfl := ExpMono.cmp_eq_iff m1 m2 hcmp; dsimp only
      split
      · rename_i hzero
        have hz : c1 + c2 = 0 := beq_iff_eq.mp hzero
        rw [evalTermsGen_add env xs ys]
        simp only [evalTermsGen]
        rw [alg_add_swap A, ← A.right_distrib, ← A.ofRat_add, hz, A.ofRat_zero, A.zero_mul, A.zero_add]
      · simp only [evalTermsGen, evalTermsGen_add env xs ys, A.ofRat_add, A.right_distrib, alg_add_swap A]

private theorem evalPolyGen_add {R : Type} {A : ExpQAlg R} (env : GenExpEnv A) (p q : ExpPoly) :
    evalPolyGen env (p.add q) = A.add (evalPolyGen env p) (evalPolyGen env q) := by
  cases p; cases q; exact evalTermsGen_add env _ _

private theorem evalTermsGen_neg {R : Type} {A : ExpQAlg R} (env : GenExpEnv A) :
    ∀ (xs : ExpTerms), evalTermsGen env (ExpTerms.neg xs) = A.neg (evalTermsGen env xs)
  | .nil => by simp [ExpTerms.neg, evalTermsGen, A.neg_zero]
  | .cons _ _ rest => by
    simp only [ExpTerms.neg, evalTermsGen, evalTermsGen_neg env rest, A.ofRat_neg, A.neg_mul, A.neg_add]

private theorem evalPolyGen_neg {R : Type} {A : ExpQAlg R} (env : GenExpEnv A) (p : ExpPoly) :
    evalPolyGen env p.neg = A.neg (evalPolyGen env p) := by cases p; exact evalTermsGen_neg env _

private theorem evalPolyGen_sub {R : Type} {A : ExpQAlg R} (env : GenExpEnv A) (p q : ExpPoly) :
    evalPolyGen env (p.sub q) = A.sub (evalPolyGen env p) (evalPolyGen env q) := by
  rw [ExpPoly.sub, evalPolyGen_add, evalPolyGen_neg, A.sub_eq]

private theorem evalPolyListGen_merge {R : Type} {A : ExpQAlg R} (env : GenExpEnv A) :
    ∀ (xs ys : ExpPolyList), evalPolyListGen env (ExpPolyList.merge xs ys) =
      A.mul (evalPolyListGen env xs) (evalPolyListGen env ys)
  | .nil, ys => by simp [ExpPolyList.merge, evalPolyListGen, A.one_mul]
  | .cons _ _, .nil => by simp [ExpPolyList.merge, evalPolyListGen, A.mul_one]
  | .cons p1 xs, .cons p2 ys => by
    unfold ExpPolyList.merge
    cases p1.cmp p2 with
    | gt =>
      simp only [evalPolyListGen, evalPolyListGen_merge env (.cons p1 xs) ys]
      rw [← A.mul_assoc (env.rsqrtFn _), A.mul_comm (env.rsqrtFn (evalPolyGen env p2)), A.mul_assoc]
    | lt | eq => simp only [evalPolyListGen, evalPolyListGen_merge env xs (.cons p2 ys), A.mul_assoc]

private theorem evalMonoEGen_mul {R : Type} {A : ExpQAlg R} (env : GenExpEnv A) (m1 m2 : ExpMono) :
    evalMonoEGen env (m1.mul m2) = A.mul (evalMonoEGen env m1) (evalMonoEGen env m2) := by
  cases m1; cases m2
  simp only [ExpMono.mul, evalMonoEGen, evalMonoGen_mulMono, evalPolyGen_add, env.exp_add, env.exp2_add,
    evalPolyListGen_merge]
  rw [alg_mul_swap A (evalMonoGen A env.varVal _), alg_mul_swap A _ _ (env.expFn _),
    alg_mul_swap A _ _ (env.exp2Fn _), alg_mul_swap A _ _ (evalPolyListGen env _)]

private theorem evalTermsGen_scaleAux {R : Type} {A : ExpQAlg R} (env : GenExpEnv A) (m : ExpMono) (c : Rat) :
    ∀ (ys acc : ExpTerms), evalTermsGen env (ExpTerms.scaleAux m c ys acc) =
      A.add (evalTermsGen env acc) (A.mul (A.mul (A.ofRat c) (evalMonoEGen env m)) (evalTermsGen env ys))
  | .nil, acc => by simp only [ExpTerms.scaleAux, evalTermsGen]; rw [A.mul_comm _ A.zero, A.zero_mul, A.add_zero]
  | .cons m2 c2 ys, acc => by
    simp only [ExpTerms.scaleAux, evalTermsGen_scaleAux env m c ys]
    split
    · rename_i hzero; have hz : c * c2 = 0 := beq_iff_eq.mp hzero
      simp only [evalTermsGen, A.left_distrib]
      rw [alg_mul_swap A, ← A.ofRat_mul, hz, A.ofRat_zero, A.zero_mul, A.zero_add]
    · simp only [evalTermsGen_add, evalTermsGen, evalMonoEGen_mul, A.add_zero, A.left_distrib, A.add_assoc,
        A.ofRat_mul, alg_mul_swap A]

private theorem evalTermsGen_scale {R : Type} {A : ExpQAlg R} (env : GenExpEnv A) (m : ExpMono) (c : Rat) (ys : ExpTerms) :
    evalTermsGen env (ExpTerms.scale m c ys) = A.mul (A.mul (A.ofRat c) (evalMonoEGen env m)) (evalTermsGen env ys) := by
  unfold ExpTerms.scale; split
  · rename_i hzero; simp only [evalTermsGen, beq_iff_eq.mp hzero, A.ofRat_zero, A.zero_mul]
  · simp only [evalTermsGen_scaleAux, evalTermsGen, A.zero_add]

private theorem evalTermsGen_mulAux {R : Type} {A : ExpQAlg R} (env : GenExpEnv A) (ys : ExpTerms) :
    ∀ (xs acc : ExpTerms), evalTermsGen env (ExpTerms.mulAux ys xs acc) =
      A.add (evalTermsGen env acc) (A.mul (evalTermsGen env xs) (evalTermsGen env ys))
  | .nil, acc => by simp only [ExpTerms.mulAux, evalTermsGen, A.zero_mul, A.add_zero]
  | .cons m c xs, acc => by
    simp only [ExpTerms.mulAux, evalTermsGen_mulAux env ys xs, evalTermsGen_add, evalTermsGen_scale,
      evalTermsGen, A.right_distrib, A.add_assoc]

private theorem evalPolyGen_mul {R : Type} {A : ExpQAlg R} (env : GenExpEnv A) (p q : ExpPoly) :
    evalPolyGen env (p.mul q) = A.mul (evalPolyGen env p) (evalPolyGen env q) := by
  cases p; cases q
  simp only [ExpPoly.mul, evalPolyGen, ExpTerms.mul, evalTermsGen_mulAux, evalTermsGen, A.zero_add]

private theorem evalPolyGen_singleton {R : Type} {A : ExpQAlg R} (env : GenExpEnv A) (m : ExpMono) :
    evalPolyGen env (ExpPoly.mk (.cons m 1 .nil)) = evalMonoEGen env m := by
  simp only [evalPolyGen, evalTermsGen, A.ofRat_one, A.one_mul, A.add_zero]

private theorem evalPolyGen_const {R : Type} {A : ExpQAlg R} (env : GenExpEnv A) (q : Rat) :
    evalPolyGen env (ExpPoly.const q) = A.ofRat q := by
  unfold ExpPoly.const; split
  · rename_i hzero; simp [evalPolyGen, ExpPoly.zero, evalTermsGen, beq_iff_eq.mp hzero, A.ofRat_zero]
  · simp [evalPolyGen, evalTermsGen, ExpMono.one, evalMonoEGen, evalMonoGen, ExpPoly.zero,
      env.exp_zero, env.exp2_zero, evalPolyListGen, A.one_mul, A.mul_one, A.add_zero]

private theorem evalPolyGen_ofExpr {R : Type} {A : ExpQAlg R} (env : GenExpEnv A) :
    ∀ e : ExpRealExpr, evalPolyGen env (ExpPoly.ofExpr e) = evalExprGen env e
  | .const q => evalPolyGen_const env q
  | .var id => by
    simp [ExpPoly.ofExpr, ExpPoly.var, evalPolyGen_singleton, evalMonoEGen, evalMonoGen, ExpPoly.zero,
      evalPolyGen, evalTermsGen, env.exp_zero, env.exp2_zero, evalPolyListGen, A.one_mul, A.mul_one, evalExprGen]
  | .atom id => by
    simp [ExpPoly.ofExpr, ExpPoly.atom, evalPolyGen_singleton, evalMonoEGen, evalMonoGen, ExpPoly.zero,
      evalPolyGen, evalTermsGen, env.exp_zero, env.exp2_zero, evalPolyListGen, A.one_mul, A.mul_one, evalExprGen]
  | .rsqrtAtom a => by
    simp [ExpPoly.ofExpr, ExpPoly.mkRsqrt, evalPolyGen_singleton, evalMonoEGen, evalMonoGen, ExpPoly.zero,
      evalPolyGen, evalTermsGen, env.exp_zero, env.exp2_zero, evalPolyListGen, A.one_mul, A.mul_one, evalExprGen,
      evalPolyGen_ofExpr env a]
  | .neg a => by simp only [ExpPoly.ofExpr, evalPolyGen_neg, evalExprGen, evalPolyGen_ofExpr env a]
  | .add a b => by simp only [ExpPoly.ofExpr, evalPolyGen_add, evalExprGen, evalPolyGen_ofExpr env a, evalPolyGen_ofExpr env b]
  | .sub a b => by simp only [ExpPoly.ofExpr, evalPolyGen_sub, evalExprGen, evalPolyGen_ofExpr env a, evalPolyGen_ofExpr env b]
  | .mul a b => by simp only [ExpPoly.ofExpr, evalPolyGen_mul, evalExprGen, evalPolyGen_ofExpr env a, evalPolyGen_ofExpr env b]
  | .fma a b c => by
    simp only [ExpPoly.ofExpr, evalPolyGen_add, evalPolyGen_mul, evalExprGen,
      evalPolyGen_ofExpr env a, evalPolyGen_ofExpr env b, evalPolyGen_ofExpr env c]
  | .exp a => by
    simp [ExpPoly.ofExpr, ExpPoly.mkExp, evalPolyGen_singleton, evalMonoEGen, evalMonoGen, ExpPoly.zero,
      evalPolyGen, evalTermsGen, env.exp2_zero, evalPolyListGen, A.one_mul, A.mul_one, evalExprGen,
      evalPolyGen_ofExpr env a]
  | .exp2 a => by
    simp [ExpPoly.ofExpr, ExpPoly.mkExp2, evalPolyGen_singleton, evalMonoEGen, evalMonoGen, ExpPoly.zero,
      evalPolyGen, evalTermsGen, env.exp_zero, evalPolyListGen, A.one_mul, A.mul_one, evalExprGen,
      evalPolyGen_ofExpr env a]
  | .foldSum xs => evalSum xs
  | .foldProd xs => evalProd xs
where
  evalSum : ∀ xs : List ExpRealExpr, evalPolyGen env (ExpPoly.ofExpr.ofSum xs) = evalExprGen.evalSum env xs
    | [] => rfl
    | x :: xs => by simp only [ExpPoly.ofExpr.ofSum, evalExprGen.evalSum, evalPolyGen_add, evalPolyGen_ofExpr env x, evalSum xs]
  evalProd : ∀ xs : List ExpRealExpr, evalPolyGen env (ExpPoly.ofExpr.ofProd xs) = evalExprGen.evalProd env xs
    | [] => by simp only [ExpPoly.ofExpr.ofProd, evalExprGen.evalProd, evalPolyGen_const, A.ofRat_one]
    | x :: xs => by simp only [ExpPoly.ofExpr.ofProd, evalExprGen.evalProd, evalPolyGen_mul, evalPolyGen_ofExpr env x, evalProd xs]

/-! ### `Rat` instantiation of `ExpQAlg` and public `ExpPoly.eval_*` bridges -/

private def ratExpQAlg : ExpQAlg Rat where
  zero := 0; one := 1; add := (· + ·); neg := (-·); sub := (· - ·); mul := (· * ·); ofRat := id
  add_comm := fun _ _ => (by grind); add_assoc := fun _ _ _ => (by grind)
  zero_add := fun _ => (by grind); add_zero := fun _ => (by grind)
  mul_comm := fun _ _ => (by grind); mul_assoc := fun _ _ _ => (by grind)
  one_mul := fun _ => (by grind); mul_one := fun _ => (by grind)
  zero_mul := fun _ => (by grind); left_distrib := fun _ _ _ => (by grind)
  right_distrib := fun _ _ _ => (by grind); ofRat_zero := rfl; ofRat_one := rfl
  ofRat_add := fun _ _ => rfl; ofRat_mul := fun _ _ => rfl; ofRat_neg := fun _ => rfl
  neg_zero := (by decide); neg_add := fun _ _ => (by grind); neg_mul := fun _ _ => (by grind)
  sub_eq := fun _ _ => (by grind)

private def ExpEnv.toGen (env : ExpEnv) : GenExpEnv ratExpQAlg where
  varVal := env.varVal; atomVal := env.atomVal; expFn := env.expFn; exp2Fn := env.exp2Fn
  rsqrtFn := env.rsqrtFn; exp_zero := env.exp_zero; exp_add := env.exp_add
  exp2_zero := env.exp2_zero; exp2_add := env.exp2_add

private theorem evalMonoGen_rat (ρ : Nat → Rat) : ∀ xs, evalMonoGen ratExpQAlg ρ xs = evalMono ρ xs
  | [] => rfl | _ :: xs => congrArg _ (evalMonoGen_rat ρ xs)

mutual
  private theorem evalPolyGen_rat (env : ExpEnv) : ∀ p, evalPolyGen env.toGen p = p.eval env
    | .mk ts => evalTermsGen_rat env ts
  private theorem evalTermsGen_rat (env : ExpEnv) : ∀ ts, evalTermsGen env.toGen ts = ts.eval env
    | .nil => rfl | .cons m c r => by simp only [evalTermsGen, ExpTerms.eval, evalMonoEGen_rat, evalTermsGen_rat]; rfl
  private theorem evalMonoEGen_rat (env : ExpEnv) : ∀ m, evalMonoEGen env.toGen m = m.eval env
    | .mk v a e e2 r => by simp only [evalMonoEGen, ExpMono.eval, evalMonoGen_rat, evalPolyGen_rat, evalPolyListGen_rat]; rfl
  private theorem evalPolyListGen_rat (env : ExpEnv) : ∀ rs, evalPolyListGen env.toGen rs = rs.eval env
    | .nil => rfl | .cons p r => by simp only [evalPolyListGen, ExpPolyList.eval, evalPolyGen_rat, evalPolyListGen_rat]; rfl
end

private theorem evalExprGen_rat (env : ExpEnv) : ∀ e, evalExprGen env.toGen e = e.eval env
  | .const _ | .var _ | .atom _ => rfl
  | .rsqrtAtom a | .neg a | .exp a | .exp2 a => congrArg _ (evalExprGen_rat env a)
  | .add a b | .sub a b | .mul a b => by simp only [evalExprGen, ExpRealExpr.eval, evalExprGen_rat env a, evalExprGen_rat env b]; rfl
  | .fma a b c => by simp only [evalExprGen, ExpRealExpr.eval, evalExprGen_rat env a, evalExprGen_rat env b, evalExprGen_rat env c]; rfl
  | .foldSum xs => evalSum xs | .foldProd xs => evalProd xs
where
  evalSum : ∀ xs, evalExprGen.evalSum env.toGen xs = ExpRealExpr.eval.evalSum env xs
    | [] => rfl | x :: xs => by simp only [evalExprGen.evalSum, ExpRealExpr.eval.evalSum, evalExprGen_rat env x, evalSum xs]; rfl
  evalProd : ∀ xs, evalExprGen.evalProd env.toGen xs = ExpRealExpr.eval.evalProd env xs
    | [] => rfl | x :: xs => by simp only [evalExprGen.evalProd, ExpRealExpr.eval.evalProd, evalExprGen_rat env x, evalProd xs]; rfl

theorem ExpPoly.eval_add (env : ExpEnv) (p q : ExpPoly) : (p.add q).eval env = p.eval env + q.eval env := by
  rw [← evalPolyGen_rat, evalPolyGen_add, evalPolyGen_rat, evalPolyGen_rat]; rfl

theorem ExpPoly.eval_neg (env : ExpEnv) (p : ExpPoly) : p.neg.eval env = -(p.eval env) := by
  rw [← evalPolyGen_rat, evalPolyGen_neg, evalPolyGen_rat]; rfl

theorem ExpPoly.eval_sub (env : ExpEnv) (p q : ExpPoly) : (p.sub q).eval env = p.eval env - q.eval env := by
  rw [← evalPolyGen_rat, evalPolyGen_sub, evalPolyGen_rat, evalPolyGen_rat]; rfl

theorem ExpMono.eval_mul (env : ExpEnv) (m1 m2 : ExpMono) : (m1.mul m2).eval env = m1.eval env * m2.eval env := by
  rw [← evalMonoEGen_rat, evalMonoEGen_mul, evalMonoEGen_rat, evalMonoEGen_rat]; rfl

private theorem ExpTerms.eval_scale (env : ExpEnv) (m : ExpMono) (c : Rat) (ys : ExpTerms) :
    (ExpTerms.scale m c ys).eval env = (c * m.eval env) * ys.eval env := by
  rw [← evalTermsGen_rat, evalTermsGen_scale, evalMonoEGen_rat, evalTermsGen_rat]; rfl

theorem ExpPoly.eval_mul (env : ExpEnv) (p q : ExpPoly) : (p.mul q).eval env = p.eval env * q.eval env := by
  rw [← evalPolyGen_rat, evalPolyGen_mul, evalPolyGen_rat, evalPolyGen_rat]; rfl

theorem ExpPoly.eval_zero (env : ExpEnv) : ExpPoly.zero.eval env = 0 := rfl

theorem ExpMono.eval_one (env : ExpEnv) : ExpMono.one.eval env = 1 := by
  simp [ExpMono.one, ExpMono.eval, evalMono, ExpPoly.eval_zero, env.exp_zero, env.exp2_zero, ExpPolyList.eval]

theorem ExpPoly.eval_const (env : ExpEnv) (q : Rat) : (ExpPoly.const q).eval env = q := by
  rw [← evalPolyGen_rat, evalPolyGen_const]; rfl

theorem ExpPoly.eval_var (env : ExpEnv) (id : Nat) : (ExpPoly.var id).eval env = env.varVal id := by
  simpa [evalPolyGen_rat, evalExprGen_rat, ExpPoly.ofExpr, ExpRealExpr.eval] using evalPolyGen_ofExpr env.toGen (.var id)

theorem ExpPoly.eval_atom (env : ExpEnv) (id : Nat) : (ExpPoly.atom id).eval env = env.atomVal id := by
  simpa [evalPolyGen_rat, evalExprGen_rat, ExpPoly.ofExpr, ExpRealExpr.eval] using evalPolyGen_ofExpr env.toGen (.atom id)

theorem ExpPoly.eval_mkExp (env : ExpEnv) (p : ExpPoly) : (ExpPoly.mkExp p).eval env = env.expFn (p.eval env) := by
  rw [← evalPolyGen_rat, ExpPoly.mkExp, evalPolyGen_singleton]
  simp only [evalMonoEGen, evalMonoGen, ExpPoly.zero, evalPolyGen, evalTermsGen, evalPolyListGen, evalPolyGen_rat]
  simp only [ExpEnv.toGen, ratExpQAlg, ExpPoly.eval, ExpTerms.eval, env.exp2_zero]; grind

theorem ExpPoly.eval_mkExp2 (env : ExpEnv) (p : ExpPoly) : (ExpPoly.mkExp2 p).eval env = env.exp2Fn (p.eval env) := by
  rw [← evalPolyGen_rat, ExpPoly.mkExp2, evalPolyGen_singleton]
  simp only [evalMonoEGen, evalMonoGen, ExpPoly.zero, evalPolyGen, evalTermsGen, evalPolyListGen, evalPolyGen_rat]
  simp only [ExpEnv.toGen, ratExpQAlg, ExpPoly.eval, ExpTerms.eval, env.exp_zero]; grind

theorem ExpPoly.eval_mkRsqrt (env : ExpEnv) (p : ExpPoly) : (ExpPoly.mkRsqrt p).eval env = env.rsqrtFn (p.eval env) := by
  rw [← evalPolyGen_rat, ExpPoly.mkRsqrt, evalPolyGen_singleton]
  simp only [evalMonoEGen, evalMonoGen, ExpPoly.zero, evalPolyGen, evalTermsGen, evalPolyListGen, evalPolyGen_rat]
  simp only [ExpEnv.toGen, ratExpQAlg, ExpPoly.eval, ExpTerms.eval, env.exp_zero, env.exp2_zero]; grind

/-- **Soundness of `ExpPoly` normalization**: evaluating `ExpPoly.ofExpr e` matches `e.eval env`
under every abstract `ExpEnv`. -/
theorem ExpPoly.eval_ofExpr (e : ExpRealExpr) (env : ExpEnv) :
    (ExpPoly.ofExpr e).eval env = e.eval env := by
  rw [← evalPolyGen_rat, ← evalExprGen_rat]; exact evalPolyGen_ofExpr env.toGen e

/-- **Soundness of `expPolyEquivB`**: if `expPolyEquivB e1 e2 = true`, then `e1` and `e2`
evaluate to the exact same rational number under **every** abstract `ExpEnv` (any `E`, `E2`
satisfying `E 0 = 1`, `E (a + b) = E a * E b`, `E2 0 = 1`, `E2 (a + b) = E2 a * E2 b`, and any
`rsqrtFn`, `varVal`, `atomVal`). Zero real-analysis axioms! -/
theorem expPolyEquivB_sound {e1 e2 : ExpRealExpr} (h : expPolyEquivB e1 e2 = true) :
    ∀ env : ExpEnv, e1.eval env = e2.eval env := fun env => by
  rw [← ExpPoly.eval_ofExpr e1 env, ← ExpPoly.eval_ofExpr e2 env, ExpPoly.eq_of_beq h]

/-- Online softmax rescaling identity `exp(x - m1) * exp(m1 - m2) = exp(x - m2)` proved directly
for every abstract exponential function `E` (and witnessed by `expPolyEquivB`). -/
theorem onlineSoftmax_rescaling_sound :
    ∀ env : ExpEnv,
      (ExpRealExpr.mul (.exp (.sub (.var 0) (.var 1))) (.exp (.sub (.var 1) (.var 2)))).eval env =
      (ExpRealExpr.exp (.sub (.var 0) (.var 2))).eval env := fun env => by
  simp only [ExpRealExpr.eval]; rw [← env.exp_add]; congr 1; grind


/-! ## `Dag → ExpRealExpr` lifting with canonical non-algebraic atom abstraction -/


theorem AtomKey.fuelLimit_side_ne (n : Nat) :
    AtomKey.fuelLimit false n ≠ AtomKey.fuelLimit true n := by
  intro h; cases h


theorem transcendentalAtomKey_exp_ne_fast (args : List ExpPoly) :
    transcendentalAtomKey "air.exp" args ≠ transcendentalAtomKey "air.fast_exp" args := by
  intro h
  simp [transcendentalAtomKey, classifyTranscendental] at h


theorem transcendentalAtomKey_exp2_ne_fast (args : List ExpPoly) :
    transcendentalAtomKey "air.exp2" args ≠ transcendentalAtomKey "air.fast_exp2" args := by
  intro h
  simp [transcendentalAtomKey, classifyTranscendental] at h


theorem transcendentalAtomKey_rsqrt_ne_fast (args : List ExpPoly) :
    transcendentalAtomKey "air.rsqrt" args ≠ transcendentalAtomKey "air.fast_rsqrt" args := by
  intro h
  simp [transcendentalAtomKey, classifyTranscendental] at h


private theorem list_beq_refl {α : Type} [BEq α] (hrefl : ∀ x : α, (x == x) = true) :
    ∀ xs : List α, (xs == xs) = true
  | [] => rfl
  | x :: xs => by
    change ((x == x) && (xs == xs)) = true
    rw [hrefl x, list_beq_refl hrefl xs]
    rfl


private theorem opq_beq_refl (o : Opq) : (o == o) = true := by
  cases o with
  | fbin op k ftz => cases op <;> cases k <;> cases ftz <;> rfl
  | fcmp p k ftz => cases p <;> cases k <;> cases ftz <;> rfl
  | fneg k => cases k <;> rfl
  | fma k ftz => cases k <;> cases ftz <;> rfl
  | fpext k ko ftz => cases k <;> cases ko <;> cases ftz <;> rfl
  | fptrunc k ko ftz => cases k <;> cases ko <;> cases ftz <;> rfl
  | itof s w ko => cases s <;> cases ko <;> change ((true && (w == w)) && true) = true <;> simp
  | ftoiOk s w k => cases s <;> cases k <;> change ((true && (w == w)) && true) = true <;> simp
  | ftoi s w k => cases s <;> cases k <;> change ((true && (w == w)) && true) = true <;> simp
  | fconvert k ko ftz => cases k <;> cases ko <;> cases ftz <;> rfl
  | airItof s w ko ftz =>
    cases s <;> cases ko <;> cases ftz <;> simp [BEq.beq, instBEqOpq.beq] <;> rfl
  | fsatI s w k ftz =>
    cases s <;> cases k <;> cases ftz <;> simp [BEq.beq, instBEqOpq.beq] <;> rfl
  | fabs k => cases k <;> rfl
  | fminmax mx k ftz => cases mx <;> cases k <;> cases ftz <;> rfl
  | fround m kn k ftz => cases m <;> cases kn <;> cases k <;> cases ftz <;> rfl
  | fsat k ftz => cases k <;> cases ftz <;> rfl
  | fclamp k ftz => cases k <;> cases ftz <;> rfl
  | fmax3 mx k ftz => cases mx <;> cases k <;> cases ftz <;> rfl
  | fmedian3 k ftz => cases k <;> cases ftz <;> rfl
  | fsqrt k ftz => cases k <;> cases ftz <;> rfl
  | fdim k ftz => cases k <;> cases ftz <;> rfl
  | fmod k ftz => cases k <;> cases ftz <;> rfl
  | fstep k ftz => cases k <;> cases ftz <;> rfl
  | fdivide k ftz => cases k <;> cases ftz <;> rfl
  | fpick mx fz k => cases mx <;> cases fz <;> cases k <;> rfl
  | fflush k => cases k <;> rfl
  | mmaFma32 ftz => cases ftz <;> rfl
  | mmaCvtF32 k => cases k <;> rfl
  | mmaCvtBf => rfl


theorem AtomKey.beq_refl (k : AtomKey) : (k == k) = true := by
  change AtomKey.beq k k = true
  cases k with
  | opq op args =>
    simp [AtomKey.beq, opq_beq_refl op, list_beq_refl ExpPoly.beq_refl args]
  | transcendental name isFast args =>
    simp [AtomKey.beq, list_beq_refl ExpPoly.beq_refl args]
  | inputByte loc =>
    simp [AtomKey.beq]
  | outputByte loc =>
    simp [AtomKey.beq]
  | bitvecNode op w aw args =>
    simp [AtomKey.beq, list_beq_refl ExpPoly.beq_refl args]
  | rawImm fk bits =>
    cases fk with
    | none => simp [AtomKey.beq]
    | some fk => cases fk <;> simp [AtomKey.beq] <;> rfl
  | fuelLimit side n =>
    simp [AtomKey.beq]


/-- **Canonical atom reuse**: interning the same `AtomKey` twice yields the exact same `atom id`
and does not allocate a duplicate entry. -/
theorem AtomTable.intern_same (tbl : AtomTable) (k : AtomKey) :
    let (tbl1, id1) := tbl.intern k
    let (tbl2, id2) := tbl1.intern k
    id2 = id1 ∧ tbl2 = tbl1 := by
  unfold AtomTable.intern
  cases h : tbl.lookup? k with
  | some id =>
    simp [h]
  | none =>
    dsimp only
    have hlook : ({ entries := (k, tbl.nextId) :: tbl.entries, nextId := tbl.nextId + 1 } : AtomTable).lookup? k =
        some tbl.nextId := by
      simp [AtomTable.lookup?, List.find?, AtomKey.beq_refl]
    simp [hlook]


/-! ## AC+I flattened/sorted/deduped `max`/`min` canonicalization -/

private structure ACIOp (op : Rat → Rat → Rat) : Prop where
  comm : ∀ a b, op a b = op b a
  assoc : ∀ a b c, op (op a b) c = op a (op b c)
  idem : ∀ a, op a a = a

private def latticeFn : LatticeOp → Rat → Rat → Rat
  | .fmax => max | .fmin => min

private theorem latticeFn_aci (lo : LatticeOp) : ACIOp (latticeFn lo) := by
  cases lo with
  | fmax => exact ⟨fun a b => by simp only [latticeFn, max]; by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ a <;> simp [h1, h2] <;> grind,
      fun a b c => by simp only [latticeFn, max]; by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ c <;> by_cases h3 : a ≤ c <;> simp [h1, h2, h3] <;> grind,
      fun a => by simp [latticeFn, max]⟩
  | fmin => exact ⟨fun a b => by simp only [latticeFn, min]; by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ a <;> simp [h1, h2] <;> grind,
      fun a b c => by simp only [latticeFn, min]; by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ c <;> by_cases h3 : a ≤ c <;> simp [h1, h2, h3] <;> grind,
      fun a => by simp [latticeFn, min]⟩

private def evalACIList (op : Rat → Rat → Rat) (env : ExpEnv) : List ExpPoly → Rat
  | [] => 0
  | [p] => p.eval env
  | p :: ps => op (p.eval env) (evalACIList op env ps)

private theorem evalACIList_max (env : ExpEnv) : ∀ xs, evalACIList max env xs = evalMaxList env xs
  | [] | [_] => rfl | p :: q :: rs => congrArg (max (p.eval env)) (evalACIList_max env (q :: rs))

private theorem evalACIList_min (env : ExpEnv) : ∀ xs, evalACIList min env xs = evalMinList env xs
  | [] | [_] => rfl | p :: q :: rs => congrArg (min (p.eval env)) (evalACIList_min env (q :: rs))

private theorem insertSortedUnique_nonempty (p : ExpPoly) (qs : List ExpPoly) :
    insertSortedUnique p qs ≠ [] := by
  cases qs with | nil => simp [insertSortedUnique] | cons q _ => unfold insertSortedUnique; cases p.cmp q <;> simp

private theorem evalACIList_cons_ne (op : Rat → Rat → Rat) (env : ExpEnv) (p : ExpPoly) :
    ∀ qs, qs ≠ [] → evalACIList op env (p :: qs) = op (p.eval env) (evalACIList op env qs)
  | [], h => absurd rfl h | _ :: _, _ => rfl

private theorem evalACIList_insertSortedUnique {op : Rat → Rat → Rat} (aci : ACIOp op) (env : ExpEnv) (p : ExpPoly) :
    ∀ qs, qs ≠ [] → evalACIList op env (insertSortedUnique p qs) = op (p.eval env) (evalACIList op env qs)
  | [], h => absurd rfl h
  | [q], _ => by
    unfold insertSortedUnique; cases hc : p.cmp q with
    | lt => rfl
    | eq => obtain rfl := ExpPoly.cmp_eq_iff p q hc; simp [evalACIList, aci.idem]
    | gt => simp [evalACIList, insertSortedUnique, aci.comm]
  | q :: r :: rs, _ => by
    unfold insertSortedUnique; cases hc : p.cmp q with
    | lt => rfl
    | eq => obtain rfl := ExpPoly.cmp_eq_iff p q hc; simp only [evalACIList]; rw [← aci.assoc, aci.idem]
    | gt =>
      rw [evalACIList_cons_ne op env q _ (insertSortedUnique_nonempty p (r :: rs)),
        evalACIList_insertSortedUnique aci env p (r :: rs) (by simp)]
      simp only [evalACIList]; rw [← aci.assoc, aci.comm (q.eval env) (p.eval env), aci.assoc]

private theorem canonACIList_nonempty : ∀ {xs : List ExpPoly}, xs ≠ [] → canonACIList xs ≠ []
  | [], h => absurd rfl h | p :: ps, _ => insertSortedUnique_nonempty p (canonACIList ps)

private theorem evalACIList_canonACIList {op : Rat → Rat → Rat} (aci : ACIOp op) (env : ExpEnv) :
    ∀ xs, evalACIList op env (canonACIList xs) = evalACIList op env xs
  | [] | [_] => rfl
  | p :: q :: rs => by
    change evalACIList op env (insertSortedUnique p (canonACIList (q :: rs))) = _
    rw [evalACIList_insertSortedUnique aci env p _ (canonACIList_nonempty (by simp)),
      evalACIList_canonACIList aci env (q :: rs)]; rfl

/-- **AC+I `max` soundness**: sorting and deduplicating a list of `ExpPoly`s preserves its `max`
value under every `ExpEnv`. -/
theorem evalMaxList_canonACIList (env : ExpEnv) (xs : List ExpPoly) :
    evalMaxList env (canonACIList xs) = evalMaxList env xs := by
  simpa [evalACIList_max, latticeFn] using evalACIList_canonACIList (latticeFn_aci .fmax) env xs

/-- **AC+I `min` soundness**: sorting and deduplicating a list of `ExpPoly`s preserves its `min`
value under every `ExpEnv`. -/
theorem evalMinList_canonACIList (env : ExpEnv) (xs : List ExpPoly) :
    evalMinList env (canonACIList xs) = evalMinList env xs := by
  simpa [evalACIList_min, latticeFn] using evalACIList_canonACIList (latticeFn_aci .fmin) env xs

private theorem evalACIList_append {op : Rat → Rat → Rat} (aci : ACIOp op) (env : ExpEnv) :
    ∀ xs ys, xs ≠ [] → ys ≠ [] → evalACIList op env (xs ++ ys) = op (evalACIList op env xs) (evalACIList op env ys)
  | [], _, hx, _ => absurd rfl hx
  | [x], ys, _, hy => evalACIList_cons_ne op env x ys hy
  | x :: x2 :: xs, ys, _, hy => by
    change evalACIList op env (x :: ((x2 :: xs) ++ ys)) = _
    rw [evalACIList_cons_ne op env x _ (by simp), evalACIList_append aci env (x2 :: xs) ys (by simp) hy]
    exact (aci.assoc _ _ _).symm

private theorem flattenSame?_sound (op : LatticeOp) (env : ExpEnv) :
    ∀ (e : LatticeExpr) (xs : List ExpPoly),
      e.flattenSame? op = some xs → xs ≠ [] ∧ evalACIList (latticeFn op) env xs = e.eval env
  | .leaf ex, xs, h => by
    simp only [LatticeExpr.flattenSame?, Option.some.injEq] at h; subst h
    exact ⟨by simp, by simp [evalACIList, LatticeExpr.eval, ExpPoly.eval_ofExpr]⟩
  | .bin op' a b, xs, h => by
    unfold LatticeExpr.flattenSame? at h
    by_cases hop : op' = op
    · subst hop
      simp only [show (op' == op') = true by cases op' <;> rfl, ↓reduceIte, Option.bind_eq_bind] at h
      cases ha : a.flattenSame? op' with
      | none => simp [ha] at h
      | some la => cases hb : b.flattenSame? op' with
        | none => simp [ha, hb] at h
        | some lb =>
          simp only [ha, hb, Option.bind_some, Option.pure_def, Option.some.injEq] at h; subst h
          obtain ⟨hna, hea⟩ := flattenSame?_sound op' env a la ha
          obtain ⟨hnb, heb⟩ := flattenSame?_sound op' env b lb hb
          refine ⟨by cases la <;> simp at hna ⊢, ?_⟩
          rw [evalACIList_append (latticeFn_aci op') env la lb hna hnb, hea, heb]
          cases op' <;> rfl
    · have hbf : (op' == op) = false := by cases op' <;> cases op <;> first | exact absurd rfl hop | rfl
      simp [hbf] at h

private theorem expPolyList_eq_of_beq :
    ∀ {xs ys : List ExpPoly}, (xs == ys) = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    change ((x == y) && (xs == ys)) = true at h; rw [Bool.and_eq_true] at h
    rw [ExpPoly.eq_of_beq h.1, expPolyList_eq_of_beq h.2]

/-- **Soundness of `latticeEquivB`**: AC+I canonicalization (flattening, sorting, deduplicating)
proves exact equality of `max`/`min` trees over `ExpRealExpr` under every `ExpEnv`. -/
theorem latticeEquivB_sound {op : LatticeOp} {e1 e2 : LatticeExpr}
    (h : latticeEquivB op e1 e2 = true) :
    ∀ env : ExpEnv, e1.eval env = e2.eval env := fun env => by
  unfold latticeEquivB at h
  cases h1 : e1.flattenSame? op with
  | none => simp [h1] at h
  | some l1 => cases h2 : e2.flattenSame? op with
    | none => simp [h1, h2] at h
    | some l2 =>
      simp only [h1, h2] at h
      have ⟨_, he1⟩ := flattenSame?_sound op env e1 l1 h1
      have ⟨_, he2⟩ := flattenSame?_sound op env e2 l2 h2
      rw [← he1, ← he2, ← evalACIList_canonACIList (latticeFn_aci op) env l1,
        ← evalACIList_canonACIList (latticeFn_aci op) env l2, expPolyList_eq_of_beq h]

/-! ## Opt-in exponential rational functions (`ExpRat`, strictly under `EquivTier.idealReal`) -/

private theorem ExpEnv.expFn_mul_neg (env : ExpEnv) (x : Rat) : env.expFn x * env.expFn (-x) = 1 := by
  rw [← env.exp_add, show x + -x = 0 by grind, env.exp_zero]

private theorem ExpEnv.exp2Fn_mul_neg (env : ExpEnv) (x : Rat) : env.exp2Fn x * env.exp2Fn (-x) = 1 := by
  rw [← env.exp2_add, show x + -x = 0 by grind, env.exp2_zero]

private theorem ExpRat.foldMonoDenom_spec (env : ExpEnv) (r : ExpRat) :
    r.foldMonoDenom.eval env = r.eval env ∧
    (r.denom.eval env ≠ 0 → r.foldMonoDenom.denom.eval env ≠ 0) := by
  rcases r with ⟨num, den⟩
  unfold ExpRat.foldMonoDenom
  split
  · rename_i _ ea e2a c hdeq
    dsimp only at hdeq
    split
    · exact ⟨rfl, id⟩
    · rename_i hc0
      have hcne : c ≠ 0 := fun h => by simp [h] at hc0
      have hden : (ExpPoly.mk (.cons (.mk [] [] ea e2a .nil) c .nil)).eval env =
          c * env.expFn (ea.eval env) * env.exp2Fn (e2a.eval env) := by
        simp [ExpPoly.eval, ExpTerms.eval, ExpMono.eval, evalMono, ExpPolyList.eval]; grind
      have hinv : (ExpPoly.mk (.cons (.mk [] [] ea.neg e2a.neg .nil) c⁻¹ .nil)).eval env =
          c⁻¹ * env.expFn (-(ea.eval env)) * env.exp2Fn (-(e2a.eval env)) := by
        simp [ExpPoly.eval, ExpTerms.eval, ExpMono.eval, evalMono, ExpPolyList.eval, ExpPoly.eval_neg]; grind
      have hprod : (c * env.expFn (ea.eval env) * env.exp2Fn (e2a.eval env)) *
          (c⁻¹ * env.expFn (-(ea.eval env)) * env.exp2Fn (-(e2a.eval env))) = 1 := by
        have hc := Rat.mul_inv_cancel c hcne
        have h1 := env.expFn_mul_neg (ea.eval env); have h2 := env.exp2Fn_mul_neg (e2a.eval env)
        calc _ = (c * c⁻¹) * (env.expFn (ea.eval env) * env.expFn (-(ea.eval env))) *
            (env.exp2Fn (e2a.eval env) * env.exp2Fn (-(e2a.eval env))) := by grind
          _ = 1 := by rw [hc, h1, h2]; grind
      have hden_ne : c * env.expFn (ea.eval env) * env.exp2Fn (e2a.eval env) ≠ 0 := fun hz => by rw [hz] at hprod; simp at hprod
      have hbi_eq : c⁻¹ * env.expFn (-(ea.eval env)) * env.exp2Fn (-(e2a.eval env)) =
          (c * env.expFn (ea.eval env) * env.exp2Fn (e2a.eval env))⁻¹ := by
        have h1 := congrArg (· * (c * env.expFn (ea.eval env) * env.exp2Fn (e2a.eval env))⁻¹) hprod
        rw [show ∀ a b d : Rat, a * b * d = b * (a * d) by intro _ _ _; grind, Rat.mul_inv_cancel _ hden_ne] at h1
        grind
      refine ⟨?_, fun _ => by simp [ExpPoly.eval_const]⟩
      simp only [ExpRat.eval, ExpPoly.eval_mul, ExpPoly.eval_const, hdeq, hden, hinv, hbi_eq]
      change num.eval env * _ * (1 : Rat)⁻¹ = num.eval env * _
      have h1inv : (1 : Rat)⁻¹ = 1 := by have := Rat.mul_inv_cancel 1 (by decide); grind
      rw [h1inv, Rat.mul_one]; rfl
  · exact ⟨rfl, id⟩

/-- **Soundness of `ExpRat.foldMonoDenom`**: folding a nonzero exponential monomial denominator
`1 / (c * exp(ea) * exp2(e2a)) = c⁻¹ * exp(-ea) * exp2(-e2a)` is exact under EVERY `ExpEnv`. -/
theorem ExpRat.eval_foldMonoDenom (env : ExpEnv) (r : ExpRat) :
    r.foldMonoDenom.eval env = r.eval env := (r.foldMonoDenom_spec env).1

private theorem ExpPoly.monoQuotient?_sound {p1 p2 : ExpPoly} {dm : ExpMono} {dc : Rat}
    (h : p1.monoQuotient? p2 = some (dm, dc)) (env : ExpEnv) :
    p2.eval env = (dc * dm.eval env) * p1.eval env := by
  unfold ExpPoly.monoQuotient? at h
  split at h
  · dsimp only at h
    split at h; · cases h
    · split at h
      · split at h
        · rename_i hsc; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          rw [← ExpPoly.eq_of_beq hsc]; simp only [ExpPoly.eval, ExpTerms.eval_scale]
        · cases h
      · cases h
  · cases h

/-- **Soundness of `expRatEquivB`**: whenever `expRatEquivB r1 r2 = true`, `r1` and `r2` evaluate
to the exact same rational number under every `ExpEnv` where both denominators are nonzero. -/
theorem expRatEquivB_sound {r1 r2 : ExpRat} (h : expRatEquivB r1 r2 = true) :
    ∀ env : ExpEnv, r1.denom.eval env ≠ 0 → r2.denom.eval env ≠ 0 →
      r1.eval env = r2.eval env := fun env hd1 hd2 => by
  rw [← (r1.foldMonoDenom_spec env).1, ← (r2.foldMonoDenom_spec env).1]
  have ha_ne := (r1.foldMonoDenom_spec env).2 hd1
  have hb_ne := (r2.foldMonoDenom_spec env).2 hd2
  have hcross : ∀ (n1 d1 n2 d2 : Rat), d1 ≠ 0 → d2 ≠ 0 → n1 * d2 = n2 * d1 → n1 / d1 = n2 / d2 := by
    intro n1 d1 n2 d2 hd1' hd2' hmul
    have hstep := congrArg (· * d1⁻¹ * d2⁻¹) hmul
    rw [show n1 * d2 * d1⁻¹ * d2⁻¹ = (n1 * d1⁻¹) * (d2 * d2⁻¹) by grind,
        show n2 * d1 * d1⁻¹ * d2⁻¹ = (n2 * d2⁻¹) * (d1 * d1⁻¹) by grind,
        Rat.mul_inv_cancel d2 hd2', Rat.mul_inv_cancel d1 hd1'] at hstep
    change n1 * d1⁻¹ = n2 * d2⁻¹; grind
  unfold expRatEquivB at h; dsimp only at h
  split at h; · cases h
  · split at h
    · rename_i hdEq; simp [ExpRat.eval, ExpPoly.eq_of_beq hdEq, ExpPoly.eq_of_beq h]
    · cases hmq : r1.foldMonoDenom.denom.monoQuotient? r2.foldMonoDenom.denom with
      | none =>
        rw [hmq] at h
        have hev := congrArg (ExpPoly.eval env) (ExpPoly.eq_of_beq h)
        simp only [ExpPoly.eval_mul] at hev; exact hcross _ _ _ _ ha_ne hb_ne hev
      | some p =>
        rcases p with ⟨dm, dc⟩; rw [hmq] at h; dsimp only at h
        cases hnumCase : r1.foldMonoDenom.numer with
        | mk aNumTerms =>
          rw [hnumCase] at h; dsimp only at h; split at h
          · rename_i hnum
            have hdm := ExpPoly.monoQuotient?_sound hmq env
            have hnm : r2.foldMonoDenom.numer.eval env = (dc * dm.eval env) * r1.foldMonoDenom.numer.eval env := by
              rw [← ExpPoly.eq_of_beq hnum, hnumCase]; simp only [ExpPoly.eval, ExpTerms.eval_scale]
            exact hcross _ _ _ _ ha_ne hb_ne (by rw [hdm, hnm]; grind)
          · have hev := congrArg (ExpPoly.eval env) (ExpPoly.eq_of_beq h)
            simp only [ExpPoly.eval_mul] at hev; unfold ExpRat.eval; rw [hnumCase]; exact hcross _ _ _ _ ha_ne hb_ne hev

/-! ## Deterministic multi-seed rational Schwartz-Zippel fast refutation oracle -/

private theorem refute_implies_false {P : Prop} {b : Bool} (hsound : b = true → P) (hne : ¬ P) : b = false := by
  cases hb : b
  · rfl
  · exact absurd (hsound hb) hne

/-- **Soundness of `schwartzZippelRefuteB`**: if the oracle returns `some env`, then
`e1.eval env ≠ e2.eval env`, giving an explicit counterexample proving `e1` and `e2` are NOT
algebraically equivalent. -/
theorem schwartzZippelRefuteB_sound {e1 e2 : RealExpr} {seeds : List (Nat → Rat)} {env : Nat → Rat}
    (h : schwartzZippelRefuteB e1 e2 seeds = some env) :
    e1.eval env ≠ e2.eval env := by
  induction seeds with
  | nil => simp [schwartzZippelRefuteB] at h
  | cons _ _ ih =>
    unfold schwartzZippelRefuteB at h; split at h
    · rename_i hne; simp only [Option.some.injEq] at h; subst h; intro heq; simp [heq] at hne
    · exact ih h

/-- **Non-equivalence corollary**: any witness returned by `schwartzZippelRefuteB` guarantees
`idealRealEquivB e1 e2 = false`. -/
theorem schwartzZippelRefuteB_implies_not_equiv {e1 e2 : RealExpr} {seeds : List (Nat → Rat)}
    {env : Nat → Rat} (h : schwartzZippelRefuteB e1 e2 seeds = some env) :
    idealRealEquivB e1 e2 = false :=
  refute_implies_false (fun heq => idealRealEquivB_sound heq env) (schwartzZippelRefuteB_sound h)

/-- **Soundness of `schwartzZippelRefuteExpB`**: any returned `some env` satisfies
`e1.eval env ≠ e2.eval env` (and hence `expPolyEquivB e1 e2 = false`). -/
theorem schwartzZippelRefuteExpB_sound {e1 e2 : ExpRealExpr} {seeds : List ExpEnv} {env : ExpEnv}
    (h : schwartzZippelRefuteExpB e1 e2 seeds = some env) :
    e1.eval env ≠ e2.eval env := by
  induction seeds with
  | nil => simp [schwartzZippelRefuteExpB] at h
  | cons _ _ ih =>
    unfold schwartzZippelRefuteExpB at h; split at h
    · rename_i hne; simp only [Option.some.injEq] at h; subst h; intro heq; simp [heq] at hne
    · exact ih h

theorem schwartzZippelRefuteExpB_implies_not_equiv {e1 e2 : ExpRealExpr} {seeds : List ExpEnv}
    {env : ExpEnv} (h : schwartzZippelRefuteExpB e1 e2 seeds = some env) :
    expPolyEquivB e1 e2 = false :=
  refute_implies_false (fun heq => expPolyEquivB_sound heq env) (schwartzZippelRefuteExpB_sound h)

/-! ## Non-constant truncated power-series homomorphism (`Dual3 = Q[ε]/(ε³)`) for Schwartz-Zippel refutation -/

theorem Dual3.homExp_nonconst {k : Rat} (hk : k ≠ 0) :
    Dual3.homExp k (Dual3.ofRat 1) ≠ Dual3.homExp k Dual3.zero := fun h => by
  simp only [Dual3.homExp, Dual3.ofRat, Dual3.zero, Dual3.mk.injEq] at h; exact hk (by grind)

local macro "dual3_ext" : tactic =>
  `(tactic| (intros; repeat (cases ‹Dual3›); simp only [Dual3.zero, Dual3.one, Dual3.ofRat,
    Dual3.add, Dual3.neg, Dual3.sub, Dual3.mul, Dual3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩))

private def dual3ExpQAlg : ExpQAlg Dual3 where
  zero := Dual3.zero; one := Dual3.one; add := Dual3.add; neg := Dual3.neg; sub := Dual3.sub
  mul := Dual3.mul; ofRat := Dual3.ofRat
  add_comm := (by dual3_ext); add_assoc := (by dual3_ext); zero_add := (by dual3_ext); add_zero := (by dual3_ext)
  mul_comm := (by dual3_ext); mul_assoc := (by dual3_ext); one_mul := (by dual3_ext); mul_one := (by dual3_ext)
  zero_mul := (by dual3_ext); left_distrib := (by dual3_ext); right_distrib := (by dual3_ext)
  ofRat_zero := rfl; ofRat_one := rfl
  ofRat_add := (by intro a b; simp [Dual3.ofRat, Dual3.add]; grind)
  ofRat_mul := (by intro a b; simp [Dual3.ofRat, Dual3.mul]; grind)
  ofRat_neg := (by intro a; simp [Dual3.ofRat, Dual3.neg])
  neg_zero := (by simp [Dual3.zero, Dual3.neg])
  neg_add := (by dual3_ext); neg_mul := (by dual3_ext); sub_eq := (by dual3_ext)

private def ExpDualEnv.toGen (env : ExpDualEnv) : GenExpEnv dual3ExpQAlg where
  varVal := env.varVal; atomVal := env.atomVal; expFn := env.expFn; exp2Fn := env.exp2Fn
  rsqrtFn := env.rsqrtFn; exp_zero := env.exp_zero; exp_add := env.exp_add
  exp2_zero := env.exp2_zero; exp2_add := env.exp2_add

private theorem evalMonoGen_dual (ρ : Nat → Dual3) : ∀ xs, evalMonoGen dual3ExpQAlg ρ xs = evalMonoDual ρ xs
  | [] => rfl | _ :: xs => congrArg _ (evalMonoGen_dual ρ xs)

mutual
  private theorem evalPolyGen_dual (env : ExpDualEnv) : ∀ p, evalPolyGen env.toGen p = p.evalDual env
    | .mk ts => evalTermsGen_dual env ts
  private theorem evalTermsGen_dual (env : ExpDualEnv) : ∀ ts, evalTermsGen env.toGen ts = ts.evalDual env
    | .nil => rfl | .cons m c r => by simp only [evalTermsGen, ExpTerms.evalDual, evalMonoEGen_dual, evalTermsGen_dual]; rfl
  private theorem evalMonoEGen_dual (env : ExpDualEnv) : ∀ m, evalMonoEGen env.toGen m = m.evalDual env
    | .mk v a e e2 r => by simp only [evalMonoEGen, ExpMono.evalDual, evalMonoGen_dual, evalPolyGen_dual, evalPolyListGen_dual]; rfl
  private theorem evalPolyListGen_dual (env : ExpDualEnv) : ∀ rs, evalPolyListGen env.toGen rs = rs.evalDual env
    | .nil => rfl | .cons p r => by simp only [evalPolyListGen, ExpPolyList.evalDual, evalPolyGen_dual, evalPolyListGen_dual]; rfl
end

private theorem evalExprGen_dual (env : ExpDualEnv) : ∀ e, evalExprGen env.toGen e = e.evalDual env
  | .const _ | .var _ | .atom _ => rfl
  | .rsqrtAtom a | .neg a | .exp a | .exp2 a => congrArg _ (evalExprGen_dual env a)
  | .add a b | .sub a b | .mul a b => by simp only [evalExprGen, ExpRealExpr.evalDual, evalExprGen_dual env a, evalExprGen_dual env b]; rfl
  | .fma a b c => by simp only [evalExprGen, ExpRealExpr.evalDual, evalExprGen_dual env a, evalExprGen_dual env b, evalExprGen_dual env c]; rfl
  | .foldSum xs => evalSum xs | .foldProd xs => evalProd xs
where
  evalSum : ∀ xs, evalExprGen.evalSum env.toGen xs = ExpRealExpr.evalDual.evalDualSum env xs
    | [] => rfl | x :: xs => by simp only [evalExprGen.evalSum, ExpRealExpr.evalDual.evalDualSum, evalExprGen_dual env x, evalSum xs]; rfl
  evalProd : ∀ xs, evalExprGen.evalProd env.toGen xs = ExpRealExpr.evalDual.evalDualProd env xs
    | [] => rfl | x :: xs => by simp only [evalExprGen.evalProd, ExpRealExpr.evalDual.evalDualProd, evalExprGen_dual env x, evalProd xs]; rfl

/-- **Soundness of `ExpPoly` over `Dual3`**: `(ExpPoly.ofExpr e).evalDual env = e.evalDual env`. -/
theorem ExpPoly.evalDual_ofExpr (e : ExpRealExpr) (env : ExpDualEnv) :
    (ExpPoly.ofExpr e).evalDual env = e.evalDual env := by
  rw [← evalPolyGen_dual, ← evalExprGen_dual]; exact evalPolyGen_ofExpr env.toGen e

theorem expPolyEquivB_sound_dual {e1 e2 : ExpRealExpr} (h : expPolyEquivB e1 e2 = true) :
    ∀ env : ExpDualEnv, e1.evalDual env = e2.evalDual env := fun env => by
  rw [← ExpPoly.evalDual_ofExpr e1 env, ← ExpPoly.evalDual_ofExpr e2 env, ExpPoly.eq_of_beq h]

private theorem Dual3.beq_refl (x : Dual3) : (x == x) = true := by change decide (x = x) = true; simp

theorem schwartzZippelRefuteExpDualB_sound {e1 e2 : ExpRealExpr} {seeds : List ExpDualEnv}
    {env : ExpDualEnv} (h : schwartzZippelRefuteExpDualB e1 e2 seeds = some env) :
    e1.evalDual env ≠ e2.evalDual env := by
  induction seeds with
  | nil => simp [schwartzZippelRefuteExpDualB] at h
  | cons _ _ ih =>
    unfold schwartzZippelRefuteExpDualB at h; split at h
    · rename_i hne; simp only [Option.some.injEq] at h; subst h; intro heq
      rw [heq] at hne; simp [bne, Dual3.beq_refl] at hne
    · exact ih h

theorem schwartzZippelRefuteExpDualB_implies_not_equiv {e1 e2 : ExpRealExpr}
    {seeds : List ExpDualEnv} {env : ExpDualEnv}
    (h : schwartzZippelRefuteExpDualB e1 e2 seeds = some env) :
    expPolyEquivB e1 e2 = false :=
  refute_implies_false (fun heq => expPolyEquivB_sound_dual heq env) (schwartzZippelRefuteExpDualB_sound h)


end AIRLean.Prove.RealBridge
