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


/-- Total comparison on `List Nat` monomials (delegating to `IdealReal.monoCmp`). -/
private theorem natListCmp_eq_iff : ∀ (xs ys : List Nat), monoCmp xs ys = .eq → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [monoCmp] at h
  | _ :: _, [], h => by simp [monoCmp] at h
  | x :: xs, y :: ys, h => by
    unfold monoCmp at h
    cases hc : compare x y with
    | lt => simp [hc] at h
    | gt => simp [hc] at h
    | eq =>
      simp only [hc] at h
      have hxy : x = y := by
        simp only [Ord.compare, compareOfLessAndEq] at hc
        split at hc
        · cases hc
        · split at hc
          · assumption
          · cases hc
      rw [hxy, natListCmp_eq_iff xs ys h]


/- Equality characterization for structural `cmp`. -/
mutual
  theorem ExpPoly.cmp_eq_iff : ∀ (p q : ExpPoly), p.cmp q = .eq → p = q
    | .mk t1, .mk t2, h => by
      simp only [ExpPoly.cmp] at h
      exact congrArg ExpPoly.mk (ExpTerms.cmp_eq_iff t1 t2 h)

  theorem ExpTerms.cmp_eq_iff : ∀ (xs ys : ExpTerms), xs.cmp ys = .eq → xs = ys
    | .nil, .nil, _ => rfl
    | .nil, .cons .., h => by simp [ExpTerms.cmp] at h
    | .cons .., .nil, h => by simp [ExpTerms.cmp] at h
    | .cons m1 c1 r1, .cons m2 c2 r2, h => by
      unfold ExpTerms.cmp at h
      cases hm : ExpMono.cmp m1 m2 with
      | lt => simp [hm] at h
      | gt => simp [hm] at h
      | eq =>
        simp only [hm] at h
        cases hc : ratCmp c1 c2 with
        | lt => simp [hc] at h
        | gt => simp [hc] at h
        | eq =>
          simp only [hc] at h
          rw [ExpMono.cmp_eq_iff m1 m2 hm, ratCmp_eq_iff hc, ExpTerms.cmp_eq_iff r1 r2 h]

  theorem ExpMono.cmp_eq_iff : ∀ (m1 m2 : ExpMono), m1.cmp m2 = .eq → m1 = m2
    | .mk v1 a1 e1 e21 r1, .mk v2 a2 e2 e22 r2, h => by
      unfold ExpMono.cmp at h
      cases hv : monoCmp v1 v2 with
      | lt => simp [hv] at h
      | gt => simp [hv] at h
      | eq =>
        simp only [hv] at h
        cases ha : monoCmp a1 a2 with
        | lt => simp [ha] at h
        | gt => simp [ha] at h
        | eq =>
          simp only [ha] at h
          cases he : ExpPoly.cmp e1 e2 with
          | lt => simp [he] at h
          | gt => simp [he] at h
          | eq =>
            simp only [he] at h
            cases he2 : ExpPoly.cmp e21 e22 with
            | lt => simp [he2] at h
            | gt => simp [he2] at h
            | eq =>
              simp only [he2] at h
              rw [natListCmp_eq_iff v1 v2 hv, natListCmp_eq_iff a1 a2 ha,
                  ExpPoly.cmp_eq_iff e1 e2 he, ExpPoly.cmp_eq_iff e21 e22 he2,
                  ExpPolyList.cmp_eq_iff r1 r2 h]

  theorem ExpPolyList.cmp_eq_iff : ∀ (xs ys : ExpPolyList), xs.cmp ys = .eq → xs = ys
    | .nil, .nil, _ => rfl
    | .nil, .cons .., h => by simp [ExpPolyList.cmp] at h
    | .cons .., .nil, h => by simp [ExpPolyList.cmp] at h
    | .cons p1 r1, .cons p2 r2, h => by
      unfold ExpPolyList.cmp at h
      cases hp : ExpPoly.cmp p1 p2 with
      | lt => simp [hp] at h
      | gt => simp [hp] at h
      | eq =>
        simp only [hp] at h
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


/-! ## Canonical polynomial operations -/


/-! ## Soundness proofs for `ExpPoly` -/


private theorem evalMono_mulMono_local (ρ : Nat → Rat) :
    ∀ (xs ys : List Nat), evalMono ρ (mulMono xs ys) = evalMono ρ xs * evalMono ρ ys
  | [], ys => by simp [mulMono, evalMono]
  | x :: xs, [] => by simp [mulMono, evalMono]
  | x :: xs, y :: ys => by
    unfold mulMono
    split
    · simp only [evalMono]
      rw [evalMono_mulMono_local ρ xs (y :: ys)]
      simp only [evalMono]
      grind
    · simp only [evalMono]
      rw [evalMono_mulMono_local ρ (x :: xs) ys]
      simp only [evalMono]
      grind


private theorem ExpTerms.eval_add (env : ExpEnv) :
    ∀ (xs ys : ExpTerms), (ExpTerms.add xs ys).eval env = xs.eval env + ys.eval env
  | .nil, ys => by simp [ExpTerms.add, ExpTerms.eval]; grind
  | .cons m1 c1 xs, .nil => by simp [ExpTerms.add, ExpTerms.eval]; grind
  | .cons m1 c1 xs, .cons m2 c2 ys => by
    unfold ExpTerms.add
    cases hcmp : m1.cmp m2 with
    | lt =>
      simp only [ExpTerms.eval]
      rw [ExpTerms.eval_add env xs (.cons m2 c2 ys)]
      simp only [ExpTerms.eval]
      grind
    | gt =>
      simp only [ExpTerms.eval]
      rw [ExpTerms.eval_add env (.cons m1 c1 xs) ys]
      simp only [ExpTerms.eval]
      grind
    | eq =>
      have hm : m1 = m2 := ExpMono.cmp_eq_iff m1 m2 hcmp
      subst hm
      dsimp only
      split
      · rename_i hzero
        have hz : c1 + c2 = 0 := beq_iff_eq.mp hzero
        rw [ExpTerms.eval_add env xs ys]
        simp only [ExpTerms.eval]
        grind
      · simp only [ExpTerms.eval]
        rw [ExpTerms.eval_add env xs ys]
        grind


theorem ExpPoly.eval_add (env : ExpEnv) (p q : ExpPoly) :
    (p.add q).eval env = p.eval env + q.eval env := by
  cases p; cases q
  exact ExpTerms.eval_add env _ _


private theorem ExpTerms.eval_neg (env : ExpEnv) :
    ∀ (xs : ExpTerms), (ExpTerms.neg xs).eval env = -(xs.eval env)
  | .nil => by simp [ExpTerms.neg, ExpTerms.eval]
  | .cons m c rest => by
    simp only [ExpTerms.neg, ExpTerms.eval]
    rw [ExpTerms.eval_neg env rest]
    grind


theorem ExpPoly.eval_neg (env : ExpEnv) (p : ExpPoly) :
    p.neg.eval env = -(p.eval env) := by
  cases p
  exact ExpTerms.eval_neg env _


theorem ExpPoly.eval_sub (env : ExpEnv) (p q : ExpPoly) :
    (p.sub q).eval env = p.eval env - q.eval env := by
  simp only [ExpPoly.sub, ExpPoly.eval_add, ExpPoly.eval_neg]
  grind


private theorem ExpPolyList.eval_merge (env : ExpEnv) :
    ∀ (xs ys : ExpPolyList), (ExpPolyList.merge xs ys).eval env = xs.eval env * ys.eval env
  | .nil, ys => by simp [ExpPolyList.merge, ExpPolyList.eval]
  | .cons p1 xs, .nil => by simp [ExpPolyList.merge, ExpPolyList.eval]
  | .cons p1 xs, .cons p2 ys => by
    unfold ExpPolyList.merge
    cases p1.cmp p2 with
    | gt =>
      simp only [ExpPolyList.eval]
      rw [ExpPolyList.eval_merge env (.cons p1 xs) ys]
      simp only [ExpPolyList.eval]
      grind
    | lt =>
      simp only [ExpPolyList.eval]
      rw [ExpPolyList.eval_merge env xs (.cons p2 ys)]
      simp only [ExpPolyList.eval]
      grind
    | eq =>
      simp only [ExpPolyList.eval]
      rw [ExpPolyList.eval_merge env xs (.cons p2 ys)]
      simp only [ExpPolyList.eval]
      grind


theorem ExpMono.eval_mul (env : ExpEnv) (m1 m2 : ExpMono) :
    (m1.mul m2).eval env = m1.eval env * m2.eval env := by
  cases m1 with | mk v1 a1 e1 e21 r1 =>
  cases m2 with | mk v2 a2 e2 e22 r2 =>
  simp only [ExpMono.mul, ExpMono.eval, evalMono_mulMono_local, ExpPoly.eval_add,
    env.exp_add, env.exp2_add, ExpPolyList.eval_merge]
  grind


private theorem ExpTerms.eval_scaleAux (env : ExpEnv) (m : ExpMono) (c : Rat) :
    ∀ (ys acc : ExpTerms),
      (ExpTerms.scaleAux m c ys acc).eval env =
        acc.eval env + (c * m.eval env) * ys.eval env
  | .nil, acc => by simp [ExpTerms.scaleAux, ExpTerms.eval]; grind
  | .cons m2 c2 ys, acc => by
    simp only [ExpTerms.scaleAux]
    rw [ExpTerms.eval_scaleAux env m c ys]
    split
    · rename_i hzero
      have hz : c * c2 = 0 := beq_iff_eq.mp hzero
      simp only [ExpTerms.eval]
      grind
    · rw [ExpTerms.eval_add]
      simp only [ExpTerms.eval, ExpMono.eval_mul]
      grind


private theorem ExpTerms.eval_scale (env : ExpEnv) (m : ExpMono) (c : Rat) (ys : ExpTerms) :
    (ExpTerms.scale m c ys).eval env = (c * m.eval env) * ys.eval env := by
  unfold ExpTerms.scale
  split
  · rename_i hzero
    have hz : c = 0 := beq_iff_eq.mp hzero
    simp [ExpTerms.eval, hz]
  · rw [ExpTerms.eval_scaleAux]
    simp [ExpTerms.eval]
    grind


private theorem ExpTerms.eval_mulAux (env : ExpEnv) (ys : ExpTerms) :
    ∀ (xs acc : ExpTerms),
      (ExpTerms.mulAux ys xs acc).eval env = acc.eval env + xs.eval env * ys.eval env
  | .nil, acc => by simp [ExpTerms.mulAux, ExpTerms.eval]; grind
  | .cons m c xs, acc => by
    simp only [ExpTerms.mulAux]
    rw [ExpTerms.eval_mulAux env ys xs, ExpTerms.eval_add, ExpTerms.eval_scale]
    simp only [ExpTerms.eval]
    grind


theorem ExpPoly.eval_mul (env : ExpEnv) (p q : ExpPoly) :
    (p.mul q).eval env = p.eval env * q.eval env := by
  cases p; cases q
  simp only [ExpPoly.mul, ExpPoly.eval, ExpTerms.mul, ExpTerms.eval_mulAux, ExpTerms.eval]
  grind


theorem ExpPoly.eval_zero (env : ExpEnv) : ExpPoly.zero.eval env = 0 := rfl


theorem ExpMono.eval_one (env : ExpEnv) : ExpMono.one.eval env = 1 := by
  simp [ExpMono.one, ExpMono.eval, evalMono, ExpPoly.eval_zero, env.exp_zero, env.exp2_zero,
    ExpPolyList.eval]


theorem ExpPoly.eval_const (env : ExpEnv) (q : Rat) : (ExpPoly.const q).eval env = q := by
  unfold ExpPoly.const
  split
  · rename_i hzero
    have hz : q = 0 := beq_iff_eq.mp hzero
    simp [ExpPoly.eval_zero, hz]
  · simp [ExpPoly.eval, ExpTerms.eval, ExpMono.eval_one]
    grind


theorem ExpPoly.eval_var (env : ExpEnv) (id : Nat) : (ExpPoly.var id).eval env = env.varVal id := by
  simp [ExpPoly.var, ExpPoly.eval, ExpTerms.eval, ExpMono.eval, evalMono, ExpPoly.eval_zero,
    env.exp_zero, env.exp2_zero, ExpPolyList.eval]
  grind


theorem ExpPoly.eval_atom (env : ExpEnv) (id : Nat) : (ExpPoly.atom id).eval env = env.atomVal id := by
  simp [ExpPoly.atom, ExpPoly.eval, ExpTerms.eval, ExpMono.eval, evalMono, ExpPoly.eval_zero,
    env.exp_zero, env.exp2_zero, ExpPolyList.eval]
  grind


theorem ExpPoly.eval_mkExp (env : ExpEnv) (p : ExpPoly) :
    (ExpPoly.mkExp p).eval env = env.expFn (p.eval env) := by
  simp [ExpPoly.mkExp, ExpPoly.eval, ExpTerms.eval, ExpMono.eval, evalMono, ExpPoly.eval_zero,
    env.exp2_zero, ExpPolyList.eval]
  grind


theorem ExpPoly.eval_mkExp2 (env : ExpEnv) (p : ExpPoly) :
    (ExpPoly.mkExp2 p).eval env = env.exp2Fn (p.eval env) := by
  simp [ExpPoly.mkExp2, ExpPoly.eval, ExpTerms.eval, ExpMono.eval, evalMono, ExpPoly.eval_zero,
    env.exp_zero, ExpPolyList.eval]
  grind


theorem ExpPoly.eval_mkRsqrt (env : ExpEnv) (p : ExpPoly) :
    (ExpPoly.mkRsqrt p).eval env = env.rsqrtFn (p.eval env) := by
  simp [ExpPoly.mkRsqrt, ExpPoly.eval, ExpTerms.eval, ExpMono.eval, evalMono, ExpPoly.eval_zero,
    env.exp_zero, env.exp2_zero, ExpPolyList.eval]
  grind


/-- **Soundness of `ExpPoly` normalization**: evaluating `ExpPoly.ofExpr e` matches `e.eval env`
under every abstract `ExpEnv`. -/
theorem ExpPoly.eval_ofExpr (e : ExpRealExpr) (env : ExpEnv) :
    (ExpPoly.ofExpr e).eval env = e.eval env := by
  match e with
  | .const q => exact ExpPoly.eval_const env q
  | .var id => exact ExpPoly.eval_var env id
  | .atom id => exact ExpPoly.eval_atom env id
  | .rsqrtAtom a =>
    simp only [ExpPoly.ofExpr, ExpPoly.eval_mkRsqrt, ExpRealExpr.eval, ExpPoly.eval_ofExpr a env]
  | .neg a =>
    simp only [ExpPoly.ofExpr, ExpPoly.eval_neg, ExpRealExpr.eval, ExpPoly.eval_ofExpr a env]
  | .add a b =>
    simp only [ExpPoly.ofExpr, ExpPoly.eval_add, ExpRealExpr.eval,
      ExpPoly.eval_ofExpr a env, ExpPoly.eval_ofExpr b env]
  | .sub a b =>
    simp only [ExpPoly.ofExpr, ExpPoly.eval_sub, ExpRealExpr.eval,
      ExpPoly.eval_ofExpr a env, ExpPoly.eval_ofExpr b env]
  | .mul a b =>
    simp only [ExpPoly.ofExpr, ExpPoly.eval_mul, ExpRealExpr.eval,
      ExpPoly.eval_ofExpr a env, ExpPoly.eval_ofExpr b env]
  | .fma a b c =>
    simp only [ExpPoly.ofExpr, ExpPoly.eval_add, ExpPoly.eval_mul, ExpRealExpr.eval,
      ExpPoly.eval_ofExpr a env, ExpPoly.eval_ofExpr b env, ExpPoly.eval_ofExpr c env]
  | .exp a =>
    simp only [ExpPoly.ofExpr, ExpPoly.eval_mkExp, ExpRealExpr.eval, ExpPoly.eval_ofExpr a env]
  | .exp2 a =>
    simp only [ExpPoly.ofExpr, ExpPoly.eval_mkExp2, ExpRealExpr.eval, ExpPoly.eval_ofExpr a env]
  | .foldSum xs => exact eval_ofSum xs env
  | .foldProd xs => exact eval_ofProd xs env
where
  eval_ofSum : ∀ (xs : List ExpRealExpr) (env : ExpEnv),
      (ExpPoly.ofExpr.ofSum xs).eval env = ExpRealExpr.eval.evalSum env xs
    | [], _ => rfl
    | x :: xs, env => by
      simp only [ExpPoly.ofExpr.ofSum, ExpRealExpr.eval.evalSum, ExpPoly.eval_add,
        ExpPoly.eval_ofExpr x env, eval_ofSum xs env]
  eval_ofProd : ∀ (xs : List ExpRealExpr) (env : ExpEnv),
      (ExpPoly.ofExpr.ofProd xs).eval env = ExpRealExpr.eval.evalProd env xs
    | [], env => by
      simp only [ExpPoly.ofExpr.ofProd, ExpRealExpr.eval.evalProd, ExpPoly.eval_const]
    | x :: xs, env => by
      simp only [ExpPoly.ofExpr.ofProd, ExpRealExpr.eval.evalProd, ExpPoly.eval_mul,
        ExpPoly.eval_ofExpr x env, eval_ofProd xs env]


/-- **Soundness of `expPolyEquivB`**: if `expPolyEquivB e1 e2 = true`, then `e1` and `e2`
evaluate to the exact same rational number under **every** abstract `ExpEnv` (any `E`, `E2`
satisfying `E 0 = 1`, `E (a + b) = E a * E b`, `E2 0 = 1`, `E2 (a + b) = E2 a * E2 b`, and any
`rsqrtFn`, `varVal`, `atomVal`). Zero real-analysis axioms! -/
theorem expPolyEquivB_sound {e1 e2 : ExpRealExpr} (h : expPolyEquivB e1 e2 = true) :
    ∀ env : ExpEnv, e1.eval env = e2.eval env := by
  intro env
  have hp : ExpPoly.ofExpr e1 = ExpPoly.ofExpr e2 := ExpPoly.eq_of_beq h
  rw [← ExpPoly.eval_ofExpr e1 env, ← ExpPoly.eval_ofExpr e2 env, hp]


/-- Online softmax rescaling identity `exp(x - m1) * exp(m1 - m2) = exp(x - m2)` proved directly
for every abstract exponential function `E` (and witnessed by `expPolyEquivB`). -/
theorem onlineSoftmax_rescaling_sound :
    ∀ env : ExpEnv,
      (ExpRealExpr.mul (.exp (.sub (.var 0) (.var 1))) (.exp (.sub (.var 1) (.var 2)))).eval env =
      (ExpRealExpr.exp (.sub (.var 0) (.var 2))).eval env := by
  intro env
  simp only [ExpRealExpr.eval]
  rw [← env.exp_add]
  congr 1
  grind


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


private theorem rat_max_comm (a b : Rat) : max a b = max b a := by
  simp only [max]
  by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ a <;> simp [h1, h2] <;> grind


private theorem rat_max_assoc (a b c : Rat) : max (max a b) c = max a (max b c) := by
  simp only [max]
  by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ c <;> by_cases h3 : a ≤ c <;>
    simp [h1, h2, h3] <;> grind


private theorem rat_max_self (a : Rat) : max a a = a := by
  simp [max]


private theorem rat_min_comm (a b : Rat) : min a b = min b a := by
  simp only [min]
  by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ a <;> simp [h1, h2] <;> grind


private theorem rat_min_assoc (a b c : Rat) : min (min a b) c = min a (min b c) := by
  simp only [min]
  by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ c <;> by_cases h3 : a ≤ c <;>
    simp [h1, h2, h3] <;> grind


private theorem rat_min_self (a : Rat) : min a a = a := by
  simp [min]


private theorem insertSortedUnique_nonempty (p : ExpPoly) (qs : List ExpPoly) :
    insertSortedUnique p qs ≠ [] := by
  cases qs with
  | nil => simp [insertSortedUnique]
  | cons q qs =>
    unfold insertSortedUnique
    cases p.cmp q <;> simp


private theorem evalMaxList_cons_nonempty (env : ExpEnv) (p : ExpPoly) :
    ∀ (qs : List ExpPoly), qs ≠ [] → evalMaxList env (p :: qs) = max (p.eval env) (evalMaxList env qs)
  | [], h => absurd rfl h
  | _ :: _, _ => rfl


private theorem evalMinList_cons_nonempty (env : ExpEnv) (p : ExpPoly) :
    ∀ (qs : List ExpPoly), qs ≠ [] → evalMinList env (p :: qs) = min (p.eval env) (evalMinList env qs)
  | [], h => absurd rfl h
  | _ :: _, _ => rfl


private theorem evalMaxList_insertSortedUnique (env : ExpEnv) (p : ExpPoly) :
    ∀ (qs : List ExpPoly), qs ≠ [] →
      evalMaxList env (insertSortedUnique p qs) = max (p.eval env) (evalMaxList env qs)
  | [], h => absurd rfl h
  | [q], _ => by
    unfold insertSortedUnique
    cases hc : p.cmp q with
    | lt => rfl
    | eq =>
      have hpq := ExpPoly.cmp_eq_iff p q hc
      subst hpq
      simp [evalMaxList, rat_max_self]
    | gt =>
      simp [evalMaxList, insertSortedUnique, rat_max_comm]
  | q :: r :: rs, _ => by
    unfold insertSortedUnique
    cases hc : p.cmp q with
    | lt => rfl
    | eq =>
      have hpq := ExpPoly.cmp_eq_iff p q hc
      subst hpq
      simp only [evalMaxList]
      rw [← rat_max_assoc, rat_max_self]
    | gt =>
      have hne : insertSortedUnique p (r :: rs) ≠ [] := insertSortedUnique_nonempty p (r :: rs)
      rw [evalMaxList_cons_nonempty env q _ hne]
      rw [evalMaxList_insertSortedUnique env p (r :: rs) (by simp)]
      simp only [evalMaxList]
      rw [← rat_max_assoc, rat_max_comm (q.eval env) (p.eval env), rat_max_assoc]


private theorem evalMinList_insertSortedUnique (env : ExpEnv) (p : ExpPoly) :
    ∀ (qs : List ExpPoly), qs ≠ [] →
      evalMinList env (insertSortedUnique p qs) = min (p.eval env) (evalMinList env qs)
  | [], h => absurd rfl h
  | [q], _ => by
    unfold insertSortedUnique
    cases hc : p.cmp q with
    | lt => rfl
    | eq =>
      have hpq := ExpPoly.cmp_eq_iff p q hc
      subst hpq
      simp [evalMinList, rat_min_self]
    | gt =>
      simp [evalMinList, insertSortedUnique, rat_min_comm]
  | q :: r :: rs, _ => by
    unfold insertSortedUnique
    cases hc : p.cmp q with
    | lt => rfl
    | eq =>
      have hpq := ExpPoly.cmp_eq_iff p q hc
      subst hpq
      simp only [evalMinList]
      rw [← rat_min_assoc, rat_min_self]
    | gt =>
      have hne : insertSortedUnique p (r :: rs) ≠ [] := insertSortedUnique_nonempty p (r :: rs)
      rw [evalMinList_cons_nonempty env q _ hne]
      rw [evalMinList_insertSortedUnique env p (r :: rs) (by simp)]
      simp only [evalMinList]
      rw [← rat_min_assoc, rat_min_comm (q.eval env) (p.eval env), rat_min_assoc]


private theorem canonACIList_nonempty : ∀ {xs : List ExpPoly}, xs ≠ [] → canonACIList xs ≠ []
  | [], h => absurd rfl h
  | p :: ps, _ => insertSortedUnique_nonempty p (canonACIList ps)


/-- **AC+I `max` soundness**: sorting and deduplicating a list of `ExpPoly`s preserves its `max`
value under every `ExpEnv`. -/
theorem evalMaxList_canonACIList (env : ExpEnv) :
    ∀ (xs : List ExpPoly), evalMaxList env (canonACIList xs) = evalMaxList env xs
  | [] => rfl
  | [p] => rfl
  | p :: q :: rs => by
    have hne : canonACIList (q :: rs) ≠ [] := canonACIList_nonempty (by simp)
    change evalMaxList env (insertSortedUnique p (canonACIList (q :: rs))) = _
    rw [evalMaxList_insertSortedUnique env p _ hne, evalMaxList_canonACIList env (q :: rs)]
    rfl


/-- **AC+I `min` soundness**: sorting and deduplicating a list of `ExpPoly`s preserves its `min`
value under every `ExpEnv`. -/
theorem evalMinList_canonACIList (env : ExpEnv) :
    ∀ (xs : List ExpPoly), evalMinList env (canonACIList xs) = evalMinList env xs
  | [] => rfl
  | [p] => rfl
  | p :: q :: rs => by
    have hne : canonACIList (q :: rs) ≠ [] := canonACIList_nonempty (by simp)
    change evalMinList env (insertSortedUnique p (canonACIList (q :: rs))) = _
    rw [evalMinList_insertSortedUnique env p _ hne, evalMinList_canonACIList env (q :: rs)]
    rfl


private theorem evalMaxList_append (env : ExpEnv) :
    ∀ (xs ys : List ExpPoly), xs ≠ [] → ys ≠ [] →
      evalMaxList env (xs ++ ys) = max (evalMaxList env xs) (evalMaxList env ys)
  | [], _, hx, _ => absurd rfl hx
  | [x], ys, _, hy => evalMaxList_cons_nonempty env x ys hy
  | x :: x2 :: xs, ys, _, hy => by
    have hne : (x2 :: xs) ++ ys ≠ [] := by simp
    change evalMaxList env (x :: ((x2 :: xs) ++ ys)) = _
    rw [evalMaxList_cons_nonempty env x _ hne, evalMaxList_append env (x2 :: xs) ys (by simp) hy]
    change max (x.eval env) (max (evalMaxList env (x2 :: xs)) (evalMaxList env ys)) =
      max (max (x.eval env) (evalMaxList env (x2 :: xs))) (evalMaxList env ys)
    rw [rat_max_assoc]


private theorem evalMinList_append (env : ExpEnv) :
    ∀ (xs ys : List ExpPoly), xs ≠ [] → ys ≠ [] →
      evalMinList env (xs ++ ys) = min (evalMinList env xs) (evalMinList env ys)
  | [], _, hx, _ => absurd rfl hx
  | [x], ys, _, hy => evalMinList_cons_nonempty env x ys hy
  | x :: x2 :: xs, ys, _, hy => by
    have hne : (x2 :: xs) ++ ys ≠ [] := by simp
    change evalMinList env (x :: ((x2 :: xs) ++ ys)) = _
    rw [evalMinList_cons_nonempty env x _ hne, evalMinList_append env (x2 :: xs) ys (by simp) hy]
    change min (x.eval env) (min (evalMinList env (x2 :: xs)) (evalMinList env ys)) =
      min (min (x.eval env) (evalMinList env (x2 :: xs))) (evalMinList env ys)
    rw [rat_min_assoc]


private theorem flattenSame?_max_sound (env : ExpEnv) :
    ∀ (e : LatticeExpr) (xs : List ExpPoly),
      e.flattenSame? .fmax = some xs → xs ≠ [] ∧ evalMaxList env xs = e.eval env
  | .leaf ex, xs, h => by
    simp only [LatticeExpr.flattenSame?, Option.some.injEq] at h
    subst h
    exact ⟨by simp, by simp [evalMaxList, LatticeExpr.eval, ExpPoly.eval_ofExpr]⟩
  | .bin op' a b, xs, h => by
    unfold LatticeExpr.flattenSame? at h
    cases op' with
    | fmin =>
      have hne : (LatticeOp.fmin == LatticeOp.fmax) = false := by decide
      simp [hne] at h
    | fmax =>
      have heq : (LatticeOp.fmax == LatticeOp.fmax) = true := by decide
      simp only [heq, ↓reduceIte, Option.bind_eq_bind] at h
      cases ha : a.flattenSame? .fmax with
      | none => simp [ha] at h
      | some la =>
        cases hb : b.flattenSame? .fmax with
        | none => simp [ha, hb] at h
        | some lb =>
          simp only [ha, hb, Option.bind_some, Option.pure_def, Option.some.injEq] at h
          subst h
          obtain ⟨hna, hea⟩ := flattenSame?_max_sound env a la ha
          obtain ⟨hnb, heb⟩ := flattenSame?_max_sound env b lb hb
          refine ⟨by intro he; cases la <;> simp at hna he, ?_⟩
          rw [evalMaxList_append env la lb hna hnb, hea, heb]
          rfl


private theorem flattenSame?_min_sound (env : ExpEnv) :
    ∀ (e : LatticeExpr) (xs : List ExpPoly),
      e.flattenSame? .fmin = some xs → xs ≠ [] ∧ evalMinList env xs = e.eval env
  | .leaf ex, xs, h => by
    simp only [LatticeExpr.flattenSame?, Option.some.injEq] at h
    subst h
    exact ⟨by simp, by simp [evalMinList, LatticeExpr.eval, ExpPoly.eval_ofExpr]⟩
  | .bin op' a b, xs, h => by
    unfold LatticeExpr.flattenSame? at h
    cases op' with
    | fmax =>
      have hne : (LatticeOp.fmax == LatticeOp.fmin) = false := by decide
      simp [hne] at h
    | fmin =>
      have heq : (LatticeOp.fmin == LatticeOp.fmin) = true := by decide
      simp only [heq, ↓reduceIte, Option.bind_eq_bind] at h
      cases ha : a.flattenSame? .fmin with
      | none => simp [ha] at h
      | some la =>
        cases hb : b.flattenSame? .fmin with
        | none => simp [ha, hb] at h
        | some lb =>
          simp only [ha, hb, Option.bind_some, Option.pure_def, Option.some.injEq] at h
          subst h
          obtain ⟨hna, hea⟩ := flattenSame?_min_sound env a la ha
          obtain ⟨hnb, heb⟩ := flattenSame?_min_sound env b lb hb
          refine ⟨by intro he; cases la <;> simp at hna he, ?_⟩
          rw [evalMinList_append env la lb hna hnb, hea, heb]
          rfl


private theorem expPolyList_eq_of_beq :
    ∀ {xs ys : List ExpPoly}, (xs == ys) = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    change ((x == y) && (xs == ys)) = true at h
    rw [Bool.and_eq_true] at h
    rw [ExpPoly.eq_of_beq h.1, expPolyList_eq_of_beq h.2]


/-- **Soundness of `latticeEquivB`**: AC+I canonicalization (flattening, sorting, deduplicating)
proves exact equality of `max`/`min` trees over `ExpRealExpr` under every `ExpEnv`. -/
theorem latticeEquivB_sound {op : LatticeOp} {e1 e2 : LatticeExpr}
    (h : latticeEquivB op e1 e2 = true) :
    ∀ env : ExpEnv, e1.eval env = e2.eval env := by
  intro env
  unfold latticeEquivB at h
  cases h1 : e1.flattenSame? op with
  | none => simp [h1] at h
  | some l1 =>
    cases h2 : e2.flattenSame? op with
    | none => simp [h1, h2] at h
    | some l2 =>
      simp only [h1, h2] at h
      have hcan : canonACIList l1 = canonACIList l2 := expPolyList_eq_of_beq h
      cases op with
      | fmax =>
        have ⟨_, he1⟩ := flattenSame?_max_sound env e1 l1 h1
        have ⟨_, he2⟩ := flattenSame?_max_sound env e2 l2 h2
        rw [← he1, ← he2, ← evalMaxList_canonACIList env l1, ← evalMaxList_canonACIList env l2, hcan]
      | fmin =>
        have ⟨_, he1⟩ := flattenSame?_min_sound env e1 l1 h1
        have ⟨_, he2⟩ := flattenSame?_min_sound env e2 l2 h2
        rw [← he1, ← he2, ← evalMinList_canonACIList env l1, ← evalMinList_canonACIList env l2, hcan]


/-! ## Opt-in exponential rational functions (`ExpRat`, strictly under `EquivTier.idealReal`) -/


private theorem ExpEnv.expFn_mul_neg (env : ExpEnv) (x : Rat) :
    env.expFn x * env.expFn (-x) = 1 := by
  rw [← env.exp_add]
  have h0 : x + -x = 0 := by grind
  rw [h0, env.exp_zero]


private theorem ExpEnv.exp2Fn_mul_neg (env : ExpEnv) (x : Rat) :
    env.exp2Fn x * env.exp2Fn (-x) = 1 := by
  rw [← env.exp2_add]
  have h0 : x + -x = 0 := by grind
  rw [h0, env.exp2_zero]


private theorem ExpEnv.expFn_ne_zero (env : ExpEnv) (x : Rat) : env.expFn x ≠ 0 := by
  intro h
  have h1 := env.expFn_mul_neg x
  rw [h] at h1
  simp at h1


private theorem ExpEnv.exp2Fn_ne_zero (env : ExpEnv) (x : Rat) : env.exp2Fn x ≠ 0 := by
  intro h
  have h1 := env.exp2Fn_mul_neg x
  rw [h] at h1
  simp at h1


/-- **Soundness of `ExpRat.foldMonoDenom`**: folding a nonzero exponential monomial denominator
`1 / (c * exp(ea) * exp2(e2a)) = c⁻¹ * exp(-ea) * exp2(-e2a)` is exact under EVERY `ExpEnv`. -/
theorem ExpRat.eval_foldMonoDenom (env : ExpEnv) (r : ExpRat) :
    r.foldMonoDenom.eval env = r.eval env := by
  rcases r with ⟨num, den⟩
  unfold ExpRat.foldMonoDenom
  cases den with
  | mk ts =>
    cases ts with
    | nil => rfl
    | cons m c rest =>
      cases m with
      | mk vs as ea e2a rs =>
        cases vs with
        | cons _ _ => rfl
        | nil =>
          cases as with
          | cons _ _ => rfl
          | nil =>
            cases rs with
            | cons _ _ => rfl
            | nil =>
              cases rest with
              | cons _ _ _ => rfl
              | nil =>
                dsimp only
                split
                · rfl
                · rename_i hc0
                  have hcne : c ≠ 0 := by
                    intro h; simp [h] at hc0
                  have hene := env.expFn_ne_zero (ea.eval env)
                  have he2ne := env.exp2Fn_ne_zero (e2a.eval env)
                  have hmul1 := env.expFn_mul_neg (ea.eval env)
                  have hmul2 := env.exp2Fn_mul_neg (e2a.eval env)
                  have hden : (ExpPoly.mk (.cons (.mk [] [] ea e2a .nil) c .nil)).eval env =
                      c * env.expFn (ea.eval env) * env.exp2Fn (e2a.eval env) := by
                    simp [ExpPoly.eval, ExpTerms.eval, ExpMono.eval, evalMono, ExpPolyList.eval]
                    grind
                  have hinv : (ExpPoly.mk (.cons (.mk [] [] ea.neg e2a.neg .nil) c⁻¹ .nil)).eval env =
                      c⁻¹ * env.expFn (-(ea.eval env)) * env.exp2Fn (-(e2a.eval env)) := by
                    simp [ExpPoly.eval, ExpTerms.eval, ExpMono.eval, evalMono, ExpPolyList.eval,
                      ExpPoly.eval_neg]
                    grind
                  have hprod : (c * env.expFn (ea.eval env) * env.exp2Fn (e2a.eval env)) *
                      (c⁻¹ * env.expFn (-(ea.eval env)) * env.exp2Fn (-(e2a.eval env))) = 1 := by
                    have hc : c * c⁻¹ = 1 := Rat.mul_inv_cancel c hcne
                    calc (c * env.expFn (ea.eval env) * env.exp2Fn (e2a.eval env)) *
                          (c⁻¹ * env.expFn (-(ea.eval env)) * env.exp2Fn (-(e2a.eval env)))
                        = (c * c⁻¹) * (env.expFn (ea.eval env) * env.expFn (-(ea.eval env))) *
                          (env.exp2Fn (e2a.eval env) * env.exp2Fn (-(e2a.eval env))) := by grind
                      _ = 1 * 1 * 1 := by rw [hc, hmul1, hmul2]
                      _ = 1 := by grind
                  have hden_ne : c * env.expFn (ea.eval env) * env.exp2Fn (e2a.eval env) ≠ 0 := by
                    intro hz
                    rw [hz] at hprod
                    simp at hprod
                  simp only [ExpRat.eval, ExpPoly.eval_mul, ExpPoly.eval_const, hden, hinv]
                  have h1 : (num.eval env * (c⁻¹ * env.expFn (-(ea.eval env)) * env.exp2Fn (-(e2a.eval env)))) / 1 =
                      num.eval env * (c⁻¹ * env.expFn (-(ea.eval env)) * env.exp2Fn (-(e2a.eval env))) := by
                    grind
                  rw [h1]
                  have hdiv_inv : ∀ (a b bi : Rat), b ≠ 0 → b * bi = 1 → a * bi = a / b := by
                    intro a b bi hb hbi
                    have hbi_eq : bi = b⁻¹ := by
                      have h1 := congrArg (· * b⁻¹) hbi
                      have h2 : b * bi * b⁻¹ = bi * (b * b⁻¹) := by grind
                      rw [h2, Rat.mul_inv_cancel b hb] at h1
                      grind
                    rw [hbi_eq]
                    rfl
                  exact hdiv_inv (num.eval env)
                    (c * env.expFn (ea.eval env) * env.exp2Fn (e2a.eval env))
                    (c⁻¹ * env.expFn (-(ea.eval env)) * env.exp2Fn (-(e2a.eval env)))
                    hden_ne hprod


private theorem ExpPoly.monoQuotient?_sound {p1 p2 : ExpPoly} {dm : ExpMono} {dc : Rat}
    (h : p1.monoQuotient? p2 = some (dm, dc)) (env : ExpEnv) :
    p2.eval env = (dc * dm.eval env) * p1.eval env := by
  unfold ExpPoly.monoQuotient? at h
  cases p1 with
  | mk ts1 =>
    cases p2 with
    | mk ts2 =>
      cases ts1 with
      | nil => cases h
      | cons m1 c1 r1 =>
        cases m1 with
        | mk v1 a1 e1 e21 rs1 =>
          cases ts2 with
          | nil => cases h
          | cons m2 c2 r2 =>
            cases m2 with
            | mk v2 a2 e2 e22 rs2 =>
              dsimp only at h
              split at h
              · cases h
              · split at h
                · split at h
                  · rename_i hsc
                    simp only [Option.some.injEq, Prod.mk.injEq] at h
                    obtain ⟨rfl, rfl⟩ := h
                    have heq := ExpPoly.eq_of_beq hsc
                    rw [← heq]
                    simp only [ExpPoly.eval, ExpTerms.eval_scale]
                  · cases h
                · cases h


/-- **Soundness of `expRatEquivB`**: whenever `expRatEquivB r1 r2 = true`, `r1` and `r2` evaluate
to the exact same rational number under every `ExpEnv` where both denominators are nonzero. -/
theorem expRatEquivB_sound {r1 r2 : ExpRat} (h : expRatEquivB r1 r2 = true) :
    ∀ env : ExpEnv, r1.denom.eval env ≠ 0 → r2.denom.eval env ≠ 0 →
      r1.eval env = r2.eval env := by
  intro env hd1 hd2
  have hfold1 := ExpRat.eval_foldMonoDenom env r1
  have hfold2 := ExpRat.eval_foldMonoDenom env r2
  rw [← hfold1, ← hfold2]
  have hd_nonzero : ∀ r : ExpRat, r.denom.eval env ≠ 0 → r.foldMonoDenom.denom.eval env ≠ 0 := by
    intro r hdr
    rcases r with ⟨num, den⟩
    unfold ExpRat.foldMonoDenom
    cases den with
    | mk ts =>
      cases ts with
      | nil => exact hdr
      | cons m c rest =>
        cases m with
        | mk vs as ea e2a rs =>
          cases vs with
          | cons _ _ => exact hdr
          | nil =>
            cases as with
            | cons _ _ => exact hdr
            | nil =>
              cases rs with
              | cons _ _ => exact hdr
              | nil =>
                cases rest with
                | cons _ _ _ => exact hdr
                | nil =>
                  dsimp only
                  split
                  · exact hdr
                  · simp [ExpPoly.eval_const]
  have ha_ne : r1.foldMonoDenom.denom.eval env ≠ 0 := hd_nonzero r1 hd1
  have hb_ne : r2.foldMonoDenom.denom.eval env ≠ 0 := hd_nonzero r2 hd2
  have hcross : ∀ (n1 d1 n2 d2 : Rat), d1 ≠ 0 → d2 ≠ 0 → n1 * d2 = n2 * d1 → n1 / d1 = n2 / d2 := by
    intro n1 d1 n2 d2 hd1' hd2' hmul
    have hstep := congrArg (· * d1⁻¹ * d2⁻¹) hmul
    have hl : n1 * d2 * d1⁻¹ * d2⁻¹ = (n1 * d1⁻¹) * (d2 * d2⁻¹) := by grind
    have hr : n2 * d1 * d1⁻¹ * d2⁻¹ = (n2 * d2⁻¹) * (d1 * d1⁻¹) := by grind
    rw [hl, hr, Rat.mul_inv_cancel d2 hd2', Rat.mul_inv_cancel d1 hd1'] at hstep
    change n1 * d1⁻¹ = n2 * d2⁻¹
    grind
  unfold expRatEquivB at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · rename_i hdEq
      have hde := ExpPoly.eq_of_beq hdEq
      have hne := ExpPoly.eq_of_beq h
      simp [ExpRat.eval, hde, hne]
    · cases hmq : r1.foldMonoDenom.denom.monoQuotient? r2.foldMonoDenom.denom with
      | none =>
        rw [hmq] at h
        have hmul := ExpPoly.eq_of_beq h
        have hev := congrArg (ExpPoly.eval env) hmul
        simp only [ExpPoly.eval_mul] at hev
        exact hcross _ _ _ _ ha_ne hb_ne hev
      | some p =>
        rcases p with ⟨dm, dc⟩
        rw [hmq] at h
        dsimp only at h
        cases hnumCase : r1.foldMonoDenom.numer with
        | mk aNumTerms =>
          rw [hnumCase] at h
          dsimp only at h
          split at h
          · rename_i hnum
            have hdm := ExpPoly.monoQuotient?_sound hmq env
            have hnm_eq := ExpPoly.eq_of_beq hnum
            have hnm : r2.foldMonoDenom.numer.eval env =
                (dc * dm.eval env) * r1.foldMonoDenom.numer.eval env := by
              rw [← hnm_eq, hnumCase]
              simp only [ExpPoly.eval, ExpTerms.eval_scale]
            apply hcross _ _ _ _ ha_ne hb_ne
            rw [hdm, hnm]
            grind
          · have hmul := ExpPoly.eq_of_beq h
            have hev := congrArg (ExpPoly.eval env) hmul
            simp only [ExpPoly.eval_mul] at hev
            unfold ExpRat.eval
            rw [hnumCase]
            exact hcross _ _ _ _ ha_ne hb_ne hev


/-! ## Deterministic multi-seed rational Schwartz-Zippel fast refutation oracle -/


/-- **Soundness of `schwartzZippelRefuteB`**: if the oracle returns `some env`, then
`e1.eval env ≠ e2.eval env`, giving an explicit counterexample proving `e1` and `e2` are NOT
algebraically equivalent. -/
theorem schwartzZippelRefuteB_sound {e1 e2 : RealExpr} {seeds : List (Nat → Rat)} {env : Nat → Rat}
    (h : schwartzZippelRefuteB e1 e2 seeds = some env) :
    e1.eval env ≠ e2.eval env := by
  induction seeds with
  | nil => simp [schwartzZippelRefuteB] at h
  | cons s rest ih =>
    unfold schwartzZippelRefuteB at h
    split at h
    · rename_i hne
      simp only [Option.some.injEq] at h
      subst h
      intro heq
      simp [heq] at hne
    · exact ih h


/-- **Non-equivalence corollary**: any witness returned by `schwartzZippelRefuteB` guarantees
`idealRealEquivB e1 e2 = false`. -/
theorem schwartzZippelRefuteB_implies_not_equiv {e1 e2 : RealExpr} {seeds : List (Nat → Rat)}
    {env : Nat → Rat} (h : schwartzZippelRefuteB e1 e2 seeds = some env) :
    idealRealEquivB e1 e2 = false := by
  cases heq : idealRealEquivB e1 e2
  · rfl
  · exfalso
    exact schwartzZippelRefuteB_sound h (idealRealEquivB_sound heq env)


/-- **Soundness of `schwartzZippelRefuteExpB`**: any returned `some env` satisfies
`e1.eval env ≠ e2.eval env` (and hence `expPolyEquivB e1 e2 = false`). -/
theorem schwartzZippelRefuteExpB_sound {e1 e2 : ExpRealExpr} {seeds : List ExpEnv} {env : ExpEnv}
    (h : schwartzZippelRefuteExpB e1 e2 seeds = some env) :
    e1.eval env ≠ e2.eval env := by
  induction seeds with
  | nil => simp [schwartzZippelRefuteExpB] at h
  | cons s rest ih =>
    unfold schwartzZippelRefuteExpB at h
    split at h
    · rename_i hne
      simp only [Option.some.injEq] at h
      subst h
      intro heq
      simp [heq] at hne
    · exact ih h


theorem schwartzZippelRefuteExpB_implies_not_equiv {e1 e2 : ExpRealExpr} {seeds : List ExpEnv}
    {env : ExpEnv} (h : schwartzZippelRefuteExpB e1 e2 seeds = some env) :
    expPolyEquivB e1 e2 = false := by
  cases heq : expPolyEquivB e1 e2
  · rfl
  · exfalso
    exact schwartzZippelRefuteExpB_sound h (expPolyEquivB_sound heq env)


/-! ## Non-constant truncated power-series homomorphism (`Dual3 = Q[ε]/(ε³)`) for Schwartz-Zippel refutation

Over `Rat` alone, every total group homomorphism `(Q, +, 0) → (Q*, *, 1)` is constant `1` because
`Q` is divisible. Evaluating in the commutative `Q`-algebra `Dual3 := Q[ε] / (ε³)` admits genuine
**non-constant** total homomorphisms `Dual3.homExp k (c0 + c1*ε + c2*ε²) := 1 + (k*c0)*ε + ((k*c0)²/2 + k*c1)*ε²`
for any `k ≠ 0`, satisfying `homExp k 0 = 1` and `homExp k (x + y) = homExp k x * homExp k y`
identically while refuting `exp(a) ≠ exp(b)`, `exp(a) ≠ exp2(a)`, and `exp(a)^2 ≠ 2*exp(a) - 1`
in O(|e1| + |e2|) per seed. -/


theorem Dual3.homExp_nonconst {k : Rat} (hk : k ≠ 0) :
    Dual3.homExp k (Dual3.ofRat 1) ≠ Dual3.homExp k Dual3.zero := by
  intro h
  simp only [Dual3.homExp, Dual3.ofRat, Dual3.zero, Dual3.mk.injEq] at h
  have h1 : k = 0 := by grind
  exact hk h1


private theorem Dual3.add_comm (x y : Dual3) : x.add y = y.add x := by
  cases x; cases y; simp only [Dual3.add, Dual3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩


private theorem Dual3.add_assoc (x y z : Dual3) : (x.add y).add z = x.add (y.add z) := by
  cases x; cases y; cases z; simp only [Dual3.add, Dual3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩


private theorem Dual3.zero_add (x : Dual3) : Dual3.zero.add x = x := by
  cases x; simp only [Dual3.zero, Dual3.add, Dual3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩


private theorem Dual3.add_zero (x : Dual3) : x.add Dual3.zero = x := by
  cases x; simp only [Dual3.zero, Dual3.add, Dual3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩


private theorem Dual3.mul_comm (x y : Dual3) : x.mul y = y.mul x := by
  cases x; cases y; simp only [Dual3.mul, Dual3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩


private theorem Dual3.mul_assoc (x y z : Dual3) : (x.mul y).mul z = x.mul (y.mul z) := by
  cases x; cases y; cases z; simp only [Dual3.mul, Dual3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩


private theorem Dual3.one_mul (x : Dual3) : Dual3.one.mul x = x := by
  cases x; simp only [Dual3.one, Dual3.mul, Dual3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩


private theorem Dual3.mul_one (x : Dual3) : x.mul Dual3.one = x := by
  cases x; simp only [Dual3.one, Dual3.mul, Dual3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩


private theorem Dual3.zero_mul (x : Dual3) : Dual3.zero.mul x = Dual3.zero := by
  cases x; simp only [Dual3.zero, Dual3.mul, Dual3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩


private theorem Dual3.left_distrib (x y z : Dual3) :
    x.mul (y.add z) = (x.mul y).add (x.mul z) := by
  cases x; cases y; cases z; simp only [Dual3.mul, Dual3.add, Dual3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩


private theorem Dual3.right_distrib (x y z : Dual3) :
    (x.add y).mul z = (x.mul z).add (y.mul z) := by
  cases x; cases y; cases z; simp only [Dual3.mul, Dual3.add, Dual3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩


private theorem Dual3.ofRat_add (a b : Rat) :
    Dual3.ofRat (a + b) = (Dual3.ofRat a).add (Dual3.ofRat b) := by
  simp only [Dual3.ofRat, Dual3.add, Dual3.mk.injEq]; exact ⟨trivial, by grind, by grind⟩


private theorem Dual3.ofRat_mul (a b : Rat) :
    Dual3.ofRat (a * b) = (Dual3.ofRat a).mul (Dual3.ofRat b) := by
  simp only [Dual3.ofRat, Dual3.mul, Dual3.mk.injEq]; exact ⟨trivial, by grind, by grind⟩


private theorem Dual3.ofRat_neg (a : Rat) :
    Dual3.ofRat (-a) = (Dual3.ofRat a).neg := by
  simp only [Dual3.ofRat, Dual3.neg, Dual3.mk.injEq]; exact ⟨trivial, by grind, by grind⟩


private theorem Dual3.neg_add (x y : Dual3) : (x.add y).neg = x.neg.add y.neg := by
  cases x; cases y; simp only [Dual3.neg, Dual3.add, Dual3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩


private theorem Dual3.neg_mul (x y : Dual3) : (x.neg).mul y = (x.mul y).neg := by
  cases x; cases y; simp only [Dual3.neg, Dual3.mul, Dual3.mk.injEq]; exact ⟨by grind, by grind, by grind⟩


private theorem Dual3.sub_eq_add_neg (x y : Dual3) : x.sub y = x.add y.neg := by
  cases x; cases y; simp only [Dual3.sub, Dual3.add, Dual3.neg, Dual3.mk.injEq]
  exact ⟨by grind, by grind, by grind⟩


private theorem evalMonoDual_mulMono (ρ : Nat → Dual3) :
    ∀ (xs ys : List Nat), evalMonoDual ρ (mulMono xs ys) = (evalMonoDual ρ xs).mul (evalMonoDual ρ ys)
  | [], ys => by simp [mulMono, evalMonoDual, Dual3.one_mul]
  | x :: xs, [] => by simp [mulMono, evalMonoDual, Dual3.mul_one]
  | x :: xs, y :: ys => by
    unfold mulMono
    split
    · simp only [evalMonoDual]
      rw [evalMonoDual_mulMono ρ xs (y :: ys)]
      simp only [evalMonoDual, Dual3.mul_assoc]
    · simp only [evalMonoDual]
      rw [evalMonoDual_mulMono ρ (x :: xs) ys]
      simp only [evalMonoDual]
      generalize ρ x = rx
      generalize ρ y = ry
      generalize evalMonoDual ρ xs = rxs
      generalize evalMonoDual ρ ys = rys
      cases rx; cases ry; cases rxs; cases rys
      simp only [Dual3.mul, Dual3.mk.injEq]
      exact ⟨by grind, by grind, by grind⟩


private theorem ExpTerms.evalDual_add (env : ExpDualEnv) :
    ∀ (xs ys : ExpTerms), (ExpTerms.add xs ys).evalDual env = (xs.evalDual env).add (ys.evalDual env)
  | .nil, ys => by simp [ExpTerms.add, ExpTerms.evalDual, Dual3.zero_add]
  | .cons m1 c1 xs, .nil => by simp [ExpTerms.add, ExpTerms.evalDual, Dual3.add_zero]
  | .cons m1 c1 xs, .cons m2 c2 ys => by
    unfold ExpTerms.add
    cases hcmp : m1.cmp m2 with
    | lt =>
      simp only [ExpTerms.evalDual]
      rw [ExpTerms.evalDual_add env xs (.cons m2 c2 ys)]
      simp only [ExpTerms.evalDual, Dual3.add_assoc]
    | gt =>
      simp only [ExpTerms.evalDual]
      rw [ExpTerms.evalDual_add env (.cons m1 c1 xs) ys]
      simp only [ExpTerms.evalDual]
      rw [← Dual3.add_assoc, Dual3.add_comm ((Dual3.ofRat c2).mul _), Dual3.add_assoc]
    | eq =>
      have hm := ExpMono.cmp_eq_iff m1 m2 hcmp
      subst hm
      dsimp only
      split
      · rename_i hzero
        have hz : c1 + c2 = 0 := beq_iff_eq.mp hzero
        rw [ExpTerms.evalDual_add env xs ys]
        simp only [ExpTerms.evalDual]
        have hsum : ((Dual3.ofRat c1).mul (m1.evalDual env)).add ((Dual3.ofRat c2).mul (m1.evalDual env)) = Dual3.zero := by
          rw [← Dual3.right_distrib, ← Dual3.ofRat_add, hz]
          exact Dual3.zero_mul _
        calc (xs.evalDual env).add (ys.evalDual env)
            = Dual3.zero.add ((xs.evalDual env).add (ys.evalDual env)) := (Dual3.zero_add _).symm
          _ = (((Dual3.ofRat c1).mul (m1.evalDual env)).add ((Dual3.ofRat c2).mul (m1.evalDual env))).add
                ((xs.evalDual env).add (ys.evalDual env)) := by rw [hsum]
          _ = ((Dual3.ofRat c1).mul (m1.evalDual env) |>.add (xs.evalDual env)).add
                ((Dual3.ofRat c2).mul (m1.evalDual env) |>.add (ys.evalDual env)) := by
              rw [Dual3.add_assoc, ← Dual3.add_assoc ((Dual3.ofRat c2).mul _),
                  Dual3.add_comm ((Dual3.ofRat c2).mul _) (xs.evalDual env),
                  Dual3.add_assoc (xs.evalDual env), ← Dual3.add_assoc]
      · simp only [ExpTerms.evalDual]
        rw [ExpTerms.evalDual_add env xs ys, Dual3.ofRat_add, Dual3.right_distrib]
        rw [Dual3.add_assoc, ← Dual3.add_assoc ((Dual3.ofRat c2).mul _),
            Dual3.add_comm ((Dual3.ofRat c2).mul _) (xs.evalDual env),
            Dual3.add_assoc (xs.evalDual env), ← Dual3.add_assoc]


private theorem ExpPoly.evalDual_add (env : ExpDualEnv) (p q : ExpPoly) :
    (p.add q).evalDual env = (p.evalDual env).add (q.evalDual env) := by
  cases p; cases q; exact ExpTerms.evalDual_add env _ _


private theorem ExpTerms.evalDual_neg (env : ExpDualEnv) :
    ∀ (xs : ExpTerms), (ExpTerms.neg xs).evalDual env = (xs.evalDual env).neg
  | .nil => by simp [ExpTerms.neg, ExpTerms.evalDual, Dual3.zero, Dual3.neg]
  | .cons m c rest => by
    simp only [ExpTerms.neg, ExpTerms.evalDual]
    rw [ExpTerms.evalDual_neg env rest, Dual3.ofRat_neg, Dual3.neg_mul, Dual3.neg_add]


private theorem ExpPoly.evalDual_neg (env : ExpDualEnv) (p : ExpPoly) :
    p.neg.evalDual env = (p.evalDual env).neg := by
  cases p; exact ExpTerms.evalDual_neg env _


private theorem ExpPoly.evalDual_sub (env : ExpDualEnv) (p q : ExpPoly) :
    (p.sub q).evalDual env = (p.evalDual env).sub (q.evalDual env) := by
  rw [ExpPoly.sub, ExpPoly.evalDual_add, ExpPoly.evalDual_neg, Dual3.sub_eq_add_neg]


private theorem ExpPolyList.evalDual_merge (env : ExpDualEnv) :
    ∀ (xs ys : ExpPolyList), (ExpPolyList.merge xs ys).evalDual env =
      (xs.evalDual env).mul (ys.evalDual env)
  | .nil, ys => by simp [ExpPolyList.merge, ExpPolyList.evalDual, Dual3.one_mul]
  | .cons p1 xs, .nil => by simp [ExpPolyList.merge, ExpPolyList.evalDual, Dual3.mul_one]
  | .cons p1 xs, .cons p2 ys => by
    unfold ExpPolyList.merge
    cases p1.cmp p2 with
    | gt =>
      simp only [ExpPolyList.evalDual]
      rw [ExpPolyList.evalDual_merge env (.cons p1 xs) ys]
      simp only [ExpPolyList.evalDual]
      generalize env.rsqrtFn (p1.evalDual env) = rp1
      generalize env.rsqrtFn (p2.evalDual env) = rp2
      generalize xs.evalDual env = rxs
      generalize ys.evalDual env = rys
      cases rp1; cases rp2; cases rxs; cases rys
      simp only [Dual3.mul, Dual3.mk.injEq]
      exact ⟨by grind, by grind, by grind⟩
    | lt =>
      simp only [ExpPolyList.evalDual]
      rw [ExpPolyList.evalDual_merge env xs (.cons p2 ys)]
      simp only [ExpPolyList.evalDual, Dual3.mul_assoc]
    | eq =>
      simp only [ExpPolyList.evalDual]
      rw [ExpPolyList.evalDual_merge env xs (.cons p2 ys)]
      simp only [ExpPolyList.evalDual, Dual3.mul_assoc]


private theorem ExpMono.evalDual_mul (env : ExpDualEnv) (m1 m2 : ExpMono) :
    (m1.mul m2).evalDual env = (m1.evalDual env).mul (m2.evalDual env) := by
  cases m1 with | mk v1 a1 e1 e21 r1 =>
  cases m2 with | mk v2 a2 e2 e22 r2 =>
  simp only [ExpMono.mul, ExpMono.evalDual, evalMonoDual_mulMono, ExpPoly.evalDual_add,
    env.exp_add, env.exp2_add, ExpPolyList.evalDual_merge]
  generalize evalMonoDual env.varVal v1 = x1
  generalize evalMonoDual env.varVal v2 = x2
  generalize evalMonoDual env.atomVal a1 = y1
  generalize evalMonoDual env.atomVal a2 = y2
  generalize env.expFn (ExpPoly.evalDual env e1) = z1
  generalize env.expFn (ExpPoly.evalDual env e2) = z2
  generalize env.exp2Fn (ExpPoly.evalDual env e21) = w1
  generalize env.exp2Fn (ExpPoly.evalDual env e22) = w2
  generalize ExpPolyList.evalDual env r1 = u1
  generalize ExpPolyList.evalDual env r2 = u2
  cases x1; cases x2; cases y1; cases y2; cases z1; cases z2; cases w1; cases w2; cases u1; cases u2
  simp only [Dual3.mul, Dual3.mk.injEq]
  exact ⟨by grind, by grind, by grind⟩


private theorem ExpTerms.evalDual_scaleAux (env : ExpDualEnv) (m : ExpMono) (c : Rat) :
    ∀ (ys acc : ExpTerms),
      (ExpTerms.scaleAux m c ys acc).evalDual env =
        (acc.evalDual env).add (((Dual3.ofRat c).mul (m.evalDual env)).mul (ys.evalDual env))
  | .nil, acc => by
    simp only [ExpTerms.scaleAux, ExpTerms.evalDual]
    rw [Dual3.mul_comm _ Dual3.zero, Dual3.zero_mul, Dual3.add_zero]
  | .cons m2 c2 ys, acc => by
    simp only [ExpTerms.scaleAux]
    rw [ExpTerms.evalDual_scaleAux env m c ys]
    split
    · rename_i hzero
      have hz : c * c2 = 0 := beq_iff_eq.mp hzero
      simp only [ExpTerms.evalDual]
      rw [Dual3.left_distrib]
      have hterm : ((Dual3.ofRat c).mul (m.evalDual env)).mul ((Dual3.ofRat c2).mul (m2.evalDual env)) = Dual3.zero := by
        have h1 : ((Dual3.ofRat c).mul (m.evalDual env)).mul ((Dual3.ofRat c2).mul (m2.evalDual env)) =
            (Dual3.ofRat (c * c2)).mul ((m.evalDual env).mul (m2.evalDual env)) := by
          rw [Dual3.ofRat_mul]
          cases m.evalDual env; cases m2.evalDual env
          simp only [Dual3.ofRat, Dual3.mul, Dual3.mk.injEq]
          exact ⟨by grind, by grind, by grind⟩
        rw [h1, hz]; exact Dual3.zero_mul _
      rw [hterm, Dual3.zero_add]
    · rw [ExpTerms.evalDual_add]
      simp only [ExpTerms.evalDual, ExpMono.evalDual_mul, Dual3.add_zero]
      rw [Dual3.left_distrib, Dual3.add_assoc]
      congr 1
      congr 1
      rw [Dual3.ofRat_mul]
      cases m.evalDual env; cases m2.evalDual env
      simp only [Dual3.ofRat, Dual3.mul, Dual3.mk.injEq]
      exact ⟨by grind, by grind, by grind⟩


private theorem ExpTerms.evalDual_scale (env : ExpDualEnv) (m : ExpMono) (c : Rat) (ys : ExpTerms) :
    (ExpTerms.scale m c ys).evalDual env = ((Dual3.ofRat c).mul (m.evalDual env)).mul (ys.evalDual env) := by
  unfold ExpTerms.scale
  split
  · rename_i hzero
    have hz : c = 0 := beq_iff_eq.mp hzero
    simp only [ExpTerms.evalDual, hz]
    change Dual3.zero = (Dual3.zero.mul (m.evalDual env)).mul (ys.evalDual env)
    rw [Dual3.zero_mul, Dual3.zero_mul]
  · rw [ExpTerms.evalDual_scaleAux]
    simp only [ExpTerms.evalDual, Dual3.zero_add]


private theorem ExpTerms.evalDual_mulAux (env : ExpDualEnv) (ys : ExpTerms) :
    ∀ (xs acc : ExpTerms),
      (ExpTerms.mulAux ys xs acc).evalDual env =
        (acc.evalDual env).add ((xs.evalDual env).mul (ys.evalDual env))
  | .nil, acc => by
    simp only [ExpTerms.mulAux, ExpTerms.evalDual, Dual3.zero_mul, Dual3.add_zero]
  | .cons m c xs, acc => by
    simp only [ExpTerms.mulAux]
    rw [ExpTerms.evalDual_mulAux env ys xs, ExpTerms.evalDual_add, ExpTerms.evalDual_scale]
    simp only [ExpTerms.evalDual, Dual3.right_distrib, Dual3.add_assoc]


private theorem ExpPoly.evalDual_mul (env : ExpDualEnv) (p q : ExpPoly) :
    (p.mul q).evalDual env = (p.evalDual env).mul (q.evalDual env) := by
  cases p; cases q
  simp only [ExpPoly.mul, ExpPoly.evalDual, ExpTerms.mul, ExpTerms.evalDual_mulAux,
    ExpTerms.evalDual, Dual3.zero_add]


private theorem ExpPoly.evalDual_zero (env : ExpDualEnv) : ExpPoly.zero.evalDual env = Dual3.zero := rfl


private theorem ExpMono.evalDual_one (env : ExpDualEnv) : ExpMono.one.evalDual env = Dual3.one := by
  simp [ExpMono.one, ExpMono.evalDual, evalMonoDual, ExpPoly.evalDual_zero,
    env.exp_zero, env.exp2_zero, ExpPolyList.evalDual, Dual3.one_mul]


private theorem ExpPoly.evalDual_const (env : ExpDualEnv) (q : Rat) :
    (ExpPoly.const q).evalDual env = Dual3.ofRat q := by
  unfold ExpPoly.const
  split
  · rename_i hzero
    have hz : q = 0 := beq_iff_eq.mp hzero
    simp [ExpPoly.evalDual_zero, hz, Dual3.ofRat, Dual3.zero]
  · simp [ExpPoly.evalDual, ExpTerms.evalDual, ExpMono.evalDual_one, Dual3.mul_one, Dual3.add_zero]


/-- **Soundness of `ExpPoly` over `Dual3`**: `(ExpPoly.ofExpr e).evalDual env = e.evalDual env`. -/
theorem ExpPoly.evalDual_ofExpr (e : ExpRealExpr) (env : ExpDualEnv) :
    (ExpPoly.ofExpr e).evalDual env = e.evalDual env := by
  match e with
  | .const q => exact ExpPoly.evalDual_const env q
  | .var id =>
    simp [ExpPoly.ofExpr, ExpPoly.var, ExpPoly.evalDual, ExpTerms.evalDual, ExpMono.evalDual,
      evalMonoDual, ExpPoly.evalDual_zero, env.exp_zero, env.exp2_zero, ExpPolyList.evalDual,
      Dual3.one_mul, Dual3.mul_one, Dual3.add_zero, ExpRealExpr.evalDual]
    exact Dual3.one_mul _
  | .atom id =>
    simp [ExpPoly.ofExpr, ExpPoly.atom, ExpPoly.evalDual, ExpTerms.evalDual, ExpMono.evalDual,
      evalMonoDual, ExpPoly.evalDual_zero, env.exp_zero, env.exp2_zero, ExpPolyList.evalDual,
      Dual3.one_mul, Dual3.mul_one, Dual3.add_zero, ExpRealExpr.evalDual]
    exact Dual3.one_mul _
  | .rsqrtAtom a =>
    simp only [ExpPoly.ofExpr, ExpPoly.mkRsqrt, ExpPoly.evalDual, ExpTerms.evalDual,
      ExpMono.evalDual, evalMonoDual, ExpPoly.evalDual_zero, env.exp_zero, env.exp2_zero,
      ExpPolyList.evalDual, Dual3.one_mul, Dual3.mul_one, Dual3.add_zero, ExpRealExpr.evalDual,
      ExpPoly.evalDual_ofExpr a env]
    exact Dual3.one_mul _
  | .neg a =>
    simp only [ExpPoly.ofExpr, ExpPoly.evalDual_neg, ExpRealExpr.evalDual, ExpPoly.evalDual_ofExpr a env]
  | .add a b =>
    simp only [ExpPoly.ofExpr, ExpPoly.evalDual_add, ExpRealExpr.evalDual,
      ExpPoly.evalDual_ofExpr a env, ExpPoly.evalDual_ofExpr b env]
  | .sub a b =>
    simp only [ExpPoly.ofExpr, ExpPoly.evalDual_sub, ExpRealExpr.evalDual,
      ExpPoly.evalDual_ofExpr a env, ExpPoly.evalDual_ofExpr b env]
  | .mul a b =>
    simp only [ExpPoly.ofExpr, ExpPoly.evalDual_mul, ExpRealExpr.evalDual,
      ExpPoly.evalDual_ofExpr a env, ExpPoly.evalDual_ofExpr b env]
  | .fma a b c =>
    simp only [ExpPoly.ofExpr, ExpPoly.evalDual_add, ExpPoly.evalDual_mul, ExpRealExpr.evalDual,
      ExpPoly.evalDual_ofExpr a env, ExpPoly.evalDual_ofExpr b env, ExpPoly.evalDual_ofExpr c env]
  | .exp a =>
    simp only [ExpPoly.ofExpr, ExpPoly.mkExp, ExpPoly.evalDual, ExpTerms.evalDual,
      ExpMono.evalDual, evalMonoDual, ExpPoly.evalDual_zero, env.exp2_zero, ExpPolyList.evalDual,
      Dual3.one_mul, Dual3.mul_one, Dual3.add_zero, ExpRealExpr.evalDual, ExpPoly.evalDual_ofExpr a env]
    exact Dual3.one_mul _
  | .exp2 a =>
    simp only [ExpPoly.ofExpr, ExpPoly.mkExp2, ExpPoly.evalDual, ExpTerms.evalDual,
      ExpMono.evalDual, evalMonoDual, ExpPoly.evalDual_zero, env.exp_zero, ExpPolyList.evalDual,
      Dual3.one_mul, Dual3.mul_one, Dual3.add_zero, ExpRealExpr.evalDual, ExpPoly.evalDual_ofExpr a env]
    exact Dual3.one_mul _
  | .foldSum xs => exact evalDual_ofSum xs env
  | .foldProd xs => exact evalDual_ofProd xs env
where
  evalDual_ofSum : ∀ (xs : List ExpRealExpr) (env : ExpDualEnv),
      (ExpPoly.ofExpr.ofSum xs).evalDual env = ExpRealExpr.evalDual.evalDualSum env xs
    | [], _ => rfl
    | x :: xs, env => by
      simp only [ExpPoly.ofExpr.ofSum, ExpRealExpr.evalDual.evalDualSum, ExpPoly.evalDual_add,
        ExpPoly.evalDual_ofExpr x env, evalDual_ofSum xs env]
  evalDual_ofProd : ∀ (xs : List ExpRealExpr) (env : ExpDualEnv),
      (ExpPoly.ofExpr.ofProd xs).evalDual env = ExpRealExpr.evalDual.evalDualProd env xs
    | [], env => by
      simp only [ExpPoly.ofExpr.ofProd, ExpRealExpr.evalDual.evalDualProd, ExpPoly.evalDual_const]
      rfl
    | x :: xs, env => by
      simp only [ExpPoly.ofExpr.ofProd, ExpRealExpr.evalDual.evalDualProd, ExpPoly.evalDual_mul,
        ExpPoly.evalDual_ofExpr x env, evalDual_ofProd xs env]


theorem expPolyEquivB_sound_dual {e1 e2 : ExpRealExpr} (h : expPolyEquivB e1 e2 = true) :
    ∀ env : ExpDualEnv, e1.evalDual env = e2.evalDual env := by
  intro env
  have hp := ExpPoly.eq_of_beq h
  rw [← ExpPoly.evalDual_ofExpr e1 env, ← ExpPoly.evalDual_ofExpr e2 env, hp]


private theorem Dual3.beq_refl (x : Dual3) : (x == x) = true := by
  change decide (x = x) = true
  simp


theorem schwartzZippelRefuteExpDualB_sound {e1 e2 : ExpRealExpr} {seeds : List ExpDualEnv}
    {env : ExpDualEnv} (h : schwartzZippelRefuteExpDualB e1 e2 seeds = some env) :
    e1.evalDual env ≠ e2.evalDual env := by
  induction seeds with
  | nil => simp [schwartzZippelRefuteExpDualB] at h
  | cons s rest ih =>
    unfold schwartzZippelRefuteExpDualB at h
    split at h
    · rename_i hne
      simp only [Option.some.injEq] at h
      subst h
      intro heq
      rw [heq] at hne
      simp [bne, Dual3.beq_refl] at hne
    · exact ih h


theorem schwartzZippelRefuteExpDualB_implies_not_equiv {e1 e2 : ExpRealExpr}
    {seeds : List ExpDualEnv} {env : ExpDualEnv}
    (h : schwartzZippelRefuteExpDualB e1 e2 seeds = some env) :
    expPolyEquivB e1 e2 = false := by
  cases heq : expPolyEquivB e1 e2
  · rfl
  · exfalso
    exact schwartzZippelRefuteExpDualB_sound h (expPolyEquivB_sound_dual heq env)


end AIRLean.Prove.RealBridge
