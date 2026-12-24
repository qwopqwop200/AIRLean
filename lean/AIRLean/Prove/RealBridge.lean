import AIRLean.Prove.IdealReal
import AIRLean.Prove.Dag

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

/-- Extended expression AST over `Rat` with `exp`, `exp2`, `rsqrtAtom`, and opaque non-algebraic
atoms `atom (id : Nat)`. -/
inductive ExpRealExpr where
  | const (q : Rat)
  | var (id : Nat)
  | atom (id : Nat)
  | rsqrtAtom (arg : ExpRealExpr)
  | neg (a : ExpRealExpr)
  | add (a b : ExpRealExpr)
  | sub (a b : ExpRealExpr)
  | mul (a b : ExpRealExpr)
  | fma (a b c : ExpRealExpr)
  | exp (e : ExpRealExpr)
  | exp2 (e : ExpRealExpr)
  | foldSum (xs : List ExpRealExpr)
  | foldProd (xs : List ExpRealExpr)
  deriving Repr, BEq, Inhabited

/-- Embed a pure algebraic `RealExpr` into `ExpRealExpr`. -/
def ExpRealExpr.ofRealExpr : RealExpr → ExpRealExpr
  | .const q => .const q
  | .var id => .var id
  | .neg a => .neg (ofRealExpr a)
  | .add a b => .add (ofRealExpr a) (ofRealExpr b)
  | .sub a b => .sub (ofRealExpr a) (ofRealExpr b)
  | .mul a b => .mul (ofRealExpr a) (ofRealExpr b)
  | .fma a b c => .fma (ofRealExpr a) (ofRealExpr b) (ofRealExpr c)
  | .foldSum xs => .foldSum (xs.map ofRealExpr)
  | .foldProd xs => .foldProd (xs.map ofRealExpr)

/-- Abstract exponential-field interpretation over `Rat` (completely axiom-free):
any additive-to-multiplicative homomorphisms `expFn`, `exp2Fn : (Rat, +, 0) → (Rat, *, 1)`
and arbitrary `rsqrtFn : Rat → Rat`, plus variable and opaque-atom valuations. -/
structure ExpEnv where
  varVal    : Nat → Rat
  atomVal   : Nat → Rat
  expFn     : Rat → Rat
  exp2Fn    : Rat → Rat
  rsqrtFn   : Rat → Rat
  exp_zero  : expFn 0 = 1
  exp_add   : ∀ a b, expFn (a + b) = expFn a * expFn b
  exp2_zero : exp2Fn 0 = 1
  exp2_add  : ∀ a b, exp2Fn (a + b) = exp2Fn a * exp2Fn b

/-- Exact evaluation of `ExpRealExpr` under an `ExpEnv`. -/
def ExpRealExpr.eval (env : ExpEnv) : ExpRealExpr → Rat
  | .const q => q
  | .var id => env.varVal id
  | .atom id => env.atomVal id
  | .rsqrtAtom a => env.rsqrtFn (a.eval env)
  | .neg a => -(a.eval env)
  | .add a b => a.eval env + b.eval env
  | .sub a b => a.eval env - b.eval env
  | .mul a b => a.eval env * b.eval env
  | .fma a b c => a.eval env * b.eval env + c.eval env
  | .exp e => env.expFn (e.eval env)
  | .exp2 e => env.exp2Fn (e.eval env)
  | .foldSum xs => evalSum env xs
  | .foldProd xs => evalProd env xs
where
  evalSum (env : ExpEnv) : List ExpRealExpr → Rat
    | [] => 0
    | x :: xs => x.eval env + evalSum env xs
  evalProd (env : ExpEnv) : List ExpRealExpr → Rat
    | [] => 1
    | x :: xs => x.eval env * evalProd env xs

/-! ## Canonical exponential-polynomial normalizer (`ExpPoly`) -/

/-- Total comparison on `Rat` with a trivial equality characterization. -/
def ratCmp (a b : Rat) : Ordering :=
  if a < b then .lt
  else if a == b then .eq
  else .gt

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

/- Mutually inductive canonical polynomial representation over variables, opaque atoms,
`exp(expArg)`, `exp2(exp2Arg)`, and `rsqrtAtom(rsqrts)`.
Using explicit `ExpTerms` and `ExpPolyList` avoids nested inductives and keeps all recursion and
induction strictly structural (zero `partial def`). -/
mutual
  inductive ExpPoly where
    | mk (terms : ExpTerms)
    deriving Repr

  inductive ExpTerms where
    | nil
    | cons (m : ExpMono) (c : Rat) (rest : ExpTerms)
    deriving Repr

  inductive ExpMono where
    | mk (vars : List Nat) (atoms : List Nat) (expArg : ExpPoly) (exp2Arg : ExpPoly)
        (rsqrts : ExpPolyList)
    deriving Repr

  inductive ExpPolyList where
    | nil
    | cons (p : ExpPoly) (rest : ExpPolyList)
    deriving Repr
end

instance : Inhabited ExpTerms := ⟨.nil⟩
instance : Inhabited ExpPoly := ⟨.mk .nil⟩
instance : Inhabited ExpPolyList := ⟨.nil⟩
instance : Inhabited ExpMono := ⟨.mk [] [] (.mk .nil) (.mk .nil) .nil⟩

/- Structural total comparison across `ExpPoly`, `ExpTerms`, `ExpMono`, `ExpPolyList`. -/
mutual
  def ExpPoly.cmp : ExpPoly → ExpPoly → Ordering
    | .mk t1, .mk t2 => ExpTerms.cmp t1 t2

  def ExpTerms.cmp : ExpTerms → ExpTerms → Ordering
    | .nil, .nil => .eq
    | .nil, .cons .. => .lt
    | .cons .., .nil => .gt
    | .cons m1 c1 r1, .cons m2 c2 r2 =>
      match ExpMono.cmp m1 m2 with
      | .eq =>
        match ratCmp c1 c2 with
        | .eq => ExpTerms.cmp r1 r2
        | o => o
      | o => o

  def ExpMono.cmp : ExpMono → ExpMono → Ordering
    | .mk v1 a1 e1 e21 r1, .mk v2 a2 e2 e22 r2 =>
      match monoCmp v1 v2 with
      | .eq =>
        match monoCmp a1 a2 with
        | .eq =>
          match ExpPoly.cmp e1 e2 with
          | .eq =>
            match ExpPoly.cmp e21 e22 with
            | .eq => ExpPolyList.cmp r1 r2
            | o => o
          | o => o
        | o => o
      | o => o

  def ExpPolyList.cmp : ExpPolyList → ExpPolyList → Ordering
    | .nil, .nil => .eq
    | .nil, .cons .. => .lt
    | .cons .., .nil => .gt
    | .cons p1 r1, .cons p2 r2 =>
      match ExpPoly.cmp p1 p2 with
      | .eq => ExpPolyList.cmp r1 r2
      | o => o
end

instance : BEq ExpPoly where
  beq a b := ExpPoly.cmp a b == .eq

instance : BEq ExpMono where
  beq a b := ExpMono.cmp a b == .eq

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

/- Exact evaluation of `ExpPoly`, `ExpTerms`, `ExpMono`, `ExpPolyList` under `ExpEnv`. -/
mutual
  def ExpPoly.eval (env : ExpEnv) : ExpPoly → Rat
    | .mk ts => ExpTerms.eval env ts

  def ExpTerms.eval (env : ExpEnv) : ExpTerms → Rat
    | .nil => 0
    | .cons m c rest => c * ExpMono.eval env m + ExpTerms.eval env rest

  def ExpMono.eval (env : ExpEnv) : ExpMono → Rat
    | .mk vs as ea e2a rs =>
      evalMono env.varVal vs * evalMono env.atomVal as *
        env.expFn (ExpPoly.eval env ea) * env.exp2Fn (ExpPoly.eval env e2a) *
        ExpPolyList.eval env rs

  def ExpPolyList.eval (env : ExpEnv) : ExpPolyList → Rat
    | .nil => 1
    | .cons p rest => env.rsqrtFn (ExpPoly.eval env p) * ExpPolyList.eval env rest
end

/-! ## Canonical polynomial operations -/

def ExpPoly.zero : ExpPoly := .mk .nil

def ExpMono.one : ExpMono := .mk [] [] ExpPoly.zero ExpPoly.zero .nil

def ExpPoly.const (q : Rat) : ExpPoly :=
  if q == 0 then ExpPoly.zero else .mk (.cons ExpMono.one q .nil)

def ExpPoly.var (id : Nat) : ExpPoly :=
  .mk (.cons (.mk [id] [] ExpPoly.zero ExpPoly.zero .nil) 1 .nil)

def ExpPoly.atom (id : Nat) : ExpPoly :=
  .mk (.cons (.mk [] [id] ExpPoly.zero ExpPoly.zero .nil) 1 .nil)

/-- Canonical `exp(p)`: note that when `p = ExpPoly.zero`, this is literally `ExpPoly.const 1`. -/
def ExpPoly.mkExp (p : ExpPoly) : ExpPoly :=
  .mk (.cons (.mk [] [] p ExpPoly.zero .nil) 1 .nil)

/-- Canonical `exp2(p)`: when `p = ExpPoly.zero`, this is literally `ExpPoly.const 1`. -/
def ExpPoly.mkExp2 (p : ExpPoly) : ExpPoly :=
  .mk (.cons (.mk [] [] ExpPoly.zero p .nil) 1 .nil)

/-- Canonical `rsqrtAtom(p)`. -/
def ExpPoly.mkRsqrt (p : ExpPoly) : ExpPoly :=
  .mk (.cons (.mk [] [] ExpPoly.zero ExpPoly.zero (.cons p .nil)) 1 .nil)

/-- Merge two canonically sorted `ExpTerms`, coalescing equal monomials and dropping zeros. -/
def ExpTerms.add : ExpTerms → ExpTerms → ExpTerms
  | .nil, ys => ys
  | xs, .nil => xs
  | .cons m1 c1 xs, .cons m2 c2 ys =>
    match m1.cmp m2 with
    | .lt => .cons m1 c1 (ExpTerms.add xs (.cons m2 c2 ys))
    | .gt => .cons m2 c2 (ExpTerms.add (.cons m1 c1 xs) ys)
    | .eq =>
      let c := c1 + c2
      if c == 0 then ExpTerms.add xs ys
      else .cons m1 c (ExpTerms.add xs ys)

def ExpPoly.add : ExpPoly → ExpPoly → ExpPoly
  | .mk xs, .mk ys => .mk (ExpTerms.add xs ys)

def ExpTerms.neg : ExpTerms → ExpTerms
  | .nil => .nil
  | .cons m c rest => .cons m (-c) (ExpTerms.neg rest)

def ExpPoly.neg : ExpPoly → ExpPoly
  | .mk xs => .mk (ExpTerms.neg xs)

def ExpPoly.sub (p q : ExpPoly) : ExpPoly := p.add q.neg

/-- Merge two `ExpPoly.cmp`-sorted `ExpPolyList`s (for multiplying `rsqrtAtom` factors). -/
def ExpPolyList.merge : ExpPolyList → ExpPolyList → ExpPolyList
  | .nil, ys => ys
  | xs, .nil => xs
  | .cons p1 xs, .cons p2 ys =>
    match p1.cmp p2 with
    | .gt => .cons p2 (ExpPolyList.merge (.cons p1 xs) ys)
    | _ => .cons p1 (ExpPolyList.merge xs (.cons p2 ys))

/-- Multiply two canonical monomials, applying `exp(a) * exp(b) = exp(a + b)` and
`exp2(a) * exp2(b) = exp2(a + b)` directly via `ExpPoly.add`! -/
def ExpMono.mul : ExpMono → ExpMono → ExpMono
  | .mk v1 a1 e1 e21 r1, .mk v2 a2 e2 e22 r2 =>
    .mk (mulMono v1 v2) (mulMono a1 a2) (e1.add e2) (e21.add e22) (r1.merge r2)

/-- Multiply canonical `ExpTerms` by a single term `(m, c)`, inserting canonically via `ExpTerms.add`. -/
def ExpTerms.scaleAux (m : ExpMono) (c : Rat) : ExpTerms → ExpTerms → ExpTerms
  | .nil, acc => acc
  | .cons m2 c2 ys, acc =>
    let c' := c * c2
    let acc' := if c' == 0 then acc else ExpTerms.add acc (.cons (m.mul m2) c' .nil)
    ExpTerms.scaleAux m c ys acc'

def ExpTerms.scale (m : ExpMono) (c : Rat) (ys : ExpTerms) : ExpTerms :=
  if c == 0 then .nil else ExpTerms.scaleAux m c ys .nil

/-- Multiply two canonical `ExpTerms`. -/
def ExpTerms.mulAux (ys : ExpTerms) : ExpTerms → ExpTerms → ExpTerms
  | .nil, acc => acc
  | .cons m c xs, acc =>
    ExpTerms.mulAux ys xs (ExpTerms.add acc (ExpTerms.scale m c ys))

def ExpTerms.mul (xs ys : ExpTerms) : ExpTerms :=
  ExpTerms.mulAux ys xs .nil

def ExpPoly.mul : ExpPoly → ExpPoly → ExpPoly
  | .mk xs, .mk ys => .mk (ExpTerms.mul xs ys)

/-- Normalize an `ExpRealExpr` into its canonical `ExpPoly`. -/
def ExpPoly.ofExpr : ExpRealExpr → ExpPoly
  | .const q => ExpPoly.const q
  | .var id => ExpPoly.var id
  | .atom id => ExpPoly.atom id
  | .rsqrtAtom a => ExpPoly.mkRsqrt (ExpPoly.ofExpr a)
  | .neg a => (ExpPoly.ofExpr a).neg
  | .add a b => (ExpPoly.ofExpr a).add (ExpPoly.ofExpr b)
  | .sub a b => (ExpPoly.ofExpr a).sub (ExpPoly.ofExpr b)
  | .mul a b => (ExpPoly.ofExpr a).mul (ExpPoly.ofExpr b)
  | .fma a b c => ((ExpPoly.ofExpr a).mul (ExpPoly.ofExpr b)).add (ExpPoly.ofExpr c)
  | .exp e => ExpPoly.mkExp (ExpPoly.ofExpr e)
  | .exp2 e => ExpPoly.mkExp2 (ExpPoly.ofExpr e)
  | .foldSum xs => ofSum xs
  | .foldProd xs => ofProd xs
where
  ofSum : List ExpRealExpr → ExpPoly
    | [] => ExpPoly.zero
    | x :: xs => (ExpPoly.ofExpr x).add (ofSum xs)
  ofProd : List ExpRealExpr → ExpPoly
    | [] => ExpPoly.const 1
    | x :: xs => (ExpPoly.ofExpr x).mul (ofProd xs)

/-- Decidable equivalence checker for `ExpRealExpr` modulo ring laws, `exp`/`exp2` homomorphisms,
and `rsqrtAtom` / opaque-atom congruence (strictly opt-in `EquivTier.idealReal`). -/
def expPolyEquivB (e1 e2 : ExpRealExpr) : Bool :=
  ExpPoly.ofExpr e1 == ExpPoly.ofExpr e2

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

/-- Canonical structural key for non-algebraic `Dag` subexpressions interned into `AtomTable`. -/
inductive AtomKey where
  | opq (op : Opq) (args : List ExpPoly)
  | inputByte (loc : Sem.Group.Loc)
  | outputByte (loc : Sem.Group.Loc)
  | bitvecNode (op : Symb.Op) (w aw : Nat) (args : List ExpPoly)
  | rawImm (k : Option FKind) (bits : Nat)
  | fuelLimit (nodeIdx : Nat)
  deriving Inhabited

def AtomKey.beq : AtomKey → AtomKey → Bool
  | .opq o1 a1, .opq o2 a2 => o1 == o2 && a1 == a2
  | .inputByte l1, .inputByte l2 => l1 == l2
  | .outputByte l1, .outputByte l2 => l1 == l2
  | .bitvecNode op1 w1 aw1 a1, .bitvecNode op2 w2 aw2 a2 =>
    op1 == op2 && w1 == w2 && aw1 == aw2 && a1 == a2
  | .rawImm k1 b1, .rawImm k2 b2 => k1 == k2 && b1 == b2
  | .fuelLimit n1, .fuelLimit n2 => n1 == n2
  | _, _ => false

instance : BEq AtomKey where
  beq := AtomKey.beq

/-- Canonical interning table mapping structurally/algebraically identical non-algebraic `Dag`
nodes to identical `atom id`s. -/
structure AtomTable where
  entries : List (AtomKey × Nat) := []
  nextId  : Nat := 0
  deriving Inhabited

/-- Look up an `AtomKey` in an `AtomTable`. -/
def AtomTable.lookup? (tbl : AtomTable) (k : AtomKey) : Option Nat :=
  (tbl.entries.find? fun p => p.1 == k).map Prod.snd

/-- Intern an `AtomKey`, returning its existing canonical `atom id` if present or allocating a
fresh ID otherwise. -/
def AtomTable.intern (tbl : AtomTable) (k : AtomKey) : AtomTable × Nat :=
  match tbl.lookup? k with
  | some id => (tbl, id)
  | none =>
    let id := tbl.nextId
    ({ entries := (k, id) :: tbl.entries, nextId := id + 1 }, id)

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
  | fuelLimit n =>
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

/-- Exact dyadic rational decoding of a finite IEEE-754 bit pattern (`float`, `half`, `bfloat`,
`double`). Returns `none` for Inf/NaN so non-finite constants stay opaque atoms. -/
def floatBitsToRat? (k : FKind) (bits : Nat) : Option Rat :=
  let (ebits, mbits, bias) := match k with
    | .float => (8, 23, 127)
    | .half => (5, 10, 15)
    | .bfloat => (8, 7, 127)
    | .double => (11, 52, 1023)
  let total := 1 + ebits + mbits
  let expMask := (1 <<< ebits) - 1
  let fracMask := (1 <<< mbits) - 1
  let sign := (bits >>> (total - 1)) &&& 1
  let exp := (bits >>> mbits) &&& expMask
  let frac := bits &&& fracMask
  if exp == expMask then none
  else
    let (mant, e) : Nat × Int :=
      if exp == 0 then (frac, (1 : Int) - (bias : Int) - (mbits : Int))
      else ((1 <<< mbits) + frac, (exp : Int) - (bias : Int) - (mbits : Int))
    let mag : Rat :=
      if mant == 0 then 0
      else if e ≥ 0 then ((mant * (2 ^ e.toNat) : Nat) : Rat)
      else ((mant : Rat) / ((2 ^ (-e).toNat : Nat) : Rat))
    some (if sign == 1 then -mag else mag)

/-- Active operand arity of an `Opq` node (so unused `.imm 0` slots do not pollute `AtomKey`). -/
def opqArity : Opq → Nat
  | .fneg _ | .fpext .. | .fptrunc .. | .itof .. | .ftoiOk .. | .ftoi ..
  | .fconvert .. | .airItof .. | .fsatI .. | .fabs _ | .fround ..
  | .fsat .. | .fsqrt .. | .fflush _ | .mmaCvtF32 _ | .mmaCvtBf => 1
  | .fbin .. | .fcmp .. | .fminmax .. | .fdim .. | .fmod .. | .fstep ..
  | .fdivide .. | .fpick .. => 2
  | .fma .. | .fclamp .. | .fmax3 .. | .fmedian3 .. | .mmaFma32 _ => 3

/-- Active operand arity of a `Symb.Node` bit-vector op. -/
def symbOpArity : Symb.Op → Nat
  | .var | .const _ => 0
  | .neg | .not | .zext | .sext | .extract _ => 1
  | .ite => 3
  | _ => 2

/-- Fuel-bounded structural lifting from `Prove.Dag` (`Arg`) into `ExpRealExpr`, threading a
canonical `AtomTable`:
- Algebraic float `Opq` nodes (`fbin .add/.sub/.mul`, `fneg`, `fma`, `mmaFma32`) lift directly to
  `ExpRealExpr` ring constructors.
- Non-algebraic `Opq` nodes (e.g., `fminmax`, `fsqrt`, `fabs`, `fdivide`, `fbin .div`) normalize
  their lifted operands via `ExpPoly.ofExpr` and intern `(op, canonical operand ExpPolys)` in
  `AtomTable`, mapping structurally/algebraically identical subgraphs to the **exact same** `atom id`.
- Finite IEEE-754 float immediates decode to exact dyadic rationals (`floatBitsToRat?`); non-finite
  immediates and opaque bit-vector/memory nodes are canonically interned in `AtomTable`. -/
def dagToExpRealAux (d : Dag) : Nat → Option FKind → AtomTable → Arg → AtomTable × ExpRealExpr
  | 0, _, tbl, .imm v =>
    let (tbl, id) := tbl.intern (.rawImm none v)
    (tbl, .atom id)
  | 0, _, tbl, .node i =>
    let (tbl, id) := tbl.intern (.fuelLimit i)
    (tbl, .atom id)
  | _ + 1, fk?, tbl, .imm v =>
    match fk? with
    | some fk =>
      match floatBitsToRat? fk v with
      | some q => (tbl, .const q)
      | none =>
        let (tbl, id) := tbl.intern (.rawImm (some fk) v)
        (tbl, .atom id)
    | none =>
      let (tbl, id) := tbl.intern (.rawImm none v)
      (tbl, .atom id)
  | fuel + 1, _, tbl, .node i =>
    match d.nodes[i]? with
    | none =>
      let (tbl, id) := tbl.intern (.fuelLimit i)
      (tbl, .atom id)
    | some n =>
      match d.opq.get? i with
      | some o =>
        match o with
        | .fbin .add k _ =>
          let (tbl, ea) := dagToExpRealAux d fuel (some k) tbl n.a
          let (tbl, eb) := dagToExpRealAux d fuel (some k) tbl n.b
          (tbl, .add ea eb)
        | .fbin .sub k _ =>
          let (tbl, ea) := dagToExpRealAux d fuel (some k) tbl n.a
          let (tbl, eb) := dagToExpRealAux d fuel (some k) tbl n.b
          (tbl, .sub ea eb)
        | .fbin .mul k _ =>
          let (tbl, ea) := dagToExpRealAux d fuel (some k) tbl n.a
          let (tbl, eb) := dagToExpRealAux d fuel (some k) tbl n.b
          (tbl, .mul ea eb)
        | .fneg k =>
          let (tbl, ea) := dagToExpRealAux d fuel (some k) tbl n.a
          (tbl, .neg ea)
        | .fma k _ =>
          let (tbl, ea) := dagToExpRealAux d fuel (some k) tbl n.a
          let (tbl, eb) := dagToExpRealAux d fuel (some k) tbl n.b
          let (tbl, ec) := dagToExpRealAux d fuel (some k) tbl n.c
          (tbl, .fma ea eb ec)
        | .mmaFma32 _ =>
          let (tbl, ea) := dagToExpRealAux d fuel (some .float) tbl n.a
          let (tbl, eb) := dagToExpRealAux d fuel (some .float) tbl n.b
          let (tbl, ec) := dagToExpRealAux d fuel (some .float) tbl n.c
          (tbl, .fma ea eb ec)
        | _ =>
          -- Non-algebraic Opq: lift active operands, canonicalize via ExpPoly, and intern!
          let opFk? : Option FKind := match o with
            | .fbin _ k _ | .fcmp _ k _ | .fpext k _ _ | .fptrunc k _ _ | .ftoiOk _ _ k
            | .ftoi _ _ k | .fconvert k _ _ | .fsatI _ _ k _ | .fabs k | .fminmax _ k _
            | .fround _ _ k _ | .fsat k _ | .fclamp k _ | .fmax3 _ k _ | .fmedian3 k _
            | .fsqrt k _ | .fdim k _ | .fmod k _ | .fstep k _ | .fdivide k _ | .fpick _ _ k
            | .fflush k | .mmaCvtF32 k => some k
            | .mmaCvtBf => some .float
            | _ => none
          let ar := opqArity o
          let (tbl, pArgs) :=
            if ar == 1 then
              let (tbl, ea) := dagToExpRealAux d fuel opFk? tbl n.a
              (tbl, [ExpPoly.ofExpr ea])
            else if ar == 2 then
              let (tbl, ea) := dagToExpRealAux d fuel opFk? tbl n.a
              let (tbl, eb) := dagToExpRealAux d fuel opFk? tbl n.b
              (tbl, [ExpPoly.ofExpr ea, ExpPoly.ofExpr eb])
            else
              let (tbl, ea) := dagToExpRealAux d fuel opFk? tbl n.a
              let (tbl, eb) := dagToExpRealAux d fuel opFk? tbl n.b
              let (tbl, ec) := dagToExpRealAux d fuel opFk? tbl n.c
              (tbl, [ExpPoly.ofExpr ea, ExpPoly.ofExpr eb, ExpPoly.ofExpr ec])
          let (tbl, id) := tbl.intern (.opq o pArgs)
          (tbl, .atom id)
      | none =>
        match d.inputs.get? i with
        | some loc =>
          let (tbl, id) := tbl.intern (.inputByte loc)
          (tbl, .atom id)
        | none =>
          match d.outputs.get? i with
          | some loc =>
            let (tbl, id) := tbl.intern (.outputByte loc)
            (tbl, .atom id)
          | none =>
            let ar := symbOpArity n.op
            let (tbl, pArgs) :=
              if ar == 0 then (tbl, [])
              else if ar == 1 then
                let (tbl, ea) := dagToExpRealAux d fuel none tbl n.a
                (tbl, [ExpPoly.ofExpr ea])
              else if ar == 2 then
                let (tbl, ea) := dagToExpRealAux d fuel none tbl n.a
                let (tbl, eb) := dagToExpRealAux d fuel none tbl n.b
                (tbl, [ExpPoly.ofExpr ea, ExpPoly.ofExpr eb])
              else
                let (tbl, ea) := dagToExpRealAux d fuel none tbl n.a
                let (tbl, eb) := dagToExpRealAux d fuel none tbl n.b
                let (tbl, ec) := dagToExpRealAux d fuel none tbl n.c
                (tbl, [ExpPoly.ofExpr ea, ExpPoly.ofExpr eb, ExpPoly.ofExpr ec])
            let (tbl, id) := tbl.intern (.bitvecNode n.op n.w n.aw pArgs)
            (tbl, .atom id)

/-- Lift a single `Prove.Dag` node/arg into `ExpRealExpr` using a canonical `AtomTable`. -/
def dagToExpReal (d : Dag) (arg : Arg) (fk? : Option FKind := some .float)
    (tbl : AtomTable := {}) : AtomTable × ExpRealExpr :=
  dagToExpRealAux d (d.nodes.size + 1) fk? tbl arg

/-- Lift a pair of `Dag` outputs `(d1, a1)` and `(d2, a2)` sharing ONE canonical `AtomTable`
so that structurally/algebraically identical non-algebraic `Opq` nodes and memory loads across
both DAGs receive the exact same `atom id`. -/
def dagPairToExpReal (d1 : Dag) (a1 : Arg) (d2 : Dag) (a2 : Arg)
    (fk? : Option FKind := some .float) : AtomTable × ExpRealExpr × ExpRealExpr :=
  let (tbl1, e1) := dagToExpReal d1 a1 fk? {}
  let (tbl2, e2) := dagToExpReal d2 a2 fk? tbl1
  (tbl2, e1, e2)

/-- Opt-in `ideal_real` equivalence check between two `Dag` float outputs (with shared canonical
abstraction of non-algebraic `Opq` subgraphs). -/
def dagIdealRealEquivB (d1 : Dag) (a1 : Arg) (d2 : Dag) (a2 : Arg)
    (fk? : Option FKind := some .float) : Bool :=
  let (_, e1, e2) := dagPairToExpReal d1 a1 d2 a2 fk?
  expPolyEquivB e1 e2

/-! ## Deterministic multi-seed rational Schwartz-Zippel fast refutation oracle -/

/-- Deterministic small-prime rational seed generator for fast Schwartz-Zippel refutation.
Produces `count` distinct total variable assignments `Nat → Rat` with coprime rational values. -/
def defaultSchwartzZippelSeeds (count : Nat := 8) : List (Nat → Rat) :=
  (List.range count).map fun s =>
    fun v =>
      let num : Int := ((2 * s + 3) * (v + 1) + (7 * s + 5) : Nat)
      let den : Nat := 2 * v + s + 3
      (num : Rat) / (den : Rat)

/-- Deterministic multi-seed rational Schwartz-Zippel fast refutation checker for `RealExpr`.
Returns the first assignment `some env` from `seeds` at which `e1.eval env ≠ e2.eval env`,
proving in O(|e1| + |e2|) per seed that `e1` and `e2` are NOT algebraically equivalent. -/
def schwartzZippelRefuteB (e1 e2 : RealExpr) (seeds : List (Nat → Rat)) : Option (Nat → Rat) :=
  match seeds with
  | [] => none
  | env :: rest =>
    if e1.eval env != e2.eval env then some env
    else schwartzZippelRefuteB e1 e2 rest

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

/-- Deterministic multi-seed Schwartz-Zippel fast refutation checker for `ExpRealExpr`. -/
def schwartzZippelRefuteExpB (e1 e2 : ExpRealExpr) (seeds : List ExpEnv) : Option ExpEnv :=
  match seeds with
  | [] => none
  | env :: rest =>
    if e1.eval env != e2.eval env then some env
    else schwartzZippelRefuteExpB e1 e2 rest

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

end AIRLean.Prove.RealBridge
