
namespace AIRLean.Prove

/-- Explicit equivalence tier separating bit-exact IEEE-754 / `BitVec` equivalence from opt-in
ideal real/rational algebraic equivalence. -/
inductive EquivTier where
  | bitExact
  | idealReal
  deriving BEq, Repr, Inhabited


/-- Human-readable label explicitly documenting the semantics and limitations of each tier. -/
def EquivTier.label : EquivTier → String
  | .bitExact => "bit-exact"
  | .idealReal => "ideal-real (algebraic over Q/R; ignores IEEE-754 rounding/NaN/overflow)"


/-- Algebraic expression AST over exact rationals (`Rat`) and indexed symbolic variables. -/
inductive RealExpr where
  | const (q : Rat)
  | var (id : Nat)
  | neg (a : RealExpr)
  | add (a b : RealExpr)
  | sub (a b : RealExpr)
  | mul (a b : RealExpr)
  | fma (a b c : RealExpr)
  | foldSum (xs : List RealExpr)
  | foldProd (xs : List RealExpr)
  deriving Repr, Inhabited


/-- Exact rational evaluation of a `RealExpr` under variable assignment `ρ : Nat → Rat`. -/
def RealExpr.eval (ρ : Nat → Rat) : RealExpr → Rat
  | .const q => q
  | .var id => ρ id
  | .neg a => -(a.eval ρ)
  | .add a b => a.eval ρ + b.eval ρ
  | .sub a b => a.eval ρ - b.eval ρ
  | .mul a b => a.eval ρ * b.eval ρ
  | .fma a b c => a.eval ρ * b.eval ρ + c.eval ρ
  | .foldSum xs => evalSum ρ xs
  | .foldProd xs => evalProd ρ xs
where
  evalSum (ρ : Nat → Rat) : List RealExpr → Rat
    | [] => 0
    | x :: xs => x.eval ρ + evalSum ρ xs
  evalProd (ρ : Nat → Rat) : List RealExpr → Rat
    | [] => 1
    | x :: xs => x.eval ρ * evalProd ρ xs


/-- Lexicographic comparison on variable monomials (`List Nat`). -/
def monoCmp : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    match compare x y with
    | .eq => monoCmp xs ys
    | o => o


/-- Multiply two sorted variable monomials by merging them in non-decreasing variable-ID order. -/
def mulMono : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x ≤ y then x :: mulMono xs (y :: ys)
    else y :: mulMono (x :: xs) ys


/-- Evaluate a monomial (product of variables) under `ρ : Nat → Rat`. -/
def evalMono (ρ : Nat → Rat) : List Nat → Rat
  | [] => 1
  | v :: vs => ρ v * evalMono ρ vs


/-- Evaluate a list of `(monomial, coeff)` terms under `ρ : Nat → Rat`. -/
def evalPolyTerms (ρ : Nat → Rat) : List (List Nat × Rat) → Rat
  | [] => 0
  | (m, c) :: rest => c * evalMono ρ m + evalPolyTerms ρ rest


/-- Merge two canonically sorted term lists, coalescing equal monomials and dropping zeros. -/
def addPolyTerms : List (List Nat × Rat) → List (List Nat × Rat) → List (List Nat × Rat)
  | [], ys => ys
  | xs, [] => xs
  | (m1, c1) :: xs, (m2, c2) :: ys =>
    match monoCmp m1 m2 with
    | .lt => (m1, c1) :: addPolyTerms xs ((m2, c2) :: ys)
    | .gt => (m2, c2) :: addPolyTerms ((m1, c1) :: xs) ys
    | .eq =>
      let c := c1 + c2
      if c == 0 then addPolyTerms xs ys
      else (m1, c) :: addPolyTerms xs ys


/-- Negate all term coefficients (preserving canonical order and non-zero invariant). -/
def negPolyTerms (xs : List (List Nat × Rat)) : List (List Nat × Rat) :=
  xs.map fun (m, c) => (m, -c)


/-- Multiply a canonical term list by a single term `(m, c)`, inserting canonically via
`addPolyTerms` so the result remains strictly sorted with coalesced monomials and no zeros. -/
def scalePolyTerms (m : List Nat) (c : Rat) (ys : List (List Nat × Rat)) :
    List (List Nat × Rat) :=
  if c == 0 then []
  else ys.foldl (fun acc (m2, c2) =>
    let c' := c * c2
    if c' == 0 then acc else addPolyTerms acc [(mulMono m m2, c')]) []


/-- Multiply two canonical term lists. -/
def mulPolyTerms (xs ys : List (List Nat × Rat)) : List (List Nat × Rat) :=
  xs.foldl (fun acc (m, c) => addPolyTerms acc (scalePolyTerms m c ys)) []


/-- Canonical multivariate rational polynomial: strictly sorted `List (List Nat × Rat)` of sorted
variable monomials with nonzero `Rat` coefficients. -/
structure RealPoly where
  terms : List (List Nat × Rat)
  deriving BEq, Repr, Inhabited


/-- The zero polynomial. -/
def RealPoly.zero : RealPoly := ⟨[]⟩


/-- A constant rational polynomial (drops zero to stay canonical). -/
def RealPoly.const (q : Rat) : RealPoly :=
  if q == 0 then ⟨[]⟩ else ⟨[([], q)]⟩


/-- A single variable `x_id` with coefficient `1`. -/
def RealPoly.var (id : Nat) : RealPoly :=
  ⟨[([id], 1)]⟩


/-- Negation of a canonical `RealPoly`. -/
def RealPoly.neg (p : RealPoly) : RealPoly :=
  ⟨negPolyTerms p.terms⟩


/-- Addition of two canonical `RealPoly`s. -/
def RealPoly.add (p q : RealPoly) : RealPoly :=
  ⟨addPolyTerms p.terms q.terms⟩


/-- Subtraction of two canonical `RealPoly`s. -/
def RealPoly.sub (p q : RealPoly) : RealPoly :=
  p.add q.neg


/-- Multiplication of two canonical `RealPoly`s. -/
def RealPoly.mul (p q : RealPoly) : RealPoly :=
  ⟨mulPolyTerms p.terms q.terms⟩


/-- Exact rational evaluation of a `RealPoly` under `ρ : Nat → Rat`. -/
def RealPoly.eval (ρ : Nat → Rat) (p : RealPoly) : Rat :=
  evalPolyTerms ρ p.terms


/-- Normalize a `RealExpr` into its canonical `RealPoly`. -/
def RealPoly.ofExpr : RealExpr → RealPoly
  | .const q => RealPoly.const q
  | .var id => RealPoly.var id
  | .neg a => (RealPoly.ofExpr a).neg
  | .add a b => (RealPoly.ofExpr a).add (RealPoly.ofExpr b)
  | .sub a b => (RealPoly.ofExpr a).sub (RealPoly.ofExpr b)
  | .mul a b => (RealPoly.ofExpr a).mul (RealPoly.ofExpr b)
  | .fma a b c => ((RealPoly.ofExpr a).mul (RealPoly.ofExpr b)).add (RealPoly.ofExpr c)
  | .foldSum xs => ofSum xs
  | .foldProd xs => ofProd xs
where
  ofSum : List RealExpr → RealPoly
    | [] => RealPoly.zero
    | x :: xs => (RealPoly.ofExpr x).add (ofSum xs)
  ofProd : List RealExpr → RealPoly
    | [] => RealPoly.const 1
    | x :: xs => (RealPoly.ofExpr x).mul (ofProd xs)


/-- Decidable algebraic equivalence over `Q`/`R` (strictly opt-in `EquivTier.idealReal`). -/
def idealRealEquivB (e1 e2 : RealExpr) : Bool :=
  RealPoly.ofExpr e1 == RealPoly.ofExpr e2

end AIRLean.Prove
