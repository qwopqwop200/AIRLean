namespace AIRLean.Prove

inductive EquivTier where
  | bitExact | idealReal
  deriving BEq, Repr, Inhabited

def EquivTier.label : EquivTier → String
  | .bitExact => "bit-exact"
  | .idealReal => "ideal-real (algebraic over Q/R; ignores IEEE-754 rounding/NaN/overflow)"

inductive RealExpr where
  | const (q : Rat) | var (id : Nat) | neg (a : RealExpr)
  | add (a b : RealExpr) | sub (a b : RealExpr) | mul (a b : RealExpr)
  | fma (a b c : RealExpr) | foldSum (xs : List RealExpr) | foldProd (xs : List RealExpr)
  deriving Repr, Inhabited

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
    | [] => 0 | x :: xs => x.eval ρ + evalSum ρ xs
  evalProd (ρ : Nat → Rat) : List RealExpr → Rat
    | [] => 1 | x :: xs => x.eval ρ * evalProd ρ xs

def monoCmp : List Nat → List Nat → Ordering
  | [], [] => .eq | [], _ :: _ => .lt | _ :: _, [] => .gt
  | x :: xs, y :: ys => match compare x y with | .eq => monoCmp xs ys | o => o

def mulMono : List Nat → List Nat → List Nat
  | [], ys => ys | xs, [] => xs
  | x :: xs, y :: ys => if x ≤ y then x :: mulMono xs (y :: ys) else y :: mulMono (x :: xs) ys

def evalMono (ρ : Nat → Rat) : List Nat → Rat
  | [] => 1 | v :: vs => ρ v * evalMono ρ vs

def evalPolyTerms (ρ : Nat → Rat) : List (List Nat × Rat) → Rat
  | [] => 0 | (m, c) :: rest => c * evalMono ρ m + evalPolyTerms ρ rest

def addPolyTerms : List (List Nat × Rat) → List (List Nat × Rat) → List (List Nat × Rat)
  | [], ys => ys | xs, [] => xs
  | (m1, c1) :: xs, (m2, c2) :: ys =>
    match monoCmp m1 m2 with
    | .lt => (m1, c1) :: addPolyTerms xs ((m2, c2) :: ys)
    | .gt => (m2, c2) :: addPolyTerms ((m1, c1) :: xs) ys
    | .eq => let c := c1 + c2; if c == 0 then addPolyTerms xs ys else (m1, c) :: addPolyTerms xs ys

def negPolyTerms (xs : List (List Nat × Rat)) : List (List Nat × Rat) :=
  xs.map fun (m, c) => (m, -c)

def scalePolyTerms (m : List Nat) (c : Rat) (ys : List (List Nat × Rat)) : List (List Nat × Rat) :=
  if c == 0 then []
  else ys.foldl (fun acc (m2, c2) =>
    let c' := c * c2; if c' == 0 then acc else addPolyTerms acc [(mulMono m m2, c')]) []

def mulPolyTerms (xs ys : List (List Nat × Rat)) : List (List Nat × Rat) :=
  xs.foldl (fun acc (m, c) => addPolyTerms acc (scalePolyTerms m c ys)) []

structure RealPoly where
  terms : List (List Nat × Rat)
  deriving BEq, Repr, Inhabited

def RealPoly.zero : RealPoly := ⟨[]⟩
def RealPoly.const (q : Rat) : RealPoly := if q == 0 then ⟨[]⟩ else ⟨[([], q)]⟩
def RealPoly.var (id : Nat) : RealPoly := ⟨[([id], 1)]⟩
def RealPoly.neg (p : RealPoly) : RealPoly := ⟨negPolyTerms p.terms⟩
def RealPoly.add (p q : RealPoly) : RealPoly := ⟨addPolyTerms p.terms q.terms⟩
def RealPoly.sub (p q : RealPoly) : RealPoly := p.add q.neg
def RealPoly.mul (p q : RealPoly) : RealPoly := ⟨mulPolyTerms p.terms q.terms⟩
def RealPoly.eval (ρ : Nat → Rat) (p : RealPoly) : Rat := evalPolyTerms ρ p.terms

def RealPoly.ofExpr : RealExpr → RealPoly
  | .const q => .const q | .var id => .var id | .neg a => (ofExpr a).neg
  | .add a b => (ofExpr a).add (ofExpr b) | .sub a b => (ofExpr a).sub (ofExpr b)
  | .mul a b => (ofExpr a).mul (ofExpr b)
  | .fma a b c => ((ofExpr a).mul (ofExpr b)).add (ofExpr c)
  | .foldSum xs => ofSum xs | .foldProd xs => ofProd xs
where
  ofSum : List RealExpr → RealPoly | [] => .zero | x :: xs => (ofExpr x).add (ofSum xs)
  ofProd : List RealExpr → RealPoly | [] => .const 1 | x :: xs => (ofExpr x).mul (ofProd xs)

def idealRealEquivB (e1 e2 : RealExpr) : Bool := RealPoly.ofExpr e1 == RealPoly.ofExpr e2

end AIRLean.Prove
