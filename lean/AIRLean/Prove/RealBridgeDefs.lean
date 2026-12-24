import AIRLean.Prove.IdealRealDefs
import AIRLean.Prove.Dag

namespace AIRLean.Prove.RealBridge
open AIRLean.Prove
open AIRLean.Symb
open AIRLean.IR (FKind)
open AIRLean.Sem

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


/-- Total comparison on `Rat` with a trivial equality characterization. -/
def ratCmp (a b : Rat) : Ordering :=
  if a < b then .lt
  else if a == b then .eq
  else .gt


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


/-- Canonical structural key for non-algebraic `Dag` subexpressions interned into `AtomTable`. -/
inductive AtomKey where
  | opq (op : Opq) (args : List ExpPoly)
  | transcendental (name : String) (isFast : Bool) (args : List ExpPoly)
  | inputByte (loc : Sem.Group.Loc)
  | outputByte (loc : Sem.Group.Loc)
  | bitvecNode (op : Symb.Op) (w aw : Nat) (args : List ExpPoly)
  | rawImm (k : Option FKind) (bits : Nat)
  | fuelLimit (side : Bool) (nodeIdx : Nat)
  deriving Inhabited


/-- Classify an AIR transcendental intrinsic name into `(canonicalBaseName, isFast)` so that
exact vs fast variants (`air.exp` ≠ `air.fast_exp`, `air.exp2` ≠ `air.fast_exp2`,
`air.rsqrt` ≠ `air.fast_rsqrt`) are ALWAYS kept distinct. -/
def classifyTranscendental (name : String) : String × Bool :=
  if name == "air.fast_exp" || name.startsWith "air.fast_exp." then ("exp", true)
  else if name == "air.exp" || name.startsWith "air.exp." then ("exp", false)
  else if name == "air.fast_exp2" || name.startsWith "air.fast_exp2." then ("exp2", true)
  else if name == "air.exp2" || name.startsWith "air.exp2." then ("exp2", false)
  else if name == "air.fast_rsqrt" || name.startsWith "air.fast_rsqrt." then ("rsqrt", true)
  else if name == "air.rsqrt" || name.startsWith "air.rsqrt." then ("rsqrt", false)
  else (name, name.startsWith "air.fast_")


/-- Construct a canonical transcendental `AtomKey` keeping exact and `fast_*` variants distinct. -/
def transcendentalAtomKey (name : String) (args : List ExpPoly) : AtomKey :=
  let (base, isFast) := classifyTranscendental name
  .transcendental base isFast args


def AtomKey.beq : AtomKey → AtomKey → Bool
  | .opq o1 a1, .opq o2 a2 => o1 == o2 && a1 == a2
  | .transcendental n1 f1 a1, .transcendental n2 f2 a2 => n1 == n2 && f1 == f2 && a1 == a2
  | .inputByte l1, .inputByte l2 => l1 == l2
  | .outputByte l1, .outputByte l2 => l1 == l2
  | .bitvecNode op1 w1 aw1 a1, .bitvecNode op2 w2 aw2 a2 =>
    op1 == op2 && w1 == w2 && aw1 == aw2 && a1 == a2
  | .rawImm k1 b1, .rawImm k2 b2 => k1 == k2 && b1 == b2
  | .fuelLimit s1 n1, .fuelLimit s2 n2 => s1 == s2 && n1 == n2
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


/-- True when `bits` encodes an IEEE-754 NaN in format `k` (`exp = all 1s` and `frac ≠ 0`). -/
def isFloatNaNBits (k : FKind) (bits : Nat) : Bool :=
  let (ebits, mbits) := match k with
    | .float => (8, 23)
    | .half => (5, 10)
    | .bfloat => (8, 7)
    | .double => (11, 52)
  let expMask := (1 <<< ebits) - 1
  let fracMask := (1 <<< mbits) - 1
  let exp := (bits >>> mbits) &&& expMask
  let frac := bits &&& fracMask
  exp == expMask && frac != 0


/-- Insert `p` into a strictly `ExpPoly.cmp`-sorted list, deduplicating equal entries
(associativity + commutativity + idempotence). -/
def insertSortedUnique (p : ExpPoly) : List ExpPoly → List ExpPoly
  | [] => [p]
  | q :: qs =>
    match p.cmp q with
    | .lt => p :: q :: qs
    | .eq => q :: qs
    | .gt => q :: insertSortedUnique p qs


/-- Canonicalize a list of `ExpPoly` operands under AC+I (sort by `ExpPoly.cmp` and deduplicate). -/
def canonACIList : List ExpPoly → List ExpPoly
  | [] => []
  | p :: ps => insertSortedUnique p (canonACIList ps)


/-- Evaluate a list of `ExpPoly`s under `max` (0 for empty list). -/
def evalMaxList (env : ExpEnv) : List ExpPoly → Rat
  | [] => 0
  | [p] => p.eval env
  | p :: q :: rest => max (p.eval env) (evalMaxList env (q :: rest))


/-- Evaluate a list of `ExpPoly`s under `min` (0 for empty list). -/
def evalMinList (env : ExpEnv) : List ExpPoly → Rat
  | [] => 0
  | [p] => p.eval env
  | p :: q :: rest => min (p.eval env) (evalMinList env (q :: rest))


/-- Lattice expression AST for AC+I `max`/`min` trees over `ExpRealExpr` leaves. -/
inductive LatticeOp where
  | fmax
  | fmin
  deriving BEq, DecidableEq, Repr, Inhabited


inductive LatticeExpr where
  | leaf (e : ExpRealExpr)
  | bin (op : LatticeOp) (a b : LatticeExpr)
  deriving Repr, Inhabited


def LatticeExpr.eval (env : ExpEnv) : LatticeExpr → Rat
  | .leaf e => e.eval env
  | .bin .fmax a b => max (a.eval env) (b.eval env)
  | .bin .fmin a b => min (a.eval env) (b.eval env)


/-- Flatten all nested nodes of the same `op` into a list of canonical `ExpPoly` leaves (stopping
at opposite-op nodes, which are not flattened across). Returns `none` if mixed ops occur. -/
def LatticeExpr.flattenSame? (op : LatticeOp) : LatticeExpr → Option (List ExpPoly)
  | .leaf e => some [ExpPoly.ofExpr e]
  | .bin op' a b =>
    if op' == op then do
      let la ← a.flattenSame? op
      let lb ← b.flattenSame? op
      pure (la ++ lb)
    else none


/-- Decidable AC+I equivalence check for pure `max` or pure `min` lattice trees over `ExpRealExpr`. -/
def latticeEquivB (op : LatticeOp) (e1 e2 : LatticeExpr) : Bool :=
  match e1.flattenSame? op, e2.flattenSame? op with
  | some l1, some l2 => canonACIList l1 == canonACIList l2
  | _, _ => false


/-- Exact rational expression `numer / denom` over `ExpPoly` (strictly under opt-in
`EquivTier.idealReal`, never bit-exact). -/
structure ExpRat where
  numer : ExpPoly
  denom : ExpPoly
  deriving Repr, Inhabited


/-- Exact rational evaluation `numer / denom` under `ExpEnv`. -/
def ExpRat.eval (env : ExpEnv) (r : ExpRat) : Rat :=
  r.numer.eval env / r.denom.eval env


def ExpRat.ofPoly (p : ExpPoly) : ExpRat := ⟨p, ExpPoly.const 1⟩


def ExpRat.neg (a : ExpRat) : ExpRat := ⟨a.numer.neg, a.denom⟩


def ExpRat.add (a b : ExpRat) : ExpRat :=
  if a.denom == b.denom then ⟨a.numer.add b.numer, a.denom⟩
  else ⟨(a.numer.mul b.denom).add (b.numer.mul a.denom), a.denom.mul b.denom⟩


def ExpRat.sub (a b : ExpRat) : ExpRat := a.add b.neg


def ExpRat.mul (a b : ExpRat) : ExpRat :=
  ⟨a.numer.mul b.numer, a.denom.mul b.denom⟩


/-- Monomial-denominator folding: folds `numer / (c * exp(ea) * exp2(e2a))` (with `c ≠ 0` and no
variable/atom/rsqrt factors in the denominator) into `(numer * (c⁻¹ * exp(-ea) * exp2(-e2a))) / 1`,
keeping denominators trivial across softmax rescaling and constant divisions. -/
def ExpRat.foldMonoDenom (r : ExpRat) : ExpRat :=
  match r.denom with
  | .mk (.cons (.mk [] [] ea e2a .nil) c .nil) =>
    if c == 0 then r
    else
      let invMono : ExpPoly := .mk (.cons (.mk [] [] ea.neg e2a.neg .nil) c⁻¹ .nil)
      ⟨r.numer.mul invMono, ExpPoly.const 1⟩
  | _ => r


/-- Fail-closed division on `ExpRat` (returns `none` on syntactically zero divisor), folding
monomial denominators immediately. -/
def ExpRat.div (a b : ExpRat) : Option ExpRat :=
  if b.numer == ExpPoly.zero then none
  else some (ExpRat.foldMonoDenom ⟨a.numer.mul b.denom, a.denom.mul b.numer⟩)


/-- `O(|p1|)` monomial-quotient fast path: checks whether `p2 = (dc * dm) * p1` for a single
exponential monomial factor `(dm, dc)` extracted in `O(1)` from the leading terms of `p1` and `p2`. -/
def ExpPoly.monoQuotient? (p1 p2 : ExpPoly) : Option (ExpMono × Rat) :=
  match p1, p2 with
  | .mk (.cons (.mk v1 a1 e1 e21 r1) c1 _), .mk (.cons (.mk v2 a2 e2 e22 r2) c2 _) =>
    if c1 == 0 || c2 == 0 then none
    else if v1 == v2 && a1 == a2 && r1.cmp r2 == .eq then
      let dm : ExpMono := .mk [] [] (e2.sub e1) (e22.sub e21) .nil
      let dc : Rat := c2 / c1
      let scaled : ExpPoly := .mk (ExpTerms.scale dm dc (match p1 with | .mk ts => ts))
      if scaled == p2 then some (dm, dc) else none
    else none
  | _, _ => none


/-- Decidable equivalence checker for `ExpRat` (strictly under `EquivTier.idealReal`):
1. Folds monomial denominators (`1 / (c * e^p) = c⁻¹ * e^{-p}`).
2. Fails closed on syntactically zero denominators.
3. Equal-denominator fast path (`a.denom == b.denom → a.numer == b.numer`).
4. `O(|d|)` monomial-quotient fast path (handles online softmax rescaling `n1/d1 = (q*n1)/(q*d1)`
   in linear time without quadratic cross-multiplication).
5. Exact cross-multiplication fallback (`a.numer * b.denom == b.numer * a.denom`). -/
def expRatEquivB (r1 r2 : ExpRat) : Bool :=
  let a := r1.foldMonoDenom
  let b := r2.foldMonoDenom
  if a.denom == ExpPoly.zero || b.denom == ExpPoly.zero then false
  else if a.denom == b.denom then a.numer == b.numer
  else
    match a.denom.monoQuotient? b.denom with
    | some (dm, dc) =>
      let aNumTerms := match a.numer with | .mk ts => ts
      if ExpPoly.mk (ExpTerms.scale dm dc aNumTerms) == b.numer then true
      else a.numer.mul b.denom == b.numer.mul a.denom
    | none => a.numer.mul b.denom == b.numer.mul a.denom


/-- Exact dyadic rational decoding of a finite IEEE-754 bit pattern (`float`, `half`, `bfloat`,
`double`). Returns `none` for Inf/NaN so non-finite constants are never decoded as finite rationals. -/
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


/-- Memoization table for linear-time DAG lifting across shared diamond subgraphs. -/
abbrev LiftMemo := Std.HashMap (Nat × Option FKind) ExpRealExpr


/-- Look up the `AtomKey` of an already-interned `.atom id` in `tbl`. -/
def AtomTable.keyOf? (tbl : AtomTable) (id : Nat) : Option AtomKey :=
  (tbl.entries.find? fun p => p.2 == id).map Prod.fst


/-- Collect flattened AC+I `ExpPoly` operands when lifting `fminmax isMax k ftz`: if a lifted child
is an `.atom id` whose key in `tbl` is `.opq (.fminmax isMax k ftz) subArgs`, splice `subArgs` in
before sorting and deduplicating via `canonACIList`. -/
def flattenFminmaxArg (tbl : AtomTable) (isMax : Bool) (k : FKind) (ftz : Bool)
    (e : ExpRealExpr) : List ExpPoly :=
  match e with
  | .atom id =>
    match tbl.keyOf? id with
    | some (.opq (.fminmax isMax' k' ftz') subArgs) =>
      if isMax' == isMax && k' == k && ftz' == ftz then subArgs else [ExpPoly.ofExpr e]
    | _ => [ExpPoly.ofExpr e]
  | _ => [ExpPoly.ofExpr e]


/-- Fuel-bounded, memoized, fail-closed lifting from `Prove.Dag` (`Arg`) into `ExpRealExpr`,
threading a canonical `AtomTable` and per-DAG `LiftMemo` (so diamond DAGs lift in linear time):
- Fails closed (`Except.error`) on fuel exhaustion, dangling `d.nodes[i]?`, or any NaN / non-finite
  float immediate (never interning identical NaN bit patterns to the same atom!).
- Algebraic float `Opq` nodes (`fbin .add/.sub/.mul`, `fneg`, `fma`, `mmaFma32`) lift directly to
  `ExpRealExpr` ring constructors.
- Non-algebraic `Opq` nodes normalize their lifted operands via `ExpPoly.ofExpr` (with AC+I
  flattening/sorting/deduplication for `fminmax`) and intern `(op, canonical operand ExpPolys)` in
  `AtomTable`, mapping structurally/algebraically identical subgraphs to the **exact same** `atom id`. -/
def dagToExpRealAux (d : Dag) (side : Bool) :
    Nat → Option FKind → AtomTable → LiftMemo → Arg →
    Except String (AtomTable × LiftMemo × ExpRealExpr)
  | 0, _, _, _, _ =>
    .error s!"realbridge: fuel exhausted while lifting DAG (side={side})"
  | _ + 1, fk?, tbl, memo, .imm v =>
    match fk? with
    | some fk =>
      if isFloatNaNBits fk v then
        .error s!"realbridge: NaN immediate (bits={v}) cannot be lifted to ideal-real"
      else match floatBitsToRat? fk v with
      | some q => .ok (tbl, memo, .const q)
      | none =>
        .error s!"realbridge: non-finite float immediate (bits={v}) cannot be lifted to ideal-real"
    | none =>
      let (tbl, id) := tbl.intern (.rawImm none v)
      .ok (tbl, memo, .atom id)
  | fuel + 1, fk?, tbl, memo, .node i =>
    match memo.get? (i, fk?) with
    | some cached => .ok (tbl, memo, cached)
    | none =>
      match d.nodes[i]? with
      | none =>
        .error s!"realbridge: dangling DAG node {i} (side={side})"
      | some n => do
        let (tbl, memo, e) ← match d.opq.get? i with
          | some o =>
            match o with
            | .fbin .add k _ => do
              let (tbl, memo, ea) ← dagToExpRealAux d side fuel (some k) tbl memo n.a
              let (tbl, memo, eb) ← dagToExpRealAux d side fuel (some k) tbl memo n.b
              pure (tbl, memo, .add ea eb)
            | .fbin .sub k _ => do
              let (tbl, memo, ea) ← dagToExpRealAux d side fuel (some k) tbl memo n.a
              let (tbl, memo, eb) ← dagToExpRealAux d side fuel (some k) tbl memo n.b
              pure (tbl, memo, .sub ea eb)
            | .fbin .mul k _ => do
              let (tbl, memo, ea) ← dagToExpRealAux d side fuel (some k) tbl memo n.a
              let (tbl, memo, eb) ← dagToExpRealAux d side fuel (some k) tbl memo n.b
              pure (tbl, memo, .mul ea eb)
            | .fneg k => do
              let (tbl, memo, ea) ← dagToExpRealAux d side fuel (some k) tbl memo n.a
              pure (tbl, memo, .neg ea)
            | .fma k _ => do
              let (tbl, memo, ea) ← dagToExpRealAux d side fuel (some k) tbl memo n.a
              let (tbl, memo, eb) ← dagToExpRealAux d side fuel (some k) tbl memo n.b
              let (tbl, memo, ec) ← dagToExpRealAux d side fuel (some k) tbl memo n.c
              pure (tbl, memo, .fma ea eb ec)
            | .mmaFma32 _ => do
              let (tbl, memo, ea) ← dagToExpRealAux d side fuel (some .float) tbl memo n.a
              let (tbl, memo, eb) ← dagToExpRealAux d side fuel (some .float) tbl memo n.b
              let (tbl, memo, ec) ← dagToExpRealAux d side fuel (some .float) tbl memo n.c
              pure (tbl, memo, .fma ea eb ec)
            | .fminmax isMax k ftz => do
              let (tbl, memo, ea) ← dagToExpRealAux d side fuel (some k) tbl memo n.a
              let (tbl, memo, eb) ← dagToExpRealAux d side fuel (some k) tbl memo n.b
              let flat := flattenFminmaxArg tbl isMax k ftz ea ++ flattenFminmaxArg tbl isMax k ftz eb
              let (tbl, id) := tbl.intern (.opq o (canonACIList flat))
              pure (tbl, memo, .atom id)
            | _ => do
              let opFk? : Option FKind := match o with
                | .fbin _ k _ | .fcmp _ k _ | .fpext k _ _ | .fptrunc k _ _ | .ftoiOk _ _ k
                | .ftoi _ _ k | .fconvert k _ _ | .fsatI _ _ k _ | .fabs k | .fminmax _ k _
                | .fround _ _ k _ | .fsat k _ | .fclamp k _ | .fmax3 _ k _ | .fmedian3 k _
                | .fsqrt k _ | .fdim k _ | .fmod k _ | .fstep k _ | .fdivide k _ | .fpick _ _ k
                | .fflush k | .mmaCvtF32 k => some k
                | .mmaCvtBf => some .float
                | _ => none
              let ar := opqArity o
              let (tbl, memo, pArgs) ←
                if ar == 1 then do
                  let (tbl, memo, ea) ← dagToExpRealAux d side fuel opFk? tbl memo n.a
                  pure (tbl, memo, [ExpPoly.ofExpr ea])
                else if ar == 2 then do
                  let (tbl, memo, ea) ← dagToExpRealAux d side fuel opFk? tbl memo n.a
                  let (tbl, memo, eb) ← dagToExpRealAux d side fuel opFk? tbl memo n.b
                  pure (tbl, memo, [ExpPoly.ofExpr ea, ExpPoly.ofExpr eb])
                else do
                  let (tbl, memo, ea) ← dagToExpRealAux d side fuel opFk? tbl memo n.a
                  let (tbl, memo, eb) ← dagToExpRealAux d side fuel opFk? tbl memo n.b
                  let (tbl, memo, ec) ← dagToExpRealAux d side fuel opFk? tbl memo n.c
                  pure (tbl, memo, [ExpPoly.ofExpr ea, ExpPoly.ofExpr eb, ExpPoly.ofExpr ec])
              let (tbl, id) := tbl.intern (.opq o pArgs)
              pure (tbl, memo, .atom id)
          | none =>
            match d.inputs.get? i with
            | some loc =>
              let (tbl, id) := tbl.intern (.inputByte loc)
              pure (tbl, memo, .atom id)
            | none =>
              match d.outputs.get? i with
              | some loc =>
                let (tbl, id) := tbl.intern (.outputByte loc)
                pure (tbl, memo, .atom id)
              | none => do
                let ar := symbOpArity n.op
                let (tbl, memo, pArgs) ←
                  if ar == 0 then pure (tbl, memo, [])
                  else if ar == 1 then do
                    let (tbl, memo, ea) ← dagToExpRealAux d side fuel none tbl memo n.a
                    pure (tbl, memo, [ExpPoly.ofExpr ea])
                  else if ar == 2 then do
                    let (tbl, memo, ea) ← dagToExpRealAux d side fuel none tbl memo n.a
                    let (tbl, memo, eb) ← dagToExpRealAux d side fuel none tbl memo n.b
                    pure (tbl, memo, [ExpPoly.ofExpr ea, ExpPoly.ofExpr eb])
                  else do
                    let (tbl, memo, ea) ← dagToExpRealAux d side fuel none tbl memo n.a
                    let (tbl, memo, eb) ← dagToExpRealAux d side fuel none tbl memo n.b
                    let (tbl, memo, ec) ← dagToExpRealAux d side fuel none tbl memo n.c
                    pure (tbl, memo, [ExpPoly.ofExpr ea, ExpPoly.ofExpr eb, ExpPoly.ofExpr ec])
                let (tbl, id) := tbl.intern (.bitvecNode n.op n.w n.aw pArgs)
                pure (tbl, memo, .atom id)
        pure (tbl, memo.insert (i, fk?) e, e)


/-- Fail-closed lifting of a single `Prove.Dag` node/arg into `ExpRealExpr` using a canonical
`AtomTable` and linear-time memoization. Returns `.error` on fuel exhaustion, dangling nodes, or
NaN/non-finite float immediates. -/
def dagToExpReal? (d : Dag) (arg : Arg) (fk? : Option FKind := some .float)
    (tbl : AtomTable := {}) (side : Bool := false) : Except String (AtomTable × ExpRealExpr) := do
  let (tbl', _, e) ← dagToExpRealAux d side (d.nodes.size + 1) fk? tbl {} arg
  pure (tbl', e)


/-- Fail-closed lifting of a pair of `Dag` outputs `(d1, a1)` and `(d2, a2)` sharing ONE canonical
`AtomTable` (with distinct `side` tags `false`/`true` and independent per-DAG memo tables). -/
def dagPairToExpReal? (d1 : Dag) (a1 : Arg) (d2 : Dag) (a2 : Arg)
    (fk? : Option FKind := some .float) : Except String (AtomTable × ExpRealExpr × ExpRealExpr) := do
  let (tbl1, e1) ← dagToExpReal? d1 a1 fk? {} false
  let (tbl2, e2) ← dagToExpReal? d2 a2 fk? tbl1 true
  pure (tbl2, e1, e2)


/-- Backwards-compatible wrapper over `dagToExpReal?` (allocates a side-tagged `.fuelLimit` atom
on error; prefer `dagToExpReal?` / `dagIdealRealEquivB` for strict fail-closed handling). -/
def dagToExpReal (d : Dag) (arg : Arg) (fk? : Option FKind := some .float)
    (tbl : AtomTable := {}) (side : Bool := false) : AtomTable × ExpRealExpr :=
  match dagToExpReal? d arg fk? tbl side with
  | .ok r => r
  | .error _ =>
    let idx := match arg with | .node i => i | .imm v => v
    let (tbl', id) := tbl.intern (.fuelLimit side idx)
    (tbl', .atom id)


/-- Backwards-compatible wrapper over `dagPairToExpReal?` with distinct side tags `false`/`true`
so error fallback atoms can NEVER alias across DAGs. -/
def dagPairToExpReal (d1 : Dag) (a1 : Arg) (d2 : Dag) (a2 : Arg)
    (fk? : Option FKind := some .float) : AtomTable × ExpRealExpr × ExpRealExpr :=
  let (tbl1, e1) := dagToExpReal d1 a1 fk? {} false
  let (tbl2, e2) := dagToExpReal d2 a2 fk? tbl1 true
  (tbl2, e1, e2)


/-- Opt-in `ideal_real` equivalence check between two `Dag` float outputs (with shared canonical
abstraction of non-algebraic `Opq` subgraphs). Strictly fails closed (`false`) if lifting either
DAG fails (fuel exhaustion, dangling node, or NaN/non-finite immediate). -/
def dagIdealRealEquivB (d1 : Dag) (a1 : Arg) (d2 : Dag) (a2 : Arg)
    (fk? : Option FKind := some .float) : Bool :=
  match dagPairToExpReal? d1 a1 d2 a2 fk? with
  | .ok (_, e1, e2) => expPolyEquivB e1 e2
  | .error _ => false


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


/-- Deterministic multi-seed Schwartz-Zippel fast refutation checker for `ExpRealExpr`. -/
def schwartzZippelRefuteExpB (e1 e2 : ExpRealExpr) (seeds : List ExpEnv) : Option ExpEnv :=
  match seeds with
  | [] => none
  | env :: rest =>
    if e1.eval env != e2.eval env then some env
    else schwartzZippelRefuteExpB e1 e2 rest


/-- Truncated power series ring `Q[ε] / (ε³)` (`c0 + c1*ε + c2*ε²`, `ε³ = 0`). -/
structure Dual3 where
  c0 : Rat
  c1 : Rat
  c2 : Rat
  deriving DecidableEq, Repr, Inhabited


instance : BEq Dual3 where
  beq a b := decide (a = b)


def Dual3.ofRat (q : Rat) : Dual3 := ⟨q, 0, 0⟩

def Dual3.zero : Dual3 := ⟨0, 0, 0⟩

def Dual3.one : Dual3 := ⟨1, 0, 0⟩

def Dual3.neg (x : Dual3) : Dual3 := ⟨-x.c0, -x.c1, -x.c2⟩

def Dual3.add (x y : Dual3) : Dual3 := ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩

def Dual3.sub (x y : Dual3) : Dual3 := ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2⟩

def Dual3.mul (x y : Dual3) : Dual3 :=
  ⟨x.c0 * y.c0,
   x.c0 * y.c1 + x.c1 * y.c0,
   x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0⟩


/-- Non-constant exponential homomorphism `(Dual3, +, 0) → (Dual3, *, 1)` parameterized by
rational base-scale `k` (`exp(k * (c0*ε + c1*ε²)) mod ε³`). -/
def Dual3.homExp (k : Rat) (x : Dual3) : Dual3 :=
  let u := k * x.c0
  let v := k * x.c1
  ⟨1, u, u * u / 2 + v⟩


theorem Dual3.homExp_zero (k : Rat) : Dual3.homExp k Dual3.zero = Dual3.one := by
  simp only [Dual3.homExp, Dual3.zero, Dual3.one, Dual3.mk.injEq]
  exact ⟨trivial, by grind, by grind⟩


theorem Dual3.homExp_add (k : Rat) (x y : Dual3) :
    Dual3.homExp k (x.add y) = (Dual3.homExp k x).mul (Dual3.homExp k y) := by
  simp only [Dual3.homExp, Dual3.add, Dual3.mul, Dual3.mk.injEq]
  exact ⟨by grind, by grind, by grind⟩


/-- Non-constant exponential-field environment over `Dual3 = Q[ε]/(ε³)`. -/
structure ExpDualEnv where
  varVal    : Nat → Dual3
  atomVal   : Nat → Dual3
  expFn     : Dual3 → Dual3
  exp2Fn    : Dual3 → Dual3
  rsqrtFn   : Dual3 → Dual3
  exp_zero  : expFn Dual3.zero = Dual3.one
  exp_add   : ∀ a b, expFn (a.add b) = (expFn a).mul (expFn b)
  exp2_zero : exp2Fn Dual3.zero = Dual3.one
  exp2_add  : ∀ a b, exp2Fn (a.add b) = (exp2Fn a).mul (exp2Fn b)


def ExpRealExpr.evalDual (env : ExpDualEnv) : ExpRealExpr → Dual3
  | .const q => Dual3.ofRat q
  | .var id => env.varVal id
  | .atom id => env.atomVal id
  | .rsqrtAtom a => env.rsqrtFn (a.evalDual env)
  | .neg a => (a.evalDual env).neg
  | .add a b => (a.evalDual env).add (b.evalDual env)
  | .sub a b => (a.evalDual env).sub (b.evalDual env)
  | .mul a b => (a.evalDual env).mul (b.evalDual env)
  | .fma a b c => ((a.evalDual env).mul (b.evalDual env)).add (c.evalDual env)
  | .exp e => env.expFn (e.evalDual env)
  | .exp2 e => env.exp2Fn (e.evalDual env)
  | .foldSum xs => evalDualSum env xs
  | .foldProd xs => evalDualProd env xs
where
  evalDualSum (env : ExpDualEnv) : List ExpRealExpr → Dual3
    | [] => Dual3.zero
    | x :: xs => (x.evalDual env).add (evalDualSum env xs)
  evalDualProd (env : ExpDualEnv) : List ExpRealExpr → Dual3
    | [] => Dual3.one
    | x :: xs => (x.evalDual env).mul (evalDualProd env xs)


def evalMonoDual (ρ : Nat → Dual3) : List Nat → Dual3
  | [] => Dual3.one
  | v :: vs => (ρ v).mul (evalMonoDual ρ vs)


mutual
  def ExpPoly.evalDual (env : ExpDualEnv) : ExpPoly → Dual3
    | .mk ts => ExpTerms.evalDual env ts

  def ExpTerms.evalDual (env : ExpDualEnv) : ExpTerms → Dual3
    | .nil => Dual3.zero
    | .cons m c rest => ((Dual3.ofRat c).mul (ExpMono.evalDual env m)).add (ExpTerms.evalDual env rest)

  def ExpMono.evalDual (env : ExpDualEnv) : ExpMono → Dual3
    | .mk vs as ea e2a rs =>
      ((((evalMonoDual env.varVal vs).mul (evalMonoDual env.atomVal as)).mul
        (env.expFn (ExpPoly.evalDual env ea))).mul
        (env.exp2Fn (ExpPoly.evalDual env e2a))).mul
        (ExpPolyList.evalDual env rs)

  def ExpPolyList.evalDual (env : ExpDualEnv) : ExpPolyList → Dual3
    | .nil => Dual3.one
    | .cons p rest => (env.rsqrtFn (ExpPoly.evalDual env p)).mul (ExpPolyList.evalDual env rest)
end


/-- Deterministic multi-seed non-constant `ExpDualEnv` generator using distinct non-zero base
scales for `expFn` and `exp2Fn` over `Q[ε]/(ε³)`, so `schwartzZippelRefuteExpDualB` refutes
`exp(a) ≠ exp(b)`, `exp2(a) ≠ exp2(b)`, `exp(a) ≠ exp2(a)`, and `exp(a)^2 ≠ 2*exp(a) - 1`. -/
def defaultExpDualSeeds (count : Nat := 8) : List ExpDualEnv :=
  (List.range count).map fun s =>
    let valFn : Nat → Rat := fun v =>
      let num : Int := ((2 * s + 3) * (v + 1) + (7 * s + 5) : Nat)
      let den : Nat := 2 * v + s + 3
      (num : Rat) / (den : Rat)
    let kExp : Rat := ((3 * s + 5 : Nat) : Rat)
    let kExp2 : Rat := ((5 * s + 7 : Nat) : Rat)
    { varVal := fun v => ⟨valFn v, valFn (v + 17), 0⟩
      atomVal := fun id => ⟨valFn (id + 101), valFn (id + 211), 0⟩
      expFn := Dual3.homExp kExp
      exp2Fn := Dual3.homExp kExp2
      rsqrtFn := fun x => ⟨x.c0 + 1, x.c1 * 3 + 1, x.c2 * 5 + x.c0⟩
      exp_zero := Dual3.homExp_zero kExp
      exp_add := Dual3.homExp_add kExp
      exp2_zero := Dual3.homExp_zero kExp2
      exp2_add := Dual3.homExp_add kExp2 }


/-- Deterministic multi-seed Schwartz-Zippel fast refutation checker for `ExpRealExpr` using
non-constant `Dual3` exponential homomorphisms. -/
def schwartzZippelRefuteExpDualB (e1 e2 : ExpRealExpr) (seeds : List ExpDualEnv) : Option ExpDualEnv :=
  match seeds with
  | [] => none
  | env :: rest =>
    if e1.evalDual env != e2.evalDual env then some env
    else schwartzZippelRefuteExpDualB e1 e2 rest

end AIRLean.Prove.RealBridge
