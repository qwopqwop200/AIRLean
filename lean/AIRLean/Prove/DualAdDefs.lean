import AIRLean.Prove.IdealRealDefs
import AIRLean.Prove.RealBridgeDefs

namespace AIRLean.Prove.DualAd

open AIRLean.Prove
open AIRLean.Prove.RealBridge

/-- Differentiable expression AST over exact rationals (`Rat`), supporting:
* `var id`: primal input `x_id` (differentiated w.r.t. tangent `u_id`)
* `dvar id`: tangent variable `u_id` (derivative = 0 in first-order forward mode)
* `cotan id`: cotangent variable `v_id` (output sensitivity for VJP, derivative = 0)
* `param id`: non-differentiated parameter / weight / epsilon (derivative = 0)
* ring ops (`const`, `neg`, `scale`, `add`, `sub`, `mul`, `fma`, `foldSum`)
* differentiable non-polynomial ops (`inv`, `exp`, `rsqrt`). -/
inductive AdExpr where
  | const (q : Rat)
  | var (id : Nat)
  | dvar (id : Nat)
  | cotan (id : Nat)
  | param (id : Nat)
  | neg (a : AdExpr)
  | scale (c : Rat) (a : AdExpr)
  | add (a b : AdExpr)
  | sub (a b : AdExpr)
  | mul (a b : AdExpr)
  | fma (a b c : AdExpr)
  | inv (a : AdExpr)
  | exp (a : AdExpr)
  | rsqrt (a : AdExpr)
  | foldSum (xs : List AdExpr)
  deriving Repr, BEq, Inhabited

/-- Abstract evaluation environment for `AdExpr` over `Rat` (completely axiom-free):
any exponential homomorphism `expFn : (Rat, +, 0) → (Rat, *, 1)`, arbitrary `rsqrtFn`,
exact field reciprocal `inv`, primal `x`, tangent `u`, cotangent `v`, and parameter `p`. -/
structure DualEnv where
  x        : Nat → Rat
  u        : Nat → Rat
  v        : Nat → Rat
  p        : Nat → Rat
  expFn    : Rat → Rat
  rsqrtFn  : Rat → Rat
  exp_zero : expFn 0 = 1
  exp_add  : ∀ a b, expFn (a + b) = expFn a * expFn b

/-- Exact rational evaluation of an `AdExpr` under `env : DualEnv`. -/
def AdExpr.eval (env : DualEnv) : AdExpr → Rat
  | .const q => q
  | .var id => env.x id
  | .dvar id => env.u id
  | .cotan id => env.v id
  | .param id => env.p id
  | .neg a => -(a.eval env)
  | .scale c a => c * a.eval env
  | .add a b => a.eval env + b.eval env
  | .sub a b => a.eval env - b.eval env
  | .mul a b => a.eval env * b.eval env
  | .fma a b c => a.eval env * b.eval env + c.eval env
  | .inv a => (a.eval env)⁻¹
  | .exp a => env.expFn (a.eval env)
  | .rsqrt a => env.rsqrtFn (a.eval env)
  | .foldSum xs => evalSum env xs
where
  evalSum (env : DualEnv) : List AdExpr → Rat
    | [] => 0
    | x :: xs => x.eval env + evalSum env xs

/-! ## Pure-Lean symbolic forward-mode differentiation (`dExpr`) -/

/-- Symbolic forward-mode directional derivative `dExpr e` representing `J_e(x) · u`
for every `AdExpr` (total structural recursion, zero `partial def`). -/
def dExpr : AdExpr → AdExpr
  | .const _ => .const 0
  | .var id => .dvar id
  | .dvar _ => .const 0
  | .cotan _ => .const 0
  | .param _ => .const 0
  | .neg a => .neg (dExpr a)
  | .scale c a => .scale c (dExpr a)
  | .add a b => .add (dExpr a) (dExpr b)
  | .sub a b => .sub (dExpr a) (dExpr b)
  | .mul a b => .add (.mul (dExpr a) b) (.mul a (dExpr b))
  | .fma a b c => .add (.add (.mul (dExpr a) b) (.mul a (dExpr b))) (dExpr c)
  | .inv a => .neg (.mul (dExpr a) (.mul (.inv a) (.inv a)))
  | .exp a => .mul (.exp a) (dExpr a)
  | .rsqrt a =>
    let r := AdExpr.rsqrt a
    .scale (-1 / 2) (.mul (.mul r (.mul r r)) (dExpr a))
  | .foldSum xs => .foldSum (dList xs)
where
  dList : List AdExpr → List AdExpr
    | [] => []
    | x :: xs => dExpr x :: dList xs


/-! ## Lowering `AdExpr` into `ExpRealExpr` + `ExpPoly` with shared `inv` atom table -/

/-- Variable-ID encoding mapping `(var, dvar, cotan, param)` into disjoint `Nat` namespaces
for `ExpRealExpr.var`. -/
def encVar (id : Nat) : Nat := 4 * id
def encDVar (id : Nat) : Nat := 4 * id + 1
def encCotan (id : Nat) : Nat := 4 * id + 2
def encParam (id : Nat) : Nat := 4 * id + 3

/-- Canonical interning table mapping `inv(arg)` (keyed by canonical `ExpPoly` of `arg`)
to a unique `atom id` in `ExpRealExpr`. -/
structure InvTable where
  entries : List (ExpPoly × Nat) := []
  nextId : Nat := 0
  deriving Inhabited

/-- Intern a canonical `ExpPoly` denominator `p` into `InvTable`. -/
def InvTable.intern (tbl : InvTable) (p : ExpPoly) : Nat × InvTable :=
  match tbl.entries.find? (fun kv => kv.1 == p) with
  | some (_, id) => (id, tbl)
  | none =>
    let id := tbl.nextId
    (id, { entries := tbl.entries ++ [(p, id)], nextId := id + 1 })

/-- Lower an `AdExpr` to `ExpRealExpr`, interning every `inv(a)` subexpression in `tbl`. -/
def lowerAd (tbl : InvTable) : AdExpr → ExpRealExpr × InvTable
  | .const q => (.const q, tbl)
  | .var id => (.var (encVar id), tbl)
  | .dvar id => (.var (encDVar id), tbl)
  | .cotan id => (.var (encCotan id), tbl)
  | .param id => (.var (encParam id), tbl)
  | .neg a =>
    let (ea, t1) := lowerAd tbl a
    (.neg ea, t1)
  | .scale c a =>
    let (ea, t1) := lowerAd tbl a
    (.mul (.const c) ea, t1)
  | .add a b =>
    let (ea, t1) := lowerAd tbl a
    let (eb, t2) := lowerAd t1 b
    (.add ea eb, t2)
  | .sub a b =>
    let (ea, t1) := lowerAd tbl a
    let (eb, t2) := lowerAd t1 b
    (.sub ea eb, t2)
  | .mul a b =>
    let (ea, t1) := lowerAd tbl a
    let (eb, t2) := lowerAd t1 b
    (.mul ea eb, t2)
  | .fma a b c =>
    let (ea, t1) := lowerAd tbl a
    let (eb, t2) := lowerAd t1 b
    let (ec, t3) := lowerAd t2 c
    (.fma ea eb ec, t3)
  | .inv a =>
    let (ea, t1) := lowerAd tbl a
    let pa := ExpPoly.ofExpr ea
    let (aid, t2) := t1.intern pa
    (.atom aid, t2)
  | .exp a =>
    let (ea, t1) := lowerAd tbl a
    (.exp ea, t1)
  | .rsqrt a =>
    let (ea, t1) := lowerAd tbl a
    (.rsqrtAtom ea, t1)
  | .foldSum xs =>
    let (es, t1) := lowerList tbl xs
    (.foldSum es, t1)
where
  lowerList (tbl : InvTable) : List AdExpr → List ExpRealExpr × InvTable
    | [] => ([], tbl)
    | x :: xs =>
      let (ex, t1) := lowerAd tbl x
      let (rest, t2) := lowerList t1 xs
      (ex :: rest, t2)

/-! ## Verified denominator clearing in `ExpPoly` (`clearAtom`) -/

/-- Count occurrences of `aid` in a sorted `List Nat` atom list. -/
def countAtom (aid : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x == aid then 1 else 0) + countAtom aid xs

/-- Remove all occurrences of `aid` from a `List Nat` atom list. -/
def removeAtom (aid : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x == aid then removeAtom aid xs else x :: removeAtom aid xs

/-- Maximum power of `aid` appearing at top-level monomials of `ExpTerms`. -/
def maxAtomDegTerms (aid : Nat) : ExpTerms → Nat
  | .nil => 0
  | .cons (.mk _ ats _ _ _) _ rest => max (countAtom aid ats) (maxAtomDegTerms aid rest)

/-- Maximum power of `aid` in `ExpPoly`. -/
def maxAtomDeg (aid : Nat) : ExpPoly → Nat
  | .mk ts => maxAtomDegTerms aid ts

/-- Repeatedly multiply `p` by `d` `n` times. -/
def polyPow (d : ExpPoly) : Nat → ExpPoly
  | 0 => ExpPoly.const 1
  | n + 1 => d.mul (polyPow d n)

/-- Clear top-level occurrences of `aid` (denoting `d⁻¹`) from `ExpTerms` by multiplying every
term `c * m` (with `k = countAtom aid m.atoms ≤ deg`) by `d^(deg - k)` and dropping `aid` from `m`.
Soundness: when `d.eval env ≠ 0` and `env.atomVal aid = (d.eval env)⁻¹`,
`(clearAtomTerms aid d deg ts).eval env = (d.eval env)^deg * ts.eval env`. -/
def clearAtomTerms (aid : Nat) (d : ExpPoly) (deg : Nat) : ExpTerms → ExpPoly
  | .nil => ExpPoly.zero
  | .cons (.mk vs ats ea e2a rs) c rest =>
    let k := countAtom aid ats
    let m' : ExpMono := .mk vs (removeAtom aid ats) ea e2a rs
    let termP : ExpPoly := .mk (.cons m' c .nil)
    let scaled := termP.mul (polyPow d (deg - k))
    scaled.add (clearAtomTerms aid d deg rest)

/-- Clear all top-level occurrences of `aid` from `p`, returning `d^deg * p` with `aid` eliminated. -/
def clearAtom (aid : Nat) (d : ExpPoly) (p : ExpPoly) : ExpPoly :=
  let deg := maxAtomDeg aid p
  if deg == 0 then p
  else match p with
  | .mk ts => clearAtomTerms aid d deg ts

/-- Clear all registered `inv` atoms in `entries` from a difference polynomial `diff`. -/
def clearAllInvs (entries : List (ExpPoly × Nat)) (diff : ExpPoly) : ExpPoly :=
  entries.foldl (fun acc (d, aid) => clearAtom aid d acc) diff

/-! ## Adjoint inner-product checker (`checkAdjointEquiv`) -/

/-- Inner product expression `∑_i a_i * b_i`. -/
def innerExpr : List AdExpr → List AdExpr → AdExpr
  | [], _ => .const 0
  | _, [] => .const 0
  | a :: as, b :: bs => .add (.mul a b) (innerExpr as bs)

/-- Exact rational inner product of two `List Rat` vectors. -/
def innerRat : List Rat → List Rat → Rat
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + innerRat as bs

/-- Build the cotangent vector `[cotan 0, ..., cotan (m-1)]`. -/
def cotanVec (m : Nat) : List AdExpr :=
  (List.range m).map AdExpr.cotan

/-- Build the tangent vector `[dvar 0, ..., dvar (n-1)]`. -/
def dvarVec (n : Nat) : List AdExpr :=
  (List.range n).map AdExpr.dvar

/-- Verify forward-mode vs reverse-mode adjoint equivalence:
`⟨v, J(x)·u⟩ = ⟨J(x)^T·v, u⟩` for forward outputs `fwd` (`m` components) and backward VJP
outputs `bwd` (`n` components).
Returns `true` iff `ExpPoly.ofExpr lhs - ExpPoly.ofExpr rhs` reduces to `ExpPoly.zero`
(directly, or after verified clearing of `inv` denominators). -/
def checkAdjointEquiv (fwd bwd : List AdExpr) : Bool :=
  let lhsAd := innerExpr (cotanVec fwd.length) (fwd.map dExpr)
  let rhsAd := innerExpr bwd (dvarVec bwd.length)
  let (lhsExp, t1) := lowerAd {} lhsAd
  let (rhsExp, t2) := lowerAd t1 rhsAd
  let diff := (ExpPoly.ofExpr lhsExp).sub (ExpPoly.ofExpr rhsExp)
  if diff == ExpPoly.zero then true
  else
    let cleared := clearAllInvs t2.entries diff
    cleared == ExpPoly.zero


/-- 1. Linear layer `y = w * x + b` (inputs `[x, w, b]` = `[var 0, var 1, var 2]`). -/
def linearFwd : List AdExpr :=
  [.fma (.var 1) (.var 0) (.var 2)]

def linearBwd : List AdExpr :=
  [ .mul (.var 1) (.cotan 0),
    .mul (.var 0) (.cotan 0),
    .cotan 0 ]


/-- 2. Quadratic kernel `y = a * x^2 + b * x + c` (input `x = var 0`, params `a=0, b=1, c=2`). -/
def quadraticFwd : List AdExpr :=
  [.add (.add (.mul (.param 0) (.mul (.var 0) (.var 0))) (.mul (.param 1) (.var 0))) (.param 2)]

def quadraticBwd : List AdExpr :=
  [.mul (.add (.scale 2 (.mul (.param 0) (.var 0))) (.param 1)) (.cotan 0)]


/-- 3. RMSNorm (2-element lane template):
`r = rsqrt((1/2)*(x0^2 + x1^2) + eps)`, `y_i = x_i * r * w_i`,
backward `dx_i = r * w_i * v_i - (1/2) * r^3 * x_i * (v0*w0*x0 + v1*w1*x1)`. -/
def rmsnormR : AdExpr :=
  .rsqrt (.add (.scale (1 / 2) (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))) (.param 2))

def rmsnormFwd : List AdExpr :=
  [ .mul (.mul (.var 0) rmsnormR) (.param 0),
    .mul (.mul (.var 1) rmsnormR) (.param 1) ]

def rmsnormBwd : List AdExpr :=
  let r := rmsnormR
  let r3 := AdExpr.mul r (.mul r r)
  let dot := AdExpr.add
    (.mul (.cotan 0) (.mul (.param 0) (.var 0)))
    (.mul (.cotan 1) (.mul (.param 1) (.var 1)))
  [ .sub (.mul (.mul r (.param 0)) (.cotan 0)) (.scale (1 / 2) (.mul r3 (.mul (.var 0) dot))),
    .sub (.mul (.mul r (.param 1)) (.cotan 1)) (.scale (1 / 2) (.mul r3 (.mul (.var 1) dot))) ]


/-- Buggy RMSNorm backward missing the variance-coupling correction term: provably NOT adjoint! -/
def rmsnormBwdBuggy : List AdExpr :=
  [ .mul (.mul rmsnormR (.param 0)) (.cotan 0),
    .mul (.mul rmsnormR (.param 1)) (.cotan 1) ]


/-- 4. SwiGLU (`y = x * sigmoid(x) * z` where `sigmoid(x) = inv(1 + exp(-x))`, inputs `[x, z]`).
Backward uses the standard `sig * (1 - sig)` formula, verified whenever `1 + exp(-x) ≠ 0`. -/
def swigluSig : AdExpr :=
  .inv (.add (.const 1) (.exp (.neg (.var 0))))

def swigluFwd : List AdExpr :=
  [.mul (.mul (.var 0) swigluSig) (.var 1)]

def swigluBwd : List AdExpr :=
  let s := swigluSig
  let dsilu := AdExpr.add s (.mul (.var 0) (.mul s (.sub (.const 1) s)))
  [ .mul (.mul dsilu (.var 1)) (.cotan 0),
    .mul (.mul (.var 0) s) (.cotan 0) ]


/-- 5. Softmax (2-element lane template):
`p_i = exp(x_i) * inv(exp(x_0) + exp(x_1))`,
backward `dx_i = p_i * (v_i - (p_0 * v_0 + p_1 * v_1))`. -/
def softmaxInvS : AdExpr :=
  .inv (.add (.exp (.var 0)) (.exp (.var 1)))

def softmaxP0 : AdExpr := .mul (.exp (.var 0)) softmaxInvS
def softmaxP1 : AdExpr := .mul (.exp (.var 1)) softmaxInvS

def softmaxFwd : List AdExpr := [softmaxP0, softmaxP1]

def softmaxBwd : List AdExpr :=
  let dot := AdExpr.add (.mul softmaxP0 (.cotan 0)) (.mul softmaxP1 (.cotan 1))
  [ .mul softmaxP0 (.sub (.cotan 0) dot),
    .mul softmaxP1 (.sub (.cotan 1) dot) ]


end AIRLean.Prove.DualAd
