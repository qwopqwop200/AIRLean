import AIRLean.Prove.IdealRealDefs
import AIRLean.Prove.RealBridgeDefs

namespace AIRLean.Prove.DualAd
open AIRLean.Prove AIRLean.Prove.RealBridge

inductive AdExpr where
  | const (q : Rat) | var (id : Nat) | dvar (id : Nat) | cotan (id : Nat) | param (id : Nat)
  | neg (a : AdExpr) | scale (c : Rat) (a : AdExpr)
  | add (a b : AdExpr) | sub (a b : AdExpr) | mul (a b : AdExpr) | fma (a b c : AdExpr)
  | inv (a : AdExpr) | exp (a : AdExpr) | rsqrt (a : AdExpr) | foldSum (xs : List AdExpr)
  deriving Repr, BEq, Inhabited

structure DualEnv where
  x : Nat → Rat
  u : Nat → Rat
  v : Nat → Rat
  p : Nat → Rat
  expFn : Rat → Rat
  rsqrtFn : Rat → Rat
  exp_zero : expFn 0 = 1
  exp_add : ∀ a b, expFn (a + b) = expFn a * expFn b

def AdExpr.eval (env : DualEnv) : AdExpr → Rat
  | .const q => q | .var id => env.x id | .dvar id => env.u id | .cotan id => env.v id | .param id => env.p id
  | .neg a => -(a.eval env) | .scale c a => c * a.eval env
  | .add a b => a.eval env + b.eval env | .sub a b => a.eval env - b.eval env
  | .mul a b => a.eval env * b.eval env | .fma a b c => a.eval env * b.eval env + c.eval env
  | .inv a => (a.eval env)⁻¹ | .exp a => env.expFn (a.eval env) | .rsqrt a => env.rsqrtFn (a.eval env)
  | .foldSum xs => evalSum env xs
where
  evalSum (env : DualEnv) : List AdExpr → Rat
    | [] => 0
    | x :: xs => x.eval env + evalSum env xs

def dExpr : AdExpr → AdExpr
  | .const _ | .dvar _ | .cotan _ | .param _ => .const 0
  | .var id => .dvar id
  | .neg a => .neg (dExpr a)
  | .scale c a => .scale c (dExpr a)
  | .add a b => .add (dExpr a) (dExpr b)
  | .sub a b => .sub (dExpr a) (dExpr b)
  | .mul a b => .add (.mul (dExpr a) b) (.mul a (dExpr b))
  | .fma a b c => .add (.add (.mul (dExpr a) b) (.mul a (dExpr b))) (dExpr c)
  | .inv a => .neg (.mul (dExpr a) (.mul (.inv a) (.inv a)))
  | .exp a => .mul (.exp a) (dExpr a)
  | .rsqrt a => let r := AdExpr.rsqrt a; .scale (-1 / 2) (.mul (.mul r (.mul r r)) (dExpr a))
  | .foldSum xs => .foldSum (dList xs)
where
  dList : List AdExpr → List AdExpr
    | [] => []
    | x :: xs => dExpr x :: dList xs

def encVar (id : Nat) : Nat := 4 * id
def encDVar (id : Nat) : Nat := 4 * id + 1
def encCotan (id : Nat) : Nat := 4 * id + 2
def encParam (id : Nat) : Nat := 4 * id + 3

structure InvTable where
  entries : List (ExpPoly × Nat) := []
  nextId : Nat := 0
  deriving Inhabited

def InvTable.intern (tbl : InvTable) (p : ExpPoly) : Nat × InvTable :=
  match tbl.entries.find? (·.1 == p) with
  | some (_, id) => (id, tbl)
  | none => let id := tbl.nextId; (id, { entries := tbl.entries ++ [(p, id)], nextId := id + 1 })

def lowerAd (tbl : InvTable) : AdExpr → ExpRealExpr × InvTable
  | .const q => (.const q, tbl)
  | .var id => (.var (encVar id), tbl) | .dvar id => (.var (encDVar id), tbl)
  | .cotan id => (.var (encCotan id), tbl) | .param id => (.var (encParam id), tbl)
  | .neg a => let (ea, t1) := lowerAd tbl a; (.neg ea, t1)
  | .scale c a => let (ea, t1) := lowerAd tbl a; (.mul (.const c) ea, t1)
  | .add a b => let (ea, t1) := lowerAd tbl a; let (eb, t2) := lowerAd t1 b; (.add ea eb, t2)
  | .sub a b => let (ea, t1) := lowerAd tbl a; let (eb, t2) := lowerAd t1 b; (.sub ea eb, t2)
  | .mul a b => let (ea, t1) := lowerAd tbl a; let (eb, t2) := lowerAd t1 b; (.mul ea eb, t2)
  | .fma a b c => let (ea, t1) := lowerAd tbl a; let (eb, t2) := lowerAd t1 b; let (ec, t3) := lowerAd t2 c; (.fma ea eb ec, t3)
  | .inv a => let (ea, t1) := lowerAd tbl a; let (aid, t2) := t1.intern (ExpPoly.ofExpr ea); (.atom aid, t2)
  | .exp a => let (ea, t1) := lowerAd tbl a; (.exp ea, t1)
  | .rsqrt a => let (ea, t1) := lowerAd tbl a; (.rsqrtAtom ea, t1)
  | .foldSum xs => let (es, t1) := lowerList tbl xs; (.foldSum es, t1)
where
  lowerList (tbl : InvTable) : List AdExpr → List ExpRealExpr × InvTable
    | [] => ([], tbl)
    | x :: xs => let (ex, t1) := lowerAd tbl x; let (rest, t2) := lowerList t1 xs; (ex :: rest, t2)

def countAtom (aid : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x == aid then 1 else 0) + countAtom aid xs

def removeAtom (aid : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x == aid then removeAtom aid xs else x :: removeAtom aid xs

def maxAtomDegTerms (aid : Nat) : ExpTerms → Nat
  | .nil => 0
  | .cons (.mk _ ats _ _ _) _ rest => max (countAtom aid ats) (maxAtomDegTerms aid rest)

def maxAtomDeg (aid : Nat) : ExpPoly → Nat | .mk ts => maxAtomDegTerms aid ts

def polyPow (d : ExpPoly) : Nat → ExpPoly
  | 0 => ExpPoly.const 1
  | n + 1 => d.mul (polyPow d n)

def clearAtomTerms (aid : Nat) (d : ExpPoly) (deg : Nat) : ExpTerms → ExpPoly
  | .nil => ExpPoly.zero
  | .cons (.mk vs ats ea e2a rs) c rest =>
    let k := countAtom aid ats
    let termP : ExpPoly := .mk (.cons (.mk vs (removeAtom aid ats) ea e2a rs) c .nil)
    (termP.mul (polyPow d (deg - k))).add (clearAtomTerms aid d deg rest)

def clearAtom (aid : Nat) (d : ExpPoly) (p : ExpPoly) : ExpPoly :=
  let deg := maxAtomDeg aid p
  if deg == 0 then p else match p with | .mk ts => clearAtomTerms aid d deg ts

def clearAllInvs (entries : List (ExpPoly × Nat)) (diff : ExpPoly) : ExpPoly :=
  entries.foldl (fun acc (d, aid) => clearAtom aid d acc) diff

def innerExpr : List AdExpr → List AdExpr → AdExpr
  | [], _ | _, [] => .const 0
  | a :: as, b :: bs => .add (.mul a b) (innerExpr as bs)

def innerRat : List Rat → List Rat → Rat
  | [], _ | _, [] => 0
  | a :: as, b :: bs => a * b + innerRat as bs

def cotanVec (m : Nat) : List AdExpr := (List.range m).map AdExpr.cotan
def dvarVec (n : Nat) : List AdExpr := (List.range n).map AdExpr.dvar

def checkAdjointEquiv (fwd bwd : List AdExpr) : Bool :=
  let (lhsExp, t1) := lowerAd {} (innerExpr (cotanVec fwd.length) (fwd.map dExpr))
  let (rhsExp, t2) := lowerAd t1 (innerExpr bwd (dvarVec bwd.length))
  let diff := (ExpPoly.ofExpr lhsExp).sub (ExpPoly.ofExpr rhsExp)
  if diff == ExpPoly.zero then true else clearAllInvs t2.entries diff == ExpPoly.zero

def linearFwd : List AdExpr := [.fma (.var 1) (.var 0) (.var 2)]
def linearBwd : List AdExpr := [.mul (.var 1) (.cotan 0), .mul (.var 0) (.cotan 0), .cotan 0]

def quadraticFwd : List AdExpr := [.add (.add (.mul (.param 0) (.mul (.var 0) (.var 0))) (.mul (.param 1) (.var 0))) (.param 2)]
def quadraticBwd : List AdExpr := [.mul (.add (.scale 2 (.mul (.param 0) (.var 0))) (.param 1)) (.cotan 0)]

def rmsnormR : AdExpr := .rsqrt (.add (.scale (1 / 2) (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))) (.param 2))
def rmsnormFwd : List AdExpr := [.mul (.mul (.var 0) rmsnormR) (.param 0), .mul (.mul (.var 1) rmsnormR) (.param 1)]
def rmsnormBwd : List AdExpr :=
  let r := rmsnormR; let r3 := AdExpr.mul r (.mul r r)
  let dot := AdExpr.add (.mul (.cotan 0) (.mul (.param 0) (.var 0))) (.mul (.cotan 1) (.mul (.param 1) (.var 1)))
  [.sub (.mul (.mul r (.param 0)) (.cotan 0)) (.scale (1 / 2) (.mul r3 (.mul (.var 0) dot))),
   .sub (.mul (.mul r (.param 1)) (.cotan 1)) (.scale (1 / 2) (.mul r3 (.mul (.var 1) dot)))]
def rmsnormBwdBuggy : List AdExpr := [.mul (.mul rmsnormR (.param 0)) (.cotan 0), .mul (.mul rmsnormR (.param 1)) (.cotan 1)]

def swigluSig : AdExpr := .inv (.add (.const 1) (.exp (.neg (.var 0))))
def swigluFwd : List AdExpr := [.mul (.mul (.var 0) swigluSig) (.var 1)]
def swigluBwd : List AdExpr :=
  let s := swigluSig; let dsilu := AdExpr.add s (.mul (.var 0) (.mul s (.sub (.const 1) s)))
  [.mul (.mul dsilu (.var 1)) (.cotan 0), .mul (.mul (.var 0) s) (.cotan 0)]

def softmaxInvS : AdExpr := .inv (.add (.exp (.var 0)) (.exp (.var 1)))
def softmaxP0 : AdExpr := .mul (.exp (.var 0)) softmaxInvS
def softmaxP1 : AdExpr := .mul (.exp (.var 1)) softmaxInvS
def softmaxFwd : List AdExpr := [softmaxP0, softmaxP1]
def softmaxBwd : List AdExpr :=
  let dot := AdExpr.add (.mul softmaxP0 (.cotan 0)) (.mul softmaxP1 (.cotan 1))
  [.mul softmaxP0 (.sub (.cotan 0) dot), .mul softmaxP1 (.sub (.cotan 1) dot)]

end AIRLean.Prove.DualAd
