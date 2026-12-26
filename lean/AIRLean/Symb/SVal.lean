import AIRLean.Symb.Term
import AIRLean.IR.Syntax
import AIRLean.IR.LowerDefs

/-!
# Stage C symbolic executor values (`Symb.Search`)

Concrete integers (`Nat`), symbolic integers (`Tm` + unsigned interval `[lo, hi]` + `dd`),
floats (exact bit pattern or unknown `fs`), pointers (`uid`, 64-bit offset), vectors/aggregates,
and integer poison (`Poi`).
-/

namespace AIRLean.Symb.Search
open AIRLean.Symb

/-- Symbolic integer: term of width `w`, unsigned interval `[lo, hi]`, and data-dependence flag. -/
structure S where
  e : Tm
  w : Nat
  lo : Nat
  hi : Nat
  dd : Bool
  deriving Inhabited

inductive SV where
  | i (v : Nat) | s (x : S) | f (k : IR.FKind) (b : UInt64) | fs (dd : Bool)
  | p (uid : Nat) (off : SV) | pu (why : String) | t (es : Array SV) | none
  deriving Inhabited

/-- Poison condition: always (`t`) or when a Boolean term holds. -/
inductive PC where | t | c (e : Tm) deriving Inhabited, BEq

/-- Poison entries `(line, condition, message)` in insertion order. -/
abbrev Poi := Array (Nat × PC × String)

def SV.isS : SV → Bool | .s _ => true | _ => false
def SV.isInt : SV → Bool | .i _ => true | _ => false
def SV.iv : SV → Nat | .i v => v | _ => 0
def SV.dd : SV → Bool | .s x => x.dd | _ => false

/-- Collapse constant terms and singleton intervals to concrete `.i`. -/
def mkS (e : Tm) (w lo hi : Nat) (dd : Bool) : SV :=
  match e.cv? with
  | some v => .i v
  | none =>
    let m := mask w
    let (lo, hi) := if hi > m || lo > hi then (0, m) else (lo, hi)
    if lo == hi then .i lo else .s ⟨e, w, lo, hi, dd⟩

def z (v : SV) (w : Nat) : Tm := match v with | .s x => x.e | .i n => Tm.c n w | _ => Tm.c 0 w
def rng (v : SV) : Nat × Nat := match v with | .s x => (x.lo, x.hi) | .i n => (n, n) | _ => (0, 0)

abbrev sextInt := sx
abbrev toU := toW

private def ddOfAux : Nat → Array SV → Bool
  | 0, _ => true
  | fuel + 1, vs => vs.any fun
    | .s x => x.dd | .fs d => d | .t es => ddOfAux fuel es | .p _ (.s x) => x.dd | _ => false

def ddOf (vs : Array SV) : Bool := ddOfAux 10000 vs
def np2m1 (x : Nat) : Nat := if x == 0 then 0 else 2 ^ (Nat.log2 x + 1) - 1

def binOp? : IR.BinOp → Option Op
  | .add => some .add | .sub => some .sub | .mul => some .mul
  | .and => some .and | .or => some .or | .xor => some .xor
  | .shl => some .shl | .lshr => some .lshr | .ashr => some .ashr
  | .udiv => some .udiv | .urem => some .urem | .sdiv => some .sdiv | .srem => some .srem
  | _ => none

def sym (op : IR.BinOp) (a b : Tm) : TM Tm := match binOp? op with | some o => bin o a b | none => pure a

/-- Concrete wrapping integer operation (division by 0 gives 0). -/
def conc (op : IR.BinOp) (x y w : Nat) : Nat :=
  match op with
  | .add => (x + y) % 2 ^ w | .sub => toU ((x : Int) - y) w | .mul => (x * y) % 2 ^ w
  | .and => x &&& y | .or => x ||| y | .xor => x ^^^ y
  | .shl => if y < w then (x <<< y) % 2 ^ w else 0
  | .lshr => if y < w then x >>> y else 0
  | .ashr => if y < w then toU (sextInt x w >>> y) w else 0
  | .udiv => if y != 0 then x / y else 0
  | .urem => if y != 0 then x % y else 0
  | .sdiv | .srem =>
    if y == 0 then 0 else
    let (a, b) := (sextInt x w, sextInt y w)
    if a == -(2 ^ (w - 1) : Int) && b == -1 then (if op == .sdiv then x else 0) else
    let q0 : Int := (a.natAbs / b.natAbs : Nat)
    let q := if (a < 0) != (b < 0) then -q0 else q0
    if op == .sdiv then toU q w else toU (a - q * b) w
  | _ => 0

/-- Integer binary operation without poison (wrapping). -/
def binop (op : IR.BinOp) (a b : SV) (w : Nat) : TM SV := do
  let (m, ca, cb) := (mask w, !a.isS, !b.isS)
  if ca && cb then return .i (conc op a.iv b.iv w)
  let (dd, ea, eb) := (a.dd || b.dd, z a w, z b w)
  if w == 1 then
    match op with
    | .and | .mul =>
      if ca then return if a.iv % 2 == 1 then b else .i 0
      if cb then return if b.iv % 2 == 1 then a else .i 0
      return .s ⟨← andT [ea, eb], 1, 0, 1, dd⟩
    | .or =>
      if ca then return if a.iv % 2 == 1 then .i 1 else b
      if cb then return if b.iv % 2 == 1 then .i 1 else a
      return .s ⟨← orT [ea, eb], 1, 0, 1, dd⟩
    | .xor | .add | .sub =>
      if ca && a.iv % 2 == 0 then return b
      if cb && b.iv % 2 == 0 then return a
      return .s ⟨← xorT ea eb, 1, 0, 1, dd⟩
    | _ => return .s ⟨← eqT (← sym op ea eb) (Tm.c 1 1), 1, 0, 1, dd⟩
  let ((alo, ahi), (blo, bhi), half) := (rng a, rng b, 2 ^ (w - 1))
  let (lo, hi) ← match op with
    | .add =>
      if cb && b.iv == 0 then return a
      if ca && a.iv == 0 then return b
      pure (if ahi + bhi ≤ m then (alo + blo, ahi + bhi) else (0, m))
    | .sub =>
      if cb && b.iv == 0 then return a
      pure (if alo ≥ bhi then (alo - bhi, ahi - blo) else (0, m))
    | .mul =>
      if cb && b.iv == 1 then return a
      if ca && a.iv == 1 then return b
      if (ca && a.iv == 0) || (cb && b.iv == 0) then return .i 0
      pure (if ahi * bhi ≤ m then (alo * blo, ahi * bhi) else (0, m))
    | .and =>
      if cb && b.iv == m then return a
      if ca && a.iv == m then return b
      if (ca && a.iv == 0) || (cb && b.iv == 0) then return .i 0
      pure (0, min ahi bhi)
    | .or =>
      if cb && b.iv == 0 then return a
      if ca && a.iv == 0 then return b
      pure (max alo blo, np2m1 (max ahi bhi))
    | .xor =>
      if cb && b.iv == 0 then return a
      pure (0, np2m1 (max ahi bhi))
    | .shl | .lshr =>
      if cb then
        if b.iv ≥ w then return .i 0
        if b.iv == 0 then return a
        if op == .shl then pure (if ahi <<< b.iv ≤ m then (alo <<< b.iv, ahi <<< b.iv) else (0, m))
        else pure (alo >>> b.iv, ahi >>> b.iv)
      else pure (0, if op == .lshr then ahi else m)
    | .ashr =>
      pure (if ahi < half then (if cb && b.iv < w then alo >>> b.iv else 0, if cb && b.iv < w then ahi >>> b.iv else ahi) else (0, m))
    | .udiv =>
      if cb && b.iv == 1 then return a
      pure (if blo > 0 then (alo / bhi, ahi / blo) else (0, m))
    | .urem => pure (if blo > 0 then (0, min ahi (bhi - 1)) else (0, m))
    | .sdiv => pure (if blo > 0 && ahi < half && bhi < half then (alo / bhi, ahi / blo) else (0, m))
    | .srem => pure (if blo > 0 && ahi < half && bhi < half then (0, min ahi (bhi - 1)) else (0, m))
    | _ => pure (0, m)
  return mkS (← sym op ea eb) w lo hi dd

def concPoison (op : IR.BinOp) (nsw nuw exact : Bool) (x y w : Nat) : Bool :=
  let (m, w1) := (mask w, w - 1)
  match op with
  | .add => let r := (x + y) % 2 ^ w; (nuw && x + y > m) || (nsw && ((x ^^^ r) &&& (y ^^^ r)) >>> w1 % 2 == 1)
  | .sub => let r := toU ((x : Int) - y) w; (nuw && x < y) || (nsw && ((x ^^^ y) &&& (x ^^^ r)) >>> w1 % 2 == 1)
  | .mul => let p := sextInt x w * sextInt y w; (nuw && x * y > m) || (nsw && (p < -(2 ^ w1 : Int) || p ≥ (2 ^ w1 : Int)))
  | .shl => if y ≥ w then true else let r := (x <<< y) % 2 ^ w; (nuw && (x <<< y) >>> w != 0) || (nsw && (sextInt r w >>> y) != sextInt x w)
  | .lshr | .ashr => if y ≥ w then true else exact && x &&& (2 ^ y - 1) != 0
  | .udiv => exact && y != 0 && x % y != 0
  | .sdiv =>
    if !(exact && y != 0) then false else
    let (a, b) := (sextInt x w, sextInt y w)
    !(a == -(2 ^ w1 : Int) && b == -1) && a.natAbs % b.natAbs != 0
  | _ => false

/-- Poison condition of an integer op (`nsw`/`nuw`/`exact`/overshift), `none` if impossible. -/
def overflowCond (op : IR.BinOp) (flags : List String) (a b : SV) (w : Nat) : TM (Option PC) := do
  let (nsw, nuw, exact) := (flags.contains "nsw", flags.contains "nuw", flags.contains "exact")
  if !(nsw || nuw || exact || op == .shl || op == .lshr || op == .ashr) then return none
  if !a.isS && !b.isS then return if concPoison op nsw nuw exact a.iv b.iv w then some .t else none
  let (ea, eb, (alo, ahi), (_, bhi), m, half) := (z a w, z b w, rng a, rng b, mask w, 2 ^ (w - 1))
  let mut cs : Array Tm := #[]
  match op with
  | .add =>
    if nuw && ahi + bhi > m then cs := cs.push (← uaddOvf ea eb)
    if nsw && !(ahi + bhi < half) then cs := cs.push (← saddOvf ea eb)
  | .sub =>
    if nuw && !(alo ≥ bhi) then cs := cs.push (← ultT ea eb)
    if nsw && !(ahi < half && bhi < half) then cs := cs.push (← ssubOvf ea eb)
  | .mul =>
    if nuw && ahi * bhi > m then cs := cs.push (← umulOvf ea eb)
    if nsw && !(ahi * bhi < half) then cs := cs.push (← smulOvf ea eb)
  | .shl | .lshr | .ashr =>
    if bhi ≥ w then cs := cs.push (← uleT (Tm.c w w) eb)
    if op == .shl then
      if nuw then cs := cs.push (← neT (← bin .lshr (← bin .shl ea eb) eb) ea)
      if nsw then cs := cs.push (← neT (← bin .ashr (← bin .shl ea eb) eb) ea)
    else if exact then
      cs := cs.push (← neT (← bin .shl (← bin (if op == .lshr then .lshr else .ashr) ea eb) eb) ea)
  | .udiv | .sdiv =>
    if exact then
      let r ← bin (if op == .udiv then .urem else .srem) ea eb
      cs := cs.push (← andT [← neT eb (eb.k 0), ← neT r (r.k 0)])
  | _ => pure ()
  if cs.isEmpty then return none
  if cs.size == 1 then return some (.c cs[0]!)
  return some (.c (← orT cs.toList))

/-! ## Casts & Comparisons -/

def zextV (a : SV) (w0 w1 : Nat) : TM SV := match a with
  | .s x => do pure (.s ⟨← zextT (w1 - w0) x.e, w1, x.lo, x.hi, x.dd⟩) | _ => pure a

def sextV (a : SV) (w0 w1 : Nat) : TM SV := do
  match a with
  | .s x =>
    if w0 == 1 then return .s ⟨← iteT x.e (Tm.c (mask w1) w1) (Tm.c 0 w1), w1, 0, mask w1, x.dd⟩
    let (e, half) := (← sextT (w1 - w0) x.e, 2 ^ (w0 - 1))
    if x.hi < half then return .s ⟨e, w1, x.lo, x.hi, x.dd⟩
    if x.lo ≥ half then let d := mask w1 - mask w0; return .s ⟨e, w1, x.lo + d, x.hi + d, x.dd⟩
    return .s ⟨e, w1, 0, mask w1, x.dd⟩
  | .i v => return .i (toU (sextInt v w0) w1)
  | _ => return a

def truncV (a : SV) (_w0 w1 : Nat) : TM SV := do
  match a with
  | .s x =>
    if w1 == 1 then
      return ← if x.hi > 0 then (mkS · 1 0 1 x.dd) <$> extractT 0 0 x.e else pure (.i 0)
    let e ← extractT (w1 - 1) 0 x.e
    return if x.hi ≤ mask w1 then mkS e w1 x.lo x.hi x.dd else .s ⟨e, w1, 0, mask w1, x.dd⟩
  | .i v => return .i (v % 2 ^ w1)
  | _ => return a

def resize (a : SV) (w0 w1 : Nat) (signed : Bool := false) : TM SV :=
  if w0 == w1 then pure a else if w1 < w0 then truncV a w0 w1
  else if signed then sextV a w0 w1 else zextV a w0 w1

def icmpC (pred : IR.ICmp) (x y w : Nat) : Nat :=
  let (p, x, y) := IR.Lower.canonICmpPair pred x y
  let r := match p with
    | .eq => x == y | .ne => x != y | .ult => x < y | .ule => x ≤ y
    | .slt => sx x w < sx y w | .sle => sx x w ≤ sx y w | _ => false
  if r then 1 else 0

def icmp (pred : IR.ICmp) (a b : SV) (w : Nat) : TM SV := do
  let (pred, a, b) := IR.Lower.canonICmpPair pred a b
  if !a.isS && !b.isS then return .i (icmpC pred a.iv b.iv w)
  let (dd, ea, eb) := (a.dd || b.dd, z a w, z b w)
  if w == 1 then
    if pred == .eq then return .s ⟨← eqT ea eb, 1, 0, 1, dd⟩
    if pred == .ne then return .s ⟨← xorT ea eb, 1, 0, 1, dd⟩
  let ((alo, ahi), (blo, bhi), half) := (rng a, rng b, 2 ^ (w - 1))
  let p : IR.ICmp :=
    if (ahi < half && bhi < half) || (alo ≥ half && blo ≥ half) then
      match pred with | .slt => .ult | .sle => .ule | q => q
    else pred
  let r : Option Nat := match p with
    | .eq => if ahi < blo || bhi < alo then some 0 else none
    | .ne => if ahi < blo || bhi < alo then some 1 else none
    | .ult => if ahi < blo then some 1 else if alo ≥ bhi then some 0 else none
    | .ule => if ahi ≤ blo then some 1 else if alo > bhi then some 0 else none
    | _ => none
  if let some v := r then return .i v
  let e ← match pred with
    | .eq => eqT ea eb | .ne => neT ea eb | .ult => ultT ea eb
    | .ule => uleT ea eb | .slt => sltT ea eb | _ => sleT ea eb
  return .s ⟨e, 1, 0, 1, dd⟩

def ite (c a b : SV) (w : Nat) : TM SV := do
  match c with
  | .s cx =>
    if !a.isS && !b.isS && a.iv == b.iv then return a
    let ((alo, ahi), (blo, bhi)) := (rng a, rng b)
    return mkS (← iteT cx.e (z a w) (z b w)) w (min alo blo) (max ahi bhi) (cx.dd || a.dd || b.dd)
  | _ => return if c.iv % 2 == 1 then a else b

def umin (a b : SV) (w : Nat) : TM SV := do ite (← icmp .ule a b w) a b w
def umax (a b : SV) (w : Nat) : TM SV := do ite (← icmp .uge a b w) a b w
def smin (a b : SV) (w : Nat) : TM SV := do ite (← icmp .sle a b w) a b w
def smax (a b : SV) (w : Nat) : TM SV := do ite (← icmp .sge a b w) a b w

end AIRLean.Symb.Search
