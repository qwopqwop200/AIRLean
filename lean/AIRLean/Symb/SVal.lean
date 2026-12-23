import AIRLean.Symb.Term
import AIRLean.IR.Syntax

/-!
# Values of stage C's symbolic executor (the port of `tests/symb_ref/values.py`, formerly airlean/symb/)

A port of the Python engine's value layer for the search in Lean (`Symb.Engine`): a concrete
integer is a `Nat` without width (the instruction's type gives it), a symbolic one a term of
`Symb.Term` with an unsigned interval `[lo, hi]` over-approximating its values and `dd`
(depends on unknown data); a float is its bit pattern in its format or unknown (`fs`); a
pointer an allocation id and a 64-bit offset (concrete or symbolic); vectors and aggregates are
arrays. The operations fold constants and intervals exactly as `values.py`, so the search
builds the same terms in the same order (the enumeration's models, and so the witnesses,
depend on them). Integer poison is kept beside a value (`Poi`), as `engine.py` does.
-/

namespace AIRLean.Symb.Search
open AIRLean.Symb

/-- A symbolic integer: a term of width `w`, an interval of its values and `dd`. -/
structure S where
  e : Tm
  w : Nat
  lo : Nat
  hi : Nat
  dd : Bool
  deriving Inhabited

inductive SV where
  | i (v : Nat)
  | s (x : S)
  | f (k : IR.FKind) (b : UInt64)
  | fs (dd : Bool)
  | p (uid : Nat) (off : SV)
  | pu (why : String)
  | t (es : Array SV)
  | none
  deriving Inhabited

/-- A poison condition: always (`t`) or when a Boolean holds. -/
inductive PC where
  | t
  | c (e : Tm)
  deriving Inhabited, BEq

/-- Poison entries `(line, condition, message)` in insertion order (Python's dict). -/
abbrev Poi := Array (Nat × PC × String)

def SV.isS : SV → Bool
  | .s _ => true
  | _ => false

def SV.isInt : SV → Bool
  | .i _ => true
  | _ => false

def SV.iv : SV → Nat
  | .i v => v
  | _ => 0

/-- `mk`: a constant term is its value; a one-value interval too. -/
def mkS (e : Tm) (w lo hi : Nat) (dd : Bool) : SV :=
  match e.cv? with
  | some v => .i v
  | none =>
    let m := mask w
    let (lo, hi) := if hi > m || lo > hi then (0, m) else (lo, hi)
    if lo == hi then .i lo else .s ⟨e, w, lo, hi, dd⟩

/-- The term of an integer value of width `w`. -/
def z (v : SV) (w : Nat) : Tm :=
  match v with
  | .s x => x.e
  | .i n => Tm.c n w
  | _ => Tm.c 0 w

def rng (v : SV) : Nat × Nat :=
  match v with
  | .s x => (x.lo, x.hi)
  | .i n => (n, n)
  | _ => (0, 0)

def sextInt (x w : Nat) : Int := if w > 0 && x >>> (w - 1) % 2 == 1 then (x : Int) - 2 ^ w else x

def toU (x : Int) (w : Nat) : Nat := (x % (2 ^ w : Int)).toNat

private def ddOfAux (fuel : Nat) (vs : Array SV) : Bool :=
  match fuel with
  | 0 => true
  | fuel + 1 =>
    vs.any fun
      | .s x => x.dd
      | .fs d => d
      | .t es => ddOfAux fuel es
      | .p _ (.s x) => x.dd
      | _ => false

def ddOf (vs : Array SV) : Bool := ddOfAux 10000 vs

def np2m1 (x : Nat) : Nat := if x == 0 then 0 else 2 ^ (Nat.log2 x + 1) - 1

/-- `values._sym`. -/
def sym (op : IR.BinOp) (a b : Tm) : TM Tm :=
  match op with
  | .add => bin .add a b
  | .sub => bin .sub a b
  | .mul => bin .mul a b
  | .and => bin .and a b
  | .or => bin .or a b
  | .xor => bin .xor a b
  | .shl => bin .shl a b
  | .lshr => bin .lshr a b
  | .ashr => bin .ashr a b
  | .udiv => bin .udiv a b
  | .urem => bin .urem a b
  | .sdiv => bin .sdiv a b
  | .srem => bin .srem a b
  | _ => pure a

/-- `values._conc`: a wrapping operation on concrete values (division by 0 gives 0). -/
def conc (op : IR.BinOp) (x y w : Nat) : Nat :=
  let m := mask w
  match op with
  | .add => (x + y) % 2 ^ w
  | .sub => toU ((x : Int) - y) w
  | .mul => (x * y) % 2 ^ w
  | .and => x &&& y
  | .or => x ||| y
  | .xor => x ^^^ y
  | .shl => if y < w then (x <<< y) % 2 ^ w else 0
  | .lshr => if y < w then x >>> y else 0
  | .ashr => if y < w then toU (sextInt x w >>> y) w else 0
  | .udiv => if y != 0 then x / y else 0
  | .urem => if y != 0 then x % y else 0
  | .sdiv | .srem =>
    if y == 0 then 0 else
    let a := sextInt x w
    let b := sextInt y w
    if a == -(2 ^ (w - 1) : Int) && b == -1 then (if op == .sdiv then x else 0) else
    let q0 : Int := (a.natAbs / b.natAbs : Nat)
    let q := if (a < 0) != (b < 0) then -q0 else q0
    if op == .sdiv then toU q w else toU (a - q * b) w
  | _ => let _ := m; 0

/-- `values.binop`: an integer operation without poison (wrapping). -/
def binop (op : IR.BinOp) (a b : SV) (w : Nat) : TM SV := do
  let m := mask w
  let ca := !a.isS
  let cb := !b.isS
  if ca && cb then return .i (conc op a.iv b.iv w)
  let dd := (match a with | .s x => x.dd | _ => false) || (match b with | .s x => x.dd | _ => false)
  if w == 1 then
    let ea := z a 1
    let eb := z b 1
    match op with
    | .and | .mul =>
      if ca then return (if a.iv % 2 == 1 then b else .i 0)
      if cb then return (if b.iv % 2 == 1 then a else .i 0)
      return .s ⟨← andT [ea, eb], 1, 0, 1, dd⟩
    | .or =>
      if ca then return (if a.iv % 2 == 1 then .i 1 else b)
      if cb then return (if b.iv % 2 == 1 then .i 1 else a)
      return .s ⟨← orT [ea, eb], 1, 0, 1, dd⟩
    | .xor | .add | .sub =>
      if ca && a.iv % 2 == 0 then return b
      if cb && b.iv % 2 == 0 then return a
      return .s ⟨← xorT ea eb, 1, 0, 1, dd⟩
    | _ =>
      let r ← sym op ea eb
      return .s ⟨← eqT r (Tm.c 1 1), 1, 0, 1, dd⟩
  let (alo, ahi) := rng a
  let (blo, bhi) := rng b
  let ea := z a w
  let eb := z b w
  let half := 2 ^ (w - 1)
  let mut lo := 0
  let mut hi := m
  match op with
  | .add =>
    if cb && b.iv == 0 then return a
    if ca && a.iv == 0 then return b
    if ahi + bhi ≤ m then lo := alo + blo; hi := ahi + bhi
  | .sub =>
    if cb && b.iv == 0 then return a
    if alo ≥ bhi then lo := alo - bhi; hi := ahi - blo
  | .mul =>
    if cb && b.iv == 1 then return a
    if ca && a.iv == 1 then return b
    if (ca && a.iv == 0) || (cb && b.iv == 0) then return .i 0
    if ahi * bhi ≤ m then lo := alo * blo; hi := ahi * bhi
  | .and =>
    if cb && b.iv == m then return a
    if ca && a.iv == m then return b
    if (ca && a.iv == 0) || (cb && b.iv == 0) then return .i 0
    lo := 0; hi := min ahi bhi
  | .or =>
    if cb && b.iv == 0 then return a
    if ca && a.iv == 0 then return b
    lo := max alo blo; hi := np2m1 (max ahi bhi)
  | .xor =>
    if cb && b.iv == 0 then return a
    lo := 0; hi := np2m1 (max ahi bhi)
  | .shl =>
    if cb then
      if b.iv ≥ w then return .i 0
      if b.iv == 0 then return a
      if ahi <<< b.iv ≤ m then lo := alo <<< b.iv; hi := ahi <<< b.iv
  | .lshr =>
    if cb then
      if b.iv ≥ w then return .i 0
      if b.iv == 0 then return a
      lo := alo >>> b.iv; hi := ahi >>> b.iv
    else lo := 0; hi := ahi
  | .ashr =>
    if cb && b.iv < w && ahi < half then lo := alo >>> b.iv; hi := ahi >>> b.iv
    else if ahi < half then lo := 0; hi := ahi
  | .udiv =>
    if cb && b.iv == 1 then return a
    if blo > 0 then lo := alo / bhi; hi := ahi / blo
  | .urem =>
    if blo > 0 then lo := 0; hi := min ahi (bhi - 1)
  | .sdiv =>
    if blo > 0 && ahi < half && bhi < half then lo := alo / bhi; hi := ahi / blo
  | .srem =>
    if blo > 0 && ahi < half && bhi < half then lo := 0; hi := min ahi (bhi - 1)
  | _ => pure ()
  return mkS (← sym op ea eb) w lo hi dd

/-- `values._conc_poison`. -/
def concPoison (op : IR.BinOp) (nsw nuw exact : Bool) (x y w : Nat) : Bool :=
  let m := mask w
  let w1 := w - 1
  match op with
  | .add =>
    let r := (x + y) % 2 ^ w
    (nuw && x + y > m) || (nsw && ((x ^^^ r) &&& (y ^^^ r)) >>> w1 % 2 == 1)
  | .sub =>
    let r := toU ((x : Int) - y) w
    (nuw && x < y) || (nsw && ((x ^^^ y) &&& (x ^^^ r)) >>> w1 % 2 == 1)
  | .mul =>
    let p := sextInt x w * sextInt y w
    (nuw && x * y > m) || (nsw && (p < -(2 ^ w1 : Int) || p ≥ (2 ^ w1 : Int)))
  | .shl =>
    if y ≥ w then true else
    let r := (x <<< y) % 2 ^ w
    (nuw && (x <<< y) >>> w != 0) || (nsw && (sextInt r w >>> y) != sextInt x w)
  | .lshr | .ashr => if y ≥ w then true else exact && x &&& (2 ^ y - 1) != 0
  | .udiv => exact && y != 0 && x % y != 0
  | .sdiv =>
    if !(exact && y != 0) then false else
    let a := sextInt x w
    let b := sextInt y w
    !(a == -(2 ^ w1 : Int) && b == -1) && a.natAbs % b.natAbs != 0
  | _ => false

/-- `values.overflow_cond`: the poison condition of an integer operation (nsw/nuw/exact, a shift
by the width or more), `none` if it cannot make poison. -/
def overflowCond (op : IR.BinOp) (flags : List String) (a b : SV) (w : Nat) : TM (Option PC) := do
  let nsw := flags.contains "nsw"
  let nuw := flags.contains "nuw"
  let exact := flags.contains "exact"
  let shift := op == .shl || op == .lshr || op == .ashr
  if !(nsw || nuw || exact || shift) then return none
  if !a.isS && !b.isS then
    return if concPoison op nsw nuw exact a.iv b.iv w then some .t else none
  let ea := z a w
  let eb := z b w
  let (alo, ahi) := rng a
  let (_, bhi) := rng b
  let m := mask w
  let half := 2 ^ (w - 1)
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
      let r ← bin (if op == .lshr then .lshr else .ashr) ea eb
      cs := cs.push (← neT (← bin .shl r eb) ea)
  | .udiv | .sdiv =>
    if exact then
      let r ← bin (if op == .udiv then .urem else .srem) ea eb
      cs := cs.push (← andT [← neT eb (eb.k 0), ← neT r (r.k 0)])
  | _ => pure ()
  if cs.isEmpty then return none
  if cs.size == 1 then return some (.c cs[0]!)
  return some (.c (← orT cs.toList))

/-! ## Casts -/

def zextV (a : SV) (w0 w1 : Nat) : TM SV := do
  match a with
  | .s x => return .s ⟨← zextT (w1 - w0) x.e, w1, x.lo, x.hi, x.dd⟩
  | _ => return a

def sextV (a : SV) (w0 w1 : Nat) : TM SV := do
  match a with
  | .s x =>
    if w0 == 1 then
      return .s ⟨← iteT x.e (Tm.c (mask w1) w1) (Tm.c 0 w1), w1, 0, mask w1, x.dd⟩
    let e ← sextT (w1 - w0) x.e
    let half := 2 ^ (w0 - 1)
    if x.hi < half then return .s ⟨e, w1, x.lo, x.hi, x.dd⟩
    if x.lo ≥ half then
      let d := mask w1 - mask w0
      return .s ⟨e, w1, x.lo + d, x.hi + d, x.dd⟩
    return .s ⟨e, w1, 0, mask w1, x.dd⟩
  | .i v => return .i (toU (sextInt v w0) w1)
  | _ => return a

def truncV (a : SV) (w0 w1 : Nat) : TM SV := do
  let _ := w0
  match a with
  | .s x =>
    if w1 == 1 then
      if x.hi > 0 then return mkS (← extractT 0 0 x.e) 1 0 1 x.dd
      return .i 0
    let e ← extractT (w1 - 1) 0 x.e
    if x.hi ≤ mask w1 then return mkS e w1 x.lo x.hi x.dd
    return .s ⟨e, w1, 0, mask w1, x.dd⟩
  | .i v => return .i (v % 2 ^ w1)
  | _ => return a

def resize (a : SV) (w0 w1 : Nat) (signed : Bool := false) : TM SV :=
  if w0 == w1 then pure a
  else if w1 < w0 then truncV a w0 w1
  else if signed then sextV a w0 w1 else zextV a w0 w1

/-! ## Comparisons -/

def icmpC (pred : IR.ICmp) (x y w : Nat) : Nat :=
  let s (v : Nat) : Int := sextInt v w
  let r := match pred with
    | .eq => x == y | .ne => x != y
    | .ult => x < y | .ule => x ≤ y | .ugt => x > y | .uge => x ≥ y
    | .slt => s x < s y | .sle => s x ≤ s y | .sgt => s x > s y | .sge => s x ≥ s y
  if r then 1 else 0

def icmp (pred : IR.ICmp) (a b : SV) (w : Nat) : TM SV := do
  if !a.isS && !b.isS then return .i (icmpC pred a.iv b.iv w)
  let dd := (match a with | .s x => x.dd | _ => false) || (match b with | .s x => x.dd | _ => false)
  let ea := z a w
  let eb := z b w
  if w == 1 then
    if pred == .eq then return .s ⟨← eqT ea eb, 1, 0, 1, dd⟩
    if pred == .ne then return .s ⟨← xorT ea eb, 1, 0, 1, dd⟩
  let (alo, ahi) := rng a
  let (blo, bhi) := rng b
  let half := 2 ^ (w - 1)
  let p : IR.ICmp :=
    if (ahi < half && bhi < half) || (alo ≥ half && blo ≥ half) then
      match pred with
      | .slt => .ult | .sle => .ule | .sgt => .ugt | .sge => .uge | q => q
    else pred
  let r : Option Nat := match p with
    | .eq => if ahi < blo || bhi < alo then some 0 else none
    | .ne => if ahi < blo || bhi < alo then some 1 else none
    | .ult => if ahi < blo then some 1 else if alo ≥ bhi then some 0 else none
    | .ule => if ahi ≤ blo then some 1 else if alo > bhi then some 0 else none
    | .ugt => if alo > bhi then some 1 else if ahi ≤ blo then some 0 else none
    | .uge => if alo ≥ bhi then some 1 else if ahi < blo then some 0 else none
    | _ => none
  if let some v := r then return .i v
  let e ← match pred with
    | .eq => eqT ea eb
    | .ne => neT ea eb
    | .ult => ultT ea eb
    | .ule => uleT ea eb
    | .ugt => ugtT ea eb
    | .uge => ugeT ea eb
    | .slt => sltT ea eb
    | .sle => sleT ea eb
    | .sgt => sltT eb ea
    | .sge => sleT eb ea
  return .s ⟨e, 1, 0, 1, dd⟩

/-- `select` on integers (`c` an i1 value). -/
def ite (c a b : SV) (w : Nat) : TM SV := do
  match c with
  | .s cx =>
    if !a.isS && !b.isS && a.iv == b.iv then return a
    let (alo, ahi) := rng a
    let (blo, bhi) := rng b
    let dd := cx.dd || (match a with | .s x => x.dd | _ => false) || (match b with | .s x => x.dd | _ => false)
    return mkS (← iteT cx.e (z a w) (z b w)) w (min alo blo) (max ahi bhi) dd
  | _ => return if c.iv % 2 == 1 then a else b

def umin (a b : SV) (w : Nat) : TM SV := do ite (← icmp .ule a b w) a b w
def umax (a b : SV) (w : Nat) : TM SV := do ite (← icmp .uge a b w) a b w
def smin (a b : SV) (w : Nat) : TM SV := do ite (← icmp .sle a b w) a b w
def smax (a b : SV) (w : Nat) : TM SV := do ite (← icmp .sge a b w) a b w

end AIRLean.Symb.Search
