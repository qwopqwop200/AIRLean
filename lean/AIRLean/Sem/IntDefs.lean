import AIRLean.Sem.IntSpec

/-!
# Integer semantics: the executable (runtime definitions)

Runtime definitions for `AIRLean.Sem.Int`, decoupled from the `BitVec` equivalence proofs in
`AIRLean.Sem.Int` so `airlean-bin` does not import proof-heavy modules.
-/

namespace AIRLean.Sem.Int
open IntSpec

/-! ## Encoding and low-level helpers -/

@[inline] def ok (w : Nat) (r : UInt64) : R Val := .ok (.int w r)
@[inline] def pois (w : Nat) : R Val := .ok (.poison (.int w))

/-- `2^(w-1)`: the sign bit of width `w`. -/
@[inline] def top (w : Nat) : UInt64 := (1 : UInt64) <<< (w - 1).toUInt64

@[inline] def msb (w : Nat) (x : UInt64) : Bool := top w ≤ x
@[inline] def addE (w : Nat) (x y : UInt64) : UInt64 := (x + y) &&& mask w
@[inline] def subE (w : Nat) (x y : UInt64) : UInt64 := (x - y) &&& mask w
@[inline] def mulE (w : Nat) (x y : UInt64) : UInt64 := (x * y) &&& mask w
@[inline] def negE (w : Nat) (x : UInt64) : UInt64 := (0 - x) &&& mask w
@[inline] def notE (w : Nat) (x : UInt64) : UInt64 := mask w - x
@[inline] def shlE (w : Nat) (x y : UInt64) : UInt64 := (x <<< y) &&& mask w
/-- Arithmetic shift right, as `BitVec.sshiftRight_eq_of_msb_true` computes it. -/
@[inline] def ashrE (w : Nat) (x y : UInt64) : UInt64 :=
  if msb w x then notE w (notE w x >>> y) else x >>> y
@[inline] def absE (w : Nat) (x : UInt64) : UInt64 := if msb w x then negE w x else x

/-- `x * y > l` on the full product, without a wider type: the 64-bit product wrapped if
dividing it by `x` does not give `y` back. -/
@[inline] def mulGt (x y l : UInt64) : Bool := x != 0 && ((x * y) / x != y || x * y > l)

/-- Signed division and remainder by cases on the signs, as `BitVec.sdiv` and `BitVec.srem`. -/
def sdivE (w : Nat) (x y : UInt64) : UInt64 :=
  match msb w x, msb w y with
  | false, false => x / y
  | false, true => negE w (x / negE w y)
  | true, false => negE w (negE w x / y)
  | true, true => negE w x / negE w y

def sremE (w : Nat) (x y : UInt64) : UInt64 :=
  match msb w x, msb w y with
  | false, false => x % y
  | false, true => x % negE w y
  | true, false => negE w (negE w x % y)
  | true, true => negE w (negE w x % negE w y)

/-! ## Binary operations

Each takes the width `w` (`1 ≤ w ≤ 64`) and two operands holding values of width `w`. -/

def add (f : IntFlags) (w : Nat) (x y : UInt64) : R Val :=
  let r := addE w x y
  if f.nsw && (msb w x == msb w y && !(msb w r == msb w x)) || f.nuw && r < x then pois w
  else ok w r

def sub (f : IntFlags) (w : Nat) (x y : UInt64) : R Val :=
  let r := subE w x y
  if f.nsw && ((!msb w x && msb w y && msb w r) || (msb w x && !msb w y && !msb w r))
      || f.nuw && x < y then pois w
  else ok w r

def mul (f : IntFlags) (w : Nat) (x y : UInt64) : R Val :=
  let ax := absE w x
  let ay := absE w y
  if f.nsw && (if msb w x == msb w y then mulGt ax ay (top w - 1) else mulGt ax ay (top w))
      || f.nuw && mulGt x y (mask w) then pois w
  else ok w (mulE w x y)

@[inline] def and (w : Nat) (x y : UInt64) : R Val := ok w (x &&& y)
@[inline] def or (w : Nat) (x y : UInt64) : R Val := ok w (x ||| y)
@[inline] def xor (w : Nat) (x y : UInt64) : R Val := ok w (x ^^^ y)

def shl (f : IntFlags) (w : Nat) (x y : UInt64) : R Val :=
  if w.toUInt64 ≤ y then pois w
  else
    let r := shlE w x y
    if f.nsw && ashrE w r y != x || f.nuw && r >>> y != x then pois w else ok w r

def lshr (f : IntFlags) (w : Nat) (x y : UInt64) : R Val :=
  if w.toUInt64 ≤ y then pois w
  else
    let r := x >>> y
    if f.exact && shlE w r y != x then pois w else ok w r

def ashr (f : IntFlags) (w : Nat) (x y : UInt64) : R Val :=
  if w.toUInt64 ≤ y then pois w
  else if f.exact && shlE w (x >>> y) y != x then pois w else ok w (ashrE w x y)

def udiv (f : IntFlags) (w : Nat) (x y : UInt64) : R Val :=
  if y = 0 then .error .divByZero
  else if f.exact && x % y != 0 then pois w else ok w (x / y)

def urem (w : Nat) (x y : UInt64) : R Val :=
  if y = 0 then .error .divByZero else ok w (x % y)

def sdiv (f : IntFlags) (w : Nat) (x y : UInt64) : R Val :=
  if y = 0 then .error .divByZero
  else if x = top w ∧ y = mask w then .error .divOverflow
  else if f.exact && sremE w x y != 0 then pois w else ok w (sdivE w x y)

def srem (w : Nat) (x y : UInt64) : R Val :=
  if y = 0 then .error .divByZero
  else if x = top w ∧ y = mask w then .error .divOverflow
  else ok w (sremE w x y)

/-! ## Comparisons and casts -/

/-- Signed less-than: `BitVec.slt_eq_ult`. -/
@[inline] def slt (w : Nat) (x y : UInt64) : Bool := (msb w x != msb w y) ^^ decide (x < y)

def icmp (p : IR.ICmp) (w : Nat) (x y : UInt64) : Bool :=
  match p with
  | .eq => x == y
  | .ne => x != y
  | .ugt => y < x
  | .uge => y ≤ x
  | .ult => x < y
  | .ule => x ≤ y
  | .sgt => slt w y x
  | .sge => !slt w x y
  | .slt => slt w x y
  | .sle => !slt w y x

/-- `trunc` to width `v`. `zext` leaves the bits unchanged. -/
@[inline] def trunc (v : Nat) (x : UInt64) : UInt64 := x &&& mask v

/-- `sext` from width `w` to width `v ≥ w`. -/
@[inline] def sext (w v : Nat) (x : UInt64) : UInt64 := if msb w x then x + (mask v - mask w) else x

/-! ## LLVM intrinsics -/

@[inline] def umax (x y : UInt64) : UInt64 := if y ≤ x then x else y
@[inline] def umin (x y : UInt64) : UInt64 := if x ≤ y then x else y
@[inline] def smax (w : Nat) (x y : UInt64) : UInt64 := if !slt w x y then x else y
@[inline] def smin (w : Nat) (x y : UInt64) : UInt64 := if !slt w y x then x else y

def abs (p : Bool) (w : Nat) (x : UInt64) : R Val :=
  if p && x == top w then pois w else ok w (absE w x)

/-- Bit `i` of `x`. -/
@[inline] def bit (x : UInt64) (i : Nat) : Bool := (x >>> i.toUInt64) &&& 1 != 0

/-- `BitVec.cpopNatRec` on `UInt64`. -/
def cpopE (x : UInt64) : Nat → UInt64 → UInt64
  | 0, acc => acc
  | n + 1, acc => cpopE x n (acc + ((x >>> n.toUInt64) &&& 1))

/-- `BitVec.clzAuxRec`: the first set bit from bit `n` down. -/
def clzE (w : Nat) (x : UInt64) : Nat → UInt64
  | 0 => if bit x 0 then (w - 1).toUInt64 else w.toUInt64
  | n + 1 => if bit x (n + 1) then (w - 1 - (n + 1)).toUInt64 else clzE w x n

/-- `clzE` of the reversed bits (`BitVec.ctz = clz ∘ reverse`): the first set bit from bit
`w - 1 - n` up. -/
def ctzE (w : Nat) (x : UInt64) : Nat → UInt64
  | 0 => if bit x (w - 1) then (w - 1).toUInt64 else w.toUInt64
  | n + 1 => if bit x (w - 1 - (n + 1)) then (w - 1 - (n + 1)).toUInt64 else ctzE w x n

@[inline] def ctpop (w : Nat) (x : UInt64) : UInt64 := cpopE x w 0

def ctlz (p : Bool) (w : Nat) (x : UInt64) : R Val :=
  if p && x == 0 then pois w else ok w (clzE w x (w - 1))

def cttz (p : Bool) (w : Nat) (x : UInt64) : R Val :=
  if p && x == 0 then pois w else ok w (ctzE w x (w - 1))

/-- Bits `0 .. n-1` of `x` reversed into bits `w-1 .. w-n` of `acc`. -/
def revE (w : Nat) (x : UInt64) : Nat → UInt64 → UInt64
  | 0, acc => acc
  | n + 1, acc =>
    revE w x n (acc ||| (((x >>> n.toUInt64) &&& 1) <<< (w - 1 - n).toUInt64))

@[inline] def bitreverse (w : Nat) (x : UInt64) : UInt64 := revE w x w 0

/-- `IntSpec.bswapNat` on `UInt64`. -/
def bswapE : Nat → UInt64 → UInt64
  | 0, _ => 0
  | k + 1, x => ((x &&& 255) <<< (8 * k).toUInt64) ||| bswapE k (x >>> 8)

@[inline] def bswap (w : Nat) (x : UInt64) : UInt64 := bswapE (w / 8) x

/-- `with.overflow`: the struct `{ iw, i1 }`. -/
@[inline] def pair (w : Nat) (r : UInt64) (o : Bool) : Val :=
  .agg #[.int w r, .int 1 (if o then 1 else 0)]

def saddo (w : Nat) (x y : UInt64) : Val :=
  let r := addE w x y
  pair w r (msb w x == msb w y && !(msb w r == msb w x))
def uaddo (w : Nat) (x y : UInt64) : Val := let r := addE w x y; pair w r (r < x)
def ssubo (w : Nat) (x y : UInt64) : Val :=
  let r := subE w x y
  pair w r ((!msb w x && msb w y && msb w r) || (msb w x && !msb w y && !msb w r))
def usubo (w : Nat) (x y : UInt64) : Val := pair w (subE w x y) (x < y)
def smulo (w : Nat) (x y : UInt64) : Val :=
  let ax := absE w x
  let ay := absE w y
  pair w (mulE w x y)
    (if msb w x == msb w y then mulGt ax ay (top w - 1) else mulGt ax ay (top w))
def umulo (w : Nat) (x y : UInt64) : Val := pair w (mulE w x y) (mulGt x y (mask w))

def fshl (w : Nat) (x y z : UInt64) : UInt64 :=
  let s := z % w.toUInt64
  if s = 0 then x else shlE w x s ||| (y >>> (w.toUInt64 - s))

def fshr (w : Nat) (x y z : UInt64) : UInt64 :=
  let s := z % w.toUInt64
  if s = 0 then y else shlE w x (w.toUInt64 - s) ||| (y >>> s)

/-! ## Integer-valued intrinsics

Saturating and widening intrinsics compute on `Int` (exact, slower than `UInt64`; they are rare
on address paths) and wrap the result to `w` bits. -/

/-- The value of `x` as a signed (`s`) or unsigned integer. -/
@[inline] def ival (s : Bool) (w : Nat) (x : UInt64) : Int :=
  if s && msb w x then (x.toNat : Int) - 2 ^ w else x.toNat

/-- `i` modulo `2^w`. -/
@[inline] def ofInt (w : Nat) (i : Int) : UInt64 := UInt64.ofNat (i % 2 ^ w).toNat

@[inline] def addSat (s : Bool) (w : Nat) (x y : UInt64) : UInt64 :=
  ofInt w (clampI s w (ival s w x + ival s w y))
@[inline] def subSat (s : Bool) (w : Nat) (x y : UInt64) : UInt64 :=
  ofInt w (clampI s w (ival s w x - ival s w y))

/-! ## AIR intrinsics -/

@[inline] def max (s : Bool) (w : Nat) (x y : UInt64) : UInt64 := if s then smax w x y else umax x y
@[inline] def min (s : Bool) (w : Nat) (x y : UInt64) : UInt64 := if s then smin w x y else umin x y
@[inline] def max3 (s : Bool) (w : Nat) (x y z : UInt64) : UInt64 := max s w (max s w x y) z
@[inline] def min3 (s : Bool) (w : Nat) (x y z : UInt64) : UInt64 := min s w (min s w x y) z
@[inline] def median3 (s : Bool) (w : Nat) (x y z : UInt64) : UInt64 :=
  max s w (min s w x y) (min s w (max s w x y) z)
@[inline] def clamp (s : Bool) (w : Nat) (x lo hi : UInt64) : UInt64 := min s w (max s w x lo) hi
@[inline] def airAbs (s : Bool) (w : Nat) (x : UInt64) : UInt64 := if s then absE w x else x
@[inline] def absDiff (s : Bool) (w : Nat) (x y : UInt64) : UInt64 :=
  ofInt w (ival s w x - ival s w y).natAbs
@[inline] def mulHi (s : Bool) (w : Nat) (x y : UInt64) : UInt64 :=
  ofInt w ((ival s w x * ival s w y) >>> w)
@[inline] def madHi (s : Bool) (w : Nat) (x y z : UInt64) : UInt64 := addE w (mulHi s w x y) z
@[inline] def madSat (s : Bool) (w : Nat) (x y z : UInt64) : UInt64 :=
  ofInt w (clampI s w (ival s w x * ival s w y + ival s w z))
@[inline] def hadd (s : Bool) (w : Nat) (x y : UInt64) : UInt64 :=
  ofInt w ((ival s w x + ival s w y) >>> 1)
@[inline] def rhadd (s : Bool) (w : Nat) (x y : UInt64) : UInt64 :=
  ofInt w ((ival s w x + ival s w y + 1) >>> 1)
@[inline] def low24 (s : Bool) (x : UInt64) : Int :=
  let v := (x &&& 0xFFFFFF).toNat
  if s && 2 ^ 23 ≤ v then (v : Int) - 2 ^ 24 else v
@[inline] def mul24 (s : Bool) (w : Nat) (x y : UInt64) : UInt64 := ofInt w (low24 s x * low24 s y)
@[inline] def mad24 (s : Bool) (w : Nat) (x y z : UInt64) : UInt64 :=
  addE w (mul24 s w x y) z

/-- `extract_bits`; `none` (unsupported) when `off + bits > w`, which Metal leaves undefined. -/
def extractBits (s : Bool) (w : Nat) (x : UInt64) (off bits : Nat) : Option UInt64 :=
  if w < off + bits then none
  else if bits = 0 then some 0
  else
    let v := (x >>> off.toUInt64) &&& mask bits
    some (if s && msb bits v then ofInt w ((v.toNat : Int) - 2 ^ bits) else v)

/-- `insert_bits`; `none` when `off + bits > w` or `off ≥ w`. -/
def insertBits (w : Nat) (base ins : UInt64) (off bits : Nat) : Option UInt64 :=
  if w < off + bits ∨ w ≤ off then none
  else
    let m := shlE w (mask bits) off.toUInt64
    some ((base &&& notE w m) ||| (shlE w ins off.toUInt64 &&& m))

/-! ## Values

The evaluator's entry points. Operands are `Val`s of one integer type, scalars or vectors
(lane by lane). Poison operands give poison, except where LangRef makes them undefined behaviour
(a poison divisor). `undef` operands, widths outside `1..64` (i128) and malformed operands are
`Fault.unsupported`: the checker cannot decide them. -/

namespace V
open IR

@[inline] def unsupported {α : Type} (what : String) : R α := .error (.unsupported what)

@[inline] def okW (w : Nat) : Bool := 0 < w && w ≤ 64

/-- The lanes of a vector operand, `n` copies of a scalar one. -/
def lanes (n : Nat) : Val → Option (Array Val)
  | .vec xs => if xs.size = n then some xs else none
  | .poison (.vec m t) => if m = n then some (Array.replicate n (.poison t)) else none
  | v => some (Array.replicate n v)

/-- The vector length of the operands, if any is a vector. -/
def vecLen (args : Array Val) : Option Nat :=
  args.findSome? fun
    | .vec xs => some xs.size
    | .poison (.vec n _) => some n
    | _ => none

/-- Apply `f` lane by lane when an operand is a vector. -/
def lift (f : Array Val → R Val) (args : Array Val) : R Val :=
  match vecLen args with
  | none => f args
  | some n =>
    match args.mapM (lanes n) with
    | none => unsupported "vector operands of different lengths"
    | some ls => do
      let mut out := #[]
      for i in [0:n] do
        out := out.push (← f (ls.map fun l => l[i]!))
      return .vec out

/-- The width and bits of integer operands of one width; `none` if one is poison. -/
def ints (args : Array Val) : R (Option (Nat × Array UInt64)) := do
  let mut w? : Option Nat := none
  let mut xs := #[]
  let mut pois := false
  for a in args do
    let (w, x?) ← match a with
      | .int w x => pure (w, some x)
      | .poison (.int w) => pure (w, none)
      | .undef _ => unsupported "undef integer operand"
      | _ => unsupported "non-integer operand"
    if !okW w then unsupported s!"i{w}"
    if let some w0 := w? then
      if w0 ≠ w then unsupported "operands of different widths"
    w? := some w
    match x? with
    | some x => xs := xs.push x
    | none => pois := true
  match w? with
  | none => unsupported "no operands"
  | some w => return if pois then none else some (w, xs)

/-- The width of the integer operands (poison included). -/
def width (args : Array Val) : R Nat := do
  match (args[0]? : Option Val) with
  | some (.int w _) | some (.poison (.int w)) => pure w
  | _ => unsupported "non-integer operand"

/-- A pure element-wise operation of result width = operand width: poison in, poison out. -/
def pure1 (f : Nat → Array UInt64 → R Val) (args : Array Val) : R Val :=
  lift (fun a => do
    match ← ints a with
    | some (w, xs) => f w xs
    | none => pure (.poison (.int (← width a)))) args

def binS (op : BinOp) (f : IntFlags) (w : Nat) (x y : UInt64) : R Val :=
  match op with
  | .add => add f w x y
  | .sub => sub f w x y
  | .mul => mul f w x y
  | .and => and w x y
  | .or => or w x y
  | .xor => xor w x y
  | .shl => shl f w x y
  | .lshr => lshr f w x y
  | .ashr => ashr f w x y
  | .udiv => udiv f w x y
  | .urem => urem w x y
  | .sdiv => sdiv f w x y
  | .srem => srem w x y
  | _ => unsupported "float operation on integers"

def isDiv : BinOp → Bool
  | .udiv | .urem | .sdiv | .srem => true
  | _ => false

/-- An integer binary instruction. -/
def binop (op : BinOp) (f : IntFlags) (a b : Val) : R Val :=
  lift (fun args => do
    let (a, b) := (args[0]!, args[1]!)
    match ← ints #[a, b] with
    | some (w, xs) => binS op f w xs[0]! xs[1]!
    | none =>
      let w ← width #[a]
      if isDiv op then
        match b with
        | .poison _ => .error (.poisonUse "divisor")
        | .int _ 0 => .error .divByZero
        | _ => pure (.poison (.int w))
      else pure (.poison (.int w))) #[a, b]

@[inline] def ofBool (b : Bool) : Val := .int 1 (if b then 1 else 0)

def icmpV (p : ICmp) (a b : Val) : R Val :=
  lift (fun args => do
    match ← ints args with
    | some (w, xs) => pure (ofBool (icmp p w xs[0]! xs[1]!))
    | none => pure (.poison (.int 1))) #[a, b]

/-- `select c, a, b` of result type `ty`: `c` is `i1` or a vector of `i1`. The arms may be of any
type; a poison condition gives poison. -/
def select (ty : Ty) (c a b : Val) : R Val :=
  let pick (c a b : Val) (t : Ty) : R Val :=
    match c with
    | .int 1 x => pure (if x != 0 then a else b)
    | .poison _ => pure (.poison t)
    | .undef _ => unsupported "undef select condition"
    | _ => unsupported "select condition"
  match ty, c with
  | .vec n t, .vec _ | .vec n t, .poison (.vec _ _) =>
    match lanes n c, lanes n a, lanes n b with
    | some cs, some as, some bs => do
      let mut out := #[]
      for i in [0:n] do
        out := out.push (← pick cs[i]! as[i]! bs[i]! t)
      return .vec out
    | _, _, _ => unsupported "select operands"
  | _, _ => pick c a b ty

/-- `trunc`, `zext` and `sext` to width `v`. -/
def cast (op : CastOp) (v : Nat) (a : Val) : R Val :=
  lift (fun args => do
    let w ← width args
    if !(okW w && okW v) then unsupported s!"i{w} to i{v}"
    let valid := match op with
      | .trunc => v < w
      | .zext | .sext => w < v
      | _ => false
    if !valid then unsupported "cast widths"
    match ← ints args with
    | none => pure (.poison (.int v))
    | some (w, xs) =>
      pure (.int v (match op with
        | .trunc => trunc v xs[0]!
        | .sext => sext w v xs[0]!
        | _ => xs[0]!))) #[a]

/-- `freeze`: poison and undef become `c` (its low bits). -/
def freeze (c : UInt64) (a : Val) : R Val :=
  lift (fun args =>
    match args[0]! with
    | .int w x => pure (.int w x)
    | .poison (.int w) | .undef (.int w) =>
      if okW w then pure (.int w (c &&& mask w)) else unsupported s!"i{w}"
    | _ => unsupported "freeze of a non-integer") #[a]

/-- An `i1` constant flag operand (`llvm.abs`, `llvm.ctlz`, `air.clz`). -/
def flag (v : Option Val) : R Bool :=
  match v with
  | some (.int 1 x) => pure (x != 0)
  | _ => unsupported "intrinsic flag operand"

def ok1 (w : Nat) (r : UInt64) : R Val := pure (.int w r)

/-- Scalar `llvm.{s,u}{add,sub,mul}.with.overflow` returning `{ iW, i1 }`. -/
def withOverflow1 (b : String) (a : Array Val) : R Val := do
  if !(b == "sadd" || b == "uadd" || b == "ssub" || b == "usub" || b == "smul" || b == "umul") then
    unsupported s!"llvm.{b}.with.overflow"
  else
  match ← ints a with
  | none => pure (.agg #[.poison (.int (← width a)), .poison (.int 1)])
  | some (w, xs) =>
    let (x, y) := (xs[0]!, xs[1]!)
    match b with
    | "sadd" => pure (saddo w x y)
    | "uadd" => pure (uaddo w x y)
    | "ssub" => pure (ssubo w x y)
    | "usub" => pure (usubo w x y)
    | "smul" => pure (smulo w x y)
    | "umul" => pure (umulo w x y)
    | _ => unsupported s!"llvm.{b}.with.overflow"

/-- Vector `llvm.{s,u}{add,sub,mul}.with.overflow` returning `{ <n x iW>, <n x i1> }`. -/
def withOverflowVec (b : String) (a : Array Val) (n : Nat) : R Val :=
  if !(b == "sadd" || b == "uadd" || b == "ssub" || b == "usub" || b == "smul" || b == "umul") then
    unsupported s!"llvm.{b}.with.overflow"
  else
  match a.mapM (lanes n) with
  | none => unsupported "vector operands of different lengths"
  | some ls => do
    let mut vals := #[]
    let mut ovfs := #[]
    for i in [0:n] do
      match ← withOverflow1 b (ls.map fun l => l[i]!) with
      | .agg xs =>
        if xs.size == 2 then vals := vals.push xs[0]!; ovfs := ovfs.push xs[1]!
        else unsupported s!"llvm.{b}.with.overflow"
      | _ => unsupported s!"llvm.{b}.with.overflow"
    return .agg #[.vec vals, .vec ovfs]

def llvmIntr (base : String) (rest : List String) (args : Array Val) : R Val := do
  let a := args.extract 0 2
  match base, rest with
  | "smax", _ => pure1 (fun w xs => ok1 w (smax w xs[0]! xs[1]!)) a
  | "smin", _ => pure1 (fun w xs => ok1 w (smin w xs[0]! xs[1]!)) a
  | "umax", _ => pure1 (fun w xs => ok1 w (umax xs[0]! xs[1]!)) a
  | "umin", _ => pure1 (fun w xs => ok1 w (umin xs[0]! xs[1]!)) a
  | "abs", _ => do
    let p ← flag args[1]?
    match args[0]? with
    | some a0 => pure1 (fun w xs => abs p w xs[0]!) #[a0]
    | none => unsupported "llvm.abs"
  | "ctpop", _ =>
    match args[0]? with
    | some a0 => pure1 (fun w xs => ok1 w (ctpop w xs[0]!)) #[a0]
    | none => unsupported "llvm.ctpop"
  | "ctlz", _ => do
    let p ← flag args[1]?
    match args[0]? with
    | some a0 => pure1 (fun w xs => ctlz p w xs[0]!) #[a0]
    | none => unsupported "llvm.ctlz"
  | "cttz", _ => do
    let p ← flag args[1]?
    match args[0]? with
    | some a0 => pure1 (fun w xs => cttz p w xs[0]!) #[a0]
    | none => unsupported "llvm.cttz"
  | "bitreverse", _ =>
    match args[0]? with
    | some a0 => pure1 (fun w xs => ok1 w (bitreverse w xs[0]!)) #[a0]
    | none => unsupported "llvm.bitreverse"
  | "bswap", _ =>
    match args[0]? with
    | some a0 => pure1 (fun w xs =>
        if w % 16 = 0 then ok1 w (bswap w xs[0]!) else unsupported "bswap width") #[a0]
    | none => unsupported "llvm.bswap"
  | "fshl", _ => pure1 (fun w xs => ok1 w (fshl w xs[0]! xs[1]! xs[2]!)) (args.extract 0 3)
  | "fshr", _ => pure1 (fun w xs => ok1 w (fshr w xs[0]! xs[1]! xs[2]!)) (args.extract 0 3)
  | "expect", _ =>
    match args[0]? with
    | some a0 => pure a0
    | none => unsupported "llvm.expect"
  | b, "with" :: "overflow" :: _ => do
    if !(b == "sadd" || b == "uadd" || b == "ssub" || b == "usub" || b == "smul" || b == "umul") then
      unsupported s!"llvm.{b}.with.overflow"
    else
    match vecLen a with
    | some n => withOverflowVec b a n
    | none =>
      match ← ints a with
      | none => pure (.agg #[.poison (.int (← width a)), .poison (.int 1)])
      | some (w, xs) =>
        let (x, y) := (xs[0]!, xs[1]!)
        match b with
        | "sadd" => pure (saddo w x y)
        | "uadd" => pure (uaddo w x y)
        | "ssub" => pure (ssubo w x y)
        | "usub" => pure (usubo w x y)
        | "smul" => pure (smulo w x y)
        | "umul" => pure (umulo w x y)
        | _ => unsupported s!"llvm.{b}.with.overflow"
  | b, "sat" :: _ =>
    match b with
    | "sadd" => pure1 (fun w xs => ok1 w (addSat true w xs[0]! xs[1]!)) a
    | "uadd" => pure1 (fun w xs => ok1 w (addSat false w xs[0]! xs[1]!)) a
    | "ssub" => pure1 (fun w xs => ok1 w (subSat true w xs[0]! xs[1]!)) a
    | "usub" => pure1 (fun w xs => ok1 w (subSat false w xs[0]! xs[1]!)) a
    | _ => unsupported s!"llvm.{b}.sat"
  | b, _ => unsupported s!"llvm.{b}"

/-- The `i32` operand `v` as a natural number (`extract_bits`, `insert_bits`). -/
def natArg (v : Option Val) : R (Option Nat) :=
  match v with
  | some (.int _ x) => pure (some x.toNat)
  | some (.poison _) => pure none
  | _ => unsupported "bit-field operand"

/-- Scalar `air.extract_bits`. -/
def extractBits1 (s : Bool) (args : Array Val) : R Val := do
  let w ← width args
  match ← natArg args[1]?, ← natArg args[2]?, ← ints #[args[0]!] with
  | some off, some bits, some (_, xs) =>
    match extractBits s w xs[0]! off bits with
    | some r => ok1 w r
    | none => unsupported "extract_bits outside the value"
  | _, _, _ => pure (.poison (.int w))

/-- Scalar `air.insert_bits`. -/
def insertBits1 (args : Array Val) : R Val := do
  let w ← width args
  match ← natArg args[2]?, ← natArg args[3]?, ← ints #[args[0]!, args[1]!] with
  | some off, some bits, some (_, xs) =>
    match insertBits w xs[0]! xs[1]! off bits with
    | some r => ok1 w r
    | none => unsupported "insert_bits outside the value"
  | _, _, _ => pure (.poison (.int w))

def airIntr (fam : String) (s : Bool) (args : Array Val) : R Val := do
  let a2 := args.extract 0 2
  let a3 := args.extract 0 3
  match fam with
  | "max" => pure1 (fun w xs => ok1 w (max s w xs[0]! xs[1]!)) a2
  | "min" => pure1 (fun w xs => ok1 w (min s w xs[0]! xs[1]!)) a2
  | "max3" => pure1 (fun w xs => ok1 w (max3 s w xs[0]! xs[1]! xs[2]!)) a3
  | "min3" => pure1 (fun w xs => ok1 w (min3 s w xs[0]! xs[1]! xs[2]!)) a3
  | "median3" => pure1 (fun w xs => ok1 w (median3 s w xs[0]! xs[1]! xs[2]!)) a3
  | "clamp" => pure1 (fun w xs => ok1 w (clamp s w xs[0]! xs[1]! xs[2]!)) a3
  | "abs" =>
    match args[0]? with
    | some a0 => pure1 (fun w xs => ok1 w (airAbs s w xs[0]!)) #[a0]
    | none => unsupported "air.abs"
  | "abs_diff" => pure1 (fun w xs => ok1 w (absDiff s w xs[0]! xs[1]!)) a2
  | "popcount" =>
    match args[0]? with
    | some a0 => pure1 (fun w xs => ok1 w (ctpop w xs[0]!)) #[a0]
    | none => unsupported "air.popcount"
  | "clz" | "ctz" => do
    -- the `i1` operand: a zero argument is undefined when it is set (as `llvm.ctlz`)
    let p ← if args.size > 1 then flag args[1]? else pure false
    match args[0]? with
    | some a0 =>
      pure1 (fun w xs =>
        if p && xs[0]! == 0 then unsupported s!"air.{fam}(0, true)"
        else ok1 w (if fam == "clz" then clzE w xs[0]! (w - 1) else ctzE w xs[0]! (w - 1)))
        #[a0]
    | none => unsupported s!"air.{fam}"
  | "reverse_bits" =>
    match args[0]? with
    | some a0 => pure1 (fun w xs => ok1 w (bitreverse w xs[0]!)) #[a0]
    | none => unsupported "air.reverse_bits"
  | "mul_hi" => pure1 (fun w xs => ok1 w (mulHi s w xs[0]! xs[1]!)) a2
  | "mad_hi" => pure1 (fun w xs => ok1 w (madHi s w xs[0]! xs[1]! xs[2]!)) a3
  | "add_sat" => pure1 (fun w xs => ok1 w (addSat s w xs[0]! xs[1]!)) a2
  | "sub_sat" => pure1 (fun w xs => ok1 w (subSat s w xs[0]! xs[1]!)) a2
  | "mad_sat" => pure1 (fun w xs => ok1 w (madSat s w xs[0]! xs[1]! xs[2]!)) a3
  | "hadd" => pure1 (fun w xs => ok1 w (hadd s w xs[0]! xs[1]!)) a2
  | "rhadd" => pure1 (fun w xs => ok1 w (rhadd s w xs[0]! xs[1]!)) a2
  | "rotate" => pure1 (fun w xs => ok1 w (fshl w xs[0]! xs[0]! xs[1]!)) a2
  | "mul24" => pure1 (fun w xs => ok1 w (mul24 s w xs[0]! xs[1]!)) a2
  | "mad24" => pure1 (fun w xs => ok1 w (mad24 s w xs[0]! xs[1]! xs[2]!)) a3
  | "extract_bits" =>
    match vecLen args with
    | some _ => lift (extractBits1 s) (args.extract 0 3)
    | none => extractBits1 s args
  | "insert_bits" =>
    match vecLen args with
    | some _ => lift insertBits1 (args.extract 0 4)
    | none => insertBits1 args
  | f => unsupported s!"air.{f}"

/-- A call of an integer intrinsic by its full name (`llvm.smax.i32`, `air.min.s.v4i32`). -/
def intrinsic (name : String) (args : Array Val) : R Val :=
  match name.splitOn "." with
  | "llvm" :: base :: rest => llvmIntr base rest args
  | "air" :: fam :: rest => airIntr fam (rest.dropLast.contains "s") args
  | _ => unsupported name

end V

/-! ## Wide integers (`64 < w ≤ 128`, e.g. `i128`)

Exact two's-complement arithmetic, comparisons, casts, and core LLVM intrinsics for `Val.wide`.
Kept separate from `Int.V` so the hot 1..64-bit `UInt64` path and its `BitVec` proofs stay untouched. -/

namespace Wide
open AIRLean.IR AIRLean.Sem

def isWide : Val → Bool
  | .wide .. => true
  | .poison (.int w) | .undef (.int w) => okWide w
  | .poison (.vec _ (.int w)) | .undef (.vec _ (.int w)) => okWide w
  | .vec es => es.attach.any fun ⟨e, _⟩ => isWide e
  | _ => false

def hasWide (args : Array Val) : Bool := args.any isWide

private def sminVal (w : Nat) : Int := -(2 ^ (w - 1) : Int)
private def smaxVal (w : Nat) : Int := (2 ^ (w - 1) : Int) - 1
private def umaxVal (w : Nat) : Nat := 2 ^ w - 1

/-- Scalar binary operation on two `w`-bit wide integers (`64 < w ≤ 128`). -/
def binS (op : BinOp) (f : IntFlags) (w : Nat) (lo1 hi1 lo2 hi2 : UInt64) : R Val :=
  let ua := wideToNat w lo1 hi1
  let ub := wideToNat w lo2 hi2
  let sa := wideToInt w lo1 hi1
  let sb := wideToInt w lo2 hi2
  let hiMask := mask (w - 64)
  let pois := pure (.poison (.int w))
  let checkSigned (s : Int) : R Val :=
    if f.nsw && (s < sminVal w || s > smaxVal w) then pois else pure (wideOfInt w s)
  match op with
  | .add =>
    let u := ua + ub
    let s := sa + sb
    if (f.nuw && u ≥ 2 ^ w) || (f.nsw && (s < sminVal w || s > smaxVal w)) then pois
    else pure (wideOfNat w u)
  | .sub =>
    let s := sa - sb
    if (f.nuw && ua < ub) || (f.nsw && (s < sminVal w || s > smaxVal w)) then pois
    else pure (wideOfInt w s)
  | .mul =>
    let u := ua * ub
    let s := sa * sb
    if (f.nuw && u ≥ 2 ^ w) || (f.nsw && (s < sminVal w || s > smaxVal w)) then pois
    else pure (wideOfNat w u)
  | .and => pure (.wide w (lo1 &&& lo2) ((hi1 &&& hi2) &&& hiMask))
  | .or  => pure (.wide w (lo1 ||| lo2) ((hi1 ||| hi2) &&& hiMask))
  | .xor => pure (.wide w (lo1 ^^^ lo2) ((hi1 ^^^ hi2) &&& hiMask))
  | .shl =>
    if ub ≥ w then pois
    else
      let u := ua <<< ub
      let s := sa * (2 ^ ub : Int)
      if (f.nuw && u ≥ 2 ^ w) || (f.nsw && (s < sminVal w || s > smaxVal w)) then pois
      else pure (wideOfNat w u)
  | .lshr =>
    if ub ≥ w then pois
    else if f.exact && ua % (2 ^ ub) ≠ 0 then pois
    else pure (wideOfNat w (ua >>> ub))
  | .ashr =>
    if ub ≥ w then pois
    else if f.exact && ua % (2 ^ ub) ≠ 0 then pois
    else pure (wideOfInt w (Int.ediv sa (2 ^ ub : Int)))
  | .udiv =>
    if ub == 0 then .error .divByZero
    else if f.exact && ua % ub ≠ 0 then pois
    else pure (wideOfNat w (ua / ub))
  | .urem =>
    if ub == 0 then .error .divByZero
    else pure (wideOfNat w (ua % ub))
  | .sdiv =>
    if sb == 0 then .error .divByZero
    else if sa == sminVal w && sb == -1 then .error .divOverflow
    else if f.exact && sa.tmod sb ≠ 0 then pois
    else checkSigned (sa.tdiv sb)
  | .srem =>
    if sb == 0 then .error .divByZero
    else if sa == sminVal w && sb == -1 then .error .divOverflow
    else pure (wideOfInt w (sa.tmod sb))
  | _ => .error (.unsupported "float operation on wide integers")

/-- Comparison of two `w`-bit wide integers. -/
def icmp (p : ICmp) (w : Nat) (lo1 hi1 lo2 hi2 : UInt64) : Bool :=
  let ua := wideToNat w lo1 hi1
  let ub := wideToNat w lo2 hi2
  let sa := wideToInt w lo1 hi1
  let sb := wideToInt w lo2 hi2
  match p with
  | .eq  => ua == ub
  | .ne  => ua != ub
  | .ugt => ua > ub
  | .uge => ua ≥ ub
  | .ult => ua < ub
  | .ule => ua ≤ ub
  | .sgt => sa > sb
  | .sge => sa ≥ sb
  | .slt => sa < sb
  | .sle => sa ≤ sb

/-- Scalar integer binary op handling `.wide` and poison operands (for `MonitorDriver`). -/
def binop (op : BinOp) (f : IntFlags) (a b : Val) : R Val :=
  V.lift (fun args =>
    match args[0]!, args[1]! with
    | .wide w lo1 hi1, .wide w' lo2 hi2 =>
      if w == w' && okWide w then binS op f w lo1 hi1 lo2 hi2
      else .error (.unsupported "wide integer operands of different widths")
    | .wide w _ _, .poison (.int w') =>
      if w != w' then .error (.unsupported "wide integer operands of different widths")
      else if V.isDiv op then .error (.poisonUse "divisor") else pure (.poison (.int w))
    | .poison (.int w), .wide w' lo2 hi2 =>
      if w != w' then .error (.unsupported "wide integer operands of different widths")
      else if V.isDiv op && wideToNat w lo2 hi2 == 0 then .error .divByZero
      else pure (.poison (.int w))
    | .poison (.int w), .poison (.int w') =>
      if w != w' then .error (.unsupported "wide integer operands of different widths")
      else if V.isDiv op then .error (.poisonUse "divisor") else pure (.poison (.int w))
    | _, _ => .error (.unsupported "wide integer binary operands")) #[a, b]

/-- Comparison handling `.wide` and poison operands (for `MonitorDriver`). -/
def icmpV (p : ICmp) (a b : Val) : R Val :=
  V.lift (fun args =>
    match args[0]!, args[1]! with
    | .wide w lo1 hi1, .wide w' lo2 hi2 =>
      if w == w' && okWide w then pure (V.ofBool (icmp p w lo1 hi1 lo2 hi2))
      else .error (.unsupported "wide icmp of different widths")
    | .wide w _ _, .poison (.int w') | .poison (.int w), .wide w' _ _
    | .poison (.int w), .poison (.int w') =>
      if w == w' then pure (.poison (.int 1))
      else .error (.unsupported "wide icmp of different widths")
    | _, _ => .error (.unsupported "wide icmp operands")) #[a, b]

/-- Scalar cast (`zext`/`sext`/`trunc`) where source or destination is wide (`64 < w ≤ 128`). -/
def cast1 (op : CastOp) (srcW dstW : Nat) (x : Val) : R Val :=
  let okS := 0 < srcW && srcW ≤ 128
  let okD := 0 < dstW && dstW ≤ 128
  if !(okS && okD) then .error (.unsupported s!"i{srcW} to i{dstW}")
  else match op, x with
  | .zext, .int w a =>
    if w == srcW && w < dstW && okWide dstW then pure (.wide dstW (a &&& mask w) 0)
    else .error (.unsupported "zext widths")
  | .sext, .int w a =>
    if w == srcW && w < dstW && okWide dstW then
      let u := (a &&& mask w).toNat
      let sv : Int := if u ≥ 2 ^ (w - 1) then (u : Int) - (2 ^ w : Int) else u
      pure (wideOfInt dstW sv)
    else .error (.unsupported "sext widths")
  | .trunc, .wide w lo hi =>
    if w == srcW && dstW < w && dstW ≤ 64 then pure (.int dstW (lo &&& mask dstW))
    else if w == srcW && dstW < w && okWide dstW then
      pure (wideOfNat dstW (wideToNat w lo hi))
    else .error (.unsupported "trunc widths")
  | .zext, .wide w lo hi =>
    if w == srcW && w < dstW && okWide dstW then pure (wideOfNat dstW (wideToNat w lo hi))
    else .error (.unsupported "zext widths")
  | .sext, .wide w lo hi =>
    if w == srcW && w < dstW && okWide dstW then pure (wideOfInt dstW (wideToInt w lo hi))
    else .error (.unsupported "sext widths")
  | _, .poison (.int w) =>
    let valid := match op with | .trunc => dstW < w | .zext | .sext => w < dstW | _ => false
    if w == srcW && valid then pure (.poison (.int dstW))
    else .error (.unsupported "cast widths")
  | _, _ => .error (.unsupported "wide integer cast operands")

/-- Vector/scalar cast handling wide integers (for `MonitorDriver`). -/
def cast (op : CastOp) (dstW : Nat) (a : Val) : R Val :=
  V.lift (fun args =>
    match args[0]! with
    | .wide w lo hi => cast1 op w dstW (.wide w lo hi)
    | .int w b => cast1 op w dstW (.int w b)
    | .poison (.int w) => cast1 op w dstW (.poison (.int w))
    | _ => .error (.unsupported "wide integer cast operands")) #[a]

private def ctpopNat (w x : Nat) : Nat :=
  (List.range w).foldl (fun acc i => if (x >>> i) &&& 1 == 1 then acc + 1 else acc) 0

private def ctlzNat (w x : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc => if (x >>> k) &&& 1 == 1 then acc else go k (acc + 1)
  go w 0

private def cttzNat (w x : Nat) : Nat :=
  let rec go (i : Nat) : Nat → Nat
    | 0 => w
    | k + 1 => if (x >>> i) &&& 1 == 1 then i else go (i + 1) k
  go 0 w

private def bitrevNat (w x : Nat) : Nat :=
  (List.range w).foldl (fun acc i => if (x >>> i) &&& 1 == 1 then acc ||| (1 <<< (w - 1 - i)) else acc) 0

private def bswapNat (w x : Nat) : Nat :=
  let nb := w / 8
  (List.range nb).foldl (fun acc i =>
    let b := (x >>> (8 * i)) &&& 0xFF
    acc ||| (b <<< (8 * (nb - 1 - i)))) 0

private def widePair (v : Val) : Option (Nat × Nat × Int) :=
  match v with
  | .wide w lo hi => if okWide w then some (w, wideToNat w lo hi, wideToInt w lo hi) else none
  | _ => none

private def wideWidth (v : Val) : Option Nat :=
  match v with
  | .wide w _ _ | .poison (.int w) => if okWide w then some w else none
  | _ => none

/-- Validate wide-integer operands of one width (`64 < w ≤ 128`): returns `(w, none)` when all
operands are well-typed wide integers/poison of matching width and at least one is poison, or
`(w, some pairs)` when none is poison. Rejects `.undef`, non-integers, invalid widths, and width
mismatches. -/
private def wideInts (what : String) (args : Array Val) : R (Nat × Option (Array (Nat × Int))) := do
  let mut w? : Option Nat := none
  let mut xs : Array (Nat × Int) := #[]
  let mut pois := false
  for a in args do
    let (w, x?) ← match a with
      | .wide w lo hi =>
        if okWide w then pure (w, some (wideToNat w lo hi, wideToInt w lo hi))
        else .error (.unsupported what)
      | .poison (.int w) =>
        if okWide w then pure (w, none)
        else .error (.unsupported what)
      | _ => .error (.unsupported what)
    if let some w0 := w? then
      if w0 != w then .error (.unsupported what)
    w? := some w
    match x? with
    | some x => xs := xs.push x
    | none => pois := true
  match w? with
  | none => .error (.unsupported what)
  | some w => return (w, if pois then none else some xs)

/-- Core LLVM integer intrinsics on wide integers (`64 < w ≤ 128`). -/
def llvmIntr1 (base : String) (rest : List String) (args : Array Val) : R Val := do
  match base, rest with
  | "expect", _ =>
    match args[0]? with
    | some v => pure v
    | none => .error (.unsupported "llvm.expect")
  | "smax", _ | "smin", _ | "umax", _ | "umin", _ =>
    let what := s!"llvm.{base}"
    match args[0]?, args[1]? with
    | some a, some b =>
      match ← wideInts what #[a, b] with
      | (w, none) => pure (.poison (.int w))
      | (w, some xs) =>
        let (ua, sa) := xs[0]!
        let (ub, sb) := xs[1]!
        pure (match base with
          | "smax" => wideOfInt w (if sa ≥ sb then sa else sb)
          | "smin" => wideOfInt w (if sa ≤ sb then sa else sb)
          | "umax" => wideOfNat w (if ua ≥ ub then ua else ub)
          | _      => wideOfNat w (if ua ≤ ub then ua else ub))
    | _, _ => .error (.unsupported what)
  | "abs", _ =>
    let p ← V.flag args[1]?
    match args[0]? with
    | some a => match widePair a with
      | some (w, _, sa) =>
        if p && sa == sminVal w then pure (.poison (.int w))
        else pure (wideOfNat w sa.natAbs)
      | none => match wideWidth a with
        | some w => pure (.poison (.int w))
        | none => .error (.unsupported "llvm.abs")
    | none => .error (.unsupported "llvm.abs")
  | "ctpop", _ | "bitreverse", _ | "bswap", _ =>
    match args[0]? with
    | some a => match widePair a with
      | some (w, ua, _) =>
        match base with
        | "ctpop" => pure (wideOfNat w (ctpopNat w ua))
        | "bitreverse" => pure (wideOfNat w (bitrevNat w ua))
        | _ => if w % 16 == 0 then pure (wideOfNat w (bswapNat w ua))
               else .error (.unsupported "bswap width")
      | none => match wideWidth a with
        | some w => pure (.poison (.int w))
        | none => .error (.unsupported s!"llvm.{base}")
    | none => .error (.unsupported s!"llvm.{base}")
  | "ctlz", _ | "cttz", _ =>
    let p ← V.flag args[1]?
    match args[0]? with
    | some a => match widePair a with
      | some (w, ua, _) =>
        if p && ua == 0 then pure (.poison (.int w))
        else pure (wideOfNat w (if base == "ctlz" then ctlzNat w ua else cttzNat w ua))
      | none => match wideWidth a with
        | some w => pure (.poison (.int w))
        | none => .error (.unsupported s!"llvm.{base}")
    | none => .error (.unsupported s!"llvm.{base}")
  | "fshl", _ | "fshr", _ =>
    let what := s!"llvm.{base}"
    match args[0]?, args[1]?, args[2]? with
    | some a, some b, some c =>
      match ← wideInts what #[a, b, c] with
      | (w, none) => pure (.poison (.int w))
      | (w, some xs) =>
        let (ua, _) := xs[0]!
        let (ub, _) := xs[1]!
        let (uc, _) := xs[2]!
        let sh := uc % w
        let cat := (ua <<< w) ||| ub
        let r := if base == "fshl" then (cat <<< sh) >>> w else cat >>> sh
        pure (wideOfNat w r)
    | _, _, _ => .error (.unsupported what)
  | b, "with" :: "overflow" :: _ =>
    let what := s!"llvm.{b}.with.overflow"
    if !["uadd", "sadd", "usub", "ssub", "umul", "smul"].contains b then
      .error (.unsupported what)
    else match args[0]?, args[1]? with
    | some x, some y =>
      match ← wideInts what #[x, y] with
      | (w, none) => pure (.agg #[.poison (.int w), .poison (.int 1)])
      | (w, some xs) =>
        let (ua, sa) := xs[0]!
        let (ub, sb) := xs[1]!
        let (res, ovf) : Val × Bool := match b with
          | "uadd" => (wideOfNat w (ua + ub), decide (ua + ub ≥ 2 ^ w))
          | "sadd" => (wideOfInt w (sa + sb), decide (sa + sb < sminVal w || sa + sb > smaxVal w))
          | "usub" => (wideOfInt w ((ua : Int) - ub), decide (ua < ub))
          | "ssub" => (wideOfInt w (sa - sb), decide (sa - sb < sminVal w || sa - sb > smaxVal w))
          | "umul" => (wideOfNat w (ua * ub), decide (ua * ub ≥ 2 ^ w))
          | _      => (wideOfInt w (sa * sb), decide (sa * sb < sminVal w || sa * sb > smaxVal w))
        pure (.agg #[res, V.ofBool ovf])
    | _, _ => .error (.unsupported what)
  | b, "sat" :: _ =>
    let what := s!"llvm.{b}.sat"
    if !["uadd", "usub", "sadd", "ssub"].contains b then
      .error (.unsupported what)
    else match args[0]?, args[1]? with
    | some x, some y =>
      match ← wideInts what #[x, y] with
      | (w, none) => pure (.poison (.int w))
      | (w, some xs) =>
        let (ua, sa) := xs[0]!
        let (ub, sb) := xs[1]!
        match b with
        | "uadd" => pure (wideOfNat w (if ua + ub ≤ umaxVal w then ua + ub else umaxVal w))
        | "usub" => pure (wideOfNat w (if ua < ub then 0 else ua - ub))
        | "sadd" =>
          let s := sa + sb
          pure (wideOfInt w (if s < sminVal w then sminVal w else if s > smaxVal w then smaxVal w else s))
        | _ =>
          let s := sa - sb
          pure (wideOfInt w (if s < sminVal w then sminVal w else if s > smaxVal w then smaxVal w else s))
    | _, _ => .error (.unsupported what)
  | b, _ => .error (.unsupported s!"llvm.{b}")

def intrinsic (name : String) (args : Array Val) : R Val :=
  match name.splitOn "." with
  | "llvm" :: base :: rest =>
    match rest with
    | "with" :: "overflow" :: _ =>
      match V.vecLen (args.extract 0 2) with
      | some n =>
        match (args.extract 0 2).mapM (V.lanes n) with
        | none => .error (.unsupported "vector operands of different lengths")
        | some ls => do
          let mut vals := #[]
          let mut ovfs := #[]
          for i in [0:n] do
            match ← llvmIntr1 base rest (ls.map fun l => l[i]!) with
            | .agg xs =>
              if xs.size == 2 then vals := vals.push xs[0]!; ovfs := ovfs.push xs[1]!
              else .error (.unsupported name)
            | _ => .error (.unsupported name)
          return .agg #[.vec vals, .vec ovfs]
      | none => llvmIntr1 base rest args
    | _ =>
      if base == "abs" || base == "ctlz" || base == "cttz" then
        match args[0]? with
        | none => .error (.unsupported name)
        | some a0 =>
          match V.vecLen #[a0] with
          | some n => do
            let p ← V.flag args[1]?
            let flg : Val := .int 1 (if p then 1 else 0)
            match V.lanes n a0 with
            | some ls => .vec <$> ls.mapM fun x => llvmIntr1 base rest #[x, flg]
            | none => .error (.unsupported name)
          | none => llvmIntr1 base rest args
      else V.lift (llvmIntr1 base rest) args
  | _ => .error (.unsupported name)

end Wide

/-- The encoding of a bit vector of width `w ≤ 64`. -/
def u64 {w : Nat} (X : BitVec w) : UInt64 := UInt64.ofNat X.toNat

end AIRLean.Sem.Int
