import AIRLean.Sem.IntSpec
import AIRLean.IR.LowerDefs

/-!
# Integer semantics: the executable (runtime definitions)

Decoupled from `AIRLean.Sem.Int` proofs so `airlean-bin` stays free of proof-heavy modules.
-/

namespace AIRLean.Sem.Int
open IntSpec

@[inline] def ok (w : Nat) (r : UInt64) : R Val := .ok (.int w r)
@[inline] def pois (w : Nat) : R Val := .ok (.poison (.int w))
@[inline] def top (w : Nat) : UInt64 := (1 : UInt64) <<< (w - 1).toUInt64
@[inline] def msb (w : Nat) (x : UInt64) : Bool := top w ≤ x
@[inline] def addE (w : Nat) (x y : UInt64) : UInt64 := (x + y) &&& mask w
@[inline] def subE (w : Nat) (x y : UInt64) : UInt64 := (x - y) &&& mask w
@[inline] def mulE (w : Nat) (x y : UInt64) : UInt64 := (x * y) &&& mask w
@[inline] def negE (w : Nat) (x : UInt64) : UInt64 := (0 - x) &&& mask w
@[inline] def notE (w : Nat) (x : UInt64) : UInt64 := mask w - x
@[inline] def shlE (w : Nat) (x y : UInt64) : UInt64 := (x <<< y) &&& mask w
@[inline] def ashrE (w : Nat) (x y : UInt64) : UInt64 := if msb w x then notE w (notE w x >>> y) else x >>> y
@[inline] def absE (w : Nat) (x : UInt64) : UInt64 := if msb w x then negE w x else x
@[inline] def mulGt (x y l : UInt64) : Bool := x != 0 && ((x * y) / x != y || x * y > l)

def sdivE (w : Nat) (x y : UInt64) : UInt64 :=
  match msb w x, msb w y with
  | false, false => x / y | false, true => negE w (x / negE w y)
  | true, false => negE w (negE w x / y) | true, true => negE w x / negE w y

def sremE (w : Nat) (x y : UInt64) : UInt64 :=
  match msb w x, msb w y with
  | false, false => x % y | false, true => x % negE w y
  | true, false => negE w (negE w x % y) | true, true => negE w (negE w x % negE w y)

@[inline] def saddOvf (w : Nat) (x y r : UInt64) : Bool := msb w x == msb w y && !(msb w r == msb w x)
@[inline] def ssubOvf (w : Nat) (x y r : UInt64) : Bool :=
  (!msb w x && msb w y && msb w r) || (msb w x && !msb w y && !msb w r)
@[inline] def smulOvf (w : Nat) (x y : UInt64) : Bool :=
  if msb w x == msb w y then mulGt (absE w x) (absE w y) (top w - 1)
  else mulGt (absE w x) (absE w y) (top w)

def add (f : IntFlags) (w : Nat) (x y : UInt64) : R Val :=
  let r := addE w x y; if f.nsw && saddOvf w x y r || f.nuw && r < x then pois w else ok w r
def sub (f : IntFlags) (w : Nat) (x y : UInt64) : R Val :=
  let r := subE w x y; if f.nsw && ssubOvf w x y r || f.nuw && x < y then pois w else ok w r
def mul (f : IntFlags) (w : Nat) (x y : UInt64) : R Val :=
  if f.nsw && smulOvf w x y || f.nuw && mulGt x y (mask w) then pois w else ok w (mulE w x y)
@[inline] def and (w : Nat) (x y : UInt64) : R Val := ok w (x &&& y)
@[inline] def or (w : Nat) (x y : UInt64) : R Val := ok w (x ||| y)
@[inline] def xor (w : Nat) (x y : UInt64) : R Val := ok w (x ^^^ y)
def shl (f : IntFlags) (w : Nat) (x y : UInt64) : R Val :=
  if w.toUInt64 ≤ y then pois w
  else let r := shlE w x y
       if f.nsw && ashrE w r y != x || f.nuw && r >>> y != x then pois w else ok w r
def lshr (f : IntFlags) (w : Nat) (x y : UInt64) : R Val :=
  if w.toUInt64 ≤ y then pois w
  else let r := x >>> y; if f.exact && shlE w r y != x then pois w else ok w r
def ashr (f : IntFlags) (w : Nat) (x y : UInt64) : R Val :=
  if w.toUInt64 ≤ y then pois w
  else if f.exact && shlE w (x >>> y) y != x then pois w else ok w (ashrE w x y)
def udiv (f : IntFlags) (w : Nat) (x y : UInt64) : R Val :=
  if y = 0 then .error .divByZero else if f.exact && x % y != 0 then pois w else ok w (x / y)
def urem (w : Nat) (x y : UInt64) : R Val := if y = 0 then .error .divByZero else ok w (x % y)
def sdiv (f : IntFlags) (w : Nat) (x y : UInt64) : R Val :=
  if y = 0 then .error .divByZero
  else if x = top w ∧ y = mask w then .error .divOverflow
  else if f.exact && sremE w x y != 0 then pois w else ok w (sdivE w x y)
def srem (w : Nat) (x y : UInt64) : R Val :=
  if y = 0 then .error .divByZero
  else if x = top w ∧ y = mask w then .error .divOverflow
  else ok w (sremE w x y)

@[inline] def slt (w : Nat) (x y : UInt64) : Bool := (msb w x != msb w y) ^^ decide (x < y)

def icmp (p : IR.ICmp) (w : Nat) (x y : UInt64) : Bool :=
  match p with
  | .eq => x == y | .ne => x != y
  | .ugt => y < x | .uge => y ≤ x | .ult => x < y | .ule => x ≤ y
  | .sgt => slt w y x | .sge => !slt w x y | .slt => slt w x y | .sle => !slt w y x

@[inline] def trunc (v : Nat) (x : UInt64) : UInt64 := x &&& mask v
@[inline] def sext (w v : Nat) (x : UInt64) : UInt64 := if msb w x then x + (mask v - mask w) else x

@[inline] def umax (x y : UInt64) : UInt64 := if y ≤ x then x else y
@[inline] def umin (x y : UInt64) : UInt64 := if x ≤ y then x else y
@[inline] def smax (w : Nat) (x y : UInt64) : UInt64 := if !slt w x y then x else y
@[inline] def smin (w : Nat) (x y : UInt64) : UInt64 := if !slt w y x then x else y
def abs (p : Bool) (w : Nat) (x : UInt64) : R Val := if p && x == top w then pois w else ok w (absE w x)
@[inline] def bit (x : UInt64) (i : Nat) : Bool := (x >>> i.toUInt64) &&& 1 != 0

def cpopE (x : UInt64) : Nat → UInt64 → UInt64
  | 0, acc => acc | n + 1, acc => cpopE x n (acc + ((x >>> n.toUInt64) &&& 1))
def clzE (w : Nat) (x : UInt64) : Nat → UInt64
  | 0 => if bit x 0 then (w - 1).toUInt64 else w.toUInt64
  | n + 1 => if bit x (n + 1) then (w - 1 - (n + 1)).toUInt64 else clzE w x n
def ctzE (w : Nat) (x : UInt64) : Nat → UInt64
  | 0 => if bit x (w - 1) then (w - 1).toUInt64 else w.toUInt64
  | n + 1 => if bit x (w - 1 - (n + 1)) then (w - 1 - (n + 1)).toUInt64 else ctzE w x n

@[inline] def ctpop (w : Nat) (x : UInt64) : UInt64 := cpopE x w 0
def ctlz (p : Bool) (w : Nat) (x : UInt64) : R Val := if p && x == 0 then pois w else ok w (clzE w x (w - 1))
def cttz (p : Bool) (w : Nat) (x : UInt64) : R Val := if p && x == 0 then pois w else ok w (ctzE w x (w - 1))

def revE (w : Nat) (x : UInt64) : Nat → UInt64 → UInt64
  | 0, acc => acc
  | n + 1, acc => revE w x n (acc ||| (((x >>> n.toUInt64) &&& 1) <<< (w - 1 - n).toUInt64))
@[inline] def bitreverse (w : Nat) (x : UInt64) : UInt64 := revE w x w 0
def bswapE : Nat → UInt64 → UInt64
  | 0, _ => 0 | k + 1, x => ((x &&& 255) <<< (8 * k).toUInt64) ||| bswapE k (x >>> 8)
@[inline] def bswap (w : Nat) (x : UInt64) : UInt64 := bswapE (w / 8) x

@[inline] def pair (w : Nat) (r : UInt64) (o : Bool) : Val := .agg #[.int w r, .int 1 (if o then 1 else 0)]
def saddo (w : Nat) (x y : UInt64) : Val := let r := addE w x y; pair w r (saddOvf w x y r)
def uaddo (w : Nat) (x y : UInt64) : Val := let r := addE w x y; pair w r (r < x)
def ssubo (w : Nat) (x y : UInt64) : Val := let r := subE w x y; pair w r (ssubOvf w x y r)
def usubo (w : Nat) (x y : UInt64) : Val := pair w (subE w x y) (x < y)
def smulo (w : Nat) (x y : UInt64) : Val := pair w (mulE w x y) (smulOvf w x y)
def umulo (w : Nat) (x y : UInt64) : Val := pair w (mulE w x y) (mulGt x y (mask w))

def fshl (w : Nat) (x y z : UInt64) : UInt64 :=
  let s := z % w.toUInt64; if s = 0 then x else shlE w x s ||| (y >>> (w.toUInt64 - s))
def fshr (w : Nat) (x y z : UInt64) : UInt64 :=
  let s := z % w.toUInt64; if s = 0 then y else shlE w x (w.toUInt64 - s) ||| (y >>> s)

@[inline] def ival (s : Bool) (w : Nat) (x : UInt64) : Int := if s && msb w x then (x.toNat : Int) - 2 ^ w else x.toNat
@[inline] def ofInt (w : Nat) (i : Int) : UInt64 := UInt64.ofNat (i % 2 ^ w).toNat
@[inline] def addSat (s : Bool) (w : Nat) (x y : UInt64) : UInt64 := ofInt w (clampI s w (ival s w x + ival s w y))
@[inline] def subSat (s : Bool) (w : Nat) (x y : UInt64) : UInt64 := ofInt w (clampI s w (ival s w x - ival s w y))

@[inline] def max (s : Bool) (w : Nat) (x y : UInt64) : UInt64 := if s then smax w x y else umax x y
@[inline] def min (s : Bool) (w : Nat) (x y : UInt64) : UInt64 := if s then smin w x y else umin x y
@[inline] def max3 (s : Bool) (w : Nat) (x y z : UInt64) : UInt64 := max s w (max s w x y) z
@[inline] def min3 (s : Bool) (w : Nat) (x y z : UInt64) : UInt64 := min s w (min s w x y) z
@[inline] def median3 (s : Bool) (w : Nat) (x y z : UInt64) : UInt64 := max s w (min s w x y) (min s w (max s w x y) z)
@[inline] def clamp (s : Bool) (w : Nat) (x lo hi : UInt64) : UInt64 := min s w (max s w x lo) hi
@[inline] def airAbs (s : Bool) (w : Nat) (x : UInt64) : UInt64 := if s then absE w x else x
@[inline] def absDiff (s : Bool) (w : Nat) (x y : UInt64) : UInt64 := ofInt w (ival s w x - ival s w y).natAbs
@[inline] def mulHi (s : Bool) (w : Nat) (x y : UInt64) : UInt64 := ofInt w ((ival s w x * ival s w y) >>> w)
@[inline] def madHi (s : Bool) (w : Nat) (x y z : UInt64) : UInt64 := addE w (mulHi s w x y) z
@[inline] def madSat (s : Bool) (w : Nat) (x y z : UInt64) : UInt64 := ofInt w (clampI s w (ival s w x * ival s w y + ival s w z))
@[inline] def hadd (s : Bool) (w : Nat) (x y : UInt64) : UInt64 := ofInt w ((ival s w x + ival s w y) >>> 1)
@[inline] def rhadd (s : Bool) (w : Nat) (x y : UInt64) : UInt64 := ofInt w ((ival s w x + ival s w y + 1) >>> 1)
@[inline] def low24 (s : Bool) (x : UInt64) : Int :=
  let v := (x &&& 0xFFFFFF).toNat; if s && 2 ^ 23 ≤ v then (v : Int) - 2 ^ 24 else v
@[inline] def mul24 (s : Bool) (w : Nat) (x y : UInt64) : UInt64 := ofInt w (low24 s x * low24 s y)
@[inline] def mad24 (s : Bool) (w : Nat) (x y z : UInt64) : UInt64 := addE w (mul24 s w x y) z

def extractBits (s : Bool) (w : Nat) (x : UInt64) (off bits : Nat) : Option UInt64 :=
  if w < off + bits then none
  else if bits = 0 then some 0
  else let v := (x >>> off.toUInt64) &&& mask bits
       some (if s && msb bits v then ofInt w ((v.toNat : Int) - 2 ^ bits) else v)

def insertBits (w : Nat) (base ins : UInt64) (off bits : Nat) : Option UInt64 :=
  if w < off + bits ∨ w ≤ off then none
  else let m := shlE w (mask bits) off.toUInt64
       some ((base &&& notE w m) ||| (shlE w ins off.toUInt64 &&& m))

/-! ## Values -/

namespace V
open IR

@[inline] def unsupported {α : Type} (what : String) : R α := .error (.unsupported what)
@[inline] def okW (w : Nat) : Bool := 0 < w && w ≤ 64

def lanes (n : Nat) : Val → Option (Array Val)
  | .vec xs => if xs.size = n then some xs else none
  | .poison (.vec m t) => if m = n then some (Array.replicate n (.poison t)) else none
  | v => some (Array.replicate n v)

def vecLen (args : Array Val) : Option Nat :=
  args.findSome? fun | .vec xs => some xs.size | .poison (.vec n _) => some n | _ => none

def lift (f : Array Val → R Val) (args : Array Val) : R Val :=
  match vecLen args with
  | none => f args
  | some n =>
    match args.mapM (lanes n) with
    | none => unsupported "vector operands of different lengths"
    | some ls => do
      let mut out := #[]
      for i in [0:n] do out := out.push (← f (ls.map fun l => l[i]!))
      return .vec out

def ints (args : Array Val) : R (Option (Nat × Array UInt64)) := do
  let mut w? : Option Nat := none
  let mut xs := #[]
  let mut pois := false
  for a in args do
    let (w, x?) ← match a with
      | .int w x => pure (w, some x) | .poison (.int w) => pure (w, none)
      | .undef _ => unsupported "undef integer operand" | _ => unsupported "non-integer operand"
    if !okW w then unsupported s!"i{w}"
    if let some w0 := w? then if w0 ≠ w then unsupported "operands of different widths"
    w? := some w
    match x? with | some x => xs := xs.push x | none => pois := true
  match w? with | none => unsupported "no operands" | some w => return if pois then none else some (w, xs)

def width (args : Array Val) : R Nat :=
  match (args[0]? : Option Val) with
  | some (.int w _) | some (.poison (.int w)) => pure w | _ => unsupported "non-integer operand"

def pure1 (f : Nat → Array UInt64 → R Val) (args : Array Val) : R Val :=
  lift (fun a => do match ← ints a with | some (w, xs) => f w xs | none => pure (.poison (.int (← width a)))) args

def binS (op : BinOp) (f : IntFlags) (w : Nat) (x y : UInt64) : R Val :=
  match op with
  | .add => add f w x y | .sub => sub f w x y | .mul => mul f w x y
  | .and => and w x y | .or => or w x y | .xor => xor w x y
  | .shl => shl f w x y | .lshr => lshr f w x y | .ashr => ashr f w x y
  | .udiv => udiv f w x y | .urem => urem w x y | .sdiv => sdiv f w x y | .srem => srem w x y
  | _ => unsupported "float operation on integers"

def isDiv : BinOp → Bool | .udiv | .urem | .sdiv | .srem => true | _ => false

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

def select (ty : Ty) (c a b : Val) : R Val :=
  let pick (c a b : Val) (t : Ty) : R Val :=
    match c with
    | .int 1 x => pure (if x != 0 then a else b) | .poison _ => pure (.poison t)
    | .undef _ => unsupported "undef select condition" | _ => unsupported "select condition"
  match ty, c with
  | .vec n t, .vec _ | .vec n t, .poison (.vec _ _) =>
    match lanes n c, lanes n a, lanes n b with
    | some cs, some as, some bs => do
      let mut out := #[]
      for i in [0:n] do out := out.push (← pick cs[i]! as[i]! bs[i]! t)
      return .vec out
    | _, _, _ => unsupported "select operands"
  | _, _ => pick c a b ty

def cast (op : CastOp) (v : Nat) (a : Val) : R Val :=
  lift (fun args => do
    let w ← width args
    if !(okW w && okW v) then unsupported s!"i{w} to i{v}"
    let valid := match op with | .trunc => v < w | .zext | .sext => w < v | _ => false
    if !valid then unsupported "cast widths"
    match ← ints args with
    | none => pure (.poison (.int v))
    | some (w, xs) => pure (.int v (match op with | .trunc => trunc v xs[0]! | .sext => sext w v xs[0]! | _ => xs[0]!))) #[a]

def freeze (c : UInt64) (a : Val) : R Val :=
  lift (fun args =>
    match args[0]! with
    | .int w x => pure (.int w x)
    | .poison (.int w) | .undef (.int w) => if okW w then pure (.int w (c &&& mask w)) else unsupported s!"i{w}"
    | _ => unsupported "freeze of a non-integer") #[a]

def flag (v : Option Val) : R Bool :=
  match v with | some (.int 1 x) => pure (x != 0) | _ => unsupported "intrinsic flag operand"

def ok1 (w : Nat) (r : UInt64) : R Val := pure (.int w r)

@[inline] def ovfOp? : String → Option (Nat → UInt64 → UInt64 → Val)
  | "sadd" => some saddo | "uadd" => some uaddo | "ssub" => some ssubo
  | "usub" => some usubo | "smul" => some smulo | "umul" => some umulo | _ => none

def liftPairVec (what : String) (f : Array Val → R Val) (a : Array Val) (n : Nat) : R Val :=
  match a.mapM (lanes n) with
  | none => unsupported "vector operands of different lengths"
  | some ls => do
    let mut vals := #[]; let mut ovfs := #[]
    for i in [0:n] do
      match ← f (ls.map fun l => l[i]!) with
      | .agg #[v, o] => vals := vals.push v; ovfs := ovfs.push o
      | _ => unsupported what
    return .agg #[.vec vals, .vec ovfs]

def withOverflow1 (b : String) (a : Array Val) : R Val := do
  let some fn := ovfOp? b | unsupported s!"llvm.{b}.with.overflow"
  match ← ints a with
  | none => pure (.agg #[.poison (.int (← width a)), .poison (.int 1)])
  | some (w, xs) => pure (fn w xs[0]! xs[1]!)

def withOverflowVec (b : String) (a : Array Val) (n : Nat) : R Val :=
  if (ovfOp? b).isNone then unsupported s!"llvm.{b}.with.overflow"
  else liftPairVec s!"llvm.{b}.with.overflow" (withOverflow1 b) a n

@[inline] abbrev u1Arg (what : String) (args : Array Val) (f : Nat → UInt64 → R Val) : R Val :=
  match args[0]? with | some a0 => pure1 (fun w xs => f w xs[0]!) #[a0] | none => unsupported what

def llvmIntr (base : String) (rest : List String) (args : Array Val) : R Val := do
  let a := args.extract 0 2
  match base, rest with
  | "smax", _ => pure1 (fun w xs => ok1 w (smax w xs[0]! xs[1]!)) a
  | "smin", _ => pure1 (fun w xs => ok1 w (smin w xs[0]! xs[1]!)) a
  | "umax", _ => pure1 (fun w xs => ok1 w (umax xs[0]! xs[1]!)) a
  | "umin", _ => pure1 (fun w xs => ok1 w (umin xs[0]! xs[1]!)) a
  | "abs", _ => do u1Arg "llvm.abs" args (abs (← flag args[1]?))
  | "ctpop", _ => u1Arg "llvm.ctpop" args (fun w x => ok1 w (ctpop w x))
  | "ctlz", _ => do u1Arg "llvm.ctlz" args (ctlz (← flag args[1]?))
  | "cttz", _ => do u1Arg "llvm.cttz" args (cttz (← flag args[1]?))
  | "bitreverse", _ => u1Arg "llvm.bitreverse" args (fun w x => ok1 w (bitreverse w x))
  | "bswap", _ => u1Arg "llvm.bswap" args (fun w x => if w % 16 = 0 then ok1 w (bswap w x) else unsupported "bswap width")
  | "fshl", _ => pure1 (fun w xs => ok1 w (fshl w xs[0]! xs[1]! xs[2]!)) (args.extract 0 3)
  | "fshr", _ => pure1 (fun w xs => ok1 w (fshr w xs[0]! xs[1]! xs[2]!)) (args.extract 0 3)
  | "expect", _ => match args[0]? with | some a0 => pure a0 | none => unsupported "llvm.expect"
  | b, "with" :: "overflow" :: _ =>
    if (ovfOp? b).isNone then unsupported s!"llvm.{b}.with.overflow"
    else match vecLen a with | some n => withOverflowVec b a n | none => withOverflow1 b a
  | b, "sat" :: _ =>
    match b with
    | "sadd" => pure1 (fun w xs => ok1 w (addSat true w xs[0]! xs[1]!)) a
    | "uadd" => pure1 (fun w xs => ok1 w (addSat false w xs[0]! xs[1]!)) a
    | "ssub" => pure1 (fun w xs => ok1 w (subSat true w xs[0]! xs[1]!)) a
    | "usub" => pure1 (fun w xs => ok1 w (subSat false w xs[0]! xs[1]!)) a
    | _ => unsupported s!"llvm.{b}.sat"
  | b, _ => unsupported s!"llvm.{b}"

def natArg (v : Option Val) : R (Option Nat) :=
  match v with | some (.int _ x) => pure (some x.toNat) | some (.poison _) => pure none | _ => unsupported "bit-field operand"

def extractBits1 (s : Bool) (args : Array Val) : R Val := do
  let w ← width args
  match ← natArg args[1]?, ← natArg args[2]?, ← ints #[args[0]!] with
  | some off, some bits, some (_, xs) =>
    match extractBits s w xs[0]! off bits with | some r => ok1 w r | none => unsupported "extract_bits outside the value"
  | _, _, _ => pure (.poison (.int w))

def insertBits1 (args : Array Val) : R Val := do
  let w ← width args
  match ← natArg args[2]?, ← natArg args[3]?, ← ints #[args[0]!, args[1]!] with
  | some off, some bits, some (_, xs) =>
    match insertBits w xs[0]! xs[1]! off bits with | some r => ok1 w r | none => unsupported "insert_bits outside the value"
  | _, _, _ => pure (.poison (.int w))

def airIntr (fam : String) (s : Bool) (args : Array Val) : R Val := do
  let a2 := args.extract 0 2; let a3 := args.extract 0 3
  match fam with
  | "max" => pure1 (fun w xs => ok1 w (max s w xs[0]! xs[1]!)) a2
  | "min" => pure1 (fun w xs => ok1 w (min s w xs[0]! xs[1]!)) a2
  | "max3" => pure1 (fun w xs => ok1 w (max3 s w xs[0]! xs[1]! xs[2]!)) a3
  | "min3" => pure1 (fun w xs => ok1 w (min3 s w xs[0]! xs[1]! xs[2]!)) a3
  | "median3" => pure1 (fun w xs => ok1 w (median3 s w xs[0]! xs[1]! xs[2]!)) a3
  | "clamp" => pure1 (fun w xs => ok1 w (clamp s w xs[0]! xs[1]! xs[2]!)) a3
  | "abs" => u1Arg "air.abs" args (fun w x => ok1 w (airAbs s w x))
  | "abs_diff" => pure1 (fun w xs => ok1 w (absDiff s w xs[0]! xs[1]!)) a2
  | "popcount" => u1Arg "air.popcount" args (fun w x => ok1 w (ctpop w x))
  | "clz" | "ctz" => do
    let p ← if args.size > 1 then flag args[1]? else pure false
    u1Arg s!"air.{fam}" args fun w x =>
      if p && x == 0 then unsupported s!"air.{fam}(0, true)"
      else ok1 w (if fam == "clz" then clzE w x (w - 1) else ctzE w x (w - 1))
  | "reverse_bits" => u1Arg "air.reverse_bits" args (fun w x => ok1 w (bitreverse w x))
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
  | "extract_bits" => match vecLen args with | some _ => lift (extractBits1 s) a3 | none => extractBits1 s args
  | "insert_bits" => match vecLen args with | some _ => lift insertBits1 (args.extract 0 4) | none => insertBits1 args
  | f => unsupported s!"air.{f}"

def intrinsic (name : String) (args : Array Val) : R Val :=
  match name.splitOn "." with
  | "llvm" :: base :: rest => llvmIntr base rest args
  | "air" :: fam :: rest => airIntr fam (rest.dropLast.contains "s") args
  | _ => unsupported name

end V

/-! ## Wide integers (`64 < w ≤ 128`, e.g. `i128`) -/

namespace Wide
open AIRLean.IR AIRLean.Sem

def isWide : Val → Bool
  | .wide .. => true
  | .poison (.int w) | .undef (.int w) | .poison (.vec _ (.int w)) | .undef (.vec _ (.int w)) => okWide w
  | .vec es => es.attach.any fun ⟨e, _⟩ => isWide e
  | _ => false

def hasWide (args : Array Val) : Bool := args.any isWide
private def sminVal (w : Nat) : Int := -(2 ^ (w - 1) : Int)
private def sOvf (w : Nat) (s : Int) : Bool := decide (s < sminVal w || s > (2 ^ (w - 1) : Int) - 1)

def binS (op : BinOp) (f : IntFlags) (w : Nat) (lo1 hi1 lo2 hi2 : UInt64) : R Val :=
  let ua := wideToNat w lo1 hi1; let ub := wideToNat w lo2 hi2
  let sa := wideToInt w lo1 hi1; let sb := wideToInt w lo2 hi2
  let hiMask := mask (w - 64); let pois := pure (.poison (.int w))
  let checkOvf (uBad : Bool) (s : Int) (res : Val) : R Val :=
    if (f.nuw && uBad) || (f.nsw && sOvf w s) then pois else pure res
  match op with
  | .add => checkOvf (decide (ua + ub ≥ 2 ^ w)) (sa + sb) (wideOfNat w (ua + ub))
  | .sub => checkOvf (decide (ua < ub)) (sa - sb) (wideOfInt w (sa - sb))
  | .mul => checkOvf (decide (ua * ub ≥ 2 ^ w)) (sa * sb) (wideOfNat w (ua * ub))
  | .and => pure (.wide w (lo1 &&& lo2) ((hi1 &&& hi2) &&& hiMask))
  | .or  => pure (.wide w (lo1 ||| lo2) ((hi1 ||| hi2) &&& hiMask))
  | .xor => pure (.wide w (lo1 ^^^ lo2) ((hi1 ^^^ hi2) &&& hiMask))
  | .shl => if ub ≥ w then pois else checkOvf (decide (ua <<< ub ≥ 2 ^ w)) (sa * (2 ^ ub : Int)) (wideOfNat w (ua <<< ub))
  | .lshr => if ub ≥ w || (f.exact && ua % (2 ^ ub) ≠ 0) then pois else pure (wideOfNat w (ua >>> ub))
  | .ashr => if ub ≥ w || (f.exact && ua % (2 ^ ub) ≠ 0) then pois else pure (wideOfInt w (Int.ediv sa (2 ^ ub : Int)))
  | .udiv => if ub == 0 then .error .divByZero else if f.exact && ua % ub ≠ 0 then pois else pure (wideOfNat w (ua / ub))
  | .urem => if ub == 0 then .error .divByZero else pure (wideOfNat w (ua % ub))
  | .sdiv =>
    if sb == 0 then .error .divByZero
    else if sa == sminVal w && sb == -1 then .error .divOverflow
    else if f.exact && sa.tmod sb ≠ 0 || f.nsw && sOvf w (sa.tdiv sb) then pois else pure (wideOfInt w (sa.tdiv sb))
  | .srem =>
    if sb == 0 then .error .divByZero
    else if sa == sminVal w && sb == -1 then .error .divOverflow
    else pure (wideOfInt w (sa.tmod sb))
  | _ => .error (.unsupported "float operation on wide integers")

def icmp (p : ICmp) (w : Nat) (lo1 hi1 lo2 hi2 : UInt64) : Bool :=
  let ua := wideToNat w lo1 hi1; let ub := wideToNat w lo2 hi2
  let sa := wideToInt w lo1 hi1; let sb := wideToInt w lo2 hi2
  match p with
  | .eq => ua == ub | .ne => ua != ub | .ugt => ua > ub | .uge => ua ≥ ub
  | .ult => ua < ub | .ule => ua ≤ ub | .sgt => sa > sb | .sge => sa ≥ sb | .slt => sa < sb | .sle => sa ≤ sb

private def wideInts (what : String) (args : Array Val) : R (Nat × Option (Array (Nat × Int))) := do
  let (w?, xs, pois) ← args.foldlM (init := (none, #[], false)) fun (w?, xs, pois) a => do
    let (w, x?) ← match a with
      | .wide w lo hi => if okWide w then pure (w, some (wideToNat w lo hi, wideToInt w lo hi)) else .error (.unsupported what)
      | .poison (.int w) => if okWide w then pure (w, none) else .error (.unsupported what)
      | _ => .error (.unsupported what)
    if let some w0 := w? then if w0 != w then .error (.unsupported what)
    pure (some w, match x? with | some x => xs.push x | none => xs, pois || x?.isNone)
  match w? with | none => .error (.unsupported what) | some w => pure (w, if pois then none else some xs)

def binop (op : BinOp) (f : IntFlags) (a b : Val) : R Val :=
  V.lift (fun args => do
    let (a, b) := (args[0]!, args[1]!)
    match ← wideInts "wide integer binary operands" #[a, b] with
    | (w, some _) =>
      match a, b with
      | .wide _ lo1 hi1, .wide _ lo2 hi2 => binS op f w lo1 hi1 lo2 hi2
      | _, _ => .error (.unsupported "wide integer binary operands")
    | (w, none) =>
      if V.isDiv op then
        match b with
        | .poison _ => .error (.poisonUse "divisor")
        | .wide _ lo2 hi2 => if wideToNat w lo2 hi2 == 0 then .error .divByZero else pure (.poison (.int w))
        | _ => pure (.poison (.int w))
      else pure (.poison (.int w))) #[a, b]

def icmpV (p : ICmp) (a b : Val) : R Val :=
  V.lift (fun args => do
    match ← wideInts "wide icmp operands" args with
    | (_, none) => pure (.poison (.int 1))
    | (w, some _) =>
      match args[0]!, args[1]! with
      | .wide _ lo1 hi1, .wide _ lo2 hi2 => pure (V.ofBool (icmp p w lo1 hi1 lo2 hi2))
      | _, _ => .error (.unsupported "wide icmp operands")) #[a, b]

def cast1 (op : CastOp) (srcW dstW : Nat) (x : Val) : R Val :=
  if !(0 < srcW && srcW ≤ 128 && 0 < dstW && dstW ≤ 128) then .error (.unsupported s!"i{srcW} to i{dstW}")
  else match op, x with
  | .zext, .int w a | .sext, .int w a =>
    if w == srcW && w < dstW && okWide dstW then
      let u := (a &&& mask w).toNat
      if op == .zext then pure (.wide dstW (a &&& mask w) 0)
      else pure (wideOfInt dstW (if u ≥ 2 ^ (w - 1) then (u : Int) - (2 ^ w : Int) else u))
    else .error (.unsupported (if op == .zext then "zext widths" else "sext widths"))
  | .trunc, .wide w lo hi =>
    if w == srcW && dstW < w then
      pure (if dstW ≤ 64 then .int dstW (lo &&& mask dstW) else wideOfNat dstW (wideToNat w lo hi))
    else .error (.unsupported "trunc widths")
  | .zext, .wide w lo hi => if w == srcW && w < dstW && okWide dstW then pure (wideOfNat dstW (wideToNat w lo hi)) else .error (.unsupported "zext widths")
  | .sext, .wide w lo hi => if w == srcW && w < dstW && okWide dstW then pure (wideOfInt dstW (wideToInt w lo hi)) else .error (.unsupported "sext widths")
  | _, .poison (.int w) =>
    let valid := match op with | .trunc => dstW < w | .zext | .sext => w < dstW | _ => false
    if w == srcW && valid then pure (.poison (.int dstW)) else .error (.unsupported "cast widths")
  | _, _ => .error (.unsupported "wide integer cast operands")

def cast (op : CastOp) (dstW : Nat) (a : Val) : R Val :=
  V.lift (fun args =>
    match args[0]! with
    | .wide w _ _ | .int w _ | .poison (.int w) => cast1 op w dstW args[0]!
    | _ => .error (.unsupported "wide integer cast operands")) #[a]

private def ctpopNat (w x : Nat) : Nat := (List.range w).foldl (fun acc i => if (x >>> i) &&& 1 == 1 then acc + 1 else acc) 0
private def ctlzNat (w x : Nat) : Nat :=
  let rec go : Nat → Nat → Nat | 0, acc => acc | k + 1, acc => if (x >>> k) &&& 1 == 1 then acc else go k (acc + 1)
  go w 0
private def cttzNat (w x : Nat) : Nat :=
  let rec go (i : Nat) : Nat → Nat | 0 => w | k + 1 => if (x >>> i) &&& 1 == 1 then i else go (i + 1) k
  go 0 w
private def bitrevNat (w x : Nat) : Nat :=
  (List.range w).foldl (fun acc i => if (x >>> i) &&& 1 == 1 then acc ||| (1 <<< (w - 1 - i)) else acc) 0

def llvmIntr1 (base : String) (rest : List String) (args : Array Val) : R Val := do
  let what := s!"llvm.{base}"
  let withN (n : Nat) (errMsg : String) (f : Nat → Array (Nat × Int) → R Val) : R Val := do
    if args.size < n then .error (.unsupported errMsg)
    else match ← wideInts errMsg (args.extract 0 n) with
      | (w, none) => pure (.poison (.int w)) | (w, some xs) => f w xs
  match IR.Lower.classifyLlvm what (base :: rest) with
  | .expect => match args[0]? with | some v => pure v | none => .error (.unsupported "llvm.expect")
  | .intUn op =>
    match op with
    | .abs _ true =>
      let p ← V.flag args[1]?
      withN 1 what fun w xs => let sa := xs[0]!.2; if p && sa == sminVal w then pure (.poison (.int w)) else pure (wideOfNat w sa.natAbs)
    | .clz | .ctz =>
      let p ← V.flag args[1]?
      withN 1 what fun w xs =>
        let ua := xs[0]!.1
        if p && ua == 0 then pure (.poison (.int w)) else pure (wideOfNat w (if op == .clz then ctlzNat w ua else cttzNat w ua))
    | .popcount => withN 1 what fun w xs => pure (wideOfNat w (ctpopNat w xs[0]!.1))
    | .bitreverse => withN 1 what fun w xs => pure (wideOfNat w (bitrevNat w xs[0]!.1))
    | .bswap => withN 1 what fun w xs => if w % 16 == 0 then pure (wideOfNat w (IntSpec.bswapNat (w / 8) xs[0]!.1)) else .error (.unsupported "bswap width")
    | _ => .error (.unsupported what)
  | .intBin op =>
    let errMsg := match rest with | "sat" :: _ => s!"llvm.{base}.sat" | _ => what
    withN 2 errMsg fun w xs =>
      let (ua, sa) := xs[0]!; let (ub, sb) := xs[1]!
      match op with
      | .smax => pure (wideOfInt w (if sa ≥ sb then sa else sb)) | .smin => pure (wideOfInt w (if sa ≤ sb then sa else sb))
      | .umax => pure (wideOfNat w (if ua ≥ ub then ua else ub)) | .umin => pure (wideOfNat w (if ua ≤ ub then ua else ub))
      | .addSatS => pure (wideOfInt w (IntSpec.clampI true w (sa + sb)))
      | .addSatU => pure (wideOfInt w (IntSpec.clampI false w ((ua : Int) + ub)))
      | .subSatS => pure (wideOfInt w (IntSpec.clampI true w (sa - sb)))
      | .subSatU => pure (wideOfInt w (IntSpec.clampI false w ((ua : Int) - ub)))
      | _ => .error (.unsupported errMsg)
  | .intTer op =>
    match op with
    | .fshl | .fshr =>
      withN 3 what fun w xs =>
        let sh := xs[2]!.1 % w; let cat := (xs[0]!.1 <<< w) ||| xs[1]!.1
        pure (wideOfNat w (if op == .fshl then (cat <<< sh) >>> w else cat >>> sh))
    | _ => .error (.unsupported what)
  | .intWithOvf op signed =>
    let errMsg := s!"llvm.{base}.with.overflow"
    if args.size < 2 then .error (.unsupported errMsg)
    else match ← wideInts errMsg (args.extract 0 2) with
    | (w, none) => pure (.agg #[.poison (.int w), .poison (.int 1)])
    | (w, some xs) =>
      let (ua, sa) := xs[0]!; let (ub, sb) := xs[1]!
      let (res, ovf) : Val × Bool := match op, signed with
        | .add, false => (wideOfNat w (ua + ub), decide (ua + ub ≥ 2 ^ w))
        | .add, true => (wideOfInt w (sa + sb), sOvf w (sa + sb))
        | .sub, false => (wideOfInt w ((ua : Int) - ub), decide (ua < ub))
        | .sub, true => (wideOfInt w (sa - sb), sOvf w (sa - sb))
        | .mul, false => (wideOfNat w (ua * ub), decide (ua * ub ≥ 2 ^ w))
        | _, _ => (wideOfInt w (sa * sb), sOvf w (sa * sb))
      pure (.agg #[res, V.ofBool ovf])
  | _ => .error (.unsupported what)

def intrinsic (name : String) (args : Array Val) : R Val :=
  match name.splitOn "." with
  | "llvm" :: base :: rest =>
    match IR.Lower.classifyLlvm name (base :: rest) with
    | .intWithOvf .. =>
      let a := args.extract 0 2
      match V.vecLen a with | some n => V.liftPairVec name (llvmIntr1 base rest) a n | none => llvmIntr1 base rest args
    | .intUn (.abs _ true) | .intUn .clz | .intUn .ctz =>
      match args[0]? with
      | none => .error (.unsupported name)
      | some a0 =>
        match V.vecLen #[a0] with
        | some n => do
          let flg := V.ofBool (← V.flag args[1]?)
          match V.lanes n a0 with
          | some ls => .vec <$> ls.mapM fun x => llvmIntr1 base rest #[x, flg]
          | none => .error (.unsupported name)
        | none => llvmIntr1 base rest args
    | _ => V.lift (llvmIntr1 base rest) args
  | _ => .error (.unsupported name)

end Wide

/-- The encoding of a bit vector of width `w ≤ 64`. -/
def u64 {w : Nat} (X : BitVec w) : UInt64 := UInt64.ofNat X.toNat

end AIRLean.Sem.Int
