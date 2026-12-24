import Lean.Data.Json
import AIRLean.Nan.Run
import AIRLean.Nan.Precision

/-!
# The shadow-precision search

`analyze --precision` runs a launch whose inputs are all exact with a shadow per float register:
the value the register would hold if every earlier modelled operation had been exact. This is
the search; `Nan/Precision.lean` (`site`) decides which sites are reported.

* **Modelled** (`model`): `fadd fsub fmul fdiv fneg fpext fptrunc select` and the calls `fma
  fmuladd sqrt fabs exp exp2 log log2` (`air.`/`llvm.`, `fast_`/`precise_` stripped) with a
  `float`, `half` or `bfloat` result, scalar or vector. Every other value (a load, an integer
  conversion, another call, a parameter) is its own shadow: memory and the inputs count as exact.
* **Shadows** (`Sh`): an exact rational (`Rat`) through `fadd fsub fmul fdiv fma fmuladd fabs
  fneg` and the conversions; a binary64 estimate (`Float`, C's `sqrt exp pow(2, x) log log2`)
  through the transcendentals, from an estimate, or when a numerator or denominator passes
  `maxBits` bits. A value that is not finite is a shadow with no rational value. An operation
  with no value on its operands (a division by zero, a logarithm of a non-positive number, an
  overflow of an estimate) has no shadow.
* **Counting** (`lane`): per AIR line and float lane with a finite result and shadow, the
  executions, those whose result loses at least `k` bits (`Precision.loses`, exact in `Rat`),
  and the crossings (it loses `k` bits, no operand does), with the worst crossing (most bits
  `lostF`, the first one on a tie) and its thread.

The shadows of a frame are dropped when it returns; phi moves carry them along branches. This is
the former Python search (`nan_search_reference.Shadow` on `tests/sem_ref`) step for step;
`tests/lean/test_lean_nan_search.py` pins that the two agree.
-/

namespace AIRLean.Nan.ShadowRun
open Lean AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval AIRLean.Nan.Run
open AIRLean.Fuzz (pow2 flog2 FV decode)
open AIRLean.ErrorBounds (ab)

/-- A shadow numerator or denominator longer than this many bits becomes an estimate
(`nan_search_reference.MAX_BITS`). -/
def maxBits : Nat := 4096

/-! ## Values -/

/-- The value of a float of format `k` given by its bits. -/
def decodeK (k : FKind) (b : UInt64) : FV :=
  let (eb, mb) : Nat × Nat := match k with
    | .half => (5, 10) | .bfloat => (8, 7) | .float => (8, 23) | .double => (11, 52)
  let e := (b >>> mb.toUInt64).toNat % 2 ^ eb
  let m := b.toNat % 2 ^ mb
  let neg := (b >>> (eb + mb).toUInt64).toNat % 2 == 1
  let bias : Int := 2 ^ (eb - 1) - 1
  if e == 2 ^ eb - 1 then (if m == 0 then .inf neg else .nan) else
  let v : Rat := if e == 0 then (m : Rat) * pow2 (1 - bias - mb)
    else ((m + 2 ^ mb : Nat) : Rat) * pow2 ((e : Int) - bias - mb)
  .num (if neg then -v else v)

/-- `q` rounded to binary64, to nearest, ties to even (Python's `float(Fraction)`); `none` when
it overflows. -/
def ratToF64? (q : Rat) : Option Float :=
  if q == 0 then some 0 else
  let n := q.num.natAbs
  let d := q.den
  let ue : Int := max (flog2 (ab q)) (-1022) - 52
  let (nu, de) := if 0 ≤ ue then (n, d * 2 ^ ue.toNat) else (n * 2 ^ (-ue).toNat, d)
  let m0 := nu / de
  let r := nu % de
  let m := if 2 * r > de || (2 * r == de && m0 % 2 == 1) then m0 + 1 else m0
  let (m, ue) := if m == 2 ^ 53 then (2 ^ 52, ue + 1) else (m, ue)
  let sign : UInt64 := if q < 0 then (1 : UInt64) <<< 63 else 0
  if m < 2 ^ 52 then some (Float.ofBits (sign ||| m.toUInt64)) else
  let be := ue + 52 + 1023
  if be ≥ 2047 then none
  else some (Float.ofBits (sign ||| (be.toNat.toUInt64 <<< 52) ||| (m - 2 ^ 52).toUInt64))

/-- A binary64 value: rational when finite. -/
def f64 (x : Float) : FV := decode x.toBits

/-- A float lane as binary64, as the interpreter holds it: exact (every format here widens to
binary64), with the sign of a zero, and a NaN's sign and payload (quieted, as the hardware's
conversion does). -/
def toF64 (k : FKind) (b : UInt64) : Float :=
  let mb : UInt64 := match k with
    | .half => 10 | .bfloat => 7 | .float => 23 | .double => 52
  let eb : UInt64 := match k with
    | .half => 5 | .bfloat => 8 | .float => 8 | .double => 11
  let sign : UInt64 := ((b >>> (eb + mb)) &&& 1) <<< 63
  match decodeK k b with
  | .num q => if q == 0 then Float.ofBits sign else (ratToF64? q).getD 0
  | .inf _ => Float.ofBits (sign ||| (0x7ff0000000000000 : UInt64))
  | .nan => Float.ofBits (sign ||| (0x7ff8000000000000 : UInt64) ||| ((b &&& (((1 : UInt64) <<< mb) - 1)) <<< (52 - mb)))

/-! ## Shadows -/

/-- A shadow: an exact rational (`Fraction`, and the exact value of a finite float), a binary64
estimate (`Approx`), or a float that is not finite. -/
inductive Sh where
  | q (r : Rat)
  | ap (x : Float)
  | nf (x : Float)
  deriving Inhabited

/-- What a register's shadow is, as the Python search held it: a number, a vector of them, or
anything else (an integer, poison, undef: a value no operation computes with). -/
inductive PV where
  | num (s : Sh)
  | tup (ls : Array PV)
  | packed (ps : Array (Val × Sh))
  | bad
  deriving Inhabited

private def rawAux (fuel : Nat) (v : Val) : PV :=
  match fuel with
  | 0 => .bad
  | fuel + 1 =>
    match v with
    | .flt k b => match decodeK k b with
      | .num q => .num (.q q)
      | _ => .num (.nf (toF64 k b))
    | .vec es => .tup (es.map (rawAux fuel))
    | _ => .bad

/-- A register value as its own shadow. -/
def raw (v : Val) : PV := rawAux 10000 v

/-- A shadow's rational value (an estimate's when finite); `none` when not finite. -/
def Sh.rat : Sh → Option Rat
  | .q r => some r
  | .ap x => match f64 x with
    | .num r => some r
    | _ => none
  | .nf _ => none

/-- The value of a float lane; `none` when not finite or not a float. -/
def lanRat : Val → Option Rat
  | .flt k b => match decodeK k b with
    | .num r => some r
    | _ => none
  | _ => none

private def PV.sameAux (fuel : Nat) (p : PV) (v : Val) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    match p, v with
    | .num (.q r), .flt k b => match decodeK k b with
      | .num r' => r == r'
      | _ => false
    | .num (.ap f), .flt k b | .num (.nf f), .flt k b => f == toF64 k b
    | .tup ls, .vec es => ls.size == es.size && (ls.zip es).all fun (l, e) => l.sameAux fuel e
    | _, _ => false

/-- `s == x` in Python: a shadow equal to the register's value is no shadow. -/
def PV.same (p : PV) (v : Val) : Bool := p.sameAux 10000 v

def Sh.neg : Sh → Sh
  | .q r => .q (-r)
  | .ap x => .ap (-x)
  | .nf x => .nf (-x)

private def PV.negAux (fuel : Nat) (p : PV) : Option PV :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match p with
    | .num s => some (.num s.neg)
    | .tup ls => (ls.mapM (PV.negAux fuel)).map .tup
    | .packed _ | .bad => none

/-- `fneg` of a shadow; `none` when a lane is not a number. -/
def PV.neg (p : PV) : Option PV := p.negAux 10000

/-- The operations that are rational on rationals (`nan_search_reference._EXACT`, plus `divide`). -/
def exactOps : List String := ["fadd", "fsub", "fmul", "fdiv", "divide", "fabs", "fma", "fmuladd"]

/-- Python's `math` function on a binary64 value: `none` where it raises (a NaN from a value
that is not, an infinity from a finite one). -/
def mathFn (f : Float → Float) (x : Float) : Option Float :=
  let r := f x
  if (r.isNaN && !x.isNaN) || (r.isInf && x.isFinite) then none else some r

/-- Binary math helper: `none` when finite inputs produce NaN or Inf. -/
def mathFn2 (f : Float → Float → Float) (a b : Float) : Option Float :=
  let r := f a b
  if (r.isNaN && !a.isNaN && !b.isNaN) || (r.isInf && a.isFinite && b.isFinite) then none else some r

/-- The binary64 estimate of an operation (`Approx`); `none` where Python raises. -/
def approxOp (name : String) (xs : List Float) : Option Float :=
  match name, xs with
  | "fadd", [a, b] => some (a + b)
  | "fsub", [a, b] => some (a - b)
  | "fmul", [a, b] => some (a * b)
  | "fdiv", [a, b] | "divide", [a, b] => if b == 0 then none else some (a / b)
  | "fma", [a, b, c] | "fmuladd", [a, b, c] => some (a * b + c)
  | "fabs", [a] => some a.abs
  | "sqrt", [a] => mathFn Float.sqrt a
  | "rsqrt", [a] => if a <= 0 then none else mathFn (fun t => 1.0 / Float.sqrt t) a
  | "exp", [a] => mathFn Float.exp a
  | "exp2", [a] => mathFn (Float.pow 2) a
  | "exp10", [a] => mathFn (Float.pow 10) a
  | "log", [a] => mathFn Float.log a
  | "log2", [a] => mathFn Float.log2 a
  | "log10", [a] => mathFn (fun t => Float.log t / Float.log 10.0) a
  | "sin", [a] => mathFn Float.sin a
  | "cos", [a] => mathFn Float.cos a
  | "tan", [a] => mathFn Float.tan a
  | "asin", [a] => mathFn Float.asin a
  | "acos", [a] => mathFn Float.acos a
  | "atan", [a] => mathFn Float.atan a
  | "atan2", [a, b] => mathFn2 Float.atan2 a b
  | "sinh", [a] => mathFn Float.sinh a
  | "cosh", [a] => mathFn Float.cosh a
  | "tanh", [a] => mathFn Float.tanh a
  | "pow", [a, b] => mathFn2 Float.pow a b
  | "powr", [a, b] => if a < 0 then none else mathFn2 Float.pow a b
  | _, _ => none

def bitLen (n : Nat) : Nat := if n == 0 then 0 else Nat.log2 n + 1

/-- `nan_search_reference._shadow`: exact for the rational operations on exact shadows, else a binary64
estimate; `none` where Python raises. -/
def shadowOf (name : String) (shs : List Sh) : Option Sh :=
  let anyAp := shs.any fun | .ap _ => true | _ => false
  if exactOps.contains name && !anyAp then
    let qs := shs.filterMap fun | .q r => some r | _ => none
    if qs.length != shs.length then none else     -- `Fraction` of a value that is not finite
    match Nan.opQ name qs with
    | none => none
    | some s =>
      if bitLen s.num.natAbs > maxBits || bitLen s.den > maxBits then (ratToF64? s).map .ap
      else some (.q s)
  else
    let fs := shs.mapM fun
      | .q r => ratToF64? r
      | .ap x | .nf x => some x
    (fs.bind (approxOp name)).map .ap

/-! ## Sites -/

/-- The worst crossing of a site. -/
structure Worst where
  bits : Float
  vals : Array Val
  shs : Array Sh
  x : Val
  s : Sh
  tg : Dim3
  lid : Dim3

/-- One AIR line (`nan_search_reference._Site`). -/
structure Site where
  name : String
  kind : Nan.PKind
  n : Nat := 0
  bad : Nat := 0
  cross : Nat := 0
  worst : Option Worst := none

/-- Non-tier-changing numerical instability precursor observed during a shadow-precision run:
* `"unstable-branch"`: an `fcmp` on finite operands whose computed boolean result disagreed with
  the exact shadow comparison (`fcmpRat`).
* `"overflow-precursor"`: a modelled float op whose finite operands produced a result in the top
  finite binade (`|v| ≥ 2^emax`, within 1 doubling of `±Inf`) or overflowed to `±Inf` while the
  exact shadow remained finite. -/
structure Precursor where
  line : Nat
  tag : String
  op : String
  kind : Nan.PKind
  count : Nat := 1
  tg : Dim3
  lid : Dim3
  detail : String

/-- Maximum distinct `(line, tag)` precursor records kept per run. -/
def maxPrecursors : Nat := 64

structure G where
  /-- `k` per format: `bits`, else `p / 2`. -/
  bits : Option Nat
  sites : Std.HashMap Nat Site := {}
  /-- Per-collective 32-lane inputs `(A, B, C)` as `(Val × Sh)` pairs for exact rational 8×8
  `simdgroup_matrix` MMA. -/
  mma : Std.HashMap (Array Nat) (Array (Option (Array (Array (Val × Sh))))) := {}
  /-- Non-tier-changing precursor diagnostic tags (`"unstable-branch"`, `"overflow-precursor"`). -/
  precursors : Std.HashMap (Nat × String) Precursor := {}

/-- Per-thread shadow state: register shadow frames and collective invocation counters. -/
structure ST where
  fs : Frames PV := [{}]
  runs : Std.HashMap Nat Nat := {}
  deriving Inhabited

def G.k (g : G) (kd : Nan.PKind) : Nat := g.bits.getD (kd.p / 2)

def pkind : FKind → Option Nan.PKind
  | .float => some .float | .half => some .half | .bfloat => some .bfloat | .double => none

/-- `nan_search_reference.lost` with Python's rounding: `log₂` of the exact ulp distance (rounded once to
binary64), plus one, in `[0, p]`. -/
def lostF (kd : Nan.PKind) (x s : Option Rat) : Float :=
  match x, s with
  | some x, some s =>
    if Nan.noLoss kd x s then 0 else
    let ulps := ab (x - s) / pow2 (Nan.ulpExp kd s - kd.p + 1)
    if ulps < 1 / 2 then 0 else
    let v := (ratToF64?  ulps).elim (1 / 0) Float.log2 + 1
    if v < kd.p.toFloat then v else kd.p.toFloat
  | _, _ => 0

/-- Exponent of the top finite binade `[2^emax, maxFin]` for format `kd`. -/
def emaxOf : Nan.PKind → Int
  | .float => 127 | .half => 15 | .bfloat => 127

/-- True when `|q|` lies in or above the format's top finite binade (`|q| ≥ 2^emax`, within one
doubling of overflow to `±Inf`). -/
def nearOvf (kd : Nan.PKind) (q : Rat) : Bool := decide (pow2 (emaxOf kd) ≤ ab q)

/-- True when scalar float value `v` encodes `±Inf`. -/
def isInfVal : Val → Bool
  | .flt k b => match decodeK k b with
    | .inf _ => true
    | _ => false
  | _ => false

/-- Returns `some neg` when scalar float `v` encodes `±Inf` (`neg = true` for `-Inf`). -/
def infSign : Val → Option Bool
  | .flt k b => match decodeK k b with
    | .inf neg => some neg
    | _ => none
  | _ => none

/-- True when scalar float value `v` encodes `NaN`. -/
def isNaNVal : Val → Bool
  | .flt k b => match decodeK k b with
    | .nan => true
    | _ => false
  | _ => false

/-- True when scalar float value `v` is a non-zero subnormal (`e == 0 && m != 0`). -/
def isSubnormalVal : Val → Bool
  | .flt k b =>
    let (eb, mb) : Nat × Nat := match k with
      | .half => (5, 10) | .bfloat => (8, 7) | .float => (8, 23) | .double => (11, 52)
    let e := (b >>> mb.toUInt64).toNat % 2 ^ eb
    let m := b.toNat % 2 ^ mb
    e == 0 && m != 0
  | _ => false

/-- True when scalar float value `v` is zero (`±0.0`) or subnormal (`e == 0`), i.e. flushes to
`±0.0` under FTZ. -/
def isZeroOrSubnormalVal : Val → Bool
  | .flt k b =>
    let (eb, mb) : Nat × Nat := match k with
      | .half => (5, 10) | .bfloat => (8, 7) | .float => (8, 23) | .double => (11, 52)
    let e := (b >>> mb.toUInt64).toNat % 2 ^ eb
    e == 0
  | _ => false

/-- True when `fsub` cancels same-sign infinities (`+inf - (+inf)`, `-inf - (-inf)`) or `fadd`
cancels opposite-sign infinities (`+inf + (-inf)`, `-inf + (+inf)`), producing `NaN`. -/
def isInfCancel (name : String) (x : Val) (vals : Array Val) : Bool :=
  isNaNVal x &&
  match vals[0]?, vals[1]? with
  | some a, some b =>
    match infSign a, infSign b with
    | some sa, some sb =>
      (name == "fsub" && sa == sb) || (name == "fadd" && sa != sb)
    | _, _ => false
  | _, _ => false

/-- True when a division (`fdiv`/`divide`) produces `NaN` from operands that both flush to zero
under FTZ (`0/0`), with at least one operand being a non-zero subnormal. -/
def isFtzZeroDivZero (name : String) (x : Val) (vals : Array Val) : Bool :=
  (name == "fdiv" || name == "divide") && isNaNVal x &&
  match vals[0]?, vals[1]? with
  | some a, some b =>
    isZeroOrSubnormalVal a && isZeroOrSubnormalVal b &&
    (isSubnormalVal a || isSubnormalVal b)
  | _, _ => false

/-- Exact rational comparison for finite operands (no NaN). -/
def fcmpRat (p : FCmp) (a b : Rat) : Bool :=
  match p with
  | .false | .uno => false
  | .true | .ord => true
  | .oeq | .ueq => a == b
  | .one | .une => a != b
  | .olt | .ult => decide (a < b)
  | .ole | .ule => decide (a ≤ b)
  | .ogt | .ugt => decide (b < a)
  | .oge | .uge => decide (b ≤ a)

/-- True when a single `fcmp` lane on finite values `(ra, rb)` with finite shadows `(qsa, qsb)`
flipped its boolean outcome (`got` vs exact `fcmpRat pred qsa qsb`) due to rounding error. -/
def unstableBranchLane (pred : FCmp) (got : Bool) (ra rb qsa qsb : Rat) : Bool :=
  got == fcmpRat pred ra rb && got != fcmpRat pred qsa qsb

/-- Record (or increment) a non-tier-changing precursor diagnostic tag at `(line, tag)`. -/
def G.addPrecursor (g : G) (ctx : ThreadCtx) (line : Nat) (tag op : String) (kd : Nan.PKind)
    (detail : String) : G :=
  let key := (line, tag)
  match g.precursors.get? key with
  | some p => { g with precursors := g.precursors.insert key { p with count := p.count + 1 } }
  | none =>
    if g.precursors.size ≥ maxPrecursors then g
    else
      let p : Precursor := { line, tag, op, kind := kd, count := 1, tg := ctx.tg, lid := ctx.lid, detail }
      { g with precursors := g.precursors.insert key p }

/-- Record non-tier-changing `"nan-precursor"` tags for infinity cancellation
(`±inf - ±inf`, `±inf + ∓inf`) and FTZ subnormal-flush `0/0` division. -/
def recordNanPrecursors (g : G) (ctx : ThreadCtx) (line : Nat) (name : String) (kd : Nan.PKind)
    (x : Val) (vals : Array Val) : G :=
  if isInfCancel name x vals then
    g.addPrecursor ctx line "nan-precursor" name kd "inf-cancel"
  else if isFtzZeroDivZero name x vals then
    g.addPrecursor ctx line "nan-precursor" name kd "ftz-subnormal-zero-div-zero"
  else g

/-- Record a single float lane `x` against its computed shadow `s` at `line`. -/
def recordLane (g : G) (ctx : ThreadCtx) (line : Nat) (name : String) (kd : Nan.PKind) (x : Val)
    (vals : Array Val) (nums : Array Sh) (s : Sh) : G × Option PV :=
  let g := recordNanPrecursors g ctx line name kd x vals
  let allOpsFin := vals.all fun v => (lanRat v).isSome
  let g :=
    if !allOpsFin then g
    else if isInfVal x && s.rat.isSome then
      g.addPrecursor ctx line "overflow-precursor" name kd "finite-shadow-overflow"
    else match lanRat x, s.rat with
      | some rx, some sr =>
        let opsNear := vals.any fun v => match lanRat v with | some rv => nearOvf kd rv | none => false
        if !opsNear && (nearOvf kd rx || nearOvf kd sr) then
          g.addPrecursor ctx line "overflow-precursor" name kd "near-max-finite"
        else g
      | _, _ => g
  let sFin := match s with
    | .ap f => f.isFinite
    | .nf _ => false
    | .q _ => true
  if !sFin || (lanRat x).isNone then (g, some (.num s)) else
  let k := g.k kd
  let site := (g.sites.get? line).getD { name, kind := kd }
  let site := { site with n := site.n + 1 }
  let done (site : Site) : G × Option PV := ({ g with sites := g.sites.insert line site }, some (.num s))
  if !Nan.loses kd k (lanRat x) s.rat then done site else
  let site := { site with bad := site.bad + 1 }
  if (vals.zip nums).any (fun (v, t) => Nan.loses kd k (lanRat v) t.rat) then done site else
  let site := { site with cross := site.cross + 1 }
  let bits := lostF kd (lanRat x) s.rat
  let better := match site.worst with
    | none => true
    | some w => bits > w.bits
  if !better then done site else
  done { site with worst := some { bits, vals, shs := nums, x, s, tg := ctx.tg, lid := ctx.lid } }

/-- One lane of a modelled arithmetic operation at `line` (`nan_search_reference.Shadow._lane`): the
result's shadow, and the site counted. -/
def lane (g : G) (ctx : ThreadCtx) (line : Nat) (name : String) (kd : Nan.PKind) (x : Val)
    (vals : Array Val) (shs : Array PV) : G × Option PV :=
  match x with
  | .flt _ _ =>
    let nums := shs.toList.filterMap fun | .num s => some s | _ => none
    if nums.length != shs.size then (g, none) else
    match shadowOf name nums with
    | none => (recordNanPrecursors g ctx line name kd x vals, none)
    | some s => recordLane g ctx line name kd x vals nums.toArray s
  | _ => (g, none)

/-- `fma` of `llvm.fma.f32` or `air.fast_fma.f32`; `none` for a call of anything else
(`nan_search_reference._base`, extended with `divide`, `rsqrt`, transcendentals, and float-to-float
`air.convert.f.*.f.*`). -/
def base (callee : String) : Option String :=
  match callee.splitOn "." with
  | "air" :: "convert" :: "f" :: _ :: "f" :: _ => some "fpconvert"
  | p0 :: b :: _ :: _ =>
    if p0 != "air" && p0 != "llvm" then none else
    let b := if b.startsWith "fast_" then (b.drop 5).toString
      else if b.startsWith "precise_" then (b.drop 8).toString else b
    if ["sqrt", "rsqrt", "divide", "fabs", "exp", "exp2", "exp10", "log", "log2", "log10",
        "sin", "cos", "tan", "asin", "acos", "atan", "atan2", "sinh", "cosh", "tanh",
        "pow", "powr", "fma", "fmuladd"].contains b then some b else none
  | _ => none

/-- A float format of the shadow mode, scalar or vector. -/
def tyKind (t : Ty) : Option Nan.PKind :=
  match laneOf t with
  | .float k => pkind k
  | _ => none

/-- The kind of a poison value of the result type (`select`'s). -/
def pzKind : Val → Option Nan.PKind
  | .poison t => tyKind t
  | .vec es => es[0]?.bind fun
    | .poison t => tyKind t
    | _ => none
  | _ => none

/-- The modelled operation of an instruction and its result format. -/
def model : POp → Option (String × Nan.PKind)
  | .fbin op _ k _ _ => do
    let n ← match op with
      | .fadd => some "fadd" | .fsub => some "fsub" | .fmul => some "fmul" | .fdiv => some "fdiv"
      | _ => none
    pure (n, ← pkind k)
  | .fneg _ k _ => do pure ("fneg", ← pkind k)
  | .cast .fpext _ _ dst _ _ => do pure ("fpext", ← tyKind dst)
  | .cast .fptrunc _ _ dst _ _ => do pure ("fptrunc", ← tyKind dst)
  | .select _ _ _ pz => do pure ("select", ← pzKind pz)
  | .ext name rty _ => do pure (← base name, ← tyKind rty)
  | _ => none

/-- The shadow of an operand: its register's, or its own value. -/
def shOf (fs : Frames PV) (x : Opnd) (v : Val) : PV := (fs.opnd? x).getD (raw v)

/-- The shadow of a modelled operation's result, counting its lanes. -/
def modelled (g : G) (fs : Frames PV) (s : Step) (name : String) (kd : Nan.PKind) : G × Option PV :=
  let ops := opnds s.ins.op
  let shs := (ops.zip s.vals).map fun (o, v) => shOf fs o v
  let x := s.res
  match name with
  | "select" =>
    match (s.vals[0]? : Option Val), shs[1]?, shs[2]? with
    | some (.int _ c), some a, some b => (g, some (if c &&& 1 != 0 then a else b))
    | some (.vec cs), some (.tup as), some (.tup bs) =>
      if cs.size != as.size || cs.size != bs.size then (g, none) else
      let pick (i : Nat) : Option PV := match cs[i]! with
        | .int _ c => some (if c &&& 1 != 0 then as[i]! else bs[i]!)
        | _ => none
      (g, ((List.range cs.size).mapM pick).map (.tup ·.toArray))
    | _, _, _ => (g, none)
  | "fneg" => (g, shs[0]?.bind PV.neg)
  | "fpext" | "fptrunc" | "fpconvert" => (g, shs[0]?)
  | _ =>
    match x with
    | .vec xs =>
      let lanes := (List.range xs.size).foldl (fun (acc : G × Option (Array PV)) i =>
        let (g, out) := acc
        let lv := s.vals.map fun | .vec es => es.getD i default | v => v
        let ls := shs.map fun | .tup es => es.getD i .bad | _ => .bad
        let (g, r) := lane g s.ctx s.ins.line name kd xs[i]! lv ls
        (g, match out, r with
          | some a, some p => some (a.push p)
          | _, _ => none)) (g, some #[])
      (lanes.1, lanes.2.map .tup)
    | _ => lane g s.ctx s.ins.line name kd x s.vals shs

/-- Coerce a shadow to a non-exact (`Sh.ap` / `Sh.nf`) witness for non-`opQ` sites (`unpack`,
`mma`, `matmul2d`, `convolution2d`) so `Nan.Precision.site` accepts the crossing cleanly. -/
def toApWit : Sh → Sh
  | .q r => match ratToF64? r with
    | some f => .ap f
    | none => .ap (if r < 0 then -1.0 / 0.0 else 1.0 / 0.0)
  | .ap f => .ap f
  | .nf f => .nf f

/-- Pair pre-pack float operand values with their shadows so `unpack` checks operand lossiness. -/
def packPairs (v : Val) (pv : PV) : Option PV :=
  match v, pv with
  | .vec vs, .tup ss =>
    if vs.size != ss.size then none else
    let ps := (vs.zip ss).filterMap fun
      | (x@(.flt _ _), .num sh) => some (x, sh)
      | _ => none
    if ps.size == vs.size then some (.packed ps) else none
  | x@(.flt _ _), .num sh => some (.packed #[(x, sh)])
  | _, _ => none

/-- Extract 2 `(Val × Sh)` element pairs from a `simdgroup_matrix` operand (`A`, `B`, or `C`). -/
def mmaPair (v : Val) (pv : PV) : Option (Array (Val × Sh)) :=
  match v, pv with
  | .vec vs, .tup es =>
    match (vs[0]? : Option Val), (vs[1]? : Option Val),
        (es[0]? : Option PV), (es[1]? : Option PV) with
    | some v0@(.flt _ _), some v1@(.flt _ _), some (.num s0), some (.num s1) =>
      some #[(v0, s0), (v1, s1)]
    | _, _, _, _ => none
  | _, _ => none

/-- Compute exact rational (or f64 estimate) `D[r, c] = C[r, c] + ∑_k A[r, k] * B[k, c]` and the
17 operand `(Val, Sh)` pairs it depends on for one element `(r, c)` of an 8×8 `simdgroup_matrix`
MMA from the 32 lanes' recorded inputs. -/
def mmaElemShadow (lanes : Array (Option (Array (Array (Val × Sh))))) (r c : Nat) :
    Option (Sh × Array Val × Array Sh) := Id.run do
  let z : Val × Sh := (default, Sh.q 0)
  let mut matA := Array.replicate 64 z
  let mut matB := Array.replicate 64 z
  let mut matC := Array.replicate 64 z
  for l in [0:Group.SIMD] do
    let some abc := lanes.getD l none | return none
    let p0 := Group.fragAt l
    for e in [0:2] do
      matA := matA.set! (p0 + e) (abc[0]![e]!)
      matB := matB.set! (p0 + e) (abc[1]![e]!)
      matC := matC.set! (p0 + e) (abc[2]![e]!)
  let (cVal, cSh) := matC[r * 8 + c]!
  let mut acc : Sh := cSh
  let mut vals : Array Val := #[cVal]
  let mut shs : Array Sh := #[cSh]
  for k in [0:8] do
    let (aVal, aSh) := matA[r * 8 + k]!
    let (bVal, bSh) := matB[k * 8 + c]!
    vals := (vals.push aVal).push bVal
    shs := (shs.push aSh).push bSh
    let some prod := shadowOf "fmul" [aSh, bSh] | return none
    let some nxt := shadowOf "fadd" [acc, prod] | return none
    acc := nxt
  return some (acc, vals, shs)

/-- Flatten scalar float lanes out of a read `Val` (scalars or vectors). -/
private def flatFloats : Nat → Val → Array Val
  | 0, _ => #[]
  | _ + 1, v@(.flt _ _) => #[v]
  | n + 1, .vec es => es.foldl (fun acc e => acc ++ flatFloats n e) #[]
  | _ + 1, _ => #[]

/-- Exact shadow of a scalar float value read from memory. -/
private def rawSh : Val → Sh
  | .flt k b => match decodeK k b with
    | .num q => .q q
    | _ => .nf (toF64 k b)
  | _ => .nf 0.0

/-- Check whether an `fcmp` instruction's computed result disagreed with the exact shadow
comparison on finite operands, tagging `"unstable-branch"` without altering any site or tier. -/
def checkUnstableBranch (g : G) (fs : Frames PV) (s : Step) (pred : FCmp) (k : FKind) : G :=
  if s.ev || s.ins.dst == 0 then g else
  match pkind k with
  | none => g
  | some kd =>
    let ops := opnds s.ins.op
    let shs := (ops.zip s.vals).map fun (o, v) => shOf fs o v
    let checkLane (g : G) (resV aV bV : Val) (aS bS : PV) : G :=
      match resV, lanRat aV, lanRat bV, aS, bS with
      | .int _ b, some ra, some rb, .num sa, .num sb =>
        match sa.rat, sb.rat with
        | some qsa, some qsb =>
          let got := (b &&& 1) != 0
          if unstableBranchLane pred got ra rb qsa qsb then
            g.addPrecursor s.ctx s.ins.line "unstable-branch" "fcmp" kd
              (if got then "computed-true-exact-false" else "computed-false-exact-true")
          else g
        | _, _ => g
      | _, _, _, _, _ => g
    match s.res, (s.vals[0]? : Option Val), (s.vals[1]? : Option Val),
        (shs[0]? : Option PV), (shs[1]? : Option PV) with
    | .vec rs, some (.vec as_), some (.vec bs_), some (.tup aSs), some (.tup bSs) =>
      (List.range rs.size).foldl (fun g i =>
        checkLane g rs[i]! (as_.getD i default) (bs_.getD i default)
          (aSs.getD i .bad) (bSs.getD i .bad)) g
    | r, some aV, some bV, some aS, some bS => checkLane g r aV bV aS bS
    | _, _, _, _, _ => g

/-- The observer: register shadows per frame, sites for the run (including FP8/FP4 pack/unpack,
`simdgroup_matrix` MMA, and Metal 4 `matmul2d`/`convolution2d`). -/
def obs : Obs ST G where
  init := {}
  step g st s :=
    let fs := st.fs
    let ops := opnds s.ins.op
    let fs := fs.track s (s.vals.map fun _ => none) none
    -- Record `"unstable-branch"` precursor when a finite `fcmp` flips vs its exact shadow.
    let g := match s.ins.op with
      | .fcmp pred _ k _ _ => checkUnstableBranch g st.fs s pred k
      | _ => g
    -- Record per-lane input shadows for `simdgroup_matrix_8x8_multiply_accumulate` collectives.
    let (g, runs) := match s.ins.op with
      | .sync (.simd op _) _ _ _ =>
        if op.startsWith "air.simdgroup_matrix_8x8_multiply_accumulate" then
          let n := st.runs.getD s.ins.line 0
          let k := #[s.ctx.tg.x, s.ctx.tg.y, s.ctx.tg.z, s.ctx.tidx / max s.ctx.simdWidth 1,
            s.ins.line, n]
          let laneIdx := s.ctx.tidx % max s.ctx.simdWidth 1
          let shs := (ops.zip s.vals).map fun (o, v) => shOf st.fs o v
          let entry : Option (Array (Array (Val × Sh))) := do
            let a ← mmaPair (s.vals.getD 0 default) (shs.getD 0 .bad)
            let b ← mmaPair (s.vals.getD 1 default) (shs.getD 1 .bad)
            let c ← mmaPair (s.vals.getD 2 default) (shs.getD 2 .bad)
            pure #[a, b, c]
          let arr := (g.mma.getD k (Array.replicate Group.SIMD none)).set! laneIdx entry
          ({ g with mma := g.mma.insert k arr }, st.runs.insert s.ins.line (n + 1))
        else (g, st.runs)
      | _ => (g, st.runs)
    if s.ins.dst == 0 || s.ins.op matches .call .. then (g, { fs, runs }) else
    -- Handle FP8/FP4 packed numeric `pack`/`unpack` quantization precision tracking.
    match s.ins.op with
    | .ext name rty _ =>
      match PackedFloat.packedOpInfo? name with
      | some (true, _, _) =>
        -- `pack`: preserve pre-quantization float values and shadows on the packed integer register
        let sh := if !s.ev && !(s.res matches .undef .label) then
            ops[0]?.bind fun o => s.vals[0]?.bind fun v => packPairs v (shOf st.fs o v)
          else none
        (g, { fs := fs.set s.ins.dst sh, runs })
      | some (false, _, _) =>
        -- `unpack`: compare quantized float result against pre-pack `(Val, Sh)` (if carried)
        match tyKind rty, s.res, ops[0]?.bind st.fs.opnd? with
        | some kd, .vec xs, some (.packed ps) =>
          if s.ev || ps.size != xs.size then (g, { fs := fs.set s.ins.dst none, runs }) else
          let (g', out) := (List.range xs.size).foldl (fun (acc : G × Array PV) i =>
            let (g, out) := acc
            let (vIn, sh) := ps[i]!
            let (g, _) := recordLane g s.ctx s.ins.line "unpack" kd xs[i]! #[vIn] #[sh] (toApWit sh)
            (g, out.push (PV.num sh))) (g, #[])
          let sh := (some (PV.tup out)).bind fun (p : PV) => if p.same s.res then none else some p
          (g', { fs := fs.set s.ins.dst sh, runs })
        | some kd, x@(.flt _ _), some (.packed ps) =>
          if s.ev || ps.size != 1 then (g, { fs := fs.set s.ins.dst none, runs }) else
          let (vIn, sh) := ps[0]!
          let (g', _) := recordLane g s.ctx s.ins.line "unpack" kd x #[vIn] #[sh] (toApWit sh)
          let p := PV.num sh
          let sh' := if p.same s.res then none else some p
          (g', { fs := fs.set s.ins.dst sh', runs })
        | _, _, _ => (g, { fs := fs.set s.ins.dst none, runs })
      | none =>
        match model s.ins.op with
        | some (mname, kd) =>
          if s.ev || s.res matches .undef .label then (g, { fs := fs.set s.ins.dst none, runs }) else
          let (g, sh) := modelled g st.fs s mname kd
          let sh := sh.bind fun p => if p.same s.res then none else some p
          (g, { fs := fs.set s.ins.dst sh, runs })
        | none => (g, { fs := fs.set s.ins.dst none, runs })
    | _ =>
      match model s.ins.op with
      | some (name, kd) =>
        if s.ev || s.res matches .undef .label then (g, { fs := fs.set s.ins.dst none, runs }) else
        let (g, sh) := modelled g st.fs s name kd
        let sh := sh.bind fun p => if p.same s.res then none else some p
        (g, { fs := fs.set s.ins.dst sh, runs })
      | none => (g, { fs := fs.set s.ins.dst none, runs })
  collResult g st s res :=
    match s.ins.op with
    | .sync (.simd op _) rty _ _ =>
      if op.startsWith "air.simdgroup_matrix_8x8_multiply_accumulate" then
        match tyKind rty, res with
        | some kd, .vec xs =>
          let n := (st.runs.getD s.ins.line 1) - 1
          let k := #[s.ctx.tg.x, s.ctx.tg.y, s.ctx.tg.z, s.ctx.tidx / max s.ctx.simdWidth 1,
            s.ins.line, n]
          match g.mma.get? k with
          | some lanes =>
            let p0 := Group.fragAt (s.ctx.tidx % max s.ctx.simdWidth 1)
            let (g', shs) := (List.range (min 2 xs.size)).foldl (fun (acc : G × Array PV) e =>
              let (g, out) := acc
              let pos := p0 + e
              match mmaElemShadow lanes (pos / 8) (pos % 8) with
              | some (sh, inVals, inShs) =>
                let (g, _) := recordLane g s.ctx s.ins.line "mma" kd xs[e]! inVals inShs (toApWit sh)
                (g, out.push (PV.num sh))
              | none => (g, out.push (raw xs[e]!))) (g, #[])
            let tail := (List.range (xs.size - min 2 xs.size)).foldl
              (fun acc i => acc.push (raw xs[i + 2]!)) shs
            let sh := (some (PV.tup tail)).bind fun (p : PV) => if p.same res then none else some p
            (g', { st with fs := if s.ins.dst != 0 then st.fs.set s.ins.dst sh else st.fs })
          | none => (g, st)
        | _, _ => (g, st)
      else (g, st)
    | _ => (g, st)
  tensorResult g st s name reads pairs dstFk _readTainted :=
    match dstFk >>= pkind with
    | some kd =>
      let opName := if name.startsWith Tensor.CONV then "convolution2d" else "matmul2d"
      let inVals := reads.foldl (fun acc v => acc ++ flatFloats 16 v) #[]
      let witVals :=
        if inVals.size ≤ 64 then inVals
        else
          let head := inVals.extract 0 62
          let acc := match inVals.find? fun v => (lanRat v).isNone with
            | some v => head.push v
            | none => head
          match inVals.find? fun v => match lanRat v with | some rv => nearOvf kd rv | none => false with
            | some v => acc.push v
            | none => acc
      let witShs := witVals.map rawSh
      let g' := pairs.foldl (fun g (v, refF) =>
        (recordLane g s.ctx s.ins.line opName kd v witVals witShs (.ap refF)).1) g
      (g', st)
    | none => (g, st)

/-! ## Output -/

def dimJ (d : Dim3) : Json := Json.arr #[d.x, d.y, d.z]

def f64Bits (v : Val) : Json :=
  match v with
  | .flt k b => (toF64 k b).toBits.toNat
  | _ => .null

def shJson : Sh → Json
  | .q r => Json.arr #[r.num, r.den]
  | .ap x | .nf x => x.toBits.toNat

def kindStr : Nan.PKind → String
  | .float => "float" | .half => "half" | .bfloat => "bfloat"

/-- The sites by line, each as nancheck's `site` request with its line and the worst crossing's
thread. -/
def G.json (g : G) : Json :=
  let sites := g.sites.toArray.qsort (·.1 < ·.1)
  Json.arr (sites.map fun (line, st) =>
    Json.mkObj [("line", line), ("name", st.name), ("kind", kindStr st.kind), ("k", g.k st.kind),
      ("n", st.n), ("bad", st.bad), ("cross", st.cross),
      ("worst", match st.worst with
        | none => .null
        | some w => Json.mkObj [("vals", Json.arr (w.vals.map f64Bits)),
            ("shs", Json.arr (w.shs.map shJson)), ("x", f64Bits w.x), ("s", shJson w.s),
            ("thread", Json.arr #[dimJ w.tg, dimJ w.lid])])])

/-- Non-tier-changing precursor diagnostic tags sorted by `(line, tag)`. -/
def G.precursorsJson (g : G) : Json :=
  let ps := g.precursors.toArray.qsort fun a b =>
    a.1.1 < b.1.1 || (a.1.1 == b.1.1 && a.1.2 < b.1.2)
  Json.arr (ps.map fun (_, p) =>
    Json.mkObj [("line", p.line), ("tag", p.tag), ("op", p.op), ("kind", kindStr p.kind),
      ("count", p.count), ("thread", Json.arr #[dimJ p.tg, dimJ p.lid]), ("detail", p.detail)])

/-! ## Precursor tag soundness -/

/-- Exact operands (no shadow divergence) never trigger `"unstable-branch"`. -/
theorem unstableBranchLane_exact_false (pred : FCmp) (got : Bool) (a b : Rat) :
    unstableBranchLane pred got a b a b = false := by
  unfold unstableBranchLane
  cases got <;> cases fcmpRat pred a b <;> rfl

/-- `nearOvf` holds iff `|q| ≥ 2^(emaxOf kd)`. -/
theorem nearOvf_iff (kd : Nan.PKind) (q : Rat) :
    nearOvf kd q = true ↔ pow2 (emaxOf kd) ≤ ab q := by
  simp [nearOvf]

/-- `-inf - (-inf) -> NaN` triggers `isInfCancel`. -/
theorem isInfCancel_fsub_neg_inf :
    isInfCancel "fsub" (.flt .float 0x7fc00000) #[.flt .float 0xff800000, .flt .float 0xff800000] = true := by
  decide

/-- `+inf + (-inf) -> NaN` triggers `isInfCancel`. -/
theorem isInfCancel_fadd_opp_inf :
    isInfCancel "fadd" (.flt .float 0x7fc00000) #[.flt .float 0x7f800000, .flt .float 0xff800000] = true := by
  decide

/-- `fdiv` of two non-zero subnormals flushing to `0/0 = NaN` triggers `isFtzZeroDivZero`. -/
theorem isFtzZeroDivZero_subnormal_true :
    isFtzZeroDivZero "fdiv" (.flt .float 0x7fc00000) #[.flt .float 0x00000001, .flt .float 0x00000001] = true := by
  decide

/-- Plain `0.0 / 0.0 -> NaN` (no subnormal operand) does not trigger `isFtzZeroDivZero`. -/
theorem isFtzZeroDivZero_zero_zero_false :
    isFtzZeroDivZero "fdiv" (.flt .float 0x7fc00000) #[.flt .float 0x00000000, .flt .float 0x00000000] = false := by
  decide

end AIRLean.Nan.ShadowRun
