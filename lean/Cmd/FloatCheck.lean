import AIRLean.Sem.Float

namespace AIRLean.Cmd.FloatCheck

/-!
# `floatcheck`: differential driver of the float semantics

Batch mode (stdin to stdout, one answer line per question line; numbers in hex; `K` is `half`,
`bfloat`, `float` or `double`; `FTZ` is 0 or 1; answers are `HEX` or `HEX A` for an approximate
value, `P` for poison, `U` for no model):

```
bin fadd|fsub|fmul|fdiv|frem K FTZ A B      fcmp PRED K FTZ A B        fneg K A
fpext K KO FTZ A     fptrunc K KO FTZ A     cvtff K KO FTZ A       itof s|u W KO A
fptoi s|u W K A      fsat s|u W K FTZ A     air FAM K FTZ ARGS...      llvm BASE K FTZ ARGS...
class air FAM K      class llvm BASE        class rcp fdiv|frem FLAG,... K
```

`floatcheck --self N SEED` compares the IEEE core of `Sem.Float` with `Sem.FloatSpec`: every
16-bit input of the unary operations and conversions, and N random and edge operand tuples per
binary operation and format; it prints the mismatches and exits 1 if there is one.
-/

open AIRLean.IR (FKind FCmp fkind? fcmp?)
open AIRLean.Sem
open AIRLean.Sem.Float

def parseHex (s : String) : Option UInt64 :=
  if s.isEmpty then none else
  s.foldl (fun acc c => acc.bind fun v =>
    if '0' ≤ c && c ≤ '9' then some (v * 16 + (c.toNat - '0'.toNat).toUInt64)
    else if 'a' ≤ c && c ≤ 'f' then some (v * 16 + (c.toNat - 'a'.toNat + 10).toUInt64)
    else if 'A' ≤ c && c ≤ 'F' then some (v * 16 + (c.toNat - 'A'.toNat + 10).toUInt64)
    else none) (some 0)

def parseFtz : String → Option Bool
  | "0" => some false
  | "1" => some true
  | _ => none

def parseSigned : String → Option Bool
  | "u" => some false
  | "s" => some true
  | _ => none

def hex (v : UInt64) : String := String.ofList (Nat.toDigits 16 v.toNat)

def parseBin : String → Option FBin
  | "fadd" => some .add | "fsub" => some .sub | "fmul" => some .mul | "fdiv" => some .div
  | "frem" => some .rem | _ => none

def res (r : FRes) : String := hex r.bits ++ (if r.approx then " A" else "")
def b01 (b : Bool) : String := if b then "1" else "0"

def answer (ws : List String) : Option String := do
  match ws with
  | ["bin", op, k, z, a, b] =>
    return res (binop (← parseBin op) (← fkind? k) (← parseFtz z) (← parseHex a) (← parseHex b))
  | ["fcmp", p, k, z, a, b] =>
    return b01 (fcmp (← fcmp? p) (← fkind? k) (← parseFtz z) (← parseHex a) (← parseHex b))
  | ["fneg", k, a] => return hex (fneg (← fkind? k) (← parseHex a))
  | ["fpext", k, ko, z, a] => return hex (fpext (← fkind? k) (← fkind? ko) (← parseFtz z) (← parseHex a))
  | ["fptrunc", k, ko, z, a] =>
    return hex (fptrunc (← fkind? k) (← fkind? ko) (← parseFtz z) (← parseHex a))
  | ["cvtff", k, ko, z, a] =>
    return res (convertF (← fkind? k) (← fkind? ko) (← parseFtz z) (← parseHex a))
  | ["itof", s, w, ko, a] => return res (itof (← parseSigned s) (← w.toNat?) (← fkind? ko) (← parseHex a))
  | ["fptoi", s, w, k, a] =>
    return match fptoi (← parseSigned s) (← w.toNat?) (← fkind? k) (← parseHex a) with
      | some v => hex v
      | none => "P"
  | ["fsat", s, w, k, z, a] => return hex (fsat (← parseSigned s) (← w.toNat?) (← fkind? k) (← parseFtz z) (← parseHex a))
  | ["class", "air", fam, k] => return b01 (exactAir fam (← fkind? k))
  | ["class", "llvm", base] => return b01 (exactLlvm base)
  | ["class", "rcp", op, flags, k] =>
    return b01 (rcpDivision (← parseBin op) ((flags.splitOn ",").filter (· != "-")) (← fkind? k))
  | "air" :: fam :: k :: z :: args =>
    let ftz ← parseFtz z
    let xs ← args.mapM parseHex
    return match airFloat fam (← fkind? k) ftz xs.toArray with
      | some r => res r
      | none => "U"
  | "llvm" :: base :: k :: z :: args =>
    let ftz ← parseFtz z
    let xs ← args.mapM parseHex
    return match llvmFloat base (← fkind? k) ftz xs.toArray with
      | some r => res r
      | none => "U"
  | _ => none

/-! ## Self check: the IEEE core against the specification -/

def kinds16 : List FKind := [.half, .bfloat]
def allKinds : List FKind := [.half, .bfloat, .float, .double]
def coreKinds : List FKind := [.half, .bfloat, .float]

structure Rng where
  s : UInt64

def Rng.next (r : Rng) : UInt64 × Rng :=
  let x := r.s ^^^ (r.s <<< 13)
  let x := x ^^^ (x >>> 7)
  let x := x ^^^ (x <<< 17)
  (x, ⟨x⟩)

def width (k : FKind) : UInt64 := k.bits.toUInt64

/-- Edge values of a format: zeros, denormals, normals near the ends, ones, infinities, NaNs. -/
def edges (k : FKind) : Array UInt64 :=
  let s := signBit k
  let base : List UInt64 := [0, 1, 2, 3, fracMask k, fracMask k - 1, fracMask k + 1, fracMask k + 2,
    one k, one k + 1, one k - 1, one k + (fracMask k + 1) / 2, one k + (fracMask k + 1),
    infBits k - 1, infBits k - fracMask k - 1, infBits k, qnan k, infBits k + 1, qnan k + 1]
  (base ++ base.map (· ||| s)).toArray

/-- A random operand: random bits, an edge value, or a value near `near` (cancellations, ties). -/
def pick (k : FKind) (near : UInt64) (r : Rng) : UInt64 × Rng :=
  let (x, r) := r.next
  let (y, r) := r.next
  let m := mask k.bits
  let v := match x % 8 with
    | 0 => (edges k)[(y % (edges k).size.toUInt64).toNat]!
    | 1 | 2 => (near + (y % 64) - 32) &&& m
    | 3 => (near ^^^ signBit k) + (y % 8) - 4
    | 4 => (near &&& ~~~(fracMask k)) ||| (y &&& fracMask k)
    | _ => y &&& m
  (v &&& m, r)

def report (name : String) (k : FKind) (args : List UInt64) (got want : String) : IO Unit :=
  IO.println s!"MISMATCH {name} {repr k} {args.map hex}: exec {got} spec {want}"

def optInt : Option Int → String
  | some v => toString v
  | none => "none"

def selfCheck (n : Nat) (seed : UInt64) : IO Nat := do
  let mut bad := 0
  let mut count := 0
  -- every 16-bit input of the unary operations and conversions
  for k in kinds16 do
    for i in [0:65536] do
      let a := i.toUInt64
      count := count + 1
      if sqrtR k (roundE k) a != FloatSpec.sqrt k a then
        bad := bad + 1; report "sqrt" k [a] (hex (sqrtR k (roundE k) a)) (hex (FloatSpec.sqrt k a))
      for ko in allKinds do
        if cvtR k ko (roundE ko) a != FloatSpec.cvt k ko a then
          bad := bad + 1
          report s!"cvt to {repr ko}" k [a] (hex (cvtR k ko (roundE ko) a)) (hex (FloatSpec.cvt k ko a))
      if truncI k a != FloatSpec.trunc k a then
        bad := bad + 1; report "trunc" k [a] (optInt (truncI k a)) (optInt (FloatSpec.trunc k a))
  -- random operands
  let mut r : Rng := ⟨seed ||| 1⟩
  for k in coreKinds do
    for _ in [0:n] do
      let (a, r1) := r.next
      let a := a &&& mask k.bits
      let (b, r2) := pick k a r1
      let (c, r3) := pick k (if (b &&& 1) == 0 then a else b) r2
      r := r3
      count := count + 1
      for op in [FBin.add, .sub, .mul, .div, .rem] do
        let x := ieeeBin op k (roundE k) a b
        let y := specBin op k a b
        if x != y then bad := bad + 1; report (repr op).pretty k [a, b] (hex x) (hex y)
      let x := fmaR k (roundE k) a b c
      let y := FloatSpec.fma k a b c
      if x != y then bad := bad + 1; report "fma" k [a, b, c] (hex x) (hex y)
      if k == .float then
        if sqrtR k (roundE k) a != FloatSpec.sqrt k a then
          bad := bad + 1; report "sqrt" k [a] (hex (sqrtR k (roundE k) a)) (hex (FloatSpec.sqrt k a))
        for ko in allKinds do
          if cvtR k ko (roundE ko) a != FloatSpec.cvt k ko a then
            bad := bad + 1
            report s!"cvt to {repr ko}" k [a] (hex (cvtR k ko (roundE ko) a)) (hex (FloatSpec.cvt k ko a))
        if truncI k a != FloatSpec.trunc k a then
          bad := bad + 1; report "trunc" k [a] (optInt (truncI k a)) (optInt (FloatSpec.trunc k a))
  -- binary64 to the narrow formats, and integers to every format
  for _ in [0:n] do
    let (a, r1) := r.next
    let (sh, r2) := r1.next
    r := r2
    let i := a >>> (sh % 64)
    for ko in allKinds do
      if cvtR .double ko (roundE ko) a != FloatSpec.cvt .double ko a then
        bad := bad + 1
        report s!"cvt to {repr ko}" .double [a] (hex (cvtR .double ko (roundE ko) a)) (hex (FloatSpec.cvt .double ko a))
      for ng in [false, true] do
        let x := ofIntR (roundE ko) ng i
        let y := FloatSpec.ofInt ko (if ng then -(i.toNat : Int) else i.toNat)
        if x != y then bad := bad + 1; report s!"ofInt neg={ng}" ko [i] (hex x) (hex y)
  IO.println s!"self check: {count} cases, {bad} mismatches"
  return bad

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--self", n, seed] =>
    match n.toNat?, seed.toNat? with
    | some nVal, some sVal =>
      let bad ← selfCheck nVal sVal.toUInt64
      return if bad == 0 then 0 else 1
    | _, _ =>
      IO.eprintln "usage: floatcheck --self N SEED"
      return 2
  | [] =>
    let stdin ← IO.getStdin
    let stdout ← IO.getStdout
    repeat
      let line ← stdin.getLine
      if line.isEmpty then break
      let ws := (line.trimAscii.toString.splitOn " ").filter (· != "")
      if ws.isEmpty then continue
      stdout.putStrLn ((answer ws).getD s!"ERR {line.trimAscii}")
      stdout.flush
    return 0
  | _ =>
    IO.eprintln "usage: floatcheck  (questions on stdin)  |  floatcheck --self N SEED"
    return 2

end AIRLean.Cmd.FloatCheck
