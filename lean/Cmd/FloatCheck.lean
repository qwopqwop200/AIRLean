import AIRLean.Sem.Float
import Cmd.JsonRpc

namespace AIRLean.Cmd.FloatCheck

/-! `floatcheck`: batch differential driver of `AIRLean.Sem.Float` (stdin→stdout) and
`floatcheck --self N SEED` comparing `Sem.Float` with `Sem.FloatSpec`. -/

open AIRLean.IR (FKind FCmp fkind? fcmp?)
open AIRLean.Sem AIRLean.Sem.Float AIRLean.Cmd.JsonRpc

def parseHex (s : String) : Option UInt64 :=
  if s.isEmpty then none else
  s.foldl (fun acc c => acc.bind fun v =>
    let d? := if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
      else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
      else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
      else none
    d?.map fun d => v * 16 + d.toUInt64) (some 0)

private def parseBool2 (f t s : String) : Option Bool :=
  if s == f then some false else if s == t then some true else none

def parseFtz : String → Option Bool := parseBool2 "0" "1"
def parseSigned : String → Option Bool := parseBool2 "u" "s"
def hex (v : UInt64) : String := String.ofList (Nat.toDigits 16 v.toNat)

def parseBin : String → Option FBin
  | "fadd" => some .add | "fsub" => some .sub | "fmul" => some .mul | "fdiv" => some .div
  | "frem" => some .rem | _ => none

def res (r : FRes) : String := hex r.bits ++ (if r.approx then " A" else "")
def b01 (b : Bool) : String := if b then "1" else "0"

def answer (ws : List String) : Option String := do
  let vecCall (fn : String → FKind → Bool → Array UInt64 → Option FRes) (name k z : String) (args : List String) := do
    return (fn name (← fkind? k) (← parseFtz z) (← args.mapM parseHex).toArray |>.map res).getD "U"
  match ws with
  | ["bin", op, k, z, a, b] => return res (binop (← parseBin op) (← fkind? k) (← parseFtz z) (← parseHex a) (← parseHex b))
  | ["fcmp", p, k, z, a, b] => return b01 (fcmp (← fcmp? p) (← fkind? k) (← parseFtz z) (← parseHex a) (← parseHex b))
  | ["fneg", k, a] => return hex (fneg (← fkind? k) (← parseHex a))
  | ["fpext", k, ko, z, a] => return hex (fpext (← fkind? k) (← fkind? ko) (← parseFtz z) (← parseHex a))
  | ["fptrunc", k, ko, z, a] => return hex (fptrunc (← fkind? k) (← fkind? ko) (← parseFtz z) (← parseHex a))
  | ["cvtff", k, ko, z, a] => return res (convertF (← fkind? k) (← fkind? ko) (← parseFtz z) (← parseHex a))
  | ["itof", s, w, ko, a] => return res (itof (← parseSigned s) (← w.toNat?) (← fkind? ko) (← parseHex a))
  | ["fptoi", s, w, k, a] => return (fptoi (← parseSigned s) (← w.toNat?) (← fkind? k) (← parseHex a) |>.map hex).getD "P"
  | ["fsat", s, w, k, z, a] => return hex (fsat (← parseSigned s) (← w.toNat?) (← fkind? k) (← parseFtz z) (← parseHex a))
  | ["class", "air", fam, k] => return b01 (exactAir fam (← fkind? k))
  | ["class", "llvm", base] => return b01 (exactLlvm base)
  | ["class", "rcp", op, flags, k] => return b01 (rcpDivision (← parseBin op) ((flags.splitOn ",").filter (· != "-")) (← fkind? k))
  | "air" :: fam :: k :: z :: args => vecCall airFloat fam k z args
  | "llvm" :: base :: k :: z :: args => vecCall llvmFloat base k z args
  | _ => none

def kinds16 : List FKind := [.half, .bfloat]
def allKinds : List FKind := [.half, .bfloat, .float, .double]
def coreKinds : List FKind := [.half, .bfloat, .float]

structure Rng where s : UInt64

def Rng.next (r : Rng) : UInt64 × Rng :=
  let x := r.s ^^^ (r.s <<< 13)
  let x := x ^^^ (x >>> 7)
  let x := x ^^^ (x <<< 17)
  (x, ⟨x⟩)

def edges (k : FKind) : Array UInt64 :=
  let (s, fm, o, inf, qn) := (signBit k, fracMask k, one k, infBits k, qnan k)
  let base : List UInt64 := [0, 1, 2, 3, fm, fm - 1, fm + 1, fm + 2, o, o + 1, o - 1, o + (fm + 1) / 2,
    o + (fm + 1), inf - 1, inf - fm - 1, inf, qn, inf + 1, qn + 1]
  (base ++ base.map (· ||| s)).toArray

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

def optInt : Option Int → String | some v => toString v | none => "none"

def selfCheck (n : Nat) (seed : UInt64) : IO Nat := do
  let bad ← IO.mkRef 0
  let mut count := 0
  let checkEq {α} [BEq α] (fmt : α → String) (name : String) (k : FKind) (args : List UInt64) (x y : α) : IO Unit := do
    if x != y then bad.modify (· + 1); report name k args (fmt x) (fmt y)
  let checkCvt (k ko : FKind) (a : UInt64) : IO Unit :=
    checkEq hex s!"cvt to {repr ko}" k [a] (cvtR k ko (roundE ko) a) (FloatSpec.cvt k ko a)
  let checkUnary (k : FKind) (a : UInt64) : IO Unit := do
    checkEq hex "sqrt" k [a] (sqrtR k (roundE k) a) (FloatSpec.sqrt k a)
    for ko in allKinds do checkCvt k ko a
    checkEq optInt "trunc" k [a] (truncI k a) (FloatSpec.trunc k a)
  for k in kinds16 do
    for i in [0:65536] do
      count := count + 1
      checkUnary k i.toUInt64
  let mut r : Rng := ⟨seed ||| 1⟩
  for k in coreKinds do
    for _ in [0:n] do
      let (a, r1) := r.next
      let a := a &&& mask k.bits
      let (b, r2) := pick k a r1
      let (c, r3) := pick k (if (b &&& 1) == 0 then a else b) r2
      r := r3; count := count + 1
      for op in [FBin.add, .sub, .mul, .div, .rem] do
        checkEq hex (repr op).pretty k [a, b] (ieeeBin op k (roundE k) a b) (specBin op k a b)
      checkEq hex "fma" k [a, b, c] (fmaR k (roundE k) a b c) (FloatSpec.fma k a b c)
      if k == .float then checkUnary k a
  for _ in [0:n] do
    let (a, r1) := r.next
    let (sh, r2) := r1.next
    r := r2
    let i := a >>> (sh % 64)
    for ko in allKinds do
      checkCvt .double ko a
      for ng in [false, true] do
        checkEq hex s!"ofInt neg={ng}" ko [i] (ofIntR (roundE ko) ng i) (FloatSpec.ofInt ko (if ng then -(i.toNat : Int) else i.toNat))
  let badN ← bad.get
  IO.println s!"self check: {count} cases, {badN} mismatches"
  return badN

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--self", n, seed] => match n.toNat?, seed.toNat? with
    | some nVal, some sVal => return if (← selfCheck nVal sVal.toUInt64) == 0 then 0 else 1
    | _, _ => IO.eprintln "usage: floatcheck --self N SEED"; return 2
  | [] => runLinesIO fun line => pure (some ((answer (splitWords line)).getD s!"ERR {line}"))
  | _ => IO.eprintln "usage: floatcheck  (questions on stdin)  |  floatcheck --self N SEED"; return 2

end AIRLean.Cmd.FloatCheck
