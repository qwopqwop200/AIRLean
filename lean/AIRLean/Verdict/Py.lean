import AIRLean.JsonUtil

/-! # JSON value helpers for verdict rules (`AIRLean.Verdict`) -/

namespace AIRLean.Verdict
open Lean

/-- Dynamic truthiness on JSON values (`null`, `false`, `0`, empty string/array/object are false). -/
def truthy : Json → Bool
  | .null => false | .bool b => b | .num n => n.mantissa != 0
  | .str s => !s.isEmpty | .arr a => !a.isEmpty | .obj o => !o.isEmpty

/-- `d.get(k)` with presence: `none` when `d` has no key `k` (a key bound to null is `some null`). -/
def get? (d : Json) (k : String) : Option Json := (d.getObjVal? k).toOption

/-- `d.get(k)`: null when absent. -/
def get (d : Json) (k : String) : Json := (get? d k).getD .null

/-- `x is True`. -/
def isTrue (j : Json) : Bool := j == .bool true

/-- A strict JSON integer: a number written without a fraction or exponent; bools and floats are not. -/
def strictInt : Json → Option Int
  | .num ⟨m, 0⟩ => some m
  | _ => none

/-- The integer a JSON number or a bool stands for (`true` = 1, `false` = 0); `none` otherwise. -/
def int? : Json → Option Int
  | .num ⟨m, 0⟩ => some m
  | .bool b => some (if b then 1 else 0)
  | j => JsonUtil.asInt? j

/-- Strict-type optional JSON field extractor with tagged error message. -/
def jOptVal (tag : String) {α} (p : Json → Option α) (ty : String) (j : Json) (k : String) (d : α) :
    Except String α :=
  match JsonUtil.jGet? j k with
  | none | some .null => .ok d
  | some v => match p v with
    | some x => .ok x
    | none => .error s!"{tag}: {k} is not a {ty}: {v.compress}"

/-- Exact ordering on JSON numbers (`mantissa * 10^(-exponent)`) without computing `10 ^ exponent`. -/
def cmpJsonNumber (a b : JsonNumber) : Ordering :=
  let sgn (m : Int) : Int := if m < 0 then -1 else if m > 0 then 1 else 0
  let sa := sgn a.mantissa; let sb := sgn b.mantissa
  if sa != sb then compare sa sb
  else if sa == 0 then .eq
  else
    let da := toString a.mantissa.natAbs; let db := toString b.mantissa.natAbs
    let ea : Int := (da.length : Int) - (a.exponent : Int)
    let eb : Int := (db.length : Int) - (b.exponent : Int)
    let strip (s : String) := String.ofList (s.toList.reverse.dropWhile (· == '0')).reverse
    let magOrd := if ea != eb then compare ea eb else compare (strip da) (strip db)
    if sa < 0 then magOrd.swap else magOrd

private def pyEqAux : Nat → Json → Json → Bool
  | 0, _, _ => false
  | fuel + 1, .num a, .num b => cmpJsonNumber a b == .eq
  | _ + 1, .num a, .bool b => cmpJsonNumber a ⟨if b then 1 else 0, 0⟩ == .eq
  | _ + 1, .bool a, .num b => cmpJsonNumber ⟨if a then 1 else 0, 0⟩ b == .eq
  | _ + 1, .bool a, .bool b => a == b
  | _ + 1, .null, .null => true
  | _ + 1, .str a, .str b => a == b
  | fuel + 1, .arr a, .arr b => a.size == b.size && (a.toList.zip b.toList).all fun (u, v) => pyEqAux fuel u v
  | fuel + 1, .obj a, .obj b =>
    a.toList.length == b.toList.length &&
      a.toList.all fun (k, v) => (b.get? k).any (pyEqAux fuel v)
  | _ + 1, _, _ => false

/-- Python `==` on JSON values. -/
def pyEq (x y : Json) : Bool := pyEqAux 10000 x y

/-- `x in xs` for a list of JSON values. -/
def pyIn (x : Json) (xs : List Json) : Bool := xs.any (pyEq x)

/-! ## Strings -/

def startsWith (s p : String) : Bool := p.toList.isPrefixOf s.toList

def infixL (p : List Char) : List Char → Bool
  | [] => p.isEmpty
  | c :: cs => p.isPrefixOf (c :: cs) || infixL p cs

def contains (s p : String) : Bool := infixL p.toList s.toList

def pySpace (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || (28 ≤ n && n ≤ 32) || n == 0x85 || n == 0xa0 || n == 0x1680 ||
    (0x2000 ≤ n && n ≤ 0x200a) || n == 0x2028 || n == 0x2029 || n == 0x202f || n == 0x205f ||
    n == 0x3000

def words (s : String) : List String :=
  let rec go : List Char → List Char → List String
    | [], w => if w.isEmpty then [] else [String.ofList w.reverse]
    | c :: cs, w =>
      if pySpace c then (if w.isEmpty then go cs [] else String.ofList w.reverse :: go cs [])
      else go cs (c :: w)
  go s.toList []

def splitOn (s sep : String) : List String := s.splitOn sep

/-! ## `str()` and `repr()` -/

def hexDigitChar (n : Nat) : Char := Char.ofNat (if n < 10 then 48 + n else 87 + n)

def reprStr (s : String) : String :=
  let q := if s.contains '\'' && !s.contains '"' then '"' else '\''
  let esc (c : Char) : String :=
    let n := c.toNat
    if c == '\\' then "\\\\"
    else if c == q then "\\" ++ c.toString
    else if c == '\n' then "\\n" else if c == '\r' then "\\r" else if c == '\t' then "\\t"
    else if n < 32 || (0x7f ≤ n && n ≤ 0xa0) then
      "\\x" ++ (hexDigitChar (n / 16)).toString ++ (hexDigitChar (n % 16)).toString
    else c.toString
  q.toString ++ String.join (s.toList.map esc) ++ q.toString

def numStr (n : JsonNumber) : String := (int? (.num n)).map toString |>.getD (toString n)

mutual
private def pyReprAux : Nat → Json → String
  | 0, _ => "..."
  | _ + 1, .str s => reprStr s
  | fuel + 1, j => pyStrAux fuel j

private def pyStrAux : Nat → Json → String
  | 0, _ => "..."
  | _ + 1, .null => "None"
  | _ + 1, .bool b => if b then "True" else "False"
  | _ + 1, .num n => numStr n
  | _ + 1, .str s => s
  | fuel + 1, .arr a => "[" ++ ", ".intercalate (a.toList.map (pyReprAux fuel)) ++ "]"
  | fuel + 1, .obj o =>
    "{" ++ ", ".intercalate (o.toList.map fun (k, v) => reprStr k ++ ": " ++ pyReprAux fuel v) ++ "}"
end

def pyRepr (j : Json) : String := pyReprAux 10000 j
def pyStr (j : Json) : String := pyStrAux 10000 j

/-! ## `fnmatch.fnmatchcase` -/

def setItems : List Char → Bool → Option (List (Char × Char) × List Char)
  | [], _ => none
  | ']' :: rest, false => some ([], rest)
  | a :: '-' :: b :: rest, _ =>
    if b == ']' then some ([(a, a), ('-', '-')], rest)
    else (setItems rest false).map fun (it, r) => ((a, b) :: it, r)
  | a :: rest, _ => (setItems rest false).map fun (it, r) => ((a, a) :: it, r)

private def globLAux : Nat → List Char → List Char → Bool
  | 0, _, _ => false
  | _ + 1, [], n => n.isEmpty
  | fuel + 1, '*' :: p, n =>
    globLAux fuel p n || match n with | [] => false | _ :: n' => globLAux fuel ('*' :: p) n'
  | fuel + 1, '?' :: p, _ :: n' => globLAux fuel p n'
  | _ + 1, '?' :: _, [] => false
  | fuel + 1, '[' :: p, n =>
    let (neg, body) := match p with | '!' :: b => (true, b) | b => (false, b)
    match setItems body true, n with
    | none, '[' :: n' => globLAux fuel p n'
    | some (items, rest), c :: n' =>
      (items.any fun (lo, hi) => lo ≤ c && c ≤ hi) != neg && globLAux fuel rest n'
    | _, _ => false
  | fuel + 1, c :: p, d :: n' => c == d && globLAux fuel p n'
  | _ + 1, _ :: _, [] => false

def globL (pat name : List Char) : Bool := globLAux (pat.length + name.length + 1) pat name
def fnmatch (name pat : String) : Bool := globL pat.toList name.toList

end AIRLean.Verdict
