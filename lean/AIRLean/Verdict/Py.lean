import Lean.Data.Json

/-!
# Python's view of JSON values

The verdict rules of `airlean/engine/findings.py`, `airlean/gpu/diffexec.py` and `airlean/gpu/check.py` read
findings whose `details` are a Python `dict` of any values, through Python's own semantics:
truthiness, `is True`, `==` across `int`/`float`/`bool`, `str()` and `repr()` in messages,
`str.startswith`, `in`, `str.split()` and `fnmatch.fnmatchcase`. `verdictcheck` gets those
values as JSON (`json.dumps`); this file gives them the same meaning.

Model choices (where this differs from Python, the requests of `tests/lean/test_lean_verdict.py`, whose
answers were frozen while the Python rules agreed, never reach it):
strings are compared as code points; `str.split()` splits at the white space `str.isspace`
accepts; `repr` escapes the control characters and the C1 range, keeping any other character
(Python also escapes the few non-printable characters above U+00A0); `fnmatchcase` sets are
items and ranges `a-z`, with `!` negation and `]` first taken literally (Python's handling of a
`-` next to another range or an empty range is not modelled).
-/

namespace AIRLean.Verdict
open Lean

/-- Python truthiness. -/
def truthy : Json → Bool
  | .null => false
  | .bool b => b
  | .num n => n.mantissa != 0
  | .str s => !s.isEmpty
  | .arr a => !a.isEmpty
  | .obj o => !o.isEmpty

/-- `d.get(k)` with presence: `none` when `d` has no key `k` (a key bound to null is `some null`). -/
def get? (d : Json) (k : String) : Option Json :=
  (d.getObjVal? k).toOption

/-- `d.get(k)`: null when absent. -/
def get (d : Json) (k : String) : Json :=
  (get? d k).getD .null

/-- `x is True`. -/
def isTrue (j : Json) : Bool := j == .bool true

/-- A JSON integer as Python's `type(x) is int` sees it: a number written without a fraction
or exponent (`json.dumps` of an `int`); bools and floats are not. -/
def strictInt : Json → Option Int
  | .num ⟨m, 0⟩ => some m
  | _ => none

/-- The integer a JSON number or a bool stands for (Python: `bool` is an `int`); `none` for
anything else, a fraction included. Short-circuits zero and exponents larger than the digit
count of `m` to avoid unbounded `10 ^ e` allocation. -/
def int? : Json → Option Int
  | .num ⟨m, 0⟩ => some m
  | .num ⟨0, _⟩ => some 0
  | .num ⟨m, e⟩ =>
    if e ≥ (toString m.natAbs).length then none
    else if m % (10 ^ e : Nat) == 0 then some (m / (10 ^ e : Nat)) else none
  | .bool b => some (if b then 1 else 0)
  | _ => none

/-- Exact ordering on JSON numbers (`mantissa * 10^(-exponent)`) without computing `10 ^ exponent`. -/
def cmpJsonNumber (a b : JsonNumber) : Ordering :=
  let sa : Int := if a.mantissa < 0 then -1 else if a.mantissa > 0 then 1 else 0
  let sb : Int := if b.mantissa < 0 then -1 else if b.mantissa > 0 then 1 else 0
  if sa != sb then compare sa sb
  else if sa == 0 then .eq
  else
    let da := toString a.mantissa.natAbs
    let db := toString b.mantissa.natAbs
    let ea : Int := (da.length : Int) - (a.exponent : Int)
    let eb : Int := (db.length : Int) - (b.exponent : Int)
    let magOrd :=
      if ea != eb then compare ea eb
      else
        let na := String.ofList (da.toList.reverse.dropWhile (· == '0')).reverse
        let nb := String.ofList (db.toList.reverse.dropWhile (· == '0')).reverse
        compare na nb
    if sa < 0 then
      match magOrd with
      | .lt => .gt
      | .eq => .eq
      | .gt => .lt
    else magOrd

private def pyEqAux (fuel : Nat) (x y : Json) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    match x, y with
    | .num a, .num b => cmpJsonNumber a b == .eq
    | .num a, .bool b => cmpJsonNumber a ⟨if b then 1 else 0, 0⟩ == .eq
    | .bool a, .num b => cmpJsonNumber ⟨if a then 1 else 0, 0⟩ b == .eq
    | .bool a, .bool b => a == b
    | .null, .null => true
    | .str a, .str b => a == b
    | .arr a, .arr b => a.size == b.size && (a.toList.zip b.toList).all fun (u, v) => pyEqAux fuel u v
    | .obj a, .obj b =>
      a.toList.length == b.toList.length &&
        a.toList.all fun (k, v) => match b.get? k with
          | some w => pyEqAux fuel v w
          | none => false
    | _, _ => false

/-- Python `==` on JSON values: numbers (and bools) by value, lists element-wise, objects by
their key-value sets. -/
def pyEq (x y : Json) : Bool := pyEqAux 10000 x y

/-- `x in xs` for a list of JSON values. -/
def pyIn (x : Json) (xs : List Json) : Bool := xs.any (pyEq x)

/-! ## Strings -/

/-- `s.startswith(p)`. -/
def startsWith (s p : String) : Bool := p.toList.isPrefixOf s.toList

/-- `p in s` on character lists. -/
def infixL (p : List Char) : List Char → Bool
  | [] => p.isEmpty
  | c :: cs => p.isPrefixOf (c :: cs) || infixL p cs

/-- `p in s`. -/
def contains (s p : String) : Bool := infixL p.toList s.toList

/-- `str.isspace` of one character. -/
def pySpace (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || (28 ≤ n && n ≤ 32) || n == 0x85 || n == 0xa0 || n == 0x1680 ||
    (0x2000 ≤ n && n ≤ 0x200a) || n == 0x2028 || n == 0x2029 || n == 0x202f || n == 0x205f ||
    n == 0x3000

/-- `s.split()`: the words between runs of white space. -/
def words (s : String) : List String :=
  let rec go : List Char → List Char → List String
    | [], w => if w.isEmpty then [] else [String.ofList w.reverse]
    | c :: cs, w =>
      if pySpace c then (if w.isEmpty then go cs [] else String.ofList w.reverse :: go cs [])
      else go cs (c :: w)
  go s.toList []

/-- `s.split(sep)` for a non-empty separator. -/
def splitOn (s sep : String) : List String := s.splitOn sep

/-! ## `str()` and `repr()` -/

def hexDigitChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

/-- `repr` of a string: single quotes unless the string holds `'` and no `"`. -/
def reprStr (s : String) : String :=
  let q := if s.contains '\'' && !s.contains '"' then '"' else '\''
  let esc (c : Char) : String :=
    let n := c.toNat
    if c == '\\' then "\\\\"
    else if c == q then "\\" ++ c.toString
    else if c == '\n' then "\\n"
    else if c == '\r' then "\\r"
    else if c == '\t' then "\\t"
    else if n < 32 || (0x7f ≤ n && n ≤ 0xa0) then
      "\\x" ++ (hexDigitChar (n / 16)).toString ++ (hexDigitChar (n % 16)).toString
    else c.toString
  q.toString ++ String.join (s.toList.map esc) ++ q.toString

/-- A JSON number as Python prints it (an integer, else Lean's decimal form). -/
def numStr (n : JsonNumber) : String :=
  match int? (.num n) with
  | some i => toString i
  | none => toString n

mutual
private def pyReprAux (fuel : Nat) (j : Json) : String :=
  match fuel with
  | 0 => "..."
  | fuel + 1 =>
    match j with
    | .str s => reprStr s
    | j => pyStrAux fuel j

private def pyStrAux (fuel : Nat) (j : Json) : String :=
  match fuel with
  | 0 => "..."
  | fuel + 1 =>
    match j with
    | .null => "None"
    | .bool b => if b then "True" else "False"
    | .num n => numStr n
    | .str s => s
    | .arr a => "[" ++ ", ".intercalate (a.toList.map (pyReprAux fuel)) ++ "]"
    | .obj o => "{" ++ ", ".intercalate (o.toList.map fun (k, v) => reprStr k ++ ": " ++ pyReprAux fuel v) ++ "}"
end

/-- `repr(x)` of the Python value a JSON value stands for. -/
def pyRepr (j : Json) : String := pyReprAux 10000 j

/-- `str(x)`. -/
def pyStr (j : Json) : String := pyStrAux 10000 j

/-! ## `fnmatch.fnmatchcase` -/

/-- The items of a set `[...]` (after `[` and an optional `!`), up to its `]`: single
characters and ranges; `none` when the set is not closed (then `[` is a literal). -/
def setItems : List Char → Bool → Option (List (Char × Char) × List Char)
  | [], _ => none
  | ']' :: rest, false => some ([], rest)
  | a :: '-' :: b :: rest, _ =>
    if b == ']' then some ([(a, a), ('-', '-')], rest)
    else (setItems rest false).map fun (it, r) => ((a, b) :: it, r)
  | a :: rest, _ => (setItems rest false).map fun (it, r) => ((a, a) :: it, r)

private def globLAux (fuel : Nat) (pat name : List Char) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    match pat, name with
    | [], n => n.isEmpty
    | '*' :: p, n => globLAux fuel p n || (match n with | [] => false | _ :: n' => globLAux fuel ('*' :: p) n')
    | '?' :: p, n => match n with | [] => false | _ :: n' => globLAux fuel p n'
    | '[' :: p, n =>
      let (neg, body) := match p with | '!' :: b => (true, b) | b => (false, b)
      match setItems body true with
      | none => match n with | '[' :: n' => globLAux fuel p n' | _ => false
      | some (items, rest) => match n with
        | [] => false
        | c :: n' =>
          let hit := items.any fun (lo, hi) => lo ≤ c && c ≤ hi
          hit != neg && globLAux fuel rest n'
    | c :: p, n => match n with | d :: n' => c == d && globLAux fuel p n' | [] => false

/-- `fnmatchcase(name, pat)` on character lists: `*`, `?`, sets. -/
def globL (pat name : List Char) : Bool := globLAux (pat.length + name.length + 1) pat name

/-- `fnmatch.fnmatchcase(name, pat)`. -/
def fnmatch (name pat : String) : Bool := globL pat.toList name.toList

end AIRLean.Verdict
