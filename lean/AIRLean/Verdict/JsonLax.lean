import Lean.Data.Json

/-!
# JSON as Python writes it

Python's `json.dumps` writes a non-finite float as the bare token `NaN`, `Infinity` or
`-Infinity`, which JSON does not have and `Lean.Json.parse` refuses. `parse` reads them as the
strings Python's `str` gives the float (`"nan"`, `"inf"`, `"-inf"`): the form the rules of
`AIRLean.Verdict` reason on ("a string NMSE is NaN or infinite"), and the form
`verdict.jsonable` sent before Lean read the tokens. The tokens are replaced outside strings
only, and only where a JSON value can stand (at the top, after `[` or `,` in a list, after `:`
in an object), as `json.loads` takes them; anywhere else the text is refused, as `json.loads`
refuses it. The rest is `Json.parse`, which like `json.loads` refuses trailing text, trailing
commas, leading zeros and control characters in strings
(`tests/lean/test_lean_observed.py::test_verdictcheck_reads_python_json`).

Model choice: a token and the string `"nan"` (`"inf"`, `"-inf"`) are the same value here.
-/

namespace AIRLean.Verdict.JsonLax
open Lean

/-- Can a JSON value stand after `last` (the last character outside strings that is not white
space; `none` at the start) in the innermost open container (`true`: an object)? -/
def valueAt : List Bool → Option Char → Bool
  | [], none => true
  | false :: _, some '[' | false :: _, some ',' => true
  | true :: _, some ':' => true
  | _, _ => false

/-- JSON's white space. -/
def ws (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- The text with the non-finite tokens outside strings replaced (`acc` holds what is done);
`none` for a token where no value can stand. `str`/`esc`: inside a string, after a backslash;
`open_`: the open containers, innermost first. -/
def subst : List Char → Bool → Bool → List Bool → Option Char → String → Option String
  | [], _, _, _, _, acc => some acc
  | c :: cs, true, esc, open_, last, acc =>
    if esc then subst cs true false open_ last (acc.push c)
    else if c == '\\' then subst cs true true open_ last (acc.push c)
    else if c == '"' then subst cs false false open_ (some '"') (acc.push c)
    else subst cs true false open_ last (acc.push c)
  | 'N' :: 'a' :: 'N' :: cs, false, _, open_, last, acc =>
    if valueAt open_ last then subst cs false false open_ (some '"') (acc ++ "\"nan\"") else none
  | 'I' :: 'n' :: 'f' :: 'i' :: 'n' :: 'i' :: 't' :: 'y' :: cs, false, _, open_, last, acc =>
    if valueAt open_ last then subst cs false false open_ (some '"') (acc ++ "\"inf\"") else none
  | '-' :: 'I' :: 'n' :: 'f' :: 'i' :: 'n' :: 'i' :: 't' :: 'y' :: cs, false, _, open_, last, acc =>
    if valueAt open_ last then subst cs false false open_ (some '"') (acc ++ "\"-inf\"") else none
  | c :: cs, false, _, open_, last, acc =>
    let open_ := if c == '{' then true :: open_ else if c == '[' then false :: open_
      else if c == '}' || c == ']' then open_.tail else open_
    subst cs (c == '"') false open_ (if ws c then last else some c) (acc.push c)

/-- `json.loads` of a line Python's `json.dumps` wrote, non-finite floats as Python's `str`. -/
def parse (s : String) : Except String Json :=
  if !(s.contains "NaN" || s.contains "Infinity") then Json.parse s
  else match subst s.toList false false [] none "" with
    | some t => Json.parse t
    | none => .error "NaN, Infinity or -Infinity where no JSON value can stand"

end AIRLean.Verdict.JsonLax
