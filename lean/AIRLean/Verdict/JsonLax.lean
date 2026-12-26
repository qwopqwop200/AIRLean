import Lean.Data.Json

/-! # Lax JSON parsing for bare `NaN`/`Infinity`/`-Infinity` tokens -/

namespace AIRLean.Verdict.JsonLax
open Lean

def valueAt : List Bool → Option Char → Bool
  | [], none => true
  | false :: _, some '[' | false :: _, some ',' => true
  | true :: _, some ':' => true
  | _, _ => false

def ws (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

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

def parse (s : String) : Except String Json :=
  if !(s.contains "NaN" || s.contains "Infinity") then Json.parse s
  else match subst s.toList false false [] none "" with
    | some t => Json.parse t
    | none => .error "NaN, Infinity or -Infinity where no JSON value can stand"

end AIRLean.Verdict.JsonLax
