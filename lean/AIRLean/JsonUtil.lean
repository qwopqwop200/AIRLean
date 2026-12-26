import Lean.Data.Json

/-!
# Pure Lean 4 JSON Helpers (`AIRLean.JsonUtil`)

Lightweight leaf module of total JSON lookup, value extraction, typed field getters,
required-field validators, and serializers shared across `AIRLean` and `Cmd`.

Zero `sorry`, zero `partial def`, zero `unsafe`, standard axioms only.
-/

namespace AIRLean.JsonUtil
open Lean

/-! ## Value-level extractors -/

def asStr? : Json → Option String
  | .str s => some s
  | _ => none

/-- Extract an exact integer from a JSON number (handling `.num ⟨m, 0⟩` and integer-valued
`JsonNumber`s without unbounded `10 ^ e` allocation; booleans are rejected). -/
def asInt? : Json → Option Int
  | .num ⟨m, 0⟩ => some m
  | .num ⟨0, _⟩ => some 0
  | .num ⟨m, e⟩ =>
    if e ≥ (toString m.natAbs).length then none
    else
      let p : Int := (10 ^ e : Nat)
      if m % p == 0 then some (m / p) else none
  | _ => none

def asNat? (j : Json) : Option Nat :=
  (asInt? j).bind fun i => if i ≥ 0 then some i.toNat else none

def asBool? : Json → Option Bool
  | .bool b => some b
  | _ => none

def asArr? : Json → Option (List Json)
  | .arr a => some a.toList
  | _ => none

def asStrList : Json → List String
  | .arr a => a.toList.filterMap asStr?
  | _ => []

def asNatList : Json → List Nat
  | .arr a => a.toList.filterMap asNat?
  | _ => []

def jObjEntries : Json → List (String × Json)
  | .obj kv => kv.toList
  | _ => []

/-! ## Field lookup -/

def jGet? (j : Json) (k : String) : Option Json :=
  (j.getObjVal? k).toOption

def jGet (j : Json) (k : String) : Json :=
  (jGet? j k).getD .null

/-- First present, non-null field matching a key in `ks`. -/
def jFirst? (j : Json) : List String → Option Json
  | [] => none
  | k :: ks =>
    match jGet? j k with
    | some .null | none => jFirst? j ks
    | some v => some v

/-! ## Typed field getters -/

def jStr? (j : Json) (k : String) : Option String := (jGet? j k).bind asStr?

/-- Non-empty string field (`none` if absent, non-string, or `""`). -/
def jStrNE? (j : Json) (k : String) : Option String :=
  (jStr? j k).bind fun s => if s.isEmpty then none else some s

def jStr (j : Json) (k : String) (d : String := "") : String := (jStr? j k).getD d
def jNat? (j : Json) (k : String) : Option Nat := (jGet? j k).bind asNat?
def jNat (j : Json) (k : String) (d : Nat := 0) : Nat := (jNat? j k).getD d
def jInt? (j : Json) (k : String) : Option Int := (jGet? j k).bind asInt?
def jInt (j : Json) (k : String) (d : Int := 0) : Int := (jInt? j k).getD d
def jBool? (j : Json) (k : String) : Option Bool := (jGet? j k).bind asBool?
def jBool (j : Json) (k : String) (d : Bool := false) : Bool := (jBool? j k).getD d
def jArr? (j : Json) (k : String) : Option (List Json) := (jGet? j k).bind asArr?
def jArr (j : Json) (k : String) : List Json := (jArr? j k).getD []

/-- Strict string-array field (`some` only when `k` is an array of strings). -/
def jStrList? (j : Json) (k : String) : Option (List String) :=
  (jArr? j k).bind (·.mapM asStr?)

def jStrList (j : Json) (k : String) : List String := (jArr j k).filterMap asStr?
def jNatList (j : Json) (k : String) : List Nat := (jArr j k).filterMap asNat?

/-! ## Required-field extractors (`Except String`) -/

def reqField (j : Json) (k : String) : Except String Json :=
  match j.getObjVal? k with
  | .ok v => .ok v
  | .error _ => .error s!"missing required field '{k}'"

def reqStr (j : Json) (k : String) : Except String String := do
  let v ← reqField j k
  match asStr? v with
  | some s => .ok s
  | none => .error s!"'{k}': expected string, got {v.compress}"

def reqNat (j : Json) (k : String) : Except String Nat := do
  let v ← reqField j k
  match asNat? v with
  | some n => .ok n
  | none => .error s!"'{k}': expected non-negative integer, got {v.compress}"

def reqInt (j : Json) (k : String) : Except String Int := do
  let v ← reqField j k
  match asInt? v with
  | some i => .ok i
  | none => .error s!"'{k}': expected integer, got {v.compress}"

def reqBool (j : Json) (k : String) : Except String Bool := do
  let v ← reqField j k
  match asBool? v with
  | some b => .ok b
  | none => .error s!"'{k}': expected bool, got {v.compress}"

def reqArr (j : Json) (k : String) : Except String (List Json) := do
  let v ← reqField j k
  match asArr? v with
  | some xs => .ok xs
  | none => .error s!"'{k}': expected array, got {v.compress}"

def reqObj (j : Json) (k : String) : Except String Json := do
  let v ← reqField j k
  match v with
  | .obj _ => .ok v
  | _ => .error s!"'{k}': expected object, got {v.compress}"

/-! ## Constructors and serializers -/

def jStrArr (xs : List String) : Json := .arr (xs.map .str).toArray
def jNatArr (xs : List Nat) : Json := .arr (xs.map fun n => .num n).toArray

def jOpt {α : Type} (f : α → Json) : Option α → Json
  | some x => f x
  | none => .null

def jOptStr : Option String → Json := jOpt .str
def jOptNat : Option Nat → Json := jOpt fun n => .num n
def jOptInt : Option Int → Json := jOpt fun i => .num i
def jOptBool : Option Bool → Json := jOpt .bool

def jOptField {α : Type} (k : String) (f : α → Json) : Option α → List (String × Json)
  | some x => [(k, f x)]
  | none => []

def jErr (msg : String) : Json :=
  Json.mkObj [("ok", .bool false), ("error", .str msg)]

def jOk (fields : List (String × Json) := []) : Json :=
  Json.mkObj (("ok", .bool true) :: fields)

end AIRLean.JsonUtil
