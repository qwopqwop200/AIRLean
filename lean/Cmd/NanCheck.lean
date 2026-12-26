import Lean.Data.Json
import AIRLean.Nan.BirthDefs
import AIRLean.Nan.OriginDefs
import AIRLean.Nan.Precision
import AIRLean.Nan.Count
import AIRLean.JsonUtil
import Cmd.JsonRpc

namespace AIRLean.Cmd.NanCheck

/-! `lake exe airlean-bin nancheck`: JSON decider for NaN-origin, nonfinite counts, birth cause,
and shadow-precision rules (`AIRLean.Nan`). -/

open Lean AIRLean.Nan AIRLean.JsonUtil AIRLean.Cmd.JsonRpc
open AIRLean.IR (FKind)

private def expectOf {α : Type} (p : Json → Option α) (what : String) (j : Json) : Except String α :=
  match p j with | some x => pure x | none => throw s!"not {what}: {j.compress}"

private def optParse {α : Type} (f : Json → Except String α) : Json → Except String (Option α)
  | .null => pure none
  | v => some <$> f v

def natOf (j : Json) : Except String Nat := do
  let i ← j.getInt?
  if i < 0 then throw s!"negative: {i}" else pure i.toNat

def arrOf : Json → Except String (List Json) := expectOf asArr? "a list"
def strOf : Json → Except String String := expectOf asStr? "a string"

def u64Of (j : Json) : Except String UInt64 := do
  let n ← natOf j
  if n ≥ 2 ^ 64 then throw s!"out of range for UInt64: {n}"
  pure n.toUInt64

def optNat : Json → Except String (Option UInt64) := optParse u64Of

def floatKind : String → Option FKind
  | "float" => some .float | "half" => some .half | "bfloat" => some .bfloat
  | "double" => some .double | _ => none

def elemOf : Json → Elem
  | .str "int" => .int
  | .str "param" => .param
  | .str s => ((floatKind s).map Elem.float <|> (PFKind.ofString? s).map Elem.packed).getD .unknown
  | _ => .unknown

def accOf : Json → Acc
  | .str "write" => .write | .str "read_write" => .readWrite | _ => .read

def bindOf (r : Json) : Except String Bind := do
  match ← arrOf r with
  | [i, e, a, x, n, f, o] =>
    let out ← optParse (fun o => do
      match ← arrOf o with
      | [n, f, w, w0, v] => pure ⟨← natOf n, ← natOf f, ← optNat w, ← optNat w0, ← strOf v⟩
      | _ => throw s!"out is not [nan, inf, new, old, via]: {o.compress}") o
    pure ⟨← natOf i, elemOf e, accOf a, ← x.getBool?, ← natOf n, ← natOf f, out⟩
  | _ => throw s!"binding is not [index, elem, access, exact, in_nan, in_inf, out]: {r.compress}"

def launchOf (j : Json) : Except String Launch := do
  pure ⟨← natOf (jGet j "seq"), ← optParse strOf (jGet j "skip"), ← (← arrOf (jGet j "binds")).mapM bindOf⟩

def judgeJson (j : Judge) : Json :=
  Json.mkObj [
    ("outputs", .arr (j.outputs.map fun (i, k, n, f, v) =>
      Json.arr #[.num i, .str k, .num n, .num f, .str v]).toArray),
    ("inputs_bad", jStrArr j.bad), ("inputs_nan", jNatArr j.nanIn)]

def namedJson : Option (Nat × Judge) → Json :=
  jOpt fun (s, j) => .arr #[.num s, judgeJson j]

def lanesOf (k : Option FKind) (j : Json) : Except String (List (Option Lane)) := do
  (← arrOf j).mapM fun x => (·.map (lane k)) <$> optNat x

def isBad (l : Option Lane) : Bool :=
  l.any fun x => x.cls == .nan || x.cls == .inf

def birthOf (o : ExtBOp) (ops : List (List (Option Lane))) (res : List (Option Lane))
    (ftzTag : Bool := false) : Except String (Option String) := do
  if ops.any (·.any isBad) then throw "an operand is NaN or Inf"
  let some i := res.findIdx? isBad | return some ""
  let some (some r) := res[i]? | return some ""
  let at? (xs : List (Option Lane)) : Option (Option Lane) :=
    if xs.length == res.length then xs[i]? else if xs.length == 1 then xs[0]? else none
  let picked := ops.map at?
  if picked.any (·.isNone) then return some ""
  let lanes := picked.filterMap id
  if o == .core .itofp || o == .convert true then
    return birthExt o (lanes.map fun _ => ⟨.fin, false, false⟩) r.cls ftzTag
  if lanes.any (·.isNone) then return some ""
  return birthExt o (lanes.filterMap id) r.cls ftzTag

def ratBits (j : Json) : Except String (Option Rat) := do
  match AIRLean.Fuzz.decode (← u64Of j) with | .num q => pure (some q) | _ => pure none

def shadowOf (j : Json) : Except String (Option Rat × Bool) := do
  match j with
  | .arr #[n, d] =>
    let d ← natOf d
    if d = 0 then throw "a shadow with denominator 0"
    pure (some (mkRat (← n.getInt?) d), true)
  | _ => pure (← ratBits j, false)

def pkindOf : String → Except String PKind
  | "float" => pure .float | "half" => pure .half | "bfloat" => pure .bfloat
  | s => throw s!"not a precision format: {s}"

def siteOf (j : Json) : Except String Site := do
  let worst ← optParse (fun w => do
    let shs ← (← arrOf (jGet w "shs")).mapM shadowOf
    let s ← shadowOf (jGet w "s")
    pure ⟨← (← arrOf (jGet w "vals")).mapM ratBits, shs.map (·.1), ← ratBits (jGet w "x"),
      s.1, shs.all (·.2) && s.2⟩) (jGet j "worst")
  pure ⟨← strOf (jGet j "name"), ← pkindOf (← strOf (jGet j "kind")), ← natOf (jGet j "k"),
    ← natOf (jGet j "n"), ← natOf (jGet j "bad"), ← natOf (jGet j "cross"), worst⟩

def answer (j : Json) : Except String Json := do
  match jGet j "op" with
  | .str "origin" =>
    let (st, o) ← origin (← (← arrOf (jGet j "launches")).mapM launchOf)
    pure (Json.mkObj [("judged", .num st.judged), ("origin", namedJson o),
      ("first_output", namedJson st.firstOut), ("first_input", namedJson st.firstIn)])
  | .str "birth" =>
    let k := (jStr? j "kind").bind floatKind
    let ftzTag := jBool j "ftz"
    let o := bopExt (← strOf (jGet j "inst")) (jStr j "callee") (jBool j "fast") ftzTag
    let ops ← (← arrOf (jGet j "operands")).mapM (lanesOf k)
    pure (Json.mkObj [("cause", jOptStr (← birthOf o ops (← lanesOf k (jGet j "result")) ftzTag))])
  | .str "site" =>
    let (rep, d) ← site (← siteOf j)
    pure (Json.mkObj [("report", .bool rep), ("bits", jOptNat (d.map (·.1.toBits.toNat))),
      ("cause", jOptStr (d.map (·.2.1))), ("exact", jOptBool (d.map (·.2.2)))])
  | op => throw s!"unknown op {op.compress}"

/-- The answer to a `nonfinite` request (it reads files). -/
def nonfiniteAnswer (j : Json) : IO Json := do
  let ks ← IO.ofExcept (strOf (jGet j "kind"))
  let raw ← IO.FS.readBinFile (← IO.ofExcept (strOf (jGet j "data")))
  let before ← match jGet j "before" with
    | .null => pure none
    | b => some <$> IO.FS.readBinFile (← IO.ofExcept (strOf b))
  let (nan, inf, new, old) ← match floatKind ks, PFKind.ofString? ks with
    | some k, _ => pure (count k raw before)
    | _, some pk => pure (countPacked pk raw before)
    | none, none => throw (IO.userError "kind is not a float format")
  return Json.mkObj [("nan", .num nan), ("inf", .num inf),
    ("new", jOptNat (new.map (·.toNat))), ("old", jOptNat (old.map (·.toNat)))]

/-- Shared `nonfinite` vs pure `answer` dispatcher returning `(exitCode, errMsg)` on failure. -/
def dispatchIO (j : Json) : IO (Except (UInt32 × String) Json) := do
  if jGet j "op" == .str "nonfinite" then
    try pure (.ok (← nonfiniteAnswer j))
    catch e => pure (.error (4, toString e))
  else
    pure ((answer j).mapError (2, ·))

def main : IO UInt32 :=
  runJsonLoopIO (lax := false) (onParseErr := bareErrJson) fun j => do
    match ← dispatchIO j with
    | .ok a => pure a
    | .error (_, e) => pure (bareErrJson e)

end AIRLean.Cmd.NanCheck
