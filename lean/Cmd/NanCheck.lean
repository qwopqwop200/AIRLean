import Lean.Data.Json
import AIRLean.Nan.BirthDefs
import AIRLean.Nan.OriginDefs
import AIRLean.Nan.Precision
import AIRLean.Nan.Count

namespace AIRLean.Cmd.NanCheck

/-!
`lake exe airlean-bin nancheck`: JSON decider exposing the NaN-origin and shadow-precision rules
of `AIRLean.Nan` for the Lean-native pipeline. Input: one JSON object per line; output: one JSON
object per line, in
order (`{"error": ...}` for a request it cannot read or an observation that breaks a rule's
premise). Floats travel as the integers of their binary64 bits.

* `origin` `{launches: [{seq, skip, binds: [[index, elem, access, exact, in_nan, in_inf, out]]}]}`,
  `elem` `"float"`/`"half"`/`"bfloat"`/`"int"`/`"param"`/null, `access` `"write"`/`"read_write"`/
  other, `out` null or `[nan, inf, new, old, via]` (`new`, `old`: the first changed NaN/Inf element's
  bits or null) -> `{judged, origin, first_output, first_input}`, each null or `[seq, {outputs,
  inputs_bad, inputs_nan}]`: `AIRLean.Nan.origin`.
* `nonfinite` `{kind, data, before}` (`data`, `before`: paths of files of bytes, `before` null or
  absent) -> `{nan, inf, new, old}`: `AIRLean.Nan.count` (the origin rule's counts of a snapshot).
* `birth` `{inst, callee, kind, operands: [[bits or null]], result: [bits or null]}` ->
  `{cause}`: `AIRLean.Nan.birth` on the first result lane that is NaN or Inf (`null`: refused).
* `site` `{name, kind, k, n, bad, cross, worst: null or {vals, shs, x, s}}` -> `{report, bits,
  cause, exact}`: `AIRLean.Nan.site` (`bits`: binary64 bits, null unless reported). `vals` and `x`
  are binary64 bits; a shadow in `shs` or `s` is `[num, den]` (exact) or binary64 bits (an
  estimate); `exact` (null unless reported): every shadow of the worst crossing was exact.
-/

open Lean AIRLean.Nan
open AIRLean.IR (FKind)

def field (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD .null

def natOf (j : Json) : Except String Nat := do
  let i ← j.getInt?
  if i < 0 then throw s!"negative: {i}" else pure i.toNat

def arrOf (j : Json) : Except String (List Json) :=
  match j with
  | .arr a => pure a.toList
  | v => throw s!"not a list: {v.compress}"

def strOf (j : Json) : Except String String :=
  match j with
  | .str s => pure s
  | v => throw s!"not a string: {v.compress}"

def u64Of (j : Json) : Except String UInt64 := do
  let n ← natOf j
  if n ≥ 2 ^ 64 then throw s!"out of range for UInt64: {n}"
  pure n.toUInt64

def optNat (j : Json) : Except String (Option UInt64) :=
  match j with
  | .null => pure none
  | v => some <$> u64Of v

def floatKind : String → Option FKind
  | "float" => some .float | "half" => some .half | "bfloat" => some .bfloat
  | "double" => some .double | _ => none

def elemOf : Json → Elem
  | .str "int" => .int
  | .str "param" => .param
  | .str s => match floatKind s with
    | some k => .float k
    | none => match PFKind.ofString? s with
      | some pk => .packed pk
      | none => .unknown
  | _ => .unknown

def accOf : Json → Acc
  | .str "write" => .write
  | .str "read_write" => .readWrite
  | _ => .read

def bindOf (r : Json) : Except String Bind := do
  match ← arrOf r with
  | [i, e, a, x, n, f, o] =>
    let out ← match o with
      | .null => pure none
      | o => match ← arrOf o with
        | [n, f, w, w0, v] => pure (some ⟨← natOf n, ← natOf f, ← optNat w, ← optNat w0, ← strOf v⟩)
        | _ => throw s!"out is not [nan, inf, new, old, via]: {o.compress}"
    pure ⟨← natOf i, elemOf e, accOf a, ← x.getBool?, ← natOf n, ← natOf f, out⟩
  | _ => throw s!"binding is not [index, elem, access, exact, in_nan, in_inf, out]: {r.compress}"

def launchOf (j : Json) : Except String Launch := do
  let skip ← match field j "skip" with
    | .null => pure none
    | v => some <$> strOf v
  pure ⟨← natOf (field j "seq"), skip, ← (← arrOf (field j "binds")).mapM bindOf⟩

def judgeJson (j : Judge) : Json :=
  Json.mkObj [
    ("outputs", .arr (j.outputs.map fun (i, k, n, f, v) =>
      Json.arr #[.num i, .str k, .num n, .num f, .str v]).toArray),
    ("inputs_bad", .arr (j.bad.map .str).toArray),
    ("inputs_nan", .arr (j.nanIn.map fun i => .num i).toArray)]

def namedJson : Option (Nat × Judge) → Json
  | some (s, j) => .arr #[.num s, judgeJson j]
  | none => .null

/-- The lanes of an interpreter value: binary64 bits per lane, null for a lane that is not a
float. -/
def lanesOf (k : Option FKind) (j : Json) : Except String (List (Option Lane)) := do
  (← arrOf j).mapM fun x => do pure ((← optNat x).map (lane k))

def isBad (l : Option Lane) : Bool :=
  match l with
  | some l => l.cls == .nan || l.cls == .inf
  | none => false

/-- The cause for the first NaN/Inf lane of `res`, from the operands' lanes at that position. -/
def birthOf (o : ExtBOp) (ops : List (List (Option Lane))) (res : List (Option Lane))
    (ftzTag : Bool := false) : Except String (Option String) := do
  if ops.any (·.any isBad) then throw "an operand is NaN or Inf"
  let some i := res.findIdx? isBad | return some ""      -- a nested value: nothing to say
  let some (some r) := res[i]? | return some ""
  let at? (xs : List (Option Lane)) : Option (Option Lane) :=
    if xs.length == res.length then xs[i]? else if xs.length == 1 then xs[0]? else none
  let picked := ops.map at?
  if picked.any (·.isNone) then return some ""          -- another shape: nothing to say
  let lanes := picked.filterMap id
  if o == .core .itofp || o == .convert true then
    return birthExt o (lanes.map fun _ => ⟨.fin, false, false⟩) r.cls ftzTag
  if lanes.any (·.isNone) then return some ""           -- an operand that is not a float
  return birthExt o (lanes.filterMap id) r.cls ftzTag

/-- A binary64 value given by its bits: its rational value, `none` when not finite. -/
def ratBits (j : Json) : Except String (Option Rat) := do
  match AIRLean.Fuzz.decode (← u64Of j) with
  | .num q => pure (some q)
  | _ => pure none

/-- A shadow: `[num, den]` (an exact rational: `(value, true)`) or binary64 bits (an estimate:
`(value, false)`). -/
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
  let worst ← match field j "worst" with
    | .null => pure none
    | w => do
      let shs ← (← arrOf (field w "shs")).mapM shadowOf
      let s ← shadowOf (field w "s")
      pure (some ⟨← (← arrOf (field w "vals")).mapM ratBits, shs.map (·.1), ← ratBits (field w "x"),
        s.1, shs.all (·.2) && s.2⟩)
  pure ⟨← strOf (field j "name"), ← pkindOf (← strOf (field j "kind")), ← natOf (field j "k"),
    ← natOf (field j "n"), ← natOf (field j "bad"), ← natOf (field j "cross"), worst⟩

def answer (j : Json) : Except String Json := do
  match field j "op" with
  | .str "origin" =>
    let ls ← (← arrOf (field j "launches")).mapM launchOf
    let (st, o) ← origin ls
    pure (Json.mkObj [("judged", .num st.judged), ("origin", namedJson o),
      ("first_output", namedJson st.firstOut), ("first_input", namedJson st.firstIn)])
  | .str "birth" =>
    let k := match field j "kind" with | .str s => floatKind s | _ => none
    let callee := match field j "callee" with | .str s => s | _ => ""
    let fast := match field j "fast" with | .bool b => b | _ => false
    let ftzTag := match field j "ftz" with | .bool b => b | _ => false
    let o := bopExt (← strOf (field j "inst")) callee fast ftzTag
    let ops ← (← arrOf (field j "operands")).mapM (lanesOf k)
    let c ← birthOf o ops (← lanesOf k (field j "result")) ftzTag
    pure (Json.mkObj [("cause", match c with | some c => .str c | none => .null)])
  | .str "site" =>
    let (rep, d) ← site (← siteOf j)
    pure (Json.mkObj [("report", .bool rep),
      ("bits", match d with | some (b, _) => .num b.toBits.toNat | none => .null),
      ("cause", match d with | some (_, c, _) => .str c | none => .null),
      ("exact", match d with | some (_, _, e) => .bool e | none => .null)])
  | op => throw s!"unknown op {op.compress}"

/-- The answer to a `nonfinite` request (it reads files). -/
def nonfiniteAnswer (j : Json) : IO Json := do
  let ks ← IO.ofExcept (strOf (field j "kind"))
  let raw ← IO.FS.readBinFile (← IO.ofExcept (strOf (field j "data")))
  let before ← match field j "before" with
    | .null => pure none
    | b => some <$> IO.FS.readBinFile (← IO.ofExcept (strOf b))
  let (nan, inf, new, old) ← match floatKind ks, PFKind.ofString? ks with
    | some k, _ => pure (count k raw before)
    | _, some pk => pure (countPacked pk raw before)
    | none, none => throw (IO.userError "kind is not a float format")
  let bits : Option UInt64 → Json := fun | some b => .num b.toNat | none => .null
  return Json.mkObj [("nan", .num nan), ("inf", .num inf), ("new", bits new), ("old", bits old)]

partial def loop (inp : IO.FS.Stream) (out : IO.FS.Stream) : IO Unit := do
  let line ← inp.getLine
  if line.isEmpty then return
  let t := line.trimAscii.toString
  unless t.isEmpty do
    let res ← match Json.parse t with
      | .ok j =>
        if field j "op" == .str "nonfinite" then
          try nonfiniteAnswer j catch e => pure (Json.mkObj [("error", .str (toString e))])
        else pure (match answer j with
          | .ok a => a
          | .error e => Json.mkObj [("error", .str e)])
      | .error e => pure (Json.mkObj [("error", .str e)])
    out.putStrLn res.compress
    out.flush
  loop inp out

def main : IO UInt32 := do
  loop (← IO.getStdin) (← IO.getStdout)
  return 0

end AIRLean.Cmd.NanCheck
