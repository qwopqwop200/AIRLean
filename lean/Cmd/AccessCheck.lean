import Std.Data.HashMap
import AIRLean.Access.AccessGroup

namespace AIRLean.Cmd.AccessCheck

/-! `lake exe airlean-test accesscheck TABLE`: checks interpreter access tables against
`AIRLean.AccessSets` (`safeB`, `crossB`) grouped per byte by `AIRLean.AccessGroup`. Exit 2 on error. -/

open AIRLean.AccessSets

def kindOf : String → Except String Kind
  | "r" => pure .r | "w" => pure .w | "a" => pure .a | "l" => pure .l
  | k => throw s!"unknown access kind {k}"

def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def parseHexBytes (s : String) : Except String (Array Nat) :=
  let rec go : List Char → Array Nat → Except String (Array Nat)
    | [], acc => pure acc
    | [c], _ => throw s!"odd-length hex string: {s} (trailing '{c}')"
    | c1 :: c2 :: rest, acc =>
      match hexDigit? c1, hexDigit? c2 with
      | some hi, some lo => go rest (acc.push (16 * hi + lo))
      | _, _ => throw s!"invalid hex character in: {s}"
  go s.toList #[]

def nat (s : String) : Except String Nat :=
  match s.toNat? with | some n => pure n | none => throw s!"not a number: {s}"

abbrev Tables := Std.HashMap IKey (Array Acc) × Std.HashMap DKey (Array Acc)

def parseLine (line : String) : Except String Line := do
  let [tg, ep, space, uid, off, n, k, hex, th] := line.trimAsciiEnd.toString.splitOn " "
    | throw s!"malformed line: {line.trimAsciiEnd}"
  let kind ← kindOf k
  let size ← nat n
  let valFn : Nat → Nat ← match kind, hex with
    | .r, "-" | .a, "-" | .l, "-" => pure fun _ => 0
    | _, _ =>
      let bytes ← parseHexBytes hex
      unless bytes.size == size do
        throw s!"hex byte length {bytes.size} does not match access size {size}"
      pure fun i => bytes.getD i 0
  return { tg := ← nat tg, ep := ← nat ep, space := ← nat space, store := ← nat uid,
           off := ← nat off, size, kind, val := valFn, th := ← nat th }

/-- Add one table line (maps kept separate so updates remain unshared in place). -/
def addRow (iv : Std.HashMap IKey (Array Acc)) (dev : Std.HashMap DKey (Array Acc))
    (line : String) : Except String Tables := do
  let r ← parseLine line
  return (addAll iv r.ivAccs, addAll dev r.devAccs)

partial def readTable (h : IO.FS.Handle) (iv : Std.HashMap IKey (Array Acc))
    (dev : Std.HashMap DKey (Array Acc)) : IO Tables := do
  let line ← h.getLine
  if line.isEmpty then return (iv, dev)
  match addRow iv dev line with
  | .ok (iv, dev) => readTable h iv dev
  | .error e => throw (IO.userError e)

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: accesscheck TABLE"; return 2
  let (iv, dev) ← try readTable (← IO.FS.Handle.mk path .read) {} {}
    catch e => IO.eprintln s!"accesscheck: {e}"; return 2
  let out ← IO.getStdout
  out.putStrLn s!"addresses {iv.size}"
  for (tg, ep, _, uid, b) in bad safeB iv do out.putStrLn s!"u {tg} {ep} {uid} {b}"
  for (uid, b) in bad crossB dev do out.putStrLn s!"d {uid} {b}"
  return 0

end AIRLean.Cmd.AccessCheck
