import Std.Data.HashMap
import AIRLean.Access.AccessGroup

namespace AIRLean.Cmd.AccessCheck

/-!
`lake exe airlean-test accesscheck TABLE`: checks interpreter access tables against the definitions of
`AIRLean.AccessSets` (`safeB`, `crossB`, proved equal to `Safe` and `CrossOK`), grouped per byte
by `AIRLean.AccessGroup` (`mem_badU`, `mem_badD`: a byte is printed exactly when its accesses in
table order fail the condition).

Input, one line per recorded access in recording order: `tg epoch space store offset size kind
value_hex thread`; `kind` is `r`, `w`, `a` (an atomic that wrote) or `l` (one that did not),
`value_hex` the bytes a plain write stored (`-` otherwise). Addresses are bytes
`(space, store, offset + i)`; `space` 1 is device memory. The table is read line by line.
Output, one line each: `addresses n`; `u tg epoch store byte` for a byte of a barrier interval
that is not `Safe`; `d store byte` for a device byte that is not `CrossOK` across threadgroups.
Exit code 2 on a malformed table.
-/

open AIRLean.AccessSets

def kindOf : String → Except String Kind
  | "r" => pure .r
  | "w" => pure .w
  | "a" => pure .a
  | "l" => pure .l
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
  match s.toNat? with
  | some n => pure n
  | none => throw s!"not a number: {s}"

abbrev Tables := Std.HashMap IKey (Array Acc) × Std.HashMap DKey (Array Acc)

def parseLine (line : String) : Except String Line := do
  let [tg, ep, space, uid, off, n, k, hex, th] := line.trimAsciiEnd.toString.splitOn " "
    | throw s!"malformed line: {line.trimAsciiEnd}"
  let kind ← kindOf k
  let size ← nat n
  let valFn ← match kind, hex with
    | .w, _ =>
      let bytes ← parseHexBytes hex
      unless bytes.size == size do
        throw s!"hex byte length {bytes.size} does not match access size {size}"
      pure fun i => bytes.getD i 0
    | _, "-" => pure fun _ => 0
    | _, _ =>
      let bytes ← parseHexBytes hex
      unless bytes.size == size do
        throw s!"hex byte length {bytes.size} does not match access size {size}"
      pure fun i => bytes.getD i 0
  return { tg := ← nat tg, ep := ← nat ep, space := ← nat space, store := ← nat uid,
           off := ← nat off, size, kind, val := valFn, th := ← nat th }

/-- Add one table line. The maps are separate arguments so that each is held once and updated
in place (a projection of a borrowed pair would copy them at every update). -/
def addRow (iv : Std.HashMap IKey (Array Acc)) (dev : Std.HashMap DKey (Array Acc))
    (line : String) : Except String Tables := do
  let r ← parseLine line
  return (addAll iv r.ivAccs, addAll dev r.devAccs)

/-- Read the table line by line (a recursive loop: the maps stay unshared). -/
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
