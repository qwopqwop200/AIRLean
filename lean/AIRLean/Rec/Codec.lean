/-!
# Byte codecs of the recording format

Base64 (snapshots inside lines, formats 0 and 1, `setBytes` arguments, GPU lines of format 1.3)
and hex (blob ids). Strict: a character outside the alphabet or a misplaced pad is an error,
where Python's `base64.b64decode` skips it; the recorder writes only strict base64.
-/

namespace AIRLean.Rec.Codec

def b64val (c : UInt8) : Option UInt32 :=
  if 65 ≤ c && c ≤ 90 then some (c - 65).toUInt32
  else if 97 ≤ c && c ≤ 122 then some (c - 71).toUInt32
  else if 48 ≤ c && c ≤ 57 then some (c + 4).toUInt32
  else if c == 43 then some 62
  else if c == 47 then some 63
  else none

/-- `b64val c`, or 64 for a byte that is not a base64 digit. -/
@[inline] def b64digit (c : UInt8) : UInt32 :=
  if 65 ≤ c && c ≤ 90 then (c - 65).toUInt32
  else if 97 ≤ c && c ≤ 122 then (c - 71).toUInt32
  else if 48 ≤ c && c ≤ 57 then (c + 4).toUInt32
  else if c == 43 then 62
  else if c == 47 then 63
  else 64

/-- The bytes of a base64 string (with `=` padding, no line breaks). Every group of four but the
last in one loop without padding cases (a recorded snapshot is tens of MiB of these). -/
def base64 (s : String) : Except String ByteArray := do
  let b := s.toUTF8
  if b.size % 4 != 0 then throw "base64 length is not a multiple of 4"
  if b.size == 0 then return .empty
  let pad := if b[b.size - 1]! == 61 then (if b[b.size - 2]! == 61 then 2 else 1) else 0
  let last := b.size - 4
  let (out, bad) := Id.run do
    let mut out := ByteArray.emptyWithCapacity (b.size / 4 * 3)
    let mut bad := false
    for q in [0:last / 4] do
      let i := 4 * q
      let (x, y, z, t) := (b64digit b[i]!, b64digit b[i + 1]!, b64digit b[i + 2]!, b64digit b[i + 3]!)
      -- a digit is below 64: the or of four has bit 6 only if one is not a digit
      bad := bad || (x ||| y ||| z ||| t) ≥ 64
      let w := (x <<< 18) ||| (y <<< 12) ||| (z <<< 6) ||| t
      out := out.push (w >>> 16).toUInt8 |>.push (w >>> 8).toUInt8 |>.push w.toUInt8
    return (out, bad)
  if bad then throw "not base64"
  let mut out := out
  let mut w : UInt32 := 0
  for k in [0:4] do
    let c := b[last + k]!
    let v ← if c == 61 && k ≥ 4 - pad then pure 0 else
      match b64val c with
      | some v => pure v
      | none => throw "not base64"
    w := (w <<< 6) ||| v
  out := out.push (w >>> 16).toUInt8
  if pad < 2 then out := out.push (w >>> 8).toUInt8
  if pad < 1 then out := out.push w.toUInt8
  return out

/-- The decoded length of a base64 string without decoding it (Python's `_b64_len`). -/
def base64Len (s : String) : Nat :=
  let n := s.utf8ByteSize
  let b := s.toUTF8
  n * 3 / 4 - (if n ≥ 1 && b[n - 1]! == 61 then 1 else 0) - (if n ≥ 2 && b[n - 2]! == 61 then 1 else 0)

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55)
  else none

/-- The bytes of a hex string. -/
def unhex (s : String) : Except String ByteArray := do
  let cs := s.toList.toArray
  if cs.size % 2 != 0 then throw "odd hex length"
  let mut out := ByteArray.emptyWithCapacity (cs.size / 2)
  for i in [0:cs.size / 2] do
    match hexVal cs[2 * i]!, hexVal cs[2 * i + 1]! with
    | some a, some b => out := out.push (16 * a + b).toUInt8
    | _, _ => throw "not hex"
  return out

/-- The little-endian `UInt32` at byte `i` of `b`. -/
def le32 (b : ByteArray) (i : Nat) : Nat :=
  b[i]!.toNat ||| (b[i+1]!.toNat <<< 8) ||| (b[i+2]!.toNat <<< 16) ||| (b[i+3]!.toNat <<< 24)

end AIRLean.Rec.Codec
