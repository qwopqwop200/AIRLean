import Lean.Data.Json
import AIRLean.Rec.Sha256

/-!
# Reading recording files in bounded memory

`Reader` reads a file forward from any byte position: Lean core has no `seek`, so a forward move
reads and drops the bytes in between and a backward one starts again from the start. Recording
files reach gigabytes; nothing here holds more than one line or one record.

`forLines` streams the lines of a JSONL file with the policy of `airlean/record/reader.py`
(`read_lines`): blank lines are skipped; a line that is not a JSON object is corruption (an
error naming the file and line) unless it is the last one, which a writer that died leaves torn:
it is dropped with a note. Lines end at `\n` only (Python's text mode also splits at `\r`, which
the recorder never writes outside a JSON string escape).
-/

namespace AIRLean.Rec
open Lean

/-- Maximum length of a single JSONL line (128 MiB; matches `reader.MAX_LINE_BYTES`). -/
def maxLineBytes : Nat := 128 <<< 20

/-- An error that names a corrupt recording (Python: `ToolError`, exit 4). -/
def corrupt {α} (msg : String) : IO α := throw (IO.userError s!"corrupt recording: {msg}")

structure Reader where
  path : System.FilePath
  h : IO.FS.Handle
  /-- The position of the next byte `read` returns. -/
  pos : IO.Ref Nat
  /-- Bytes read from `h` but not returned yet (they come before `h`'s position). -/
  ahead : IO.Ref ByteArray

def Reader.open (path : System.FilePath) : IO Reader := do
  return { path, h := ← IO.FS.Handle.mk path .read, pos := ← IO.mkRef 0, ahead := ← IO.mkRef .empty }

/-- More bytes from the file into `ahead`; false at the end of the file. -/
def Reader.fill (r : Reader) : IO Bool := do
  let b ← r.h.read 1048576
  if b.isEmpty then return false
  r.ahead.modify (· ++ b)
  return true

/-- Up to `n` bytes from the current position (fewer only at the end of the file). -/
def Reader.read (r : Reader) (n : Nat) : IO ByteArray := do
  let a ← r.ahead.swap .empty
  let mut out := a.extract 0 n
  r.ahead.set (a.extract n a.size)
  while out.size < n do
    let b ← r.h.read (min (n - out.size) (1 <<< 22)).toUSize
    if b.isEmpty then break
    out := out ++ b
  r.pos.modify (· + out.size)
  return out

/-- Move to byte `at`. -/
def Reader.seek (r : Reader) (ofs : Nat) : IO Unit := do
  if ofs < (← r.pos.get) then
    r.h.rewind
    r.pos.set 0
    r.ahead.set .empty
  let a ← r.ahead.swap .empty
  let drop := min (ofs - (← r.pos.get)) a.size
  r.ahead.set (a.extract drop a.size)
  r.pos.modify (· + drop)
  while (← r.pos.get) < ofs do
    let b ← r.h.read (min (ofs - (← r.pos.get)) (1 <<< 22)).toUSize
    if b.isEmpty then break
    r.pos.modify (· + b.size)

/-- The bytes from the current position to the next `\n` (excluded, and passed) or the end of
the file. -/
def Reader.line (r : Reader) : IO ByteArray := do
  let mut i := 0
  repeat
    let a ← r.ahead.get
    while i < a.size && i ≤ maxLineBytes && a[i]! != 10 do
      i := i + 1
    if i > maxLineBytes then
      corrupt s!"{r.path}: line exceeds {maxLineBytes} bytes"
    if i < a.size then break
    unless ← r.fill do break
  let a ← r.ahead.swap .empty
  let line := a.extract 0 i
  let next := min (i + 1) a.size
  r.ahead.set (a.extract next a.size)
  r.pos.modify (· + next)
  return line

def isBlank (b : ByteArray) : Bool :=
  b.foldl (init := true) fun ok c => ok && (c == 32 || (9 ≤ c && c ≤ 13))

/-- The JSON object of a line, or why it is not one. -/
def parseLine (b : ByteArray) : Except String Json := do
  let some s := String.fromUTF8? b | throw "not UTF-8"
  let j ← Json.parse s
  match j with
  | .obj _ => return j
  | _ => throw "not a JSON object"

/-- Fold `f` over (line number from 1, byte offset, raw bytes without `\n`) of every line. -/
def forRawLines {σ} (path : System.FilePath) (init : σ)
    (f : σ → Nat → Nat → ByteArray → IO σ) : IO σ := do
  let h ← IO.FS.Handle.mk path .read
  let mut acc := init
  let mut carry := ByteArray.empty
  let mut ofs := 0           -- file offset of the first byte of `carry`
  let mut no := 0
  repeat
    let b ← h.read 1048576
    if b.isEmpty then break
    let mut start := 0
    for i in [0:b.size] do
      if b[i]! == 10 then
        if carry.size + (i - start) > maxLineBytes then
          corrupt s!"{path}:{no + 1}: line exceeds {maxLineBytes} bytes"
        let line := carry ++ b.extract start i
        no := no + 1
        acc ← f acc no ofs line
        ofs := ofs + line.size + 1
        carry := .empty
        start := i + 1
    if carry.size + (b.size - start) > maxLineBytes then
      corrupt s!"{path}:{no + 1}: line exceeds {maxLineBytes} bytes"
    carry := carry ++ b.extract start b.size
  if !carry.isEmpty then
    acc ← f acc (no + 1) ofs carry
  return acc

/-- Fold `f` over (line number, byte offset, raw line, object) of the non-blank lines of a
JSONL file under the reader policy; a dropped torn last line is appended to `notes`. -/
def forLines {σ} (path : System.FilePath) (notes : IO.Ref (Array String)) (init : σ)
    (f : σ → Nat → Nat → ByteArray → Json → IO σ) : IO σ := do
  let (acc, bad) ← forRawLines path (init, (none : Option (Nat × String))) fun (acc, bad) no ofs raw => do
    if isBlank raw then return (acc, bad)
    if let some (n, why) := bad then corrupt s!"{path}:{n}: {why}"
    match parseLine raw with
    | .ok j => return (← f acc no ofs raw j, none)
    | .error e => return (acc, some (no, s!"not JSON ({e})"))
  if let some (n, why) := bad then
    notes.modify (·.push s!"{path}:{n}: torn last line dropped ({why})")
  return acc

/-- SHA-256 of a whole file, read in 4 MiB pieces. -/
def fileSha256 (path : System.FilePath) : IO ByteArray := do
  let h ← IO.FS.Handle.mk path .read
  let mut s := Sha256.init
  repeat
    let b ← h.read 4194304
    if b.isEmpty then break
    s := s.update b
  return s.finish

end AIRLean.Rec
