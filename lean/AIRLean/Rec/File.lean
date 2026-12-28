import Lean.Data.Json
import AIRLean.Rec.Sha256

/-!
# Reading recording files in bounded memory

`Reader` reads a file forward from any byte position: Lean core has no `seek`, so a forward move
reads and drops the bytes in between and a backward one starts again from the start. Recording
files reach gigabytes; nothing here holds more than one line or one record.

`forLines` streams the lines of a JSONL file with the recording-format torn-line policy
(`docs/architecture.md`): blank lines are skipped; a line that is not a JSON object is
corruption (an error naming the file and line) unless it is the last one, which a writer that died
leaves torn: it is dropped with a note. Lines end at `\n` only (the recorder never writes bare `\r`
outside a JSON string escape).
-/

namespace AIRLean.Rec
open Lean

/-- Maximum length of a single JSONL line (128 MiB). -/
def maxLineBytes : Nat := 128 <<< 20

/-- An error that names a corrupt recording (exit 4). -/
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

/-- Pop up to `n` buffered bytes from `ahead`. -/
private def Reader.drainAhead (r : Reader) (n : Nat) : IO ByteArray := do
  let a ← r.ahead.swap .empty
  r.ahead.set (a.extract n a.size)
  return a.extract 0 n

/-- Up to `n` bytes from the current position (fewer only at the end of the file). -/
def Reader.read (r : Reader) (n : Nat) : IO ByteArray := do
  let mut out ← r.drainAhead n
  while out.size < n do
    let b ← r.h.read (min (n - out.size) (1 <<< 22)).toUSize
    if b.isEmpty then break
    out := out ++ b
  r.pos.modify (· + out.size)
  return out

/-- Move to byte `ofs`. -/
def Reader.seek (r : Reader) (ofs : Nat) : IO Unit := do
  if ofs < (← r.pos.get) then
    r.h.rewind; r.pos.set 0; r.ahead.set .empty
  let dropped ← r.drainAhead (ofs - (← r.pos.get))
  r.pos.modify (· + dropped.size)
  while (← r.pos.get) < ofs do
    let b ← r.h.read (min (ofs - (← r.pos.get)) (1 <<< 22)).toUSize
    if b.isEmpty then break
    r.pos.modify (· + b.size)

/-- The bytes from the current position to the next `\n` (excluded, and passed) or EOF. -/
def Reader.line (r : Reader) : IO ByteArray := do
  let mut i := 0
  repeat
    let a ← r.ahead.get
    while i < a.size && i ≤ maxLineBytes && a[i]! != 10 do i := i + 1
    if i > maxLineBytes then corrupt s!"{r.path}: line exceeds {maxLineBytes} bytes"
    if i < a.size then break
    unless ← r.fill do break
  let a ← r.ahead.swap .empty
  let next := min (i + 1) a.size
  r.ahead.set (a.extract next a.size)
  r.pos.modify (· + next)
  return a.extract 0 i

def isBlank (b : ByteArray) : Bool :=
  b.foldl (init := true) fun ok c => ok && (c == 32 || (9 ≤ c && c ≤ 13))

/-- The JSON object of a line, or why it is not one. -/
def parseLine (b : ByteArray) : Except String Json := do
  let some s := String.fromUTF8? b | throw "not UTF-8"
  match ← Json.parse s with
  | j@(.obj _) => return j
  | _ => throw "not a JSON object"

/-- Fold `f` over (line number from 1, byte offset, raw bytes without `\n`) of every line. -/
def forRawLines {σ} (path : System.FilePath) (init : σ)
    (f : σ → Nat → Nat → ByteArray → IO σ) : IO σ := do
  let h ← IO.FS.Handle.mk path .read
  let checkLen (len no : Nat) : IO Unit :=
    if len > maxLineBytes then corrupt s!"{path}:{no + 1}: line exceeds {maxLineBytes} bytes" else pure ()
  let mut acc := init; let mut carry := ByteArray.empty; let mut ofs := 0; let mut no := 0
  repeat
    let b ← h.read 1048576
    if b.isEmpty then break
    let mut start := 0
    for i in [0:b.size] do
      if b[i]! == 10 then
        checkLen (carry.size + (i - start)) no
        let line := carry ++ b.extract start i
        no := no + 1; acc ← f acc no ofs line
        ofs := ofs + line.size + 1; carry := .empty; start := i + 1
    checkLen (carry.size + (b.size - start)) no
    carry := carry ++ b.extract start b.size
  if !carry.isEmpty then acc ← f acc (no + 1) ofs carry
  return acc

/-- Fold `f` over non-blank lines of a JSONL file; drops a torn last line with a note. -/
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

/-- Check that `dir` is not a symlink and `path` resolves inside `dir` (or equals `dir` when
`allowEqual`). Returns `.ok realPath`, `.error true` if `dir` is a symlink, or `.error false`. -/
def confinePath (dir path : System.FilePath) (allowEqual : Bool := true) :
    IO (Except Bool System.FilePath) := do
  let dmd ← try dir.symlinkMetadata catch _ => return .error false
  if dmd.type == .symlink then return .error true
  let rdir ← try IO.FS.realPath dir catch _ => return .error false
  let rpath ← try IO.FS.realPath path catch _ => return .error false
  let ls := rdir.toString; let ps := rpath.toString
  let inside := (allowEqual && ps == ls) ||
    (if ls == "/" then ps.startsWith "/" else ps.startsWith (ls ++ "/"))
  return if inside then .ok rpath else .error false

/-- True when `AIRLEAN_UNTRUSTED` is set as a boolean flag (`1`/`true`/`yes`, case-insensitive)
rather than a confinement directory path. -/
def isUntrustedBoolToken (s : String) : Bool :=
  let t := s.trimAscii.toString.toLower
  t == "1" || t == "true" || t == "yes"

/-- Maximum size of a recording or sidecar JSONL file under `--untrusted` (256 MiB). -/
def maxUntrustedRecFileBytes : Nat := 256 * 1024 * 1024

/-- Under `--untrusted`, verify `path` is a regular non-symlink file within `cap` bytes. -/
def checkUntrustedRecFile (path : System.FilePath) (label : String)
    (cap : Nat := maxUntrustedRecFileBytes) : IO (Except String Unit) := do
  let md ← try path.symlinkMetadata
    catch e => return .error s!"cannot stat {label} '{path}': {e}"
  if md.type != .file then
    return .error s!"refused non-regular {label} '{path}' under --untrusted"
  if md.byteSize.toNat > cap then
    return .error s!"{label} '{path}' has {md.byteSize.toNat} bytes, above the {cap} byte --untrusted cap"
  return .ok ()

/-- Under `--untrusted`, verify an optional sidecar file when present (`symlinkMetadata`).
Returns `.ok false` if absent, `.ok true` if regular and within `cap`, or `.error` otherwise. -/
def checkUntrustedOptRecFile (path : System.FilePath) (label : String)
    (cap : Nat := maxUntrustedRecFileBytes) : IO (Except String Bool) := do
  let md ← try path.symlinkMetadata
    catch e =>
      match e with
      | .noFileOrDirectory .. => return .ok false
      | other => return .error s!"cannot stat {label} '{path}': {other}"
  if md.type != .file then
    return .error s!"refused non-regular {label} '{path}' under --untrusted"
  if md.byteSize.toNat > cap then
    return .error s!"{label} '{path}' has {md.byteSize.toNat} bytes, above the {cap} byte --untrusted cap"
  return .ok true

/-- Under `--untrusted`, check that `path` resolves inside the recording's non-symlink `libs/`. -/
def confineLibsPath (libs path : System.FilePath) (label : String := path.toString) :
    IO (Except String System.FilePath) := do
  match ← confinePath libs path true with
  | .ok rp => return .ok rp
  | .error true => return .error s!"{label}: the recording's libs/ folder is a symbolic link (refused with --untrusted)"
  | .error false => return .error s!"{label} lies outside the recording's libs/ folder (refused with --untrusted)"

end AIRLean.Rec
