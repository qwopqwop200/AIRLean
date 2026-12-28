import AIRLean.IR.Metallib
import AIRLean.Rec.File

/-!
# Metallib (MTLB) bitcode provenance

Pure-Lean reader of Apple's `.metallib` container (`MTLB` header + function table) to extract
a kernel's wrapped LLVM bitcode slice and bind witness certificates to the recorded library's
bitcode hash (`Rec/Cert.lean`, `docs/lean.md` "Trust base").
-/

namespace AIRLean.Rec.Metallib
open AIRLean.Rec AIRLean.IR.Metallib

/-- Locate `(bitcode_offset, bitcode_size)` for `kernel` in raw `MTLB` bytes `data`. -/
def findBitcodeRange (data : ByteArray) (kernel : String) : Except String (Nat × Nat) := Id.run do
  if data.size < 0x58 then return .error "metallib shorter than 0x58-byte header"
  if !hasMagic data then return .error "not a metallib (missing MTLB magic)"
  let flOff := readU64LE data 0x18; let flSize := readU64LE data 0x20; let bcOff := readU64LE data 0x48
  if flOff < 0x58 || bcOff < 0x58 then return .error "metallib section offset overlaps 0x58-byte header"
  if flOff + flSize + 4 > data.size then return .error "metallib function table lies past end of file"
  let count := readU32LE data flOff
  if count * 4 > flSize then return .error "metallib function count exceeds table size"
  let mut p := flOff + 4; let flEnd := flOff + flSize + 4
  let mut found? : Option (Nat × Nat) := none
  for _ in [0:count] do
    if p + 4 > flEnd then return .error "truncated metallib function entry"
    let sz := readU32LE data p
    if sz < 4 || p + sz > flEnd then return .error "malformed metallib function entry size"
    let mut q := p + 4; let entryEnd := p + sz
    let mut name? : Option String := none; let mut mdsz? : Option Nat := none; let mut bcRel? : Option Nat := none
    while q + 4 ≤ entryEnd do
      if tagEq4 data q 0x45 0x4e 0x44 0x54 then break -- ENDT
      if q + 6 > entryEnd then return .error "truncated metallib tag"
      let ln := (readU16LE data (q + 4)).toNat
      let valStart := q + 6; let valEnd := valStart + ln
      if valEnd > entryEnd then return .error "metallib tag extends past entry"
      if tagEq4 data q 0x4e 0x41 0x4d 0x45 then -- NAME
        let some s := readCStr? data valStart valEnd | return .error "metallib NAME tag contains invalid UTF-8"
        name? := some s
      else if tagEq4 data q 0x4d 0x44 0x53 0x5a && ln ≥ 8 then mdsz? := some (readU64LE data valStart)
      else if tagEq4 data q 0x4f 0x46 0x46 0x54 && ln ≥ 24 then bcRel? := some (readU64LE data (valStart + 16))
      q := valEnd
    if name? == some kernel then
      let (some rel, some mdsz) := (bcRel?, mdsz?) | return .error s!"metallib entry for {kernel} lacks OFFT or MDSZ"
      let off := bcOff + rel
      if off + mdsz > data.size then return .error s!"bitcode range [{off}, +{mdsz}) lies past end of metallib"
      if !(off + mdsz ≤ flOff || flEnd ≤ off) then return .error s!"bitcode range [{off}, +{mdsz}) overlaps metallib function table"
      if found?.isSome then return .error s!"duplicate metallib function entry for '{kernel}'"
      found? := some (off, mdsz)
    p := entryEnd
  match found? with
  | some range => return .ok range
  | none => return .error s!"function '{kernel}' not found in metallib"

private def maxUntrustedLibrary : Nat := 256 * 1024 * 1024

private def checkMetallibPath (metallibPath : String) : IO (Except String System.FilePath) := do
  let envVal? := (← IO.getEnv "AIRLEAN_UNTRUSTED").filter (!·.isEmpty)
  let isUntrusted := envVal?.isSome
  let mut p : System.FilePath := metallibPath
  match envVal? with
  | some v =>
    if isUntrustedBoolToken v then
      let md ← try p.symlinkMetadata catch e => return .error s!"cannot stat metallib {metallibPath}: {e}"
      if md.type != .file then
        return .error s!"metallib {metallibPath} is not a regular file (or is a symlink)"
      if md.byteSize.toNat > maxUntrustedLibrary then
        return .error s!"metallib {metallibPath} has {md.byteSize.toNat} bytes, above the --untrusted cap"
      return .ok p
    else
      match ← confineLibsPath v p metallibPath with
      | .ok rp => p := rp
      | .error e => return .error e
  | none => pure ()
  let md ← try p.metadata catch e => return .error s!"cannot stat metallib {metallibPath}: {e}"
  if md.type != .file then return .error s!"metallib {metallibPath} is not a regular file"
  if isUntrusted && md.byteSize.toNat > maxUntrustedLibrary then
    return .error s!"metallib {metallibPath} has {md.byteSize.toNat} bytes, above the --untrusted cap"
  return .ok p

/-- Extract the raw LLVM bitcode bytes of `kernel` from `metallibPath`. -/
def extractBitcode (metallibPath kernel : String) : IO (Except String ByteArray) := do
  let p ← match ← checkMetallibPath metallibPath with | .ok p => pure p | .error e => return .error e
  let data ← try IO.FS.readBinFile p catch e => return .error s!"cannot read metallib {metallibPath}: {e}"
  let (off, sz) ← match findBitcodeRange data kernel with | .ok r => pure r | .error e => return .error e
  let bc := data.extract off (off + sz)
  if bc.size < 4 then return .error s!"bitcode for '{kernel}' is too short"
  let okMagic := tagEq4 bc 0 0xde 0xc0 0x17 0x0b || tagEq4 bc 0 0x42 0x43 0xc0 0xde
  if !okMagic then return .error s!"unexpected bitcode magic for '{kernel}'"
  return .ok bc

/-- Drop a leading `; ModuleID = ...` comment line so stdin and temp-file disassemblies match. -/
def stripModuleId (bs : ByteArray) : ByteArray := Id.run do
  let pref := "; ModuleID = ".toUTF8
  if bs.size < pref.size then return bs
  for i in [0:pref.size] do if bs.get! i != pref.get! i then return bs
  let mut nl := pref.size
  while nl < bs.size && bs.get! nl != 0x0a do nl := nl + 1
  if nl < bs.size then bs.extract (nl + 1) bs.size else ByteArray.empty

private def quoteSB (s : String) : String :=
  "\"" ++ (s.replace "\\" "\\\\").replace "\"" "\\\"" ++ "\""

private def parentChain (p : System.FilePath) : List System.FilePath := Id.run do
  let mut out : List System.FilePath := []; let mut cur := p.parent
  for _ in [0:64] do
    let some d := cur | break
    out := d :: out
    if d.parent == some d then break
    cur := d.parent
  return out.reverse

private def ancestorsOf (p : System.FilePath) : List String :=
  (parentChain p).foldl (fun acc d => let s := d.toString; if acc.contains s then acc else s :: acc) []

private def toolchainRoot (exe : System.FilePath) : System.FilePath :=
  ((parentChain exe).find? (·.toString.endsWith ".xctoolchain")).getD
    ((exe.parent.bind (·.parent)).bind (·.parent) |>.getD exe)

private def sandboxProfile (tools : System.FilePath) : String :=
  let ts := tools.toString
  let ancMeta := String.intercalate " " ((ancestorsOf tools).map fun a => s!"(literal {quoteSB a})")
  String.intercalate "\n" [
    "(version 1)", "(deny default)",
    s!"(allow process-exec (subpath {quoteSB ts}))",
    "(allow process-fork)", "(allow sysctl-read)",
    "(allow file-map-executable)",
    s!"(allow file-read-metadata {ancMeta})",
    s!"(allow file-read* (literal \"/\") (subpath \"/System\") (subpath \"/usr\") (literal \"/dev/null\") (literal \"/dev/urandom\") (literal \"/dev/random\") (subpath {quoteSB ts}))",
    "(allow file-write* (literal \"/dev/null\"))",
    "(deny file-read* (subpath \"/usr/local\"))"
  ]

private def resolveMetalOpt : IO (Except String System.FilePath) := do
  let r ← try IO.Process.output {
      cmd := "/usr/bin/env"
      args := #["-i", "PATH=/usr/bin:/bin", "/usr/bin/xcrun", "-sdk", "macosx", "--find", "metal-opt"]
    } catch e => return .error s!"cannot run xcrun --find metal-opt: {e}"
  if r.exitCode != 0 then
    return .error s!"xcrun --find metal-opt failed (exit {r.exitCode}): {r.stderr.take 240}"
  let exe := r.stdout.trimAscii.toString
  if exe.isEmpty then return .error "xcrun --find metal-opt returned empty path"
  try return .ok (← IO.FS.realPath exe) catch _ => return .ok exe

private def maxDisasmStdout : Nat := 256 * 1024 * 1024
private def maxDisasmStderr : Nat := 1024 * 1024

private def readBounded (h : IO.FS.Handle) (cap : Nat) (overflow : IO.Ref Bool) :
    IO (Except String ByteArray) := do
  let mut out := ByteArray.empty
  repeat
    let chunk ← h.read 65536
    if chunk.isEmpty then break
    if out.size + chunk.size > cap then
      overflow.set true; return .error s!"metal-opt -S output exceeded {cap} byte cap"
    out := out ++ chunk
  return .ok out

private def readCappedStderr (h : IO.FS.Handle) (cap : Nat) : IO ByteArray := do
  let mut out := ByteArray.empty
  repeat
    let chunk ← h.read 65536
    if chunk.isEmpty then break
    if out.size < cap then out := out ++ chunk.extract 0 (min (cap - out.size) chunk.size)
  return out

private def waitWithTimeout {cfg} (child : IO.Process.Child cfg) (timeoutMs : Nat)
    (overflow : IO.Ref Bool) : IO (Except String UInt32) := do
  let failWith (msg : String) : IO (Except String UInt32) := do
    try child.kill catch _ => pure ()
    let _ ← try child.wait catch _ => pure 1
    return .error msg
  let mut elapsed : Nat := 0; let stepMs : UInt32 := 20
  while elapsed < timeoutMs do
    if ← overflow.get then return ← failWith s!"metal-opt -S output exceeded {maxDisasmStdout} byte cap"
    if let some rc ← child.tryWait then return .ok rc
    IO.sleep stepMs; elapsed := elapsed + stepMs.toNat
  failWith s!"metal-opt -S timed out after {timeoutMs / 1000}s"

/-- Disassemble wrapped/raw AIR bitcode `bc` to textual `.ll` using Apple's `metal-opt -S`
(part of the trust base, `docs/lean.md` "Trust base"). Runs with a scrubbed environment and a
120s timeout; under `untrusted` or `AIRLEAN_UNTRUSTED`, runs inside a deny-default `sandbox-exec` profile. -/
def disassembleBitcode (bc : ByteArray) (untrusted : Bool := false) : IO (Except String ByteArray) := do
  let isUntrusted := untrusted || ((← IO.getEnv "AIRLEAN_UNTRUSTED").map (!·.isEmpty)).getD false
  let (cmd, args) ← if isUntrusted then do
      let exe ← match ← resolveMetalOpt with | .ok p => pure p | .error e => return .error e
      let root ← try IO.FS.realPath (toolchainRoot exe) catch _ => pure (toolchainRoot exe)
      pure ("/usr/bin/env", #["-i", "PATH=/usr/bin:/bin", "/usr/bin/sandbox-exec", "-p", sandboxProfile root, exe.toString, "-S", "-o", "-"])
    else
      pure ("/usr/bin/env", #["-i", "PATH=/usr/bin:/bin", "/usr/bin/xcrun", "-sdk", "macosx", "metal-opt", "-S", "-o", "-"])
  let child ← try IO.Process.spawn { cmd, args, stdin := .piped, stdout := .piped, stderr := .piped }
    catch e => return .error s!"cannot spawn {cmd}: {e}"
  let overflow ← IO.mkRef false
  let outTask ← IO.asTask (readBounded child.stdout maxDisasmStdout overflow)
  let errTask ← IO.asTask (readCappedStderr child.stderr maxDisasmStderr)
  let (stdin, child) ← child.takeStdin
  let inTask ← IO.asTask do try stdin.write bc; stdin.flush catch _ => pure ()
  let exitCode ← match ← waitWithTimeout child 120000 overflow with
    | .error e => let _ := inTask.get; return .error e
    | .ok rc => pure rc
  let _ := inTask.get
  let stdoutRes ← IO.ofExcept outTask.get
  let stderr := (String.fromUTF8? (← IO.ofExcept errTask.get)).getD ""
  if exitCode != 0 then return .error s!"metal-opt -S failed (exit {exitCode}): {stderr.take 240}"
  return stdoutRes

end AIRLean.Rec.Metallib
