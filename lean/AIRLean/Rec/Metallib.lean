import AIRLean.Rec.Sha256

/-!
# Metallib (MTLB) bitcode provenance

Pure-Lean reader of Apple's `.metallib` container (`MTLB` header + function table) to extract
a kernel's wrapped LLVM bitcode slice and bind witness certificates to the recorded library's
bitcode hash (`Rec/Cert.lean`, `docs/lean.md` "Trust base").
-/

namespace AIRLean.Rec.Metallib
open AIRLean.Rec

private def u16le (b : ByteArray) (o : Nat) : Nat :=
  (b.get! o).toNat ||| ((b.get! (o + 1)).toNat <<< 8)

private def u32le (b : ByteArray) (o : Nat) : Nat :=
  (b.get! o).toNat |||
  ((b.get! (o + 1)).toNat <<< 8) |||
  ((b.get! (o + 2)).toNat <<< 16) |||
  ((b.get! (o + 3)).toNat <<< 24)

private def u64le (b : ByteArray) (o : Nat) : Nat :=
  u32le b o ||| (u32le b (o + 4) <<< 32)

private def asciiEq (b : ByteArray) (o : Nat) (s : String) : Bool :=
  let want := s.toUTF8
  o + want.size ≤ b.size &&
  (List.range want.size).all fun i => b.get! (o + i) == want.get! i

private def cstr? (b : ByteArray) (lo hi : Nat) : Option String := Id.run do
  let mut stop := lo
  while stop < hi && b.get! stop != 0 do
    stop := stop + 1
  return String.fromUTF8? (b.extract lo stop)

/-- Locate `(bitcode_offset, bitcode_size)` for `kernel` in raw `MTLB` bytes `data`. -/
def findBitcodeRange (data : ByteArray) (kernel : String) : Except String (Nat × Nat) := Id.run do
  if data.size < 0x58 then
    return .error "metallib shorter than 0x58-byte header"
  if !asciiEq data 0 "MTLB" then
    return .error "not a metallib (missing MTLB magic)"
  let flOff := u64le data 0x18
  let flSize := u64le data 0x20
  let bcOff := u64le data 0x48
  if flOff < 0x58 || bcOff < 0x58 then
    return .error "metallib section offset overlaps 0x58-byte header"
  if flOff + flSize + 4 > data.size then
    return .error "metallib function table lies past end of file"
  let count := u32le data flOff
  if count * 4 > flSize then
    return .error "metallib function count exceeds table size"
  let mut p := flOff + 4
  let flEnd := flOff + flSize + 4
  let mut found? : Option (Nat × Nat) := none
  for _ in [0:count] do
    if p + 4 > flEnd then
      return .error "truncated metallib function entry"
    let sz := u32le data p
    if sz < 4 || p + sz > flEnd then
      return .error "malformed metallib function entry size"
    let mut q := p + 4
    let entryEnd := p + sz
    let mut name? : Option String := none
    let mut mdsz? : Option Nat := none
    let mut bcRel? : Option Nat := none
    while q + 4 ≤ entryEnd do
      if asciiEq data q "ENDT" then
        break
      if q + 6 > entryEnd then
        return .error "truncated metallib tag"
      let ln := u16le data (q + 4)
      let valStart := q + 6
      let valEnd := valStart + ln
      if valEnd > entryEnd then
        return .error "metallib tag extends past entry"
      if asciiEq data q "NAME" then
        match cstr? data valStart valEnd with
        | some s => name? := some s
        | none => return .error "metallib NAME tag contains invalid UTF-8"
      else if asciiEq data q "MDSZ" && ln ≥ 8 then
        mdsz? := some (u64le data valStart)
      else if asciiEq data q "OFFT" && ln ≥ 24 then
        bcRel? := some (u64le data (valStart + 16))
      q := valEnd
    if name? == some kernel then
      match bcRel?, mdsz? with
      | some rel, some mdsz =>
        let off := bcOff + rel
        if off + mdsz > data.size then
          return .error s!"bitcode range [{off}, +{mdsz}) lies past end of metallib"
        if !(off + mdsz ≤ flOff || flEnd ≤ off) then
          return .error s!"bitcode range [{off}, +{mdsz}) overlaps metallib function table"
        if found?.isSome then
          return .error s!"duplicate metallib function entry for '{kernel}'"
        found? := some (off, mdsz)
      | _, _ => return .error s!"metallib entry for {kernel} lacks OFFT or MDSZ"
    p := entryEnd
  match found? with
  | some range => return .ok range
  | none => return .error s!"function '{kernel}' not found in metallib"

private def maxUntrustedLibrary : Nat := 256 * 1024 * 1024

private def checkMetallibPath (metallibPath : String) : IO (Except String System.FilePath) := do
  let untrusted ← IO.getEnv "AIRLEAN_UNTRUSTED"
  let mut p : System.FilePath := metallibPath
  if let some libs := untrusted then
    if !libs.isEmpty then
      let libsP : System.FilePath := libs
      let lmd ← try libsP.symlinkMetadata catch _ =>
        return .error s!"{metallibPath} lies outside the recording's libs/ folder (refused with --untrusted)"
      if lmd.type == .symlink then
        return .error s!"{metallibPath}: the recording's libs/ folder is a symbolic link (refused with --untrusted)"
      let rlibs ← try IO.FS.realPath libsP catch _ =>
        return .error s!"{metallibPath} lies outside the recording's libs/ folder (refused with --untrusted)"
      let rpath ← try IO.FS.realPath p catch _ =>
        return .error s!"{metallibPath} lies outside the recording's libs/ folder (refused with --untrusted)"
      let ls := rlibs.toString
      let ps := rpath.toString
      if !(ps == ls || ps.startsWith (ls ++ "/")) then
        return .error s!"{metallibPath} lies outside the recording's libs/ folder (refused with --untrusted)"
      p := rpath
  let md ← try p.metadata catch e =>
    return .error s!"cannot stat metallib {metallibPath}: {e}"
  if md.type != .file then
    return .error s!"metallib {metallibPath} is not a regular file"
  if let some libs := untrusted then
    if !libs.isEmpty && md.byteSize.toNat > maxUntrustedLibrary then
      return .error s!"metallib {metallibPath} has {md.byteSize.toNat} bytes, above the --untrusted cap"
  return .ok p

/-- Extract the raw LLVM bitcode bytes of `kernel` from `metallibPath`. -/
def extractBitcode (metallibPath kernel : String) : IO (Except String ByteArray) := do
  let p ← match ← checkMetallibPath metallibPath with
    | .error e => return .error e
    | .ok p => pure p
  let data ← try IO.FS.readBinFile p
    catch e => return .error s!"cannot read metallib {metallibPath}: {e}"
  match findBitcodeRange data kernel with
  | .error e => return .error e
  | .ok (off, sz) =>
    let bc := data.extract off (off + sz)
    if bc.size < 4 then
      return .error s!"bitcode for '{kernel}' is too short"
    let m0 := bc.get! 0; let m1 := bc.get! 1; let m2 := bc.get! 2; let m3 := bc.get! 3
    let wrapped := m0 == 0xde && m1 == 0xc0 && m2 == 0x17 && m3 == 0x0b
    let raw := m0 == 0x42 && m1 == 0x43 && m2 == 0xc0 && m3 == 0xde
    if !wrapped && !raw then
      return .error s!"unexpected bitcode magic for '{kernel}'"
    return .ok bc

/-- Drop a leading `; ModuleID = ...` comment line (whose text names the temporary input file
passed to `metal-opt -S`) so disassembly from stdin and disassembly from a temp file match
byte-for-byte. -/
def stripModuleId (bs : ByteArray) : ByteArray := Id.run do
  let pref := "; ModuleID = ".toUTF8
  if bs.size < pref.size then return bs
  for i in [0:pref.size] do
    if bs.get! i != pref.get! i then return bs
  let mut nl := pref.size
  while nl < bs.size && bs.get! nl != 0x0a do
    nl := nl + 1
  if nl < bs.size then bs.extract (nl + 1) bs.size else ByteArray.empty

private def quoteSB (s : String) : String :=
  "\"" ++ (s.replace "\\" "\\\\").replace "\"" "\\\"" ++ "\""

private def ancestorsOf (p : System.FilePath) : List String := Id.run do
  let mut out : List String := []
  let mut cur : Option System.FilePath := p.parent
  for _ in [0:64] do
    match cur with
    | none => break
    | some d =>
      let s := d.toString
      if !out.contains s then out := s :: out
      if d.parent == some d then break
      cur := d.parent
  return out

private def toolchainRoot (exe : System.FilePath) : System.FilePath := Id.run do
  let mut cur : Option System.FilePath := exe.parent
  for _ in [0:64] do
    match cur with
    | none => break
    | some d =>
      if d.toString.endsWith ".xctoolchain" then return d
      if d.parent == some d then break
      cur := d.parent
  return (exe.parent.bind (·.parent)).bind (·.parent) |>.getD exe

private def sandboxProfile (tools : System.FilePath) : String :=
  let ts := tools.toString
  let ancMeta := String.intercalate " " ((ancestorsOf tools).map fun a => s!"(literal {quoteSB a})")
  String.intercalate "\n" [
    "(version 1)",
    "(deny default)",
    s!"(allow process-exec (subpath {quoteSB ts}))",
    "(allow process-fork)",
    "(allow sysctl-read)",
    s!"(allow file-read-metadata {ancMeta})",
    s!"(allow file-read* (literal \"/\") (subpath \"/System\") (subpath \"/usr\") (literal \"/dev/null\") (literal \"/dev/urandom\") (literal \"/dev/random\") (subpath {quoteSB ts}))",
    "(allow file-write* (literal \"/dev/null\"))",
    "(deny file-read* (subpath \"/usr/local\"))"
  ]

private def resolveMetalOpt : IO (Except String System.FilePath) := do
  let r ← try
      IO.Process.output {
        cmd := "/usr/bin/env"
        args := #["-i", "PATH=/usr/bin:/bin", "/usr/bin/xcrun", "-sdk", "macosx", "--find", "metal-opt"]
      }
    catch e => return .error s!"cannot run xcrun --find metal-opt: {e}"
  if r.exitCode != 0 then
    return .error s!"xcrun --find metal-opt failed (exit {r.exitCode}): {r.stderr.take 240}"
  let exe := r.stdout.trimAscii.toString
  if exe.isEmpty then return .error "xcrun --find metal-opt returned empty path"
  try return .ok (← IO.FS.realPath exe)
  catch _ => return .ok exe

private def maxDisasmStdout : Nat := 256 * 1024 * 1024
private def maxDisasmStderr : Nat := 1024 * 1024

private def readBounded (h : IO.FS.Handle) (cap : Nat) (overflow : IO.Ref Bool) :
    IO (Except String ByteArray) := do
  let mut out := ByteArray.empty
  repeat
    let chunk ← h.read 65536
    if chunk.isEmpty then break
    if out.size + chunk.size > cap then
      overflow.set true
      return .error s!"metal-opt -S output exceeded {cap} byte cap"
    out := out ++ chunk
  return .ok out

private def readCappedStderr (h : IO.FS.Handle) (cap : Nat) : IO ByteArray := do
  let mut out := ByteArray.empty
  repeat
    let chunk ← h.read 65536
    if chunk.isEmpty then break
    if out.size < cap then
      let take := min (cap - out.size) chunk.size
      out := out ++ chunk.extract 0 take
  return out

private def waitWithTimeout {cfg} (child : IO.Process.Child cfg) (timeoutMs : Nat)
    (overflow : IO.Ref Bool) : IO (Except String UInt32) := do
  let mut elapsed : Nat := 0
  let stepMs : UInt32 := 20
  while elapsed < timeoutMs do
    if ← overflow.get then
      try child.kill catch _ => pure ()
      let _ ← try child.wait catch _ => pure 1
      return .error s!"metal-opt -S output exceeded {maxDisasmStdout} byte cap"
    if let some rc ← child.tryWait then
      return .ok rc
    IO.sleep stepMs
    elapsed := elapsed + stepMs.toNat
  try child.kill catch _ => pure ()
  let _ ← try child.wait catch _ => pure 1
  return .error s!"metal-opt -S timed out after {timeoutMs / 1000}s"

private def spawnStdinWriter (stdin : IO.FS.Handle) (data : ByteArray) : IO (Task (Except IO.Error Unit)) :=
  IO.asTask do
    try
      stdin.write data
      stdin.flush
    catch _ => pure ()

/-- Disassemble wrapped/raw AIR bitcode `bc` to textual `.ll` using Apple's `metal-opt -S`
(part of the trust base, `docs/lean.md` "Trust base"). Runs with a scrubbed environment and a
120s timeout; under `AIRLEAN_UNTRUSTED`, runs inside a deny-default `sandbox-exec` profile. -/
def disassembleBitcode (bc : ByteArray) : IO (Except String ByteArray) := do
  let untrusted := ((← IO.getEnv "AIRLEAN_UNTRUSTED").map (!·.isEmpty)).getD false
  let (cmd, args) ← if untrusted then do
      let exe ← match ← resolveMetalOpt with
        | .error e => return .error e
        | .ok p => pure p
      let root ← try IO.FS.realPath (toolchainRoot exe) catch _ => pure (toolchainRoot exe)
      let prof := sandboxProfile root
      pure ("/usr/bin/env", #["-i", "PATH=/usr/bin:/bin", "/usr/bin/sandbox-exec", "-p", prof, exe.toString, "-S", "-o", "-"])
    else
      pure ("/usr/bin/env", #["-i", "PATH=/usr/bin:/bin", "/usr/bin/xcrun", "-sdk", "macosx", "metal-opt", "-S", "-o", "-"])
  let child ← try
      IO.Process.spawn {
        cmd := cmd
        args := args
        stdin := .piped
        stdout := .piped
        stderr := .piped
      }
    catch e => return .error s!"cannot spawn {cmd}: {e}"
  let overflow ← IO.mkRef false
  let outTask ← IO.asTask (readBounded child.stdout maxDisasmStdout overflow)
  let errTask ← IO.asTask (readCappedStderr child.stderr maxDisasmStderr)
  let (inTask, child) ← do
    let (stdin, child) ← child.takeStdin
    let t ← spawnStdinWriter stdin bc
    pure (t, child)
  let exitCode ← match ← waitWithTimeout child 120000 overflow with
    | .error e =>
      let _ := inTask.get
      return .error e
    | .ok rc => pure rc
  let _ := inTask.get
  let stdoutRes ← IO.ofExcept outTask.get
  let stderrBytes ← IO.ofExcept errTask.get
  let stderr := (String.fromUTF8? stderrBytes).getD ""
  if exitCode != 0 then
    return .error s!"metal-opt -S failed (exit {exitCode}): {stderr.take 240}"
  match stdoutRes with
  | .error e => return .error e
  | .ok stdout => return .ok stdout

end AIRLean.Rec.Metallib
