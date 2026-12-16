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

private def cstr (b : ByteArray) (lo hi : Nat) : String := Id.run do
  let mut stop := lo
  while stop < hi && b.get! stop != 0 do
    stop := stop + 1
  return String.fromUTF8! (b.extract lo stop)

/-- Locate `(bitcode_offset, bitcode_size)` for `kernel` in raw `MTLB` bytes `data`. -/
def findBitcodeRange (data : ByteArray) (kernel : String) : Except String (Nat × Nat) := Id.run do
  if data.size < 0x58 then
    return .error "metallib shorter than 0x58-byte header"
  if !asciiEq data 0 "MTLB" then
    return .error "not a metallib (missing MTLB magic)"
  let flOff := u64le data 0x18
  let flSize := u64le data 0x20
  let bcOff := u64le data 0x48
  if flOff + flSize + 4 > data.size then
    return .error "metallib function table lies past end of file"
  let count := u32le data flOff
  let mut p := flOff + 4
  let flEnd := flOff + flSize + 4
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
        name? := some (cstr data valStart valEnd)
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
        return .ok (off, mdsz)
      | _, _ => return .error s!"metallib entry for {kernel} lacks OFFT or MDSZ"
    p := entryEnd
  return .error s!"function '{kernel}' not found in metallib"

/-- Extract the raw LLVM bitcode bytes of `kernel` from `metallibPath`. -/
def extractBitcode (metallibPath kernel : String) : IO (Except String ByteArray) := do
  let data ← try IO.FS.readBinFile metallibPath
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

/-- Disassemble wrapped/raw AIR bitcode `bc` to textual `.ll` using Apple's `metal-opt -S`
(part of the trust base, `docs/lean.md` "Trust base"). -/
def disassembleBitcode (bc : ByteArray) : IO (Except String ByteArray) := do
  let child ← try
      IO.Process.spawn {
        cmd := "xcrun"
        args := #["-sdk", "macosx", "metal-opt", "-S", "-o", "-"]
        stdin := .piped
        stdout := .piped
        stderr := .piped
      }
    catch e => return .error s!"cannot spawn xcrun metal-opt: {e}"
  let child ← do
    let (stdin, child) ← child.takeStdin
    stdin.write bc
    stdin.flush
    pure child
  let outTask ← IO.asTask child.stdout.readToEnd
  let errTask ← IO.asTask child.stderr.readToEnd
  let exitCode ← child.wait
  let stdout ← IO.ofExcept outTask.get
  let stderr ← IO.ofExcept errTask.get
  if exitCode != 0 then
    return .error s!"metal-opt -S failed (exit {exitCode}): {stderr.take 240}"
  return .ok stdout.toUTF8

end AIRLean.Rec.Metallib
