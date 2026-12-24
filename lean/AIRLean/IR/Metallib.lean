import AIRLean.Rec.Sha256

/-!
# Pure Lean 4 Apple `.metallib` (`MTLB`) Container Parser

Total, fuel-bounded parser for Apple's binary `.metallib` (`MTLB`) container format.
Validates the `0x58`-byte `MTLB` header, parses every function entry's tag stream
(`NAME`, `TYPE`, `HASH`, `MDSZ`, `OFFT`, `VERS`, `SOFF`, `ENDT`), slices each
function's embedded LLVM bitcode payload, and computes/verifies its SHA-256 digest
in pure Lean via `AIRLean.Rec.Sha256`.

All structural safety invariants (`parseMetallib_magic_ok`,
`parseMetallib_slices_in_bounds`, `parseMetallib_bitcode_size_eq`,
`findKernel_mem`, `parseMetallib_unique_check`) are proved with zero `sorry`
and using only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace AIRLean.IR.Metallib

open AIRLean.Rec

/-- Metal function type from the 1-byte `TYPE` tag in a `.metallib` function entry. -/
inductive FnKind where
  | vertex
  | fragment
  | kernel
  | unspecialized
  | visible
  | stitchable
  | intersection
  | mesh
  | object
  | unknown (raw : UInt8)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Decode a `TYPE` tag byte into `FnKind`. -/
def FnKind.ofUInt8 : UInt8 → FnKind
  | 0 => .vertex
  | 1 => .fragment
  | 2 => .kernel
  | 3 => .unspecialized
  | 4 => .visible
  | 5 => .stitchable
  | 6 => .intersection
  | 7 => .mesh
  | 8 => .object
  | b => .unknown b

/-- Canonical lowercase name of a `FnKind`. -/
def FnKind.toString : FnKind → String
  | .vertex => "vertex"
  | .fragment => "fragment"
  | .kernel => "kernel"
  | .unspecialized => "unspecialized"
  | .visible => "visible"
  | .stitchable => "stitchable"
  | .intersection => "intersection"
  | .mesh => "mesh"
  | .object => "object"
  | .unknown b => s!"unknown({b.toNat})"

instance : ToString FnKind := ⟨FnKind.toString⟩

/-- Parsed `0x58`-byte `MTLB` container header. -/
structure MetallibHeader where
  platform : UInt16
  versionMajor : UInt16
  versionMinor : UInt16
  fileType : UInt8
  os : UInt8
  osVersionMajor : UInt16
  osVersionMinor : UInt16
  fileSize : Nat
  fnListOffset : Nat
  fnListSize : Nat
  pubMdOffset : Nat
  pubMdSize : Nat
  privMdOffset : Nat
  privMdSize : Nat
  bcOffset : Nat
  bcSize : Nat
  deriving Repr, BEq, Inhabited

/-- `VERS` tag payload (AIR version + language version, 4 × `UInt16` LE). -/
structure MetallibVersion where
  airMajor : UInt16
  airMinor : UInt16
  langMajor : UInt16
  langMinor : UInt16
  deriving Repr, BEq, Inhabited

/-- Parsed function entry from a `.metallib` function list, with its sliced bitcode and SHA-256. -/
structure MetallibFn where
  name : String
  kind : FnKind
  rawType : Option UInt8
  hashTag : Option ByteArray
  pubMdOffset : Nat
  privMdOffset : Nat
  bcRelOffset : Nat
  bcOffset : Nat
  bcSize : Nat
  version : Option MetallibVersion
  sourceOffset : Option Nat
  bitcode : ByteArray
  computedSha256 : ByteArray
  sha256Hex : String
  hashVerified : Option Bool
  deriving Inhabited

/-- Parsed `.metallib` container. -/
structure Metallib where
  header : MetallibHeader
  functions : List MetallibFn
  deriving Inhabited

/-- Little-endian `UInt16` read at byte offset `o`. -/
@[inline] def readU16LE (b : ByteArray) (o : Nat) : UInt16 :=
  (b.get! o).toUInt16 ||| ((b.get! (o + 1)).toUInt16 <<< 8)

/-- Little-endian `UInt32` read at byte offset `o` as `Nat`. -/
@[inline] def readU32LE (b : ByteArray) (o : Nat) : Nat :=
  (b.get! o).toNat |||
  ((b.get! (o + 1)).toNat <<< 8) |||
  ((b.get! (o + 2)).toNat <<< 16) |||
  ((b.get! (o + 3)).toNat <<< 24)

/-- Little-endian `UInt64` read at byte offset `o` as `Nat`. -/
@[inline] def readU64LE (b : ByteArray) (o : Nat) : Nat :=
  readU32LE b o ||| (readU32LE b (o + 4) <<< 32)

/-- True iff `bytes` begins with the 4-byte ASCII magic `"MTLB"` (`0x4d, 0x54, 0x4c, 0x42`). -/
def hasMagic (bytes : ByteArray) : Bool :=
  decide (4 ≤ bytes.size) &&
  (bytes.get! 0 == 0x4d) &&
  (bytes.get! 1 == 0x54) &&
  (bytes.get! 2 == 0x4c) &&
  (bytes.get! 3 == 0x42)

/-- Compare 4 bytes at offset `o` against four explicit ASCII byte constants. -/
@[inline] def tagEq4 (b : ByteArray) (o : Nat) (c0 c1 c2 c3 : UInt8) : Bool :=
  decide (o + 4 ≤ b.size) &&
  (b.get! o == c0) &&
  (b.get! (o + 1) == c1) &&
  (b.get! (o + 2) == c2) &&
  (b.get! (o + 3) == c3)

/-- Structural fuel-bounded scan for the first NUL byte in `[lo, hi)`. -/
def findNullLoop : Nat → ByteArray → Nat → Nat → Nat
  | 0, _, i, _ => i
  | fuel + 1, b, i, hi =>
    if i < hi && b.get! i != 0 then
      findNullLoop fuel b (i + 1) hi
    else
      i

/-- Decode a NUL-terminated UTF-8 string in `[lo, hi)`. -/
def readCStr? (b : ByteArray) (lo hi : Nat) : Option String :=
  let stop := findNullLoop (hi - lo) b lo hi
  String.fromUTF8? (b.extract lo stop)

/-- Intermediate accumulator while scanning one function entry's tag stream. -/
structure RawFnTags where
  name? : Option String := none
  rawType? : Option UInt8 := none
  hashTag? : Option ByteArray := none
  mdsz? : Option Nat := none
  offt? : Option (Nat × Nat × Nat) := none
  version? : Option MetallibVersion := none
  sourceOffset? : Option Nat := none
  deriving Inhabited

/-- Parse the `0x58`-byte `MTLB` header and check section range bounds against `bytes.size`. -/
def parseHeader (bytes : ByteArray) : Except String MetallibHeader :=
  if bytes.size < 0x58 then
    .error s!"metallib shorter than 0x58-byte header ({bytes.size} bytes)"
  else if !hasMagic bytes then
    .error "not a metallib (missing MTLB magic)"
  else
    let platform := readU16LE bytes 0x04
    let versionMajor := readU16LE bytes 0x06
    let versionMinor := readU16LE bytes 0x08
    let fileType := bytes.get! 0x0a
    let os := bytes.get! 0x0b
    let osVersionMajor := readU16LE bytes 0x0c
    let osVersionMinor := readU16LE bytes 0x0e
    let fileSize := readU64LE bytes 0x10
    let fnListOffset := readU64LE bytes 0x18
    let fnListSize := readU64LE bytes 0x20
    let pubMdOffset := readU64LE bytes 0x28
    let pubMdSize := readU64LE bytes 0x30
    let privMdOffset := readU64LE bytes 0x38
    let privMdSize := readU64LE bytes 0x40
    let bcOffset := readU64LE bytes 0x48
    let bcSize := readU64LE bytes 0x50
    if fnListOffset < 0x58 then
      .error "metallib function list offset overlaps 0x58-byte header"
    else if fnListOffset + fnListSize + 4 > bytes.size then
      .error "metallib function list extends past end of file"
    else if pubMdOffset + pubMdSize > bytes.size then
      .error "metallib public metadata section extends past end of file"
    else if privMdOffset + privMdSize > bytes.size then
      .error "metallib private metadata section extends past end of file"
    else if bcOffset + bcSize > bytes.size then
      .error "metallib bitcode section extends past end of file"
    else
      .ok {
        platform, versionMajor, versionMinor, fileType, os,
        osVersionMajor, osVersionMinor, fileSize,
        fnListOffset, fnListSize,
        pubMdOffset, pubMdSize,
        privMdOffset, privMdSize,
        bcOffset, bcSize
      }

/-- Fuel-bounded tag parser for one function entry (`[q, entryEnd)`). -/
def parseTagsLoop : Nat → ByteArray → Nat → Nat → RawFnTags → Except String RawFnTags
  | 0, _, q, entryEnd, acc =>
    if q + 4 ≤ entryEnd then
      .error "metallib tag stream exceeded fuel"
    else
      .ok acc
  | fuel + 1, bytes, q, entryEnd, acc =>
    if q + 4 > entryEnd then
      .ok acc
    else if tagEq4 bytes q 0x45 0x4e 0x44 0x54 then -- "ENDT"
      .ok acc
    else if q + 6 > entryEnd then
      .error "truncated metallib tag header"
    else
      let ln := (readU16LE bytes (q + 4)).toNat
      let valStart := q + 6
      let valEnd := valStart + ln
      if valEnd > entryEnd then
        .error "metallib tag payload extends past function entry"
      else if tagEq4 bytes q 0x4e 0x41 0x4d 0x45 then -- "NAME"
        match readCStr? bytes valStart valEnd with
        | some s => parseTagsLoop fuel bytes valEnd entryEnd { acc with name? := some s }
        | none => .error "metallib NAME tag contains invalid UTF-8"
      else if tagEq4 bytes q 0x54 0x59 0x50 0x45 then -- "TYPE"
        if ln ≥ 1 then
          parseTagsLoop fuel bytes valEnd entryEnd { acc with rawType? := some (bytes.get! valStart) }
        else
          .error "metallib TYPE tag shorter than 1 byte"
      else if tagEq4 bytes q 0x48 0x41 0x53 0x48 then -- "HASH"
        if ln == 32 then
          parseTagsLoop fuel bytes valEnd entryEnd { acc with hashTag? := some (bytes.extract valStart valEnd) }
        else
          .error s!"metallib HASH tag has unexpected length {ln} (expected 32)"
      else if tagEq4 bytes q 0x4d 0x44 0x53 0x5a then -- "MDSZ"
        if ln ≥ 8 then
          parseTagsLoop fuel bytes valEnd entryEnd { acc with mdsz? := some (readU64LE bytes valStart) }
        else
          .error "metallib MDSZ tag shorter than 8 bytes"
      else if tagEq4 bytes q 0x4f 0x46 0x46 0x54 then -- "OFFT"
        if ln ≥ 24 then
          let pubRel := readU64LE bytes valStart
          let privRel := readU64LE bytes (valStart + 8)
          let bcRel := readU64LE bytes (valStart + 16)
          parseTagsLoop fuel bytes valEnd entryEnd { acc with offt? := some (pubRel, privRel, bcRel) }
        else
          .error "metallib OFFT tag shorter than 24 bytes"
      else if tagEq4 bytes q 0x56 0x45 0x52 0x53 then -- "VERS"
        if ln ≥ 8 then
          let v : MetallibVersion := {
            airMajor := readU16LE bytes valStart
            airMinor := readU16LE bytes (valStart + 2)
            langMajor := readU16LE bytes (valStart + 4)
            langMinor := readU16LE bytes (valStart + 6)
          }
          parseTagsLoop fuel bytes valEnd entryEnd { acc with version? := some v }
        else
          .error "metallib VERS tag shorter than 8 bytes"
      else if tagEq4 bytes q 0x53 0x4f 0x46 0x46 then -- "SOFF"
        if ln ≥ 8 then
          parseTagsLoop fuel bytes valEnd entryEnd { acc with sourceOffset? := some (readU64LE bytes valStart) }
        else
          .error "metallib SOFF tag shorter than 8 bytes"
      else
        -- Safely skip unrecognized tags while respecting their declared length.
        parseTagsLoop fuel bytes valEnd entryEnd acc

/-- Parse a single function entry starting at offset `p` within `[p, flEnd)`. -/
def parseFnEntry (bytes : ByteArray) (hdr : MetallibHeader) (p flEnd : Nat) :
    Except String (MetallibFn × Nat) :=
  if p + 4 > flEnd then
    .error "truncated metallib function entry header"
  else
    let sz := readU32LE bytes p
    if sz < 4 || p + sz > flEnd then
      .error s!"malformed metallib function entry size {sz}"
    else
      let entryEnd := p + sz
      match parseTagsLoop (sz - 4) bytes (p + 4) entryEnd {} with
      | .error e => .error e
      | .ok raw =>
        match raw.name?, raw.mdsz?, raw.offt? with
        | some name, some mdsz, some (pubRel, privRel, bcRel) =>
          let absBcOff := hdr.bcOffset + bcRel
          if absBcOff + mdsz ≤ bytes.size then
            let bc := bytes.extract absBcOff (absBcOff + mdsz)
            let digest := Sha256.hash bc
            let hex := Sha256.hex digest
            let verified := raw.hashTag?.map (fun h => h == digest)
            let kind := match raw.rawType? with
              | some b => FnKind.ofUInt8 b
              | none => .unknown 0xff
            let fn : MetallibFn := {
              name := name
              kind := kind
              rawType := raw.rawType?
              hashTag := raw.hashTag?
              pubMdOffset := pubRel
              privMdOffset := privRel
              bcRelOffset := bcRel
              bcOffset := absBcOff
              bcSize := mdsz
              version := raw.version?
              sourceOffset := raw.sourceOffset?
              bitcode := bc
              computedSha256 := digest
              sha256Hex := hex
              hashVerified := verified
            }
            .ok (fn, entryEnd)
          else
            .error s!"bitcode slice [{absBcOff}, +{mdsz}) for '{name}' exceeds metallib size {bytes.size}"
        | none, _, _ => .error "metallib function entry missing NAME tag"
        | _, none, _ => .error "metallib function entry missing MDSZ tag"
        | _, _, none => .error "metallib function entry missing OFFT tag"

/-- Tail-recursive structural loop parsing `count` function entries. -/
def parseFnListLoop : Nat → ByteArray → MetallibHeader → Nat → Nat → List MetallibFn →
    Except String (List MetallibFn)
  | 0, _, _, _, _, acc => .ok acc.reverse
  | count + 1, bytes, hdr, p, flEnd, acc =>
    match parseFnEntry bytes hdr p flEnd with
    | .error e => .error e
    | .ok (fn, nextP) => parseFnListLoop count bytes hdr nextP flEnd (fn :: acc)

/-- Parse a complete `.metallib` (`MTLB`) container from raw bytes. -/
def parse (bytes : ByteArray) : Except String Metallib :=
  match parseHeader bytes with
  | .error e => .error e
  | .ok hdr =>
    let count := readU32LE bytes hdr.fnListOffset
    if count * 4 > hdr.fnListSize then
      .error s!"metallib function count {count} exceeds table size {hdr.fnListSize}"
    else
      let flStart := hdr.fnListOffset + 4
      let flEnd := hdr.fnListOffset + hdr.fnListSize + 4
      match parseFnListLoop count bytes hdr flStart flEnd [] with
      | .error e => .error e
      | .ok fns => .ok { header := hdr, functions := fns }

/-- Alias for `parse`. -/
abbrev parseMetallib := parse

/-- Look up the first function with name `name` in `lib`. -/
def findKernel (lib : Metallib) (name : String) : Option MetallibFn :=
  lib.functions.find? (fun fn => fn.name == name)

/-- Check that every function in `fns` has a distinct name. -/
def allDistinctNames : List MetallibFn → Bool
  | [] => true
  | fn :: rest => rest.all (fun other => other.name != fn.name) && allDistinctNames rest

/-- True iff all function entries in `lib` have pairwise distinct names. -/
def hasUniqueNames (lib : Metallib) : Bool :=
  allDistinctNames lib.functions

/-- True iff every function with a `HASH` tag matches its pure-Lean SHA-256 bitcode digest. -/
def verifyAllHashes (lib : Metallib) : Bool :=
  lib.functions.all (fun fn => fn.hashVerified.getD true)

/-! ## Proved Structural Invariants -/

theorem parseHeader_magic_ok (bytes : ByteArray) (hdr : MetallibHeader)
    (h : parseHeader bytes = .ok hdr) : hasMagic bytes = true := by
  unfold parseHeader at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i _ hnot
      cases hm : hasMagic bytes
      · simp [hm] at hnot
      · rfl

/-- Any successfully parsed `Metallib` came from bytes starting with `"MTLB"`. -/
theorem parseMetallib_magic_ok (bytes : ByteArray) (lib : Metallib)
    (h : parse bytes = .ok lib) : hasMagic bytes = true := by
  unfold parse at h
  cases hh : parseHeader bytes with
  | error e => simp [hh] at h
  | ok hdr => exact parseHeader_magic_ok bytes hdr hh

/-- Explicit 4-byte `"MTLB"` magic characterization for `parseMetallib_magic_ok`. -/
theorem parseMetallib_magic_bytes (bytes : ByteArray) (lib : Metallib)
    (h : parse bytes = .ok lib) :
    4 ≤ bytes.size ∧
    bytes.get! 0 = 0x4d ∧
    bytes.get! 1 = 0x54 ∧
    bytes.get! 2 = 0x4c ∧
    bytes.get! 3 = 0x42 := by
  have hm := parseMetallib_magic_ok bytes lib h
  unfold hasMagic at hm
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
  exact ⟨hm.1.1.1.1, hm.1.1.1.2, hm.1.1.2, hm.1.2, hm.2⟩

private theorem parseFnEntry_in_bounds (bytes : ByteArray) (hdr : MetallibHeader)
    (p flEnd : Nat) (fn : MetallibFn) (nextP : Nat)
    (h : parseFnEntry bytes hdr p flEnd = .ok (fn, nextP)) :
    fn.bcOffset + fn.bcSize ≤ bytes.size ∧
    fn.bitcode = bytes.extract fn.bcOffset (fn.bcOffset + fn.bcSize) := by
  unfold parseFnEntry at h
  split at h
  · cases h
  · dsimp +zetaHave only at h
    split at h
    · cases h
    · cases htags : parseTagsLoop (readU32LE bytes p - 4) bytes (p + 4) (p + readU32LE bytes p) {} with
      | error e => simp [htags] at h
      | ok raw =>
        simp only [htags] at h
        cases hname : raw.name? with
        | none => simp [hname] at h
        | some name =>
          cases hmdsz : raw.mdsz? with
          | none => simp [hname, hmdsz] at h
          | some mdsz =>
            cases hofft : raw.offt? with
            | none => simp [hname, hmdsz, hofft] at h
            | some offt =>
              rcases offt with ⟨pubRel, privRel, bcRel⟩
              simp only [hname, hmdsz, hofft] at h
              split at h
              · rename_i hBounds
                injection h with hpair
                injection hpair with hfn _
                subst hfn
                exact ⟨hBounds, rfl⟩
              · cases h

private theorem parseFnListLoop_in_bounds (count : Nat) (bytes : ByteArray) (hdr : MetallibHeader)
    (p flEnd : Nat) (acc res : List MetallibFn)
    (hacc : ∀ fn ∈ acc, fn.bcOffset + fn.bcSize ≤ bytes.size ∧
      fn.bitcode = bytes.extract fn.bcOffset (fn.bcOffset + fn.bcSize))
    (h : parseFnListLoop count bytes hdr p flEnd acc = .ok res) :
    ∀ fn ∈ res, fn.bcOffset + fn.bcSize ≤ bytes.size ∧
      fn.bitcode = bytes.extract fn.bcOffset (fn.bcOffset + fn.bcSize) := by
  induction count generalizing p acc with
  | zero =>
    simp only [parseFnListLoop, Except.ok.injEq] at h
    subst h
    intro fn hmem
    exact hacc fn (List.mem_reverse.mp hmem)
  | succ k ih =>
    simp only [parseFnListLoop] at h
    cases hent : parseFnEntry bytes hdr p flEnd with
    | error e => simp [hent] at h
    | ok pair =>
      rcases pair with ⟨fn0, nextP⟩
      simp only [hent] at h
      have h0 := parseFnEntry_in_bounds bytes hdr p flEnd fn0 nextP hent
      apply ih nextP (fn0 :: acc) _ h
      intro fn hmem
      cases hmem with
      | head => exact h0
      | tail _ htail => exact hacc fn htail

/-- Every parsed `MetallibFn` bitcode slice lies completely within `bytes`. -/
theorem parseMetallib_slices_in_bounds (bytes : ByteArray) (lib : Metallib)
    (h : parse bytes = .ok lib) :
    ∀ fn ∈ lib.functions, fn.bcOffset + fn.bcSize ≤ bytes.size := by
  unfold parse at h
  cases hh : parseHeader bytes with
  | error e => simp [hh] at h
  | ok hdr =>
    simp only [hh] at h
    split at h
    · cases h
    · cases hl : parseFnListLoop (readU32LE bytes hdr.fnListOffset) bytes hdr
          (hdr.fnListOffset + 4) (hdr.fnListOffset + hdr.fnListSize + 4) [] with
      | error e => simp [hl] at h
      | ok fns =>
        simp only [hl, Except.ok.injEq] at h
        subst h
        intro fn hmem
        exact (parseFnListLoop_in_bounds _ bytes hdr _ _ [] fns (by simp) hl fn hmem).1

/-- Every parsed `MetallibFn`'s extracted `bitcode` has exact length `fn.bcSize`. -/
theorem parseMetallib_bitcode_size_eq (bytes : ByteArray) (lib : Metallib)
    (h : parse bytes = .ok lib) :
    ∀ fn ∈ lib.functions, fn.bitcode.size = fn.bcSize := by
  unfold parse at h
  cases hh : parseHeader bytes with
  | error e => simp [hh] at h
  | ok hdr =>
    simp only [hh] at h
    split at h
    · cases h
    · cases hl : parseFnListLoop (readU32LE bytes hdr.fnListOffset) bytes hdr
          (hdr.fnListOffset + 4) (hdr.fnListOffset + hdr.fnListSize + 4) [] with
      | error e => simp [hl] at h
      | ok fns =>
        simp only [hl, Except.ok.injEq] at h
        subst h
        intro fn hmem
        have ⟨hBound, hEq⟩ := parseFnListLoop_in_bounds _ bytes hdr _ _ [] fns (by simp) hl fn hmem
        rw [hEq, ByteArray.size_extract]
        omega

/-- `findKernel lib name = some fn` implies `fn` is in `lib.functions` and has `fn.name = name`. -/
theorem findKernel_mem (lib : Metallib) (name : String) (fn : MetallibFn)
    (h : findKernel lib name = some fn) : fn ∈ lib.functions ∧ fn.name = name := by
  unfold findKernel at h
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  simp only [beq_iff_eq] at hpred
  exact ⟨hmem, hpred⟩

private theorem allDistinctNames_sound (fns : List MetallibFn)
    (h : allDistinctNames fns = true) :
    ∀ fn1 ∈ fns, ∀ fn2 ∈ fns, fn1.name = fn2.name → fn1 = fn2 := by
  induction fns with
  | nil =>
    intro fn1 h1
    cases h1
  | cons x xs ih =>
    simp only [allDistinctNames, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
    rcases h with ⟨hhead, htail⟩
    intro fn1 h1 fn2 h2 hname
    cases h1 with
    | head =>
      cases h2 with
      | head => rfl
      | tail _ h2t =>
        exact False.elim (hhead fn2 h2t hname.symm)
    | tail _ h1t =>
      cases h2 with
      | head =>
        exact False.elim (hhead fn1 h1t hname)
      | tail _ h2t =>
        exact ih htail fn1 h1t fn2 h2t hname

/-- When `hasUniqueNames lib = true`, function names uniquely identify entries in `lib.functions`. -/
theorem parseMetallib_unique_check (lib : Metallib)
    (h : hasUniqueNames lib = true)
    (fn1 fn2 : MetallibFn) (h1 : fn1 ∈ lib.functions) (h2 : fn2 ∈ lib.functions)
    (hname : fn1.name = fn2.name) : fn1 = fn2 :=
  allDistinctNames_sound lib.functions h fn1 h1 fn2 h2 hname

end AIRLean.IR.Metallib
