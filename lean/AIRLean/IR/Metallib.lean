import AIRLean.Rec.Sha256

/-!
# Pure Lean 4 Apple `.metallib` (`MTLB`) Container Parser
-/

namespace AIRLean.IR.Metallib
open AIRLean.Rec

inductive FnKind where
  | vertex | fragment | kernel | unspecialized | visible
  | stitchable | intersection | mesh | object | unknown (raw : UInt8)
  deriving Repr, BEq, DecidableEq, Inhabited

private def fnKindTable : List (UInt8 × FnKind × String) :=
  [(0, .vertex, "vertex"), (1, .fragment, "fragment"), (2, .kernel, "kernel"),
   (3, .unspecialized, "unspecialized"), (4, .visible, "visible"), (5, .stitchable, "stitchable"),
   (6, .intersection, "intersection"), (7, .mesh, "mesh"), (8, .object, "object")]

def FnKind.ofUInt8 (b : UInt8) : FnKind :=
  ((fnKindTable.find? (·.1 == b)).map (·.2.1)).getD (.unknown b)

def FnKind.toString : FnKind → String
  | .unknown b => s!"unknown({b.toNat})"
  | k => ((fnKindTable.find? (·.2.1 == k)).map (·.2.2)).getD ""

instance : ToString FnKind := ⟨FnKind.toString⟩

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

structure MetallibVersion where
  airMajor : UInt16
  airMinor : UInt16
  langMajor : UInt16
  langMinor : UInt16
  deriving Repr, BEq, Inhabited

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

structure Metallib where
  header : MetallibHeader
  functions : List MetallibFn
  deriving Inhabited

@[inline] def readU16LE (b : ByteArray) (o : Nat) : UInt16 :=
  (b.get! o).toUInt16 ||| ((b.get! (o + 1)).toUInt16 <<< 8)

@[inline] def readU32LE (b : ByteArray) (o : Nat) : Nat :=
  (b.get! o).toNat ||| ((b.get! (o + 1)).toNat <<< 8) |||
  ((b.get! (o + 2)).toNat <<< 16) ||| ((b.get! (o + 3)).toNat <<< 24)

@[inline] def readU64LE (b : ByteArray) (o : Nat) : Nat :=
  readU32LE b o ||| (readU32LE b (o + 4) <<< 32)

@[inline] def tagEq4 (b : ByteArray) (o : Nat) (c0 c1 c2 c3 : UInt8) : Bool :=
  decide (o + 4 ≤ b.size) && (b.get! o == c0) && (b.get! (o + 1) == c1) &&
  (b.get! (o + 2) == c2) && (b.get! (o + 3) == c3)

def hasMagic (bytes : ByteArray) : Bool := tagEq4 bytes 0 0x4d 0x54 0x4c 0x42

def findNullLoop : Nat → ByteArray → Nat → Nat → Nat
  | 0, _, i, _ => i
  | fuel + 1, b, i, hi => if i < hi && b.get! i != 0 then findNullLoop fuel b (i + 1) hi else i

def readCStr? (b : ByteArray) (lo hi : Nat) : Option String :=
  String.fromUTF8? (b.extract lo (findNullLoop (hi - lo) b lo hi))

structure RawFnTags where
  name? : Option String := none
  rawType? : Option UInt8 := none
  hashTag? : Option ByteArray := none
  mdsz? : Option Nat := none
  offt? : Option (Nat × Nat × Nat) := none
  version? : Option MetallibVersion := none
  sourceOffset? : Option Nat := none
  deriving Inhabited

def parseHeader (bytes : ByteArray) : Except String MetallibHeader :=
  if bytes.size < 0x58 then .error s!"metallib shorter than 0x58-byte header ({bytes.size} bytes)"
  else if !hasMagic bytes then .error "not a metallib (missing MTLB magic)"
  else do
    let fnListOffset := readU64LE bytes 0x18; let fnListSize := readU64LE bytes 0x20
    let pubMdOffset := readU64LE bytes 0x28; let pubMdSize := readU64LE bytes 0x30
    let privMdOffset := readU64LE bytes 0x38; let privMdSize := readU64LE bytes 0x40
    let bcOffset := readU64LE bytes 0x48; let bcSize := readU64LE bytes 0x50
    let checkRange (endPos : Nat) (msg : String) : Except String Unit :=
      if endPos > bytes.size then .error msg else .ok ()
    if fnListOffset < 0x58 then .error "metallib function list offset overlaps 0x58-byte header"
    else do
      checkRange (fnListOffset + fnListSize + 4) "metallib function list extends past end of file"
      checkRange (pubMdOffset + pubMdSize) "metallib public metadata section extends past end of file"
      checkRange (privMdOffset + privMdSize) "metallib private metadata section extends past end of file"
      checkRange (bcOffset + bcSize) "metallib bitcode section extends past end of file"
      .ok {
        platform := readU16LE bytes 0x04, versionMajor := readU16LE bytes 0x06
        versionMinor := readU16LE bytes 0x08, fileType := bytes.get! 0x0a, os := bytes.get! 0x0b
        osVersionMajor := readU16LE bytes 0x0c, osVersionMinor := readU16LE bytes 0x0e
        fileSize := readU64LE bytes 0x10, fnListOffset, fnListSize, pubMdOffset, pubMdSize
        privMdOffset, privMdSize, bcOffset, bcSize }

private def applyTag (bytes : ByteArray) (tag valStart valEnd ln : Nat) (acc : RawFnTags) :
    Except String RawFnTags :=
  let need (minLen : Nat) (name : String) (f : Unit → RawFnTags) : Except String RawFnTags :=
    if ln ≥ minLen then .ok (f ()) else .error s!"metallib {name} tag shorter than {minLen} bytes"
  match tag with
  | 0x454d414e => -- "NAME"
    (readCStr? bytes valStart valEnd).elim (.error "metallib NAME tag contains invalid UTF-8")
      fun s => .ok { acc with name? := some s }
  | 0x45505954 => -- "TYPE"
    if ln ≥ 1 then .ok { acc with rawType? := some (bytes.get! valStart) }
    else .error "metallib TYPE tag shorter than 1 byte"
  | 0x48534148 => -- "HASH"
    if ln == 32 then .ok { acc with hashTag? := some (bytes.extract valStart valEnd) }
    else .error s!"metallib HASH tag has unexpected length {ln} (expected 32)"
  | 0x5a53444d => need 8 "MDSZ" fun () => { acc with mdsz? := some (readU64LE bytes valStart) }
  | 0x5446464f => need 24 "OFFT" fun () =>
    { acc with offt? := some (readU64LE bytes valStart, readU64LE bytes (valStart + 8), readU64LE bytes (valStart + 16)) }
  | 0x53524556 => need 8 "VERS" fun () =>
    let v : MetallibVersion := {
      airMajor := readU16LE bytes valStart, airMinor := readU16LE bytes (valStart + 2),
      langMajor := readU16LE bytes (valStart + 4), langMinor := readU16LE bytes (valStart + 6) }
    { acc with version? := some v }
  | 0x46464f53 => need 8 "SOFF" fun () => { acc with sourceOffset? := some (readU64LE bytes valStart) }
  | _ => .ok acc

def parseTagsLoop : Nat → ByteArray → Nat → Nat → RawFnTags → Except String RawFnTags
  | 0, _, q, entryEnd, acc => if q + 4 ≤ entryEnd then .error "metallib tag stream exceeded fuel" else .ok acc
  | fuel + 1, bytes, q, entryEnd, acc =>
    if q + 4 > entryEnd then .ok acc
    else
      let tag := readU32LE bytes q
      if tag == 0x54444e45 then .ok acc -- "ENDT"
      else if q + 6 > entryEnd then .error "truncated metallib tag header"
      else
        let ln := (readU16LE bytes (q + 4)).toNat
        let valStart := q + 6; let valEnd := valStart + ln
        if valEnd > entryEnd then .error "metallib tag payload extends past function entry"
        else do parseTagsLoop fuel bytes valEnd entryEnd (← applyTag bytes tag valStart valEnd ln acc)

def parseFnEntry (bytes : ByteArray) (hdr : MetallibHeader) (p flEnd : Nat) :
    Except String (MetallibFn × Nat) :=
  if p + 4 > flEnd then .error "truncated metallib function entry header"
  else
    let sz := readU32LE bytes p
    if sz < 4 || p + sz > flEnd then .error s!"malformed metallib function entry size {sz}"
    else do
      let entryEnd := p + sz
      let raw ← parseTagsLoop (sz - 4) bytes (p + 4) entryEnd {}
      match raw.name?, raw.mdsz?, raw.offt? with
      | some name, some mdsz, some (pubRel, privRel, bcRel) =>
        let absBcOff := hdr.bcOffset + bcRel
        if absBcOff + mdsz ≤ bytes.size then
          let bc := bytes.extract absBcOff (absBcOff + mdsz)
          let digest := Sha256.hash bc
          .ok ({
            name, kind := (raw.rawType?.map FnKind.ofUInt8).getD (.unknown 0xff)
            rawType := raw.rawType?, hashTag := raw.hashTag?, pubMdOffset := pubRel, privMdOffset := privRel
            bcRelOffset := bcRel, bcOffset := absBcOff, bcSize := mdsz, version := raw.version?
            sourceOffset := raw.sourceOffset?, bitcode := bc, computedSha256 := digest
            sha256Hex := Sha256.hex digest, hashVerified := raw.hashTag?.map (· == digest) }, entryEnd)
        else .error s!"bitcode slice [{absBcOff}, +{mdsz}) for '{name}' exceeds metallib size {bytes.size}"
      | none, _, _ => .error "metallib function entry missing NAME tag"
      | _, none, _ => .error "metallib function entry missing MDSZ tag"
      | _, _, none => .error "metallib function entry missing OFFT tag"

def parseFnListLoop : Nat → ByteArray → MetallibHeader → Nat → Nat → List MetallibFn →
    Except String (List MetallibFn)
  | 0, _, _, _, _, acc => .ok acc.reverse
  | count + 1, bytes, hdr, p, flEnd, acc => do
    let (fn, nextP) ← parseFnEntry bytes hdr p flEnd
    parseFnListLoop count bytes hdr nextP flEnd (fn :: acc)

def parse (bytes : ByteArray) : Except String Metallib := do
  let hdr ← parseHeader bytes
  let count := readU32LE bytes hdr.fnListOffset
  if count * 4 > hdr.fnListSize then .error s!"metallib function count {count} exceeds table size {hdr.fnListSize}"
  else
    let fns ← parseFnListLoop count bytes hdr (hdr.fnListOffset + 4) (hdr.fnListOffset + hdr.fnListSize + 4) []
    .ok { header := hdr, functions := fns }

abbrev parseMetallib := parse

def findKernel (lib : Metallib) (name : String) : Option MetallibFn := lib.functions.find? (·.name == name)

def allDistinctNames : List MetallibFn → Bool
  | [] => true
  | fn :: rest => rest.all (·.name != fn.name) && allDistinctNames rest

def hasUniqueNames (lib : Metallib) : Bool := allDistinctNames lib.functions
def verifyAllHashes (lib : Metallib) : Bool := lib.functions.all (·.hashVerified.getD true)

/-! ## Proved Structural Invariants -/

theorem parseHeader_magic_ok (bytes : ByteArray) (hdr : MetallibHeader)
    (h : parseHeader bytes = .ok hdr) : hasMagic bytes = true := by
  unfold parseHeader at h
  split at h; · cases h
  split at h; · cases h
  cases hm : hasMagic bytes <;> simp_all

theorem parseMetallib_magic_ok (bytes : ByteArray) (lib : Metallib)
    (h : parse bytes = .ok lib) : hasMagic bytes = true := by
  unfold parse at h
  cases hh : parseHeader bytes with
  | error _ => simp [hh, bind, Except.bind] at h
  | ok hdr => exact parseHeader_magic_ok bytes hdr hh

theorem parseMetallib_magic_bytes (bytes : ByteArray) (lib : Metallib)
    (h : parse bytes = .ok lib) :
    4 ≤ bytes.size ∧ bytes.get! 0 = 0x4d ∧ bytes.get! 1 = 0x54 ∧ bytes.get! 2 = 0x4c ∧ bytes.get! 3 = 0x42 := by
  have hm := parseMetallib_magic_ok bytes lib h
  simp only [hasMagic, tagEq4, Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
  exact ⟨hm.1.1.1.1, hm.1.1.1.2, hm.1.1.2, hm.1.2, hm.2⟩

private theorem parseFnEntry_in_bounds (bytes : ByteArray) (hdr : MetallibHeader)
    (p flEnd : Nat) (fn : MetallibFn) (nextP : Nat)
    (h : parseFnEntry bytes hdr p flEnd = .ok (fn, nextP)) :
    fn.bcOffset + fn.bcSize ≤ bytes.size ∧ fn.bitcode = bytes.extract fn.bcOffset (fn.bcOffset + fn.bcSize) := by
  unfold parseFnEntry at h
  split at h; · cases h
  dsimp +zetaHave only at h
  split at h; · cases h
  cases htags : parseTagsLoop (readU32LE bytes p - 4) bytes (p + 4) (p + readU32LE bytes p) {} with
  | error _ => simp [htags, bind, Except.bind] at h
  | ok raw =>
    simp only [htags, bind, Except.bind] at h
    cases hname : raw.name? <;> cases hmdsz : raw.mdsz? <;> cases hofft : raw.offt? <;> simp [hname, hmdsz, hofft] at h
    split at h
    · rename_i hBounds; injection h with hp; injection hp with hfn _; subst hfn; exact ⟨hBounds, rfl⟩
    · cases h

private theorem parseFnListLoop_in_bounds (count : Nat) (bytes : ByteArray) (hdr : MetallibHeader)
    (p flEnd : Nat) (acc res : List MetallibFn)
    (hacc : ∀ fn ∈ acc, fn.bcOffset + fn.bcSize ≤ bytes.size ∧ fn.bitcode = bytes.extract fn.bcOffset (fn.bcOffset + fn.bcSize))
    (h : parseFnListLoop count bytes hdr p flEnd acc = .ok res) :
    ∀ fn ∈ res, fn.bcOffset + fn.bcSize ≤ bytes.size ∧ fn.bitcode = bytes.extract fn.bcOffset (fn.bcOffset + fn.bcSize) := by
  induction count generalizing p acc with
  | zero => simp only [parseFnListLoop, Except.ok.injEq] at h; subst h; exact fun fn hm => hacc fn (List.mem_reverse.mp hm)
  | succ k ih =>
    simp only [parseFnListLoop] at h
    cases hent : parseFnEntry bytes hdr p flEnd with
    | error _ => simp [hent, bind, Except.bind] at h
    | ok pair =>
      rcases pair with ⟨fn0, nextP⟩; simp only [hent, bind, Except.bind] at h
      have h0 := parseFnEntry_in_bounds bytes hdr p flEnd fn0 nextP hent
      exact ih nextP (fn0 :: acc) (fun fn hm => by cases hm with | head => exact h0 | tail _ ht => exact hacc fn ht) h

private theorem parseMetallib_in_bounds (bytes : ByteArray) (lib : Metallib)
    (h : parse bytes = .ok lib) :
    ∀ fn ∈ lib.functions, fn.bcOffset + fn.bcSize ≤ bytes.size ∧ fn.bitcode = bytes.extract fn.bcOffset (fn.bcOffset + fn.bcSize) := by
  unfold parse at h
  cases hh : parseHeader bytes with
  | error _ => simp [hh, bind, Except.bind] at h
  | ok hdr =>
    simp only [hh, bind, Except.bind] at h
    split at h; · cases h
    cases hl : parseFnListLoop (readU32LE bytes hdr.fnListOffset) bytes hdr
        (hdr.fnListOffset + 4) (hdr.fnListOffset + hdr.fnListSize + 4) [] with
    | error _ => simp [hl] at h
    | ok fns =>
      simp only [hl, Except.ok.injEq] at h; subst h
      exact parseFnListLoop_in_bounds _ bytes hdr _ _ [] fns (by simp) hl

theorem parseMetallib_slices_in_bounds (bytes : ByteArray) (lib : Metallib)
    (h : parse bytes = .ok lib) :
    ∀ fn ∈ lib.functions, fn.bcOffset + fn.bcSize ≤ bytes.size :=
  fun fn hm => (parseMetallib_in_bounds bytes lib h fn hm).1

theorem parseMetallib_bitcode_size_eq (bytes : ByteArray) (lib : Metallib)
    (h : parse bytes = .ok lib) :
    ∀ fn ∈ lib.functions, fn.bitcode.size = fn.bcSize := fun fn hm => by
  have ⟨hBound, hEq⟩ := parseMetallib_in_bounds bytes lib h fn hm
  rw [hEq, ByteArray.size_extract]; omega

theorem findKernel_mem (lib : Metallib) (name : String) (fn : MetallibFn)
    (h : findKernel lib name = some fn) : fn ∈ lib.functions ∧ fn.name = name :=
  ⟨List.mem_of_find?_eq_some h, by simpa only [beq_iff_eq] using List.find?_some h⟩

private theorem allDistinctNames_sound (fns : List MetallibFn)
    (h : allDistinctNames fns = true) :
    ∀ fn1 ∈ fns, ∀ fn2 ∈ fns, fn1.name = fn2.name → fn1 = fn2 := by
  induction fns with
  | nil => intro _ h1; cases h1
  | cons x xs ih =>
    simp only [allDistinctNames, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
    intro fn1 h1 fn2 h2 hname
    cases h1 with
    | head => cases h2 with | head => rfl | tail _ h2t => exact absurd hname.symm (h.1 fn2 h2t)
    | tail _ h1t => cases h2 with | head => exact absurd hname (h.1 fn1 h1t) | tail _ h2t => exact ih h.2 fn1 h1t fn2 h2t hname

theorem parseMetallib_unique_check (lib : Metallib)
    (h : hasUniqueNames lib = true)
    (fn1 fn2 : MetallibFn) (h1 : fn1 ∈ lib.functions) (h2 : fn2 ∈ lib.functions)
    (hname : fn1.name = fn2.name) : fn1 = fn2 :=
  allDistinctNames_sound lib.functions h fn1 h1 fn2 h2 hname

end AIRLean.IR.Metallib
