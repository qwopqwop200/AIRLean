import Std.Data.HashMap
import AIRLean.Rec.File
import AIRLean.Rec.Codec
import AIRLean.Rec.Inflate

/-!
# The blob store `REC.blobs` (format 2)

Native Lean 4 blob-store reader (`AIRLean.Rec.Blobs`, `docs/recording-format.md`): records consist
of a 28-byte header (16-byte id, content length, stored length, kind, codec) followed by the stored
bytes. Supported format-2 codecs are:
- `0`: raw (uncompressed, `stored length == content length`)
- `1`: zlib / DEFLATE
- `2`: 4-byte byte-plane shuffle (`shuffle4`) + zlib
- `3`: raw LZ4 block (`decompressLz4Raw`)
- `4`: 2-byte byte-plane shuffle (`shuffle2`) + zlib
- `5`: uniform-fill (`stored length == 1`, repeated `content length` times)

The store path is `<rec>.blobs` or a shared blob file configured via `MTLREC_BLOB_FILE` (recorded in
the meta file's `blobs_path`). The index is built in one pass over the file (the first record of an
id wins; a bad kind or codec is corruption; a torn last record is dropped with a note). A record is
read when used, decompressed with at most its content length, and refused unless SHA-256 over its
kind byte and content starts with its id. A manifest (kind 1) lists chunk ids; reading a range
reads only the chunks it spans. Decoded records are kept in a cache of `cacheBytes`.
-/

namespace AIRLean.Rec
open Std

structure BlobRec where
  ofs : Nat
  n : Nat
  sn : Nat
  kind : UInt8
  codec : UInt8

def cacheBytes : Nat := 64 <<< 20

private def shuffle4Arr (a : Array UInt8) : Array UInt8 :=
  let n := a.size
  if hlt : n < 4 then a
  else
    let q := n / 4
    Array.ofFn fun (i : Fin n) =>
      if hi : i.val < 4 * q then
        a[(i.val % q) * 4 + (i.val / q)]'(by
          have hq : 0 < q := by omega
          have hmod : i.val % q < q := Nat.mod_lt _ hq
          have hdiv : i.val / q < 4 := Nat.div_lt_of_lt_mul (by omega)
          omega)
      else a[i.val]

private def unshuffle4Arr (a : Array UInt8) : Array UInt8 :=
  let n := a.size
  if hlt : n < 4 then a
  else
    let q := n / 4
    Array.ofFn fun (i : Fin n) =>
      if hi : i.val < 4 * q then
        a[(i.val % 4) * q + (i.val / 4)]'(by
          have hdiv : i.val / 4 < q := by omega
          have hmod : i.val % 4 < 4 := Nat.mod_lt _ (by omega)
          have hmul : (i.val % 4) * q ≤ 3 * q := Nat.mul_le_mul_right q (by omega)
          omega)
      else a[i.val]

/-- 4-byte byte-plane shuffle (codec 2 pre-filter): groups byte lanes `0, 1, 2, 3` of every
4-byte word into four contiguous planes, copying trailing `n % 4` bytes unchanged. -/
def shuffle4 (bs : ByteArray) : ByteArray := ⟨shuffle4Arr bs.data⟩

/-- Inverse of `shuffle4` (codec 2 post-filter). -/
def unshuffle4 (bs : ByteArray) : ByteArray := ⟨unshuffle4Arr bs.data⟩

theorem shuffle4Arr_size (a : Array UInt8) : (shuffle4Arr a).size = a.size := by
  unfold shuffle4Arr
  dsimp only
  split <;> simp

theorem unshuffle4Arr_size (a : Array UInt8) : (unshuffle4Arr a).size = a.size := by
  unfold unshuffle4Arr
  dsimp only
  split <;> simp

private theorem unshuffle4Arr_shuffle4Arr (a : Array UInt8) :
    unshuffle4Arr (shuffle4Arr a) = a := by
  apply Array.ext
  · rw [unshuffle4Arr_size, shuffle4Arr_size]
  · intro i hi1 hi2
    have hsz : (shuffle4Arr a).size = a.size := shuffle4Arr_size a
    unfold unshuffle4Arr
    dsimp only
    by_cases hlt : a.size < 4
    · have hlt' : (shuffle4Arr a).size < 4 := by omega
      simp only [hlt', ↓reduceDIte]
      unfold shuffle4Arr; dsimp only; simp only [hlt, ↓reduceDIte]
    · have hlt' : ¬(shuffle4Arr a).size < 4 := by omega
      simp only [hlt', ↓reduceDIte, Array.getElem_ofFn]
      have hq : 0 < a.size / 4 := by omega
      by_cases hi : i < 4 * (a.size / 4)
      · have hi' : i < 4 * ((shuffle4Arr a).size / 4) := by omega
        simp only [hi', ↓reduceDIte]
        have hdiv : i / 4 < a.size / 4 := by omega
        have hmod : i % 4 < 4 := Nat.mod_lt _ (by omega)
        have hmul : i % 4 * (a.size / 4) ≤ 3 * (a.size / 4) :=
          Nat.mul_le_mul_right (a.size / 4) (by omega)
        have hj : i % 4 * (a.size / 4) + i / 4 < 4 * (a.size / 4) := by omega
        have hjEq : i % 4 * ((shuffle4Arr a).size / 4) + i / 4 = i % 4 * (a.size / 4) + i / 4 := by
          rw [hsz]
        simp only [hjEq]
        unfold shuffle4Arr
        dsimp only
        simp only [hlt, ↓reduceDIte, Array.getElem_ofFn, hj]
        have hjmod : (i % 4 * (a.size / 4) + i / 4) % (a.size / 4) = i / 4 := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hdiv]
        have hjdiv : (i % 4 * (a.size / 4) + i / 4) / (a.size / 4) = i % 4 := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hdiv,
              Nat.zero_add]
        have hidx : (i % 4 * (a.size / 4) + i / 4) % (a.size / 4) * 4 +
            (i % 4 * (a.size / 4) + i / 4) / (a.size / 4) = i := by
          rw [hjmod, hjdiv]; omega
        simp only [hidx]
      · have hi' : ¬i < 4 * ((shuffle4Arr a).size / 4) := by omega
        simp only [hi', ↓reduceDIte]
        unfold shuffle4Arr
        dsimp only
        simp only [hlt, ↓reduceDIte, Array.getElem_ofFn, hi]

theorem unshuffle4_shuffle4 (bs : ByteArray) : unshuffle4 (shuffle4 bs) = bs := by
  cases bs with
  | mk data => simp [unshuffle4, shuffle4, unshuffle4Arr_shuffle4Arr]

private def shuffle2Arr (a : Array UInt8) : Array UInt8 :=
  let n := a.size
  if hlt : n < 2 then a
  else
    let h := n / 2
    Array.ofFn fun (i : Fin n) =>
      if hi : i.val < 2 * h then
        a[(i.val % h) * 2 + (i.val / h)]'(by
          have hh : 0 < h := by omega
          have hmod : i.val % h < h := Nat.mod_lt _ hh
          have hdiv : i.val / h < 2 := Nat.div_lt_of_lt_mul (by omega)
          omega)
      else a[i.val]

private def unshuffle2Arr (a : Array UInt8) : Array UInt8 :=
  let n := a.size
  if hlt : n < 2 then a
  else
    let h := n / 2
    Array.ofFn fun (i : Fin n) =>
      if hi : i.val < 2 * h then
        a[(i.val % 2) * h + (i.val / 2)]'(by
          have hdiv : i.val / 2 < h := by omega
          have hmod : i.val % 2 < 2 := Nat.mod_lt _ (by omega)
          have hmul : (i.val % 2) * h ≤ 1 * h := Nat.mul_le_mul_right h (by omega)
          omega)
      else a[i.val]

/-- 2-byte byte-plane shuffle (codec 4 pre-filter for FP16/BF16): groups byte lanes `0, 1` of
every 2-byte word into two contiguous planes, copying any trailing byte unchanged. -/
def shuffle2 (bs : ByteArray) : ByteArray := ⟨shuffle2Arr bs.data⟩

/-- Inverse of `shuffle2` (codec 4 post-filter). -/
def unshuffle2 (bs : ByteArray) : ByteArray := ⟨unshuffle2Arr bs.data⟩

theorem shuffle2Arr_size (a : Array UInt8) : (shuffle2Arr a).size = a.size := by
  unfold shuffle2Arr
  dsimp only
  split <;> simp

theorem unshuffle2Arr_size (a : Array UInt8) : (unshuffle2Arr a).size = a.size := by
  unfold unshuffle2Arr
  dsimp only
  split <;> simp

private theorem unshuffle2Arr_shuffle2Arr (a : Array UInt8) :
    unshuffle2Arr (shuffle2Arr a) = a := by
  apply Array.ext
  · rw [unshuffle2Arr_size, shuffle2Arr_size]
  · intro i hi1 hi2
    have hsz : (shuffle2Arr a).size = a.size := shuffle2Arr_size a
    unfold unshuffle2Arr
    dsimp only
    by_cases hlt : a.size < 2
    · have hlt' : (shuffle2Arr a).size < 2 := by omega
      simp only [hlt', ↓reduceDIte]
      unfold shuffle2Arr; dsimp only; simp only [hlt, ↓reduceDIte]
    · have hlt' : ¬(shuffle2Arr a).size < 2 := by omega
      simp only [hlt', ↓reduceDIte, Array.getElem_ofFn]
      have hh : 0 < a.size / 2 := by omega
      by_cases hi : i < 2 * (a.size / 2)
      · have hi' : i < 2 * ((shuffle2Arr a).size / 2) := by omega
        simp only [hi', ↓reduceDIte]
        have hdiv : i / 2 < a.size / 2 := by omega
        have hmod : i % 2 < 2 := Nat.mod_lt _ (by omega)
        have hmul : i % 2 * (a.size / 2) ≤ a.size / 2 := by
          have := Nat.mul_le_mul_right (a.size / 2) (show i % 2 ≤ 1 by omega)
          simpa using this
        have hj : i % 2 * (a.size / 2) + i / 2 < 2 * (a.size / 2) := by omega
        have hjEq : i % 2 * ((shuffle2Arr a).size / 2) + i / 2 = i % 2 * (a.size / 2) + i / 2 := by
          rw [hsz]
        simp only [hjEq]
        unfold shuffle2Arr
        dsimp only
        simp only [hlt, ↓reduceDIte, Array.getElem_ofFn, hj]
        have hjmod : (i % 2 * (a.size / 2) + i / 2) % (a.size / 2) = i / 2 := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hdiv]
        have hjdiv : (i % 2 * (a.size / 2) + i / 2) / (a.size / 2) = i % 2 := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hh, Nat.div_eq_of_lt hdiv,
              Nat.zero_add]
        have hidx : (i % 2 * (a.size / 2) + i / 2) % (a.size / 2) * 2 +
            (i % 2 * (a.size / 2) + i / 2) / (a.size / 2) = i := by
          rw [hjmod, hjdiv]; omega
        simp only [hidx]
      · have hi' : ¬i < 2 * ((shuffle2Arr a).size / 2) := by omega
        simp only [hi', ↓reduceDIte]
        unfold shuffle2Arr
        dsimp only
        simp only [hlt, ↓reduceDIte, Array.getElem_ofFn, hi]

theorem unshuffle2_shuffle2 (bs : ByteArray) : unshuffle2 (shuffle2 bs) = bs := by
  cases bs with
  | mk data => simp [unshuffle2, shuffle2, unshuffle2Arr_shuffle2Arr]

/-- Decode a uniform-fill blob record (codec 5): a single byte repeated `expected` times. -/
def decodeUniform (raw : ByteArray) (expected : Nat) : Option ByteArray :=
  if raw.size == 1 then some ⟨Array.replicate expected raw[0]!⟩ else none

/-- Maximum uncompressed size of a single blob record (64 MiB; recorder chunks are 4 MiB). -/
def maxRecordBytes : Nat := 64 * 1024 * 1024

/-- Maximum nesting depth and visited nodes for manifest size traversal. -/
def maxManifestDepth : Nat := 16
def maxManifestNodes : Nat := 65536

/-- Decode an LZ4 raw block (codec 3, Apple `COMPRESSION_LZ4_RAW`) with strict output cap
`expected`. Returns `none` on truncated/corrupt input or if output would exceed `expected`. -/
def decompressLz4Raw (raw : ByteArray) (expected : Nat) : Option ByteArray := Id.run do
  if expected == 0 then
    return if raw.size == 0 then some .empty else none
  let mut out := ByteArray.emptyWithCapacity expected
  let mut i : Nat := 0
  let n := raw.size
  while i < n do
    let token := raw[i]!.toNat
    i := i + 1
    let mut litLen := token >>> 4
    if litLen == 15 then
      let mut cont := true
      while cont do
        if i >= n then return none
        let extra := raw[i]!.toNat
        i := i + 1
        litLen := litLen + extra
        if extra != 255 then cont := false
    if i + litLen > n || out.size + litLen > expected then return none
    if litLen > 0 then
      out := out ++ raw.extract i (i + litLen)
      i := i + litLen
    if i >= n then break
    if i + 2 > n then return none
    let offset := raw[i]!.toNat ||| (raw[i + 1]!.toNat <<< 8)
    i := i + 2
    if offset == 0 || offset > out.size then return none
    let mut matchLen := (token &&& 0x0f) + 4
    if (token &&& 0x0f) == 15 then
      let mut cont := true
      while cont do
        if i >= n then return none
        let extra := raw[i]!.toNat
        i := i + 1
        matchLen := matchLen + extra
        if extra != 255 then cont := false
    if out.size + matchLen > expected then return none
    let start := out.size - offset
    for j in [:matchLen] do
      out := out.push out[start + j]!
  return some out

/-- Pure blob header validity check (`kind ∈ {0, 1}`, `codec ∈ {0..5}`). -/
def blobHeaderOk (kind codec : UInt8) : Bool := kind ≤ 1 && codec ≤ 5

/-- Pure blob record bounds check: content and stored lengths within `maxRecordBytes`, uncompressed
records (`codec = 0`) have matching stored and content lengths, and uniform-fill records
(`codec = 5`) have 1-byte stored length. -/
def checkBlobRec (id : String) (path : System.FilePath) (e : BlobRec) : Except String Unit :=
  if e.n > maxRecordBytes then
    .error s!"blob {id} of {path} claims {e.n} bytes, above cap of {maxRecordBytes}"
  else if e.sn > maxRecordBytes then
    .error s!"blob {id} of {path} stored length {e.sn} bytes, above cap of {maxRecordBytes}"
  else if e.codec == 0 && e.sn != e.n then
    .error s!"uncompressed blob {id} of {path} has stored length {e.sn} != length {e.n}"
  else if e.codec == 5 && e.sn != 1 then
    .error s!"uniform blob {id} of {path} has stored length {e.sn} != 1"
  else .ok ()

/-- Pure manifest chunk-count bound check. -/
def manifestCountOk (m : ByteArray) : Bool := m.size / 16 ≤ maxManifestNodes

structure Store where
  path : System.FilePath
  index : HashMap String BlobRec
  reader : Reader
  cache : IO.Ref (HashMap String ByteArray × Nat)
  sizes : IO.Ref (HashMap String Nat)

def Store.open (path : System.FilePath) (notes : IO.Ref (Array String)) : IO Store := do
  let r ← Reader.open path
  let mut index : HashMap String BlobRec := {}
  let mut pos := 0
  repeat
    let hd ← r.read 28
    if hd.size < 28 then break
    let kind := hd[24]!
    let codec := hd[25]!
    if !blobHeaderOk kind codec then corrupt s!"{path}: bad blob record at byte {pos}"
    let sn := Codec.le32 hd 20
    let before ← r.pos.get
    r.seek (before + sn)
    if (← r.pos.get) < before + sn then break
    let id := Sha256.hex (hd.extract 0 16)
    unless index.contains id do
      index := index.insert id { ofs := pos + 28, n := Codec.le32 hd 16, sn, kind, codec }
    pos := pos + 28 + sn
  let size := (← System.FilePath.metadata path).byteSize.toNat
  if pos != size then
    notes.modify (·.push s!"{path}: torn last blob record dropped (byte {pos})")
  return { path, index, reader := r, cache := ← IO.mkRef ({}, 0), sizes := ← IO.mkRef {} }

def Store.entry (s : Store) (id : String) : IO BlobRec :=
  match s.index.get? id with
  | some e => pure e
  | none => corrupt s!"{s.path} has no blob {id}"

/-- (kind, content) of record `id`, checked against its id. -/
def Store.record (s : Store) (id : String) : IO (UInt8 × ByteArray) := do
  let e ← s.entry id
  if let .error msg := checkBlobRec id s.path e then corrupt msg
  if let some v := (← s.cache.get).1.get? id then return (e.kind, v)
  s.reader.seek e.ofs
  let raw ← s.reader.read e.sn
  let v :=
    if e.codec == 1 then (Inflate.zlib raw e.n).toOption.getD .empty
    else if e.codec == 2 then ((Inflate.zlib raw e.n).toOption.map unshuffle4).getD .empty
    else if e.codec == 3 then (decompressLz4Raw raw e.n).getD .empty
    else if e.codec == 4 then ((Inflate.zlib raw e.n).toOption.map unshuffle2).getD .empty
    else if e.codec == 5 then (decodeUniform raw e.n).getD .empty
    else raw
  let ok := raw.size == e.sn && v.size == e.n &&
    Sha256.hex ((Sha256.hash ((ByteArray.mk #[e.kind]) ++ v)).extract 0 16) == id
  unless ok do corrupt s!"blob {id} of {s.path} does not match its id"
  s.cache.modify fun (m, used) =>
    if used + v.size > cacheBytes then ((({} : HashMap String ByteArray).insert id v), v.size)
    else (m.insert id v, used + v.size)
  return (e.kind, v)

/-- The chunk ids of a manifest. -/
def chunkIds (manifest : ByteArray) : Array String :=
  (Array.range (manifest.size / 16)).map fun i => Sha256.hex (manifest.extract (16 * i) (16 * i + 16))

private def Store.sizeAux (s : Store) (id : String) (fuel : Nat) (visiting : List String)
    (nodes : IO.Ref Nat) : IO Nat := do
  if let some sz := (← s.sizes.get).get? id then return sz
  match fuel with
  | 0 => corrupt s!"manifest depth exceeds {maxManifestDepth} in {s.path}"
  | fuel + 1 =>
    if visiting.contains id then
      corrupt s!"cyclic blob manifest {id} in {s.path}"
    let cnt ← nodes.modifyGet fun n => (n + 1, n + 1)
    if cnt > maxManifestNodes then
      corrupt s!"manifest traversal exceeds {maxManifestNodes} nodes in {s.path}"
    let e ← s.entry id
    if e.kind == 0 then
      s.sizes.modify (·.insert id e.n)
      return e.n
    let (_, m) ← s.record id
    if !manifestCountOk m then
      corrupt s!"manifest traversal exceeds {maxManifestNodes} nodes in {s.path}"
    let total ← (chunkIds m).foldlM (fun acc c => return acc + (← s.sizeAux c fuel (id :: visiting) nodes)) 0
    s.sizes.modify (·.insert id total)
    return total

def Store.size (s : Store) (id : String) : IO Nat := do
  let nodes ← IO.mkRef 0
  s.sizeAux id (maxManifestDepth + 1) [] nodes

/-- Bytes `[lo, lo + n)` of blob `id`. A chunk of a manifest that is not in the store is
corruption even outside the range (its length is unknown, so the positions after it are). -/
def Store.read (s : Store) (id : String) (lo n : Nat) : IO ByteArray := do
  let (kind, v) ← s.record id
  let mut out := ByteArray.empty
  if kind == 0 then
    out := v.extract lo (lo + n)
  else
    if !manifestCountOk v then
      corrupt s!"manifest traversal exceeds {maxManifestNodes} nodes in {s.path}"
    let mut pos := 0
    for c in chunkIds v do
      if pos ≥ lo + n then break
      let e ← s.entry c
      if e.kind != 0 then corrupt s!"nested manifest chunk {c} in {s.path}"
      let cn := e.n
      if pos + cn > lo && pos < lo + n then
        let (k, chunk) ← s.record c
        if k != 0 then corrupt s!"nested manifest chunk {c} in {s.path}"
        out := out ++ chunk.extract (lo - pos) (lo + n - pos)
      pos := pos + cn
  if out.size != n then corrupt s!"blob {id} of {s.path} is shorter than a line says"
  return out

end AIRLean.Rec
