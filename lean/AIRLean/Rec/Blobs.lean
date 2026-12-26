import Std.Data.HashMap
import AIRLean.Rec.File
import AIRLean.Rec.Codec
import AIRLean.Rec.Inflate

/-!
# The blob store `REC.blobs` (format 2)

Native Lean 4 blob-store reader (`AIRLean.Rec.Blobs`, `docs/architecture.md`): records consist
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

/-- Transpose the leading `stride * count` bytes of `a` (`count` blocks of `stride` -> `stride`
planes of `count`), leaving trailing bytes unchanged. Shuffle uses `(k, n / k)` and unshuffle uses
`(n / k, k)`. -/
def permutePlanes (a : Array UInt8) (stride count : Nat) (h : stride * count ≤ a.size) : Array UInt8 :=
  if h0 : stride * count == 0 then a
  else
    Array.ofFn fun (i : Fin a.size) =>
      if hi : i.val < stride * count then
        a[(i.val % count) * stride + (i.val / count)]'(by
          have hpos : 0 < stride * count := by
            cases he : stride * count with
            | zero => simp [he] at h0
            | succ _ => omega
          have hc : 0 < count := Nat.pos_of_mul_pos_left hpos
          have hmod : i.val % count < count := Nat.mod_lt _ hc
          have hdiv : i.val / count < stride := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
          have hmul : (i.val % count + 1) * stride ≤ count * stride := Nat.mul_le_mul_right stride hmod
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm count stride] at hmul
          omega)
      else a[i.val]

/-- 4-byte byte-plane shuffle (codec 2 pre-filter). -/
def shuffle4 (bs : ByteArray) : ByteArray :=
  ⟨permutePlanes bs.data 4 (bs.size / 4) (Nat.mul_div_le _ 4)⟩

/-- Inverse of `shuffle4` (codec 2 post-filter). -/
def unshuffle4 (bs : ByteArray) : ByteArray :=
  ⟨permutePlanes bs.data (bs.size / 4) 4 (Nat.div_mul_le_self _ 4)⟩

/-- 2-byte byte-plane shuffle (codec 4 pre-filter for FP16/BF16). -/
def shuffle2 (bs : ByteArray) : ByteArray :=
  ⟨permutePlanes bs.data 2 (bs.size / 2) (Nat.mul_div_le _ 2)⟩

/-- Inverse of `shuffle2` (codec 4 post-filter). -/
def unshuffle2 (bs : ByteArray) : ByteArray :=
  ⟨permutePlanes bs.data (bs.size / 2) 2 (Nat.div_mul_le_self _ 2)⟩

/-- Decode a uniform-fill blob record (codec 5): a single byte repeated `expected` times. -/
def decodeUniform (raw : ByteArray) (expected : Nat) : Option ByteArray :=
  if raw.size == 1 then some ⟨Array.replicate expected raw[0]!⟩ else none

/-- Maximum uncompressed size of a single blob record (64 MiB; recorder chunks are 4 MiB). -/
def maxRecordBytes : Nat := 64 * 1024 * 1024

/-- Maximum nesting depth and visited nodes for manifest size traversal. -/
def maxManifestDepth : Nat := 16
def maxManifestNodes : Nat := 65536

private def readLz4Ext (raw : ByteArray) (i len : Nat) : Option (Nat × Nat) := Id.run do
  let mut i := i; let mut len := len; let mut cont := true
  while cont do
    if i >= raw.size then return none
    let extra := raw[i]!.toNat
    i := i + 1; len := len + extra
    if extra != 255 then cont := false
  return some (i, len)

/-- Decode an LZ4 raw block (codec 3, Apple `COMPRESSION_LZ4_RAW`) with strict output cap
`expected`. Returns `none` on truncated/corrupt input or if output would exceed `expected`. -/
def decompressLz4Raw (raw : ByteArray) (expected : Nat) : Option ByteArray := Id.run do
  if expected == 0 then
    return if raw.size == 0 then some .empty else none
  let mut out := ByteArray.emptyWithCapacity expected
  let mut i : Nat := 0
  let n := raw.size
  while i < n do
    let token := raw[i]!.toNat; i := i + 1
    let mut litLen := token >>> 4
    if litLen == 15 then
      let some (i', l') := readLz4Ext raw i litLen | return none
      i := i'; litLen := l'
    if i + litLen > n || out.size + litLen > expected then return none
    if litLen > 0 then
      out := out ++ raw.extract i (i + litLen); i := i + litLen
    if i >= n then break
    if i + 2 > n then return none
    let offset := raw[i]!.toNat ||| (raw[i + 1]!.toNat <<< 8); i := i + 2
    if offset == 0 || offset > out.size then return none
    let mut matchLen := (token &&& 0x0f) + 4
    if (token &&& 0x0f) == 15 then
      let some (i', l') := readLz4Ext raw i matchLen | return none
      i := i'; matchLen := l'
    if out.size + matchLen > expected then return none
    let start := out.size - offset
    for j in [:matchLen] do out := out.push out[start + j]!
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
  let v := match e.codec with
    | 1 => (Inflate.zlib raw e.n).toOption.getD .empty
    | 2 => ((Inflate.zlib raw e.n).toOption.map unshuffle4).getD .empty
    | 3 => (decompressLz4Raw raw e.n).getD .empty
    | 4 => ((Inflate.zlib raw e.n).toOption.map unshuffle2).getD .empty
    | 5 => (decodeUniform raw e.n).getD .empty
    | _ => raw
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
