import Std.Data.HashMap
import AIRLean.Rec.File
import AIRLean.Rec.Codec
import AIRLean.Rec.Inflate

/-!
# The blob store `REC.blobs` (format 2)

As `airlean/recording.py` (`Store`): records of a 28-byte header (16-byte id, content length,
stored length, kind, codec) and the stored bytes. The index is built in one pass over the file
(the first record of an id wins; a bad kind or codec is corruption; a torn last record is dropped
with a note). A record is read when used, decompressed with at most its content length, and
refused unless SHA-256 over its kind byte and content starts with its id. A manifest (kind 1)
lists chunk ids; reading a range reads only the chunks it spans. Decoded records are kept in a
cache of `cacheBytes`.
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

structure Store where
  path : System.FilePath
  index : HashMap String BlobRec
  reader : Reader
  cache : IO.Ref (HashMap String ByteArray × Nat)

def Store.open (path : System.FilePath) (notes : IO.Ref (Array String)) : IO Store := do
  let r ← Reader.open path
  let mut index : HashMap String BlobRec := {}
  let mut pos := 0
  repeat
    let hd ← r.read 28
    if hd.size < 28 then break
    let kind := hd[24]!
    let codec := hd[25]!
    if kind > 1 || codec > 1 then corrupt s!"{path}: bad blob record at byte {pos}"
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
  return { path, index, reader := ← Reader.open path, cache := ← IO.mkRef ({}, 0) }

def Store.entry (s : Store) (id : String) : IO BlobRec :=
  match s.index.get? id with
  | some e => pure e
  | none => corrupt s!"{s.path} has no blob {id}"

/-- (kind, content) of record `id`, checked against its id. -/
def Store.record (s : Store) (id : String) : IO (UInt8 × ByteArray) := do
  let e ← s.entry id
  if let some v := (← s.cache.get).1.get? id then return (e.kind, v)
  s.reader.seek e.ofs
  let raw ← s.reader.read e.sn
  let v := if e.codec == 1 then (Inflate.zlib raw e.n).toOption.getD .empty else raw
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

partial def Store.size (s : Store) (id : String) : IO Nat := do
  let e ← s.entry id
  if e.kind == 0 then return e.n
  let (_, m) ← s.record id
  (chunkIds m).foldlM (fun acc c => return acc + (← s.size c)) 0

/-- Bytes `[lo, lo + n)` of blob `id`. A chunk of a manifest that is not in the store is
corruption even outside the range (its length is unknown, so the positions after it are). -/
def Store.read (s : Store) (id : String) (lo n : Nat) : IO ByteArray := do
  let (kind, v) ← s.record id
  let mut out := ByteArray.empty
  if kind == 0 then
    out := v.extract lo (lo + n)
  else
    let mut pos := 0
    for c in chunkIds v do
      if pos ≥ lo + n then break
      let cn := (← s.entry c).n
      if pos + cn > lo && pos < lo + n then
        let (_, chunk) ← s.record c
        out := out ++ chunk.extract (lo - pos) (lo + n - pos)
      pos := pos + cn
  if out.size != n then corrupt s!"blob {id} of {s.path} is shorter than a line says"
  return out

end AIRLean.Rec
