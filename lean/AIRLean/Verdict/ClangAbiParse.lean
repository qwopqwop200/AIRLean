import Lean.Data.Json
import AIRLean.Verdict.AbiLayout
import AIRLean.Verdict.Py

/-!
# Pure-Lean Clang `-fdump-record-layouts-simple` Parser & MSL Vector Spec Table

Parses Clang record-layout dump text directly in Lean 4:
1. Single-line `Layout(struct Foo, size=..., align=..., fieldOffsets=[...])`
2. Multiline `-fdump-record-layouts-simple` (`Type: struct Foo`, `Size:`, `Alignment:`, `FieldOffsets: [...]`)
3. Full `-fdump-record-layouts` (`0 | struct Foo`, field rows, `sizeof=..., dsize=..., align=...`)

Provides a verified MSL scalar/vector/packed alignment table (`mslVecSpec`) and bridges parsed
`HostStruct` layouts directly into `AIRLean.Verdict.AbiLayout.checkStructAbi`.

All definitions are total (zero `partial def`, zero `sorry`, standard 3 axioms only).

Headline theorems:
* `mslVecSpec_float3_align16`
* `mslVecSpec_packedFloat3_size12`
* `parseClangLayout_deterministic`
-/

namespace AIRLean.Verdict.ClangAbiParse

open Lean
open AIRLean.Verdict.AbiLayout
open AIRLean.Verdict (get get? int? truthy)

/-! ## Verified MSL & Host Type Alignment Tables -/

/-- Verified Metal Shading Language scalar, vector (`T2`/`T3`/`T4`), and packed (`packed_T3`)
`(size, align)` table in bytes (mirrors `MSL_TYPE_LAYOUTS` in `airlean/checks/abi.py`).
In MSL, non-packed 3-element vectors have the same size and alignment as 4-element vectors
(e.g., `float3` is 16/16, `half3` is 8/8), whereas `packed_float3` is 12/4 and `packed_half3` is 6/2. -/
def mslVecSpec : String → Option (Nat × Nat)
  -- 1-byte scalars
  | "bool" | "char" | "int8_t" | "i8" | "uchar" | "uint8_t" | "u8" => some (1, 1)
  -- 2-byte scalars
  | "short" | "int16_t" | "i16" | "ushort" | "uint16_t" | "u16"
  | "half" | "f16" | "bfloat" | "bf16" => some (2, 2)
  -- 4-byte scalars
  | "int" | "int32_t" | "i32" | "uint" | "uint32_t" | "u32"
  | "float" | "f32" => some (4, 4)
  -- 8-byte scalars
  | "long" | "int64_t" | "i64" | "ulong" | "uint64_t" | "u64"
  | "double" | "f64" => some (8, 8)
  -- 2-lane vectors
  | "char2" | "uchar2" => some (2, 2)
  | "short2" | "ushort2" | "half2" => some (4, 4)
  | "int2" | "uint2" | "float2" => some (8, 8)
  | "long2" | "ulong2" => some (16, 16)
  -- 3-lane non-packed vectors (4 * elemSize size and alignment in MSL)
  | "char3" | "uchar3" => some (4, 4)
  | "short3" | "ushort3" | "half3" => some (8, 8)
  | "int3" | "uint3" | "float3" => some (16, 16)
  | "long3" | "ulong3" => some (32, 32)
  -- 4-lane vectors
  | "char4" | "uchar4" => some (4, 4)
  | "short4" | "ushort4" | "half4" => some (8, 8)
  | "int4" | "uint4" | "float4" => some (16, 16)
  | "long4" | "ulong4" => some (32, 32)
  -- Packed 3-lane vectors (3 * elemSize size, elemSize alignment)
  | "packed_char3" | "packed_uchar3" => some (3, 1)
  | "packed_short3" | "packed_ushort3" | "packed_half3" => some (6, 2)
  | "packed_int3" | "packed_uint3" | "packed_float3" => some (12, 4)
  | _ => none

/-- Extended host-side type `(size, align)` table (mirrors `HOST_TYPE_LAYOUTS` in `abi.py`). -/
def hostTypeSpec (tyName : String) : Option (Nat × Nat) :=
  match tyName with
  | "c_float3" | "rust_f32x3" | "c_int3" | "c_uint3" => some (12, 4)
  | "c_half3" => some (6, 2)
  | "bool32" | "gl_bool" => some (4, 4)
  | "objc_bool" => some (1, 1)
  | other => mslVecSpec other

/-- **Headline Theorem**: MSL `float3` has size 16 bytes and alignment 16 bytes. -/
theorem mslVecSpec_float3_align16 : mslVecSpec "float3" = some (16, 16) := rfl

/-- **Headline Theorem**: MSL `packed_float3` has size 12 bytes and alignment 4 bytes. -/
theorem mslVecSpec_packedFloat3_size12 : mslVecSpec "packed_float3" = some (12, 4) := rfl

theorem mslVecSpec_half3_align8 : mslVecSpec "half3" = some (8, 8) := rfl
theorem mslVecSpec_packedHalf3_size6 : mslVecSpec "packed_half3" = some (6, 2) := rfl
theorem mslVecSpec_bool_align1 : mslVecSpec "bool" = some (1, 1) := rfl

/-! ## Layout Arithmetic & MSL/Schema Struct Builders -/

/-- Round `offset` up to the next multiple of `max 1 align`. -/
def roundUp (offset align : Nat) : Nat :=
  let a := max 1 align
  ((offset + a - 1) / a) * a

/-- Compute an `AirStructLayout` from MSL field `(name, type)` declarations
(mirrors `compute_msl_struct_layout` in `airlean/checks/abi.py`). -/
def computeMslStructLayout (name : String) (fields : List (String × String))
    (packed : Bool := false) : Except String AirStructLayout := do
  let mut cur : Nat := 0
  let mut maxAlign : Nat := 1
  let mut outFields : List AirFieldLayout := []
  let mut idx : Nat := 0
  for (_, ftype) in fields do
    match mslVecSpec ftype with
    | none => throw s!"unknown MSL field type '{ftype}' in struct '{name}'"
    | some (sz, al) =>
      let eff := if packed then 1 else max 1 al
      let off := roundUp cur eff
      let alloc := roundUp sz eff
      outFields := outFields ++ [{ index := idx, offset := off, size := sz, align := al, alloc }]
      cur := off + alloc
      maxAlign := max maxAlign eff
      idx := idx + 1
  let total := roundUp cur maxAlign
  pure { name, fields := outFields, size := total, align := maxAlign, alloc := total, packed }

private def jNat? (j : Json) : Option Nat :=
  match int? j with
  | some i => if i ≥ 0 then some i.toNat else none
  | none => none

/-- Extract a `HostStruct` from a declarative JSON schema (mirrors `extract_from_schema` in `abi.py`). -/
def extractHostFromSchema (schema : Json) : Except String HostStruct := do
  let name ← match get schema "name" with
    | .str s => if s.isEmpty then throw "host struct schema requires non-empty 'name'" else pure s
    | _ => throw "host struct schema requires string 'name'"
  let rawFields ← match get schema "fields" with
    | .arr a => pure a.toList
    | _ => throw s!"host struct '{name}': 'fields' must be a list"
  let packed := truthy (get schema "packed")
  let mut cur : Nat := 0
  let mut maxAlign : Nat := 1
  let mut parsed : List HostField := []
  let mut idx : Nat := 0
  for raw in rawFields do
    let fname := match get raw "name" with
      | .str s => if s.isEmpty then s!"field_{idx}" else s
      | _ => s!"field_{idx}"
    let szOpt := jNat? (get raw "size")
    let alOpt := jNat? (get raw "align")
    let (sz, al) ← match szOpt, alOpt with
      | some s, some a => pure (s, a)
      | _, _ =>
        match get raw "type" with
        | .str ftype =>
          match hostTypeSpec ftype with
          | some (dsz, dal) => pure (szOpt.getD dsz, alOpt.getD dal)
          | none => throw s!"host struct '{name}' field '{fname}': unknown type '{ftype}'"
        | _ => throw s!"host struct '{name}' field '{fname}': missing type or size/align"
    if al < 1 then
      throw s!"host struct '{name}' field '{fname}': invalid align={al}"
    let eff := if packed then 1 else al
    let off := (jNat? (get raw "offset")).getD (roundUp cur eff)
    let isDead := match get? raw "is_dead" with
      | some v => truthy v
      | none => truthy (get raw "isDead")
    parsed := parsed ++ [{ name := fname, offset := off, size := sz, align := al, isDead }]
    cur := max cur (off + sz)
    maxAlign := max maxAlign eff
    idx := idx + 1
  let align := (jNat? (get schema "align")).getD maxAlign
  let size := (jNat? (get schema "size")).getD (roundUp cur align)
  let stride := (jNat? (get schema "stride")).getD size
  pure { name, fields := parsed, size, align, stride }

/-! ## Pure-Lean Clang Record-Layout Dump Parser -/

private def largestPow2AlignGo (fuel p2 ab off fsz : Nat) : Nat :=
  match fuel with
  | 0 => p2
  | fuel + 1 =>
    let next := p2 * 2
    if next ≤ ab && next ≤ fsz && off % next == 0 then
      largestPow2AlignGo fuel next ab off fsz
    else p2

private def inferFieldAlign (ab off fsz : Nat) : Nat :=
  let fal := if fsz > 0 then min ab fsz else 1
  if fal > 1 && off > 0 then
    max 1 (largestPow2AlignGo 16 1 ab off fsz)
  else
    max 1 fal

/-- Build a `HostStruct` from byte offsets, struct size, and struct alignment. -/
def buildHostStructFromOffsets (name : String) (byteOffs : List Nat) (sizeBytes alignBytes : Nat) :
    HostStruct :=
  let ab := max 1 alignBytes
  let arr := byteOffs.toArray
  let fields := (List.range arr.size).map fun idx =>
    let off := arr[idx]!
    let nextOff := if h : idx + 1 < arr.size then arr[idx + 1] else sizeBytes
    let fsz := if nextOff ≥ off then nextOff - off else 0
    let fal := inferFieldAlign ab off fsz
    { name := s!"field_{idx}", offset := off, size := fsz, align := fal, isDead := false : HostField }
  { name, fields, size := sizeBytes, align := ab, stride := sizeBytes }

private def stripTrailingAngle (s : String) : String :=
  let t := s.trimAscii.toString
  if t.endsWith ">" then (t.dropEnd 1).toString.trimAscii.toString else t

private def parseBracketNatList (s : String) : Option (List Nat) :=
  match s.splitOn "[" with
  | _ :: afterOpen :: _ =>
    match afterOpen.splitOn "]" with
    | inside :: _ =>
      let parts := (inside.splitOn ",").map (fun p => p.trimAscii.toString) |>.filter (!·.isEmpty)
      parts.mapM String.toNat?
    | _ => none
  | _ => none

private def takeIdentChars (cs : List Char) : List Char :=
  cs.takeWhile fun c => c.isAlphanum || c == '_' || c == ':'

private def parseFirstNatIn (s : String) : Option Nat :=
  let cs := s.toList.dropWhile (fun c => !c.isDigit)
  let ds := cs.takeWhile Char.isDigit
  if ds.isEmpty then none else (String.ofList ds).toNat?

private def parseKvNat (body key : String) : Option Nat :=
  match body.splitOn (key ++ "=") with
  | _ :: rest :: _ => parseFirstNatIn rest
  | _ => none

private def stripKindPrefix (s : String) : String :=
  let t := s.trimAscii.toString
  if t.startsWith "struct " then (t.drop 7).toString.trimAscii.toString
  else if t.startsWith "class " then (t.drop 6).toString.trimAscii.toString
  else if t.startsWith "union " then (t.drop 6).toString.trimAscii.toString
  else t

/-- Parse a single-line `Layout(struct Foo, size=..., align=..., fieldOffsets=[...])` record. -/
def parseSingleLineLayout? (line : String) (inBits : Bool := true) : Option HostStruct := do
  let t := line.trimAscii.toString
  guard (t.startsWith "Layout(")
  let inner := (t.drop 7).toString
  let inner := if inner.endsWith ")" then (inner.dropEnd 1).toString else inner
  let commaParts := inner.splitOn ","
  let head ← commaParts.head?
  let nameRaw := stripKindPrefix head
  let name := String.ofList (takeIdentChars nameRaw.toList)
  guard (!name.isEmpty)
  let szRaw ← parseKvNat inner "size"
  let alRaw ← parseKvNat inner "align"
  let offsRaw ← match inner.splitOn "fieldOffsets=" with
    | _ :: rest :: _ => parseBracketNatList rest
    | _ => match inner.splitOn "FieldOffsets=" with
      | _ :: rest :: _ => parseBracketNatList rest
      | _ => some []
  let scale (v : Nat) : Nat := if inBits then v / 8 else v
  let sb := scale szRaw
  let ab := max 1 (scale alRaw)
  let boffs := offsRaw.map scale
  some (buildHostStructFromOffsets name boffs sb ab)

private def parseSimpleTypeHeader? (line : String) : Option String := do
  let t := line.trimAscii.toString
  guard (t.startsWith "Type:")
  let rest := (t.drop 5).toString.trimAscii.toString
  guard (rest.startsWith "struct " || rest.startsWith "class " || rest.startsWith "union ")
  let nameRaw := stripKindPrefix rest
  let name := String.ofList (takeIdentChars nameRaw.toList)
  guard (!name.isEmpty)
  some name

private def parseSimpleKeyVal? (line key : String) : Option Nat := do
  let t := stripTrailingAngle line
  guard (t.startsWith key)
  let rest := (t.drop key.length).toString.trimAscii.toString
  guard (rest.startsWith ":")
  let numStr := stripTrailingAngle ((rest.drop 1).toString)
  numStr.toNat?

private def parseSimpleFieldOffsets? (line : String) : Option (List Nat) := do
  let t := stripTrailingAngle line
  guard (t.startsWith "FieldOffsets:")
  parseBracketNatList t

private def parseFullHeader? (line : String) : Option String := do
  let t := line.trimAscii.toString
  guard (t.startsWith "0 | struct " || t.startsWith "0 | class ")
  let parts := (t.splitOn " ").filter (!·.isEmpty)
  let raw ← parts[3]?
  let name := String.ofList (takeIdentChars raw.toList)
  guard (!name.isEmpty)
  some name

private def parseFullSizeof? (line : String) : Option (Nat × Nat) := do
  let sb ← parseKvNat line "sizeof"
  let ab ← parseKvNat line "align"
  some (sb, max 1 ab)

private def parseFullFieldRow? (line : String) : Option (Nat × String × String) := do
  let parts := line.splitOn "|"
  match parts with
  | [left, right] =>
    let off ← left.trimAscii.toString.toNat?
    let r := right.trimAscii.toString
    guard (!r.isEmpty && !r.startsWith "[")
    let toks := (r.splitOn " ").filter (!·.isEmpty)
    guard (toks.length ≥ 2)
    let fname := toks.getLast!
    let ftype := String.intercalate " " toks.dropLast
    some (off, ftype, fname)
  | _ => none

private def buildFullHostStruct (name : String) (entries : List (Nat × String × String))
    (sb ab : Nat) : HostStruct :=
  let arr := entries.toArray
  let fields := (List.range arr.size).map fun idx =>
    let (off, ft, fn) := arr[idx]!
    let tok := (ft.replace "const " "").trimAscii.toString
    let nextOff := if h : idx + 1 < arr.size then arr[idx + 1].1 else sb
    let span := if nextOff ≥ off then nextOff - off else 0
    let (fsz, fal) := match hostTypeSpec tok with
      | some p => p
      | none => (span, min ab (max 1 span))
    { name := fn, offset := off, size := fsz, align := max 1 fal, isDead := false : HostField }
  { name, fields, size := sb, align := max 1 ab, stride := sb }

private def consumeSimpleBlock (lines : List String) (inBits : Bool)
    (offs? : Option (List Nat)) (sbits? abits? : Option Nat) :
    (Option (List Nat) × Option Nat × Option Nat) × List String :=
  match lines with
  | [] => ((offs?, sbits?, abits?), [])
  | l :: rest =>
    let t := l.trimAscii.toString
    if t.startsWith "Type:" || t.startsWith "***" || t.startsWith "Layout(" then
      ((offs?, sbits?, abits?), l :: rest)
    else
      let offs' := match parseSimpleFieldOffsets? l with | some xs => some xs | none => offs?
      let sb' := match parseSimpleKeyVal? l "Size" with | some v => some v | none => sbits?
      let ab' := match parseSimpleKeyVal? l "Alignment" with | some v => some v | none => abits?
      consumeSimpleBlock rest inBits offs' sb' ab'

private def consumeFullBlock (lines : List String) (entries : List (Nat × String × String)) :
    (List (Nat × String × String) × Nat × Nat) × List String :=
  match lines with
  | [] => ((entries, 0, 1), [])
  | l :: rest =>
    match parseFullSizeof? l with
    | some (sb, ab) => ((entries, sb, ab), rest)
    | none =>
      let entries' := match parseFullFieldRow? l with
        | some row => entries ++ [row]
        | none => entries
      consumeFullBlock rest entries'

private def parseClangLinesGo (fuel : Nat) (lines : List String) (inBits : Bool)
    (acc : List HostStruct) : List HostStruct :=
  match fuel, lines with
  | 0, _ | _, [] => acc
  | fuel + 1, l :: rest =>
    match parseSingleLineLayout? l inBits with
    | some hs =>
      parseClangLinesGo fuel rest inBits (acc ++ [hs])
    | none =>
      match parseSimpleTypeHeader? l with
      | some sname =>
        let ((offs?, sbits?, abits?), rem) := consumeSimpleBlock rest inBits none none none
        let acc' := match offs?, sbits?, abits? with
          | some offs, some sb, some ab =>
            let scale (v : Nat) : Nat := if inBits then v / 8 else v
            acc ++ [buildHostStructFromOffsets sname (offs.map scale) (scale sb) (max 1 (scale ab))]
          | _, _, _ => acc
        parseClangLinesGo fuel rem inBits acc'
      | none =>
        match parseFullHeader? l with
        | some sname =>
          let ((entries, sb, ab), rem) := consumeFullBlock rest []
          parseClangLinesGo fuel rem inBits (acc ++ [buildFullHostStruct sname entries sb ab])
        | none =>
          parseClangLinesGo fuel rest inBits acc

/-- Pure-Lean Clang record-layout parser supporting `-fdump-record-layouts-simple`
(`Layout(struct Foo, size=..., align=..., fieldOffsets=[...])` and `Type: struct Foo / Size / Alignment / FieldOffsets`)
and full `-fdump-record-layouts` dumps. -/
def parseClangLayout (dumpText : String) (inBits : Bool := true) : List HostStruct :=
  let lines := dumpText.splitOn "\n"
  parseClangLinesGo (lines.length + 1) lines inBits []

/-- **Headline Theorem**: `parseClangLayout` is completely deterministic (pure function of input text). -/
theorem parseClangLayout_deterministic (s1 s2 : String) (inBits : Bool) (h : s1 = s2) :
    parseClangLayout s1 inBits = parseClangLayout s2 inBits :=
  congrArg (fun s => parseClangLayout s inBits) h

/-- Look up a parsed struct by name from Clang dump text and check its ABI against `air` via
`AIRLean.Verdict.AbiLayout.checkStructAbi`. -/
def checkClangVsAirAbi (dumpText : String) (air : AirStructLayout) (inBits : Bool := true) :
    Except String (HostStruct × List AbiMismatch) :=
  let structs := parseClangLayout dumpText inBits
  match structs.find? (·.name == air.name) with
  | some hs => .ok (hs, checkStructAbi hs air)
  | none =>
    match structs with
    | [hs] => .ok (hs, checkStructAbi hs air)
    | [] => .error s!"no struct layout found in Clang dump for '{air.name}'"
    | _ => .error s!"struct '{air.name}' not found in Clang dump"

/-- Soundness bridge: every mismatch returned by `checkClangVsAirAbi` satisfies
`AbiLayout.AbiMismatchHolds`. -/
theorem checkClangVsAirAbi_sound (dumpText : String) (air : AirStructLayout) (inBits : Bool)
    (hs : HostStruct) (ms : List AbiMismatch)
    (h : checkClangVsAirAbi dumpText air inBits = .ok (hs, ms)) :
    ∀ m ∈ ms, AbiMismatchHolds hs air m := by
  unfold checkClangVsAirAbi at h
  dsimp only at h
  cases hf : (parseClangLayout dumpText inBits).find? (·.name == air.name) with
  | some hFound =>
    rw [hf] at h
    injection h with hEq
    cases hEq
    intro m hm
    exact checkStructAbi_sound hs air m hm
  | none =>
    rw [hf] at h
    cases hl : parseClangLayout dumpText inBits with
    | nil => rw [hl] at h; cases h
    | cons x xs =>
      cases xs with
      | nil =>
        rw [hl] at h
        injection h with hEq
        cases hEq
        intro m hm
        exact checkStructAbi_sound hs air m hm
      | cons y ys =>
        rw [hl] at h; cases h

/-! ## JSON Serialization (100% compatible with `abi.py` and `wavecheck abi_layout`) -/

def hostFieldToJson (f : HostField) : Json :=
  Json.mkObj [
    ("name", .str f.name),
    ("offset", .num f.offset),
    ("size", .num f.size),
    ("align", .num f.align),
    ("isDead", .bool f.isDead),
    ("is_dead", .bool f.isDead)
  ]

def hostStructToJson (hs : HostStruct) : Json :=
  Json.mkObj [
    ("name", .str hs.name),
    ("size", .num hs.size),
    ("align", .num hs.align),
    ("stride", .num hs.stride),
    ("fields", .arr (hs.fields.map hostFieldToJson).toArray)
  ]

def airFieldToJson (f : AirFieldLayout) : Json :=
  Json.mkObj [
    ("index", .num f.index),
    ("offset", .num f.offset),
    ("size", .num f.size),
    ("align", .num f.align),
    ("alloc", .num f.alloc)
  ]

def airStructToJson (air : AirStructLayout) : Json :=
  Json.mkObj [
    ("name", .str air.name),
    ("size", .num air.size),
    ("align", .num air.align),
    ("alloc", .num air.alloc),
    ("packed", .bool air.packed),
    ("fields", .arr (air.fields.map airFieldToJson).toArray)
  ]

def abiMismatchToJson (structName : String) (tier : String := "definite") : AbiMismatch → Json
  | .fieldOffsetDrift fn idx ho ao => Json.mkObj [
      ("kind", .str "field-offset-drift"), ("struct_name", .str structName),
      ("field_name", .str fn), ("field_index", .num idx),
      ("host_offset", .num ho), ("air_offset", .num ao), ("tier", .str tier)]
  | .strideSkew sn hs as_ => Json.mkObj [
      ("kind", .str "stride-skew"), ("struct_name", .str sn),
      ("host_stride", .num hs), ("air_stride", .num as_), ("tier", .str tier)]
  | .sizeMismatch fn idx hs as_ => Json.mkObj [
      ("kind", .str "size-mismatch"), ("struct_name", .str structName),
      ("field_name", .str fn), ("field_index", .num idx),
      ("host_size", .num hs), ("air_size", .num as_), ("tier", .str tier)]
  | .alignMismatch fn idx ha aa => Json.mkObj [
      ("kind", .str "align-mismatch"), ("struct_name", .str structName),
      ("field_name", .str fn), ("field_index", .num idx),
      ("host_align", .num ha), ("air_align", .num aa), ("tier", .str tier)]

end AIRLean.Verdict.ClangAbiParse
