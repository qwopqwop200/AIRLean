import Lean.Data.Json
import AIRLean.JsonUtil
import AIRLean.Verdict.AbiLayout
import AIRLean.Verdict.Py

/-! # Pure-Lean Clang Record-Layout Parser & MSL Vector Spec Table -/

namespace AIRLean.Verdict.ClangAbiParse

open Lean
open AIRLean.JsonUtil (jArr? jFirst? jGet jNat? jStr? jStrNE?)
open AIRLean.Verdict.AbiLayout
open AIRLean.Verdict (truthy)

/-! ## Verified MSL & Host Type Alignment Tables -/

def mslVecSpec : String → Option (Nat × Nat)
  | "bool" | "char" | "int8_t" | "i8" | "uchar" | "uint8_t" | "u8" => some (1, 1)
  | "short" | "int16_t" | "i16" | "ushort" | "uint16_t" | "u16" | "half" | "f16" | "bfloat" | "bf16" => some (2, 2)
  | "int" | "int32_t" | "i32" | "uint" | "uint32_t" | "u32" | "float" | "f32" => some (4, 4)
  | "long" | "int64_t" | "i64" | "ulong" | "uint64_t" | "u64" | "double" | "f64" => some (8, 8)
  | "char2" | "uchar2" => some (2, 2)
  | "short2" | "ushort2" | "half2" => some (4, 4)
  | "int2" | "uint2" | "float2" => some (8, 8)
  | "long2" | "ulong2" => some (16, 16)
  | "char3" | "uchar3" => some (4, 4)
  | "short3" | "ushort3" | "half3" => some (8, 8)
  | "int3" | "uint3" | "float3" => some (16, 16)
  | "long3" | "ulong3" => some (32, 32)
  | "char4" | "uchar4" => some (4, 4)
  | "short4" | "ushort4" | "half4" => some (8, 8)
  | "int4" | "uint4" | "float4" => some (16, 16)
  | "long4" | "ulong4" => some (32, 32)
  | "packed_char3" | "packed_uchar3" => some (3, 1)
  | "packed_short3" | "packed_ushort3" | "packed_half3" => some (6, 2)
  | "packed_int3" | "packed_uint3" | "packed_float3" => some (12, 4)
  | _ => none

def hostTypeSpec : String → Option (Nat × Nat)
  | "c_float3" | "rust_f32x3" | "c_int3" | "c_uint3" => some (12, 4)
  | "c_half3" => some (6, 2)
  | "bool32" | "gl_bool" => some (4, 4)
  | "objc_bool" => some (1, 1)
  | other => mslVecSpec other

theorem mslVecSpec_float3_align16 : mslVecSpec "float3" = some (16, 16) := rfl
theorem mslVecSpec_packedFloat3_size12 : mslVecSpec "packed_float3" = some (12, 4) := rfl
theorem mslVecSpec_half3_align8 : mslVecSpec "half3" = some (8, 8) := rfl
theorem mslVecSpec_packedHalf3_size6 : mslVecSpec "packed_half3" = some (6, 2) := rfl
theorem mslVecSpec_bool_align1 : mslVecSpec "bool" = some (1, 1) := rfl

/-! ## Layout Arithmetic & MSL/Schema Struct Builders -/

def roundUp (offset align : Nat) : Nat :=
  let a := max 1 align; ((offset + a - 1) / a) * a

def computeMslStructLayout (name : String) (fields : List (String × String))
    (packed : Bool := false) : Except String AirStructLayout := do
  let mut cur : Nat := 0; let mut maxAlign : Nat := 1
  let mut outFields : List AirFieldLayout := []; let mut idx : Nat := 0
  for (_, ftype) in fields do
    let some (sz, al) := mslVecSpec ftype | throw s!"unknown MSL field type '{ftype}' in struct '{name}'"
    let eff := if packed then 1 else max 1 al
    let off := roundUp cur eff; let alloc := roundUp sz eff
    outFields := outFields ++ [{ index := idx, offset := off, size := sz, align := al, alloc }]
    cur := off + alloc; maxAlign := max maxAlign eff; idx := idx + 1
  let total := roundUp cur maxAlign
  pure { name, fields := outFields, size := total, align := maxAlign, alloc := total, packed }

def extractHostFromSchema (schema : Json) : Except String HostStruct := do
  let some name := jStr? schema "name" | throw "host struct schema requires string 'name'"
  if name.isEmpty then throw "host struct schema requires non-empty 'name'"
  let some rawFields := jArr? schema "fields" | throw s!"host struct '{name}': 'fields' must be a list"
  let packed := truthy (jGet schema "packed")
  let mut cur : Nat := 0; let mut maxAlign : Nat := 1
  let mut parsed : List HostField := []; let mut idx : Nat := 0
  for raw in rawFields do
    let fname := (jStrNE? raw "name").getD s!"field_{idx}"
    let szOpt := jNat? raw "size"; let alOpt := jNat? raw "align"
    let (sz, al) ← match szOpt, alOpt with
      | some s, some a => pure (s, a)
      | _, _ =>
        let some ftype := jStr? raw "type" | throw s!"host struct '{name}' field '{fname}': missing type or size/align"
        let some (dsz, dal) := hostTypeSpec ftype | throw s!"host struct '{name}' field '{fname}': unknown type '{ftype}'"
        pure (szOpt.getD dsz, alOpt.getD dal)
    if al < 1 then throw s!"host struct '{name}' field '{fname}': invalid align={al}"
    let eff := if packed then 1 else al
    let off := (jNat? raw "offset").getD (roundUp cur eff)
    let isDead := truthy ((jFirst? raw ["is_dead", "isDead"]).getD .null)
    parsed := parsed ++ [{ name := fname, offset := off, size := sz, align := al, isDead }]
    cur := max cur (off + sz); maxAlign := max maxAlign eff; idx := idx + 1
  let align := (jNat? schema "align").getD maxAlign
  let size := (jNat? schema "size").getD (roundUp cur align)
  pure { name, fields := parsed, size, align, stride := (jNat? schema "stride").getD size }

/-! ## Pure-Lean Clang Record-Layout Dump Parser -/

private def largestPow2AlignGo : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, p2, _, _, _ => p2
  | fuel + 1, p2, ab, off, fsz =>
    let next := p2 * 2
    if next ≤ ab && next ≤ fsz && off % next == 0 then largestPow2AlignGo fuel next ab off fsz else p2

private def inferFieldAlign (ab off fsz : Nat) : Nat :=
  let fal := if fsz > 0 then min ab fsz else 1
  max 1 (if fal > 1 && off > 0 then largestPow2AlignGo 16 1 ab off fsz else fal)

private def mapWithSpan {α β : Type} [Inhabited α] (xs : List α) (offOf : α → Nat) (sizeBytes : Nat)
    (mk : Nat → α → Nat → β) : List β :=
  let arr := xs.toArray
  (List.range arr.size).map fun idx =>
    let item := arr[idx]!; let off := offOf item
    let nextOff := if h : idx + 1 < arr.size then offOf arr[idx + 1] else sizeBytes
    mk idx item (if nextOff ≥ off then nextOff - off else 0)

def buildHostStructFromOffsets (name : String) (byteOffs : List Nat) (sizeBytes alignBytes : Nat) :
    HostStruct :=
  let ab := max 1 alignBytes
  let fields := mapWithSpan byteOffs id sizeBytes fun idx off fsz =>
    { name := s!"field_{idx}", offset := off, size := fsz, align := inferFieldAlign ab off fsz, isDead := false }
  { name, fields, size := sizeBytes, align := ab, stride := sizeBytes }

private def scaleBits (inBits : Bool) (v : Nat) : Nat := if inBits then v / 8 else v

private def stripTrailingAngle (s : String) : String :=
  let t := s.trimAscii.toString
  if t.endsWith ">" then (t.dropEnd 1).toString.trimAscii.toString else t

private def parseBracketNatList (s : String) : Option (List Nat) :=
  match s.splitOn "[" with
  | _ :: afterOpen :: _ => match afterOpen.splitOn "]" with
    | inside :: _ => ((inside.splitOn ",").map (·.trimAscii.toString) |>.filter (!·.isEmpty)).mapM String.toNat?
    | _ => none
  | _ => none

private def takeIdentChars (cs : List Char) : List Char :=
  cs.takeWhile fun c => c.isAlphanum || c == '_' || c == ':'

private def parseFirstNatIn (s : String) : Option Nat :=
  let ds := (s.toList.dropWhile (!·.isDigit)).takeWhile Char.isDigit
  if ds.isEmpty then none else (String.ofList ds).toNat?

private def parseKvNat (body key : String) : Option Nat :=
  match body.splitOn (key ++ "=") with | _ :: rest :: _ => parseFirstNatIn rest | _ => none

private def stripKindPrefix (s : String) : String :=
  let t := s.trimAscii.toString
  if t.startsWith "struct " then (t.drop 7).toString.trimAscii.toString
  else if t.startsWith "class " || t.startsWith "union " then (t.drop 6).toString.trimAscii.toString
  else t

private def parseIdentAfterKind? (s : String) : Option String := do
  let name := String.ofList (takeIdentChars (stripKindPrefix s).toList)
  guard (!name.isEmpty); some name

def parseSingleLineLayout? (line : String) (inBits : Bool := true) : Option HostStruct := do
  let t := line.trimAscii.toString; guard (t.startsWith "Layout(")
  let inner := (t.drop 7).toString
  let inner := if inner.endsWith ")" then (inner.dropEnd 1).toString else inner
  let name ← parseIdentAfterKind? (← (inner.splitOn ",").head?)
  let szRaw ← parseKvNat inner "size"; let alRaw ← parseKvNat inner "align"
  let offsRaw ← match inner.splitOn "fieldOffsets=" with
    | _ :: rest :: _ => parseBracketNatList rest
    | _ => match inner.splitOn "FieldOffsets=" with | _ :: rest :: _ => parseBracketNatList rest | _ => some []
  some (buildHostStructFromOffsets name (offsRaw.map (scaleBits inBits)) (scaleBits inBits szRaw) (max 1 (scaleBits inBits alRaw)))

private def parseSimpleTypeHeader? (line : String) : Option String := do
  let t := line.trimAscii.toString; guard (t.startsWith "Type:")
  let rest := (t.drop 5).toString.trimAscii.toString
  guard (rest.startsWith "struct " || rest.startsWith "class " || rest.startsWith "union ")
  parseIdentAfterKind? rest

private def parseSimpleKeyVal? (line key : String) : Option Nat := do
  let t := stripTrailingAngle line; guard (t.startsWith key)
  let rest := (t.drop key.length).toString.trimAscii.toString; guard (rest.startsWith ":")
  (stripTrailingAngle ((rest.drop 1).toString)).toNat?

private def parseSimpleFieldOffsets? (line : String) : Option (List Nat) := do
  let t := stripTrailingAngle line; guard (t.startsWith "FieldOffsets:"); parseBracketNatList t

private def parseFullHeader? (line : String) : Option String := do
  let t := line.trimAscii.toString
  guard (t.startsWith "0 | struct " || t.startsWith "0 | class ")
  let raw ← ((t.splitOn " ").filter (!·.isEmpty))[3]?
  let name := String.ofList (takeIdentChars raw.toList)
  guard (!name.isEmpty); some name

private def parseFullSizeof? (line : String) : Option (Nat × Nat) := do
  some (← parseKvNat line "sizeof", max 1 (← parseKvNat line "align"))

private def parseFullFieldRow? (line : String) : Option (Nat × String × String) := do
  let [left, right] := line.splitOn "|" | none
  let off ← left.trimAscii.toString.toNat?
  let r := right.trimAscii.toString; guard (!r.isEmpty && !r.startsWith "[")
  let toks := (r.splitOn " ").filter (!·.isEmpty); guard (toks.length ≥ 2)
  some (off, String.intercalate " " toks.dropLast, toks.getLast!)

private def buildFullHostStruct (name : String) (entries : List (Nat × String × String))
    (sb ab : Nat) : HostStruct :=
  let fields := mapWithSpan entries (·.1) sb fun _ (off, ft, fn) span =>
    let tok := (ft.replace "const " "").trimAscii.toString
    let (fsz, fal) := (hostTypeSpec tok).getD (span, min ab (max 1 span))
    { name := fn, offset := off, size := fsz, align := max 1 fal, isDead := false }
  { name, fields, size := sb, align := max 1 ab, stride := sb }

private def consumeSimpleBlock (lines : List String)
    (offs? : Option (List Nat)) (sbits? abits? : Option Nat) :
    (Option (List Nat) × Option Nat × Option Nat) × List String :=
  match lines with
  | [] => ((offs?, sbits?, abits?), [])
  | l :: rest =>
    let t := l.trimAscii.toString
    if t.startsWith "Type:" || t.startsWith "***" || t.startsWith "Layout(" then
      ((offs?, sbits?, abits?), l :: rest)
    else
      consumeSimpleBlock rest (parseSimpleFieldOffsets? l <|> offs?)
        (parseSimpleKeyVal? l "Size" <|> sbits?) (parseSimpleKeyVal? l "Alignment" <|> abits?)

private def consumeFullBlock (lines : List String) (entries : List (Nat × String × String)) :
    (List (Nat × String × String) × Nat × Nat) × List String :=
  match lines with
  | [] => ((entries, 0, 1), [])
  | l :: rest => match parseFullSizeof? l with
    | some (sb, ab) => ((entries, sb, ab), rest)
    | none => consumeFullBlock rest (entries ++ (parseFullFieldRow? l).toList)

private def parseClangLinesGo (fuel : Nat) (lines : List String) (inBits : Bool)
    (acc : List HostStruct) : List HostStruct :=
  match fuel, lines with
  | 0, _ | _, [] => acc
  | fuel + 1, l :: rest =>
    if let some hs := parseSingleLineLayout? l inBits then
      parseClangLinesGo fuel rest inBits (acc ++ [hs])
    else if let some sname := parseSimpleTypeHeader? l then
      let ((offs?, sbits?, abits?), rem) := consumeSimpleBlock rest none none none
      let acc' := match offs?, sbits?, abits? with
        | some offs, some sb, some ab =>
          acc ++ [buildHostStructFromOffsets sname (offs.map (scaleBits inBits)) (scaleBits inBits sb) (max 1 (scaleBits inBits ab))]
        | _, _, _ => acc
      parseClangLinesGo fuel rem inBits acc'
    else if let some sname := parseFullHeader? l then
      let ((entries, sb, ab), rem) := consumeFullBlock rest []
      parseClangLinesGo fuel rem inBits (acc ++ [buildFullHostStruct sname entries sb ab])
    else parseClangLinesGo fuel rest inBits acc

def parseClangLayout (dumpText : String) (inBits : Bool := true) : List HostStruct :=
  let lines := dumpText.splitOn "\n"
  parseClangLinesGo (lines.length + 1) lines inBits []

theorem parseClangLayout_deterministic (s1 s2 : String) (inBits : Bool) (h : s1 = s2) :
    parseClangLayout s1 inBits = parseClangLayout s2 inBits :=
  congrArg (fun s => parseClangLayout s inBits) h

def checkClangVsAirAbi (dumpText : String) (air : AirStructLayout) (inBits : Bool := true) :
    Except String (HostStruct × List AbiMismatch) :=
  let structs := parseClangLayout dumpText inBits
  match structs.find? (·.name == air.name) with
  | some hs => .ok (hs, checkStructAbi hs air)
  | none => match structs with
    | [hs] => .ok (hs, checkStructAbi hs air)
    | [] => .error s!"no struct layout found in Clang dump for '{air.name}'"
    | _ => .error s!"struct '{air.name}' not found in Clang dump"

theorem checkClangVsAirAbi_sound (dumpText : String) (air : AirStructLayout) (inBits : Bool)
    (hs : HostStruct) (ms : List AbiMismatch)
    (h : checkClangVsAirAbi dumpText air inBits = .ok (hs, ms)) :
    ∀ m ∈ ms, AbiMismatchHolds hs air m := by
  unfold checkClangVsAirAbi at h; dsimp only at h
  cases hf : (parseClangLayout dumpText inBits).find? (·.name == air.name) <;> rw [hf] at h
  · cases hl : parseClangLayout dumpText inBits with
    | nil => rw [hl] at h; cases h
    | cons _ xs => cases xs <;> rw [hl] at h <;> cases h; exact checkStructAbi_sound hs air
  · cases h; exact checkStructAbi_sound hs air

/-! ## JSON Serialization (`Cmd.WaveCheck` `abi_layout`) -/

def hostFieldToJson (f : HostField) : Json :=
  Json.mkObj [("name", .str f.name), ("offset", .num f.offset), ("size", .num f.size),
    ("align", .num f.align), ("isDead", .bool f.isDead), ("is_dead", .bool f.isDead)]

def hostStructToJson (hs : HostStruct) : Json :=
  Json.mkObj [("name", .str hs.name), ("size", .num hs.size), ("align", .num hs.align),
    ("stride", .num hs.stride), ("fields", .arr (hs.fields.map hostFieldToJson).toArray)]

def airFieldToJson (f : AirFieldLayout) : Json :=
  Json.mkObj [("index", .num f.index), ("offset", .num f.offset), ("size", .num f.size),
    ("align", .num f.align), ("alloc", .num f.alloc)]

def airStructToJson (air : AirStructLayout) : Json :=
  Json.mkObj [("name", .str air.name), ("size", .num air.size), ("align", .num air.align),
    ("alloc", .num air.alloc), ("packed", .bool air.packed),
    ("fields", .arr (air.fields.map airFieldToJson).toArray)]

def abiMismatchToJson (structName : String) (tier : String := "definite") : AbiMismatch → Json
  | .strideSkew sn hs as_ => Json.mkObj [
      ("kind", .str "stride-skew"), ("struct_name", .str sn),
      ("host_stride", .num hs), ("air_stride", .num as_), ("tier", .str tier)]
  | m =>
    let (kind, fn, idx, hk, hv, ak, av) := match m with
      | .fieldOffsetDrift fn idx ho ao => ("field-offset-drift", fn, idx, "host_offset", ho, "air_offset", ao)
      | .sizeMismatch fn idx hs as_ => ("size-mismatch", fn, idx, "host_size", hs, "air_size", as_)
      | .alignMismatch fn idx ha aa => ("align-mismatch", fn, idx, "host_align", ha, "air_align", aa)
      | .strideSkew .. => ("stride-skew", "", 0, "", 0, "", 0)
    Json.mkObj [("kind", .str kind), ("struct_name", .str structName), ("field_name", .str fn),
      ("field_index", .num idx), (hk, .num hv), (ak, .num av), ("tier", .str tier)]

end AIRLean.Verdict.ClangAbiParse
