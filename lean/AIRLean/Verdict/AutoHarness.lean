import Lean.Data.Json
import AIRLean.Verdict.Py
import AIRLean.Hazard.HazardRules

/-!
# Pure-Lean Standalone Kernel `--auto` Launch-Spec & Function-Constant Matrix Synthesizer

Given `AirInfo` kernel metadata (`args`, `function_constants`, `max_work_group_size`),
deterministically synthesizes concrete launch specifications (grid, threadgroup clamped within
device & pipeline limits, buffer shapes/dtypes/fills, constant buffer sizes, threadgroup memory,
textures) and bounded `[[function_constant(N)]]` specialization matrices with exact little-endian
Base64 encodings directly in Lean 4.

Mirrors `airlean/checks/harness.py` 100% with zero Python loops and zero `partial def`.

Headline theorems:
* `autoHarness_tg_within_max`
* `autoHarness_grid_positive`
* `fcMatrix_bounded_size`
-/

namespace AIRLean.Verdict.AutoHarness

open Lean
open AIRLean.Verdict (get get? int? truthy)

/-! ## Type normalization & buffer dtype inference -/

/-- Map a normalized scalar type token to `(numpy_dtype, byte_size)` (mirrors `_TYPE_TO_DTYPE`). -/
def scalarDtype? : String → Option (String × Nat)
  | "bool" | "i1" => some ("bool", 1)
  | "char" | "signed char" | "int8" | "int8_t" | "i8" => some ("int8", 1)
  | "uchar" | "unsigned char" | "uint8" | "uint8_t" | "u8" => some ("uint8", 1)
  | "short" | "int16" | "int16_t" | "i16" => some ("int16", 2)
  | "ushort" | "unsigned short" | "uint16" | "uint16_t" | "u16" => some ("uint16", 2)
  | "half" | "float16" | "f16" => some ("float16", 2)
  | "bfloat" | "bfloat16" | "bf16" => some ("bfloat16", 2)
  | "int" | "int32" | "int32_t" | "i32" => some ("int32", 4)
  | "uint" | "unsigned int" | "uint32" | "uint32_t" | "u32" => some ("uint32", 4)
  | "float" | "float32" | "f32" => some ("float32", 4)
  | "long" | "int64" | "int64_t" | "i64" => some ("int64", 8)
  | "ulong" | "unsigned long" | "uint64" | "uint64_t" | "u64" => some ("uint64", 8)
  | _ => none

private def isQualifierWord : String → Bool
  | "const" | "volatile" | "device" | "constant" | "threadgroup" | "thread" => true
  | _ => false

/-- Normalize an MSL/AIR type string by stripping address-space qualifiers, `metal::`, pointers,
references, and extra whitespace (mirrors `_normalize_type_token` in `harness.py`). -/
def normalizeTypeToken (raw : String) : String :=
  let cleaned := raw.toLower.replace "metal::" "" |>.replace "*" "" |>.replace "&" ""
  let words := (cleaned.splitOn " ").flatMap (·.splitOn "\t")
    |>.map (fun w => w.trimAscii.toString)
    |>.filter (fun w => !w.isEmpty && !isQualifierWord w)
  String.intercalate " " words

private def parseVecSuffix? (raw : String) : Option (Bool × String × Nat) :=
  let (isPacked, body) :=
    if raw.startsWith "packed_" then (true, (raw.drop 7).toString) else (false, raw)
  if body.length < 2 then none
  else
    let last := (body.toList.getLastD ' ')
    let base := String.ofList body.toList.dropLast
    let lanes? : Option Nat := match last with
      | '2' => some 2
      | '3' => some 3
      | '4' => some 4
      | _ => none
    match lanes? with
    | none => none
    | some n =>
      match base with
      | "bool" | "char" | "uchar" | "short" | "ushort" | "int" | "uint"
      | "long" | "ulong" | "half" | "bfloat" | "float" => some (isPacked, base, n)
      | _ => none

/-- Infer `(dtype, elem_byte_size, lane_stride)` from an argument's `type_name` and `elem`
(mirrors `infer_buffer_dtype` in `harness.py`). Non-packed 3-lane vectors get stride 4. -/
def inferBufferDtype (typeName elem : String) : String × Nat × Nat :=
  let raw := normalizeTypeToken typeName
  match parseVecSuffix? raw with
  | some (isPacked, base, lanes) =>
    let (dtype, bsz) := (scalarDtype? base).getD ("float32", 4)
    let stride := if lanes == 3 && !isPacked then 4 else lanes
    (dtype, bsz, stride)
  | none =>
    match scalarDtype? raw with
    | some (dtype, bsz) => (dtype, bsz, 1)
    | none =>
      let elemNorm := normalizeTypeToken elem
      match scalarDtype? elemNorm with
      | some (dtype, bsz) => (dtype, bsz, 1)
      | none => ("uint8", 1, 1)

/-! ## Pure-Lean Base64 & Little-Endian Binary Encoder for `[[function_constant]]` -/

private def b64Alphabet : Array Char :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.toArray

private def b64Char (idx : Nat) : Char :=
  b64Alphabet.getD idx '='

private def b64EncodeLoop (b : ByteArray) (i : Nat) : Nat → String → String
  | 0, acc => acc
  | fuel + 1, acc =>
    if i ≥ b.size then acc
    else
      let b0 := b.get! i |>.toNat
      let has1 := i + 1 < b.size
      let has2 := i + 2 < b.size
      let b1 := if has1 then (b.get! (i + 1)).toNat else 0
      let b2 := if has2 then (b.get! (i + 2)).toNat else 0
      let triple := (b0 <<< 16) ||| (b1 <<< 8) ||| b2
      let c0 := b64Char ((triple >>> 18) &&& 63)
      let c1 := b64Char ((triple >>> 12) &&& 63)
      let c2 := if has1 then b64Char ((triple >>> 6) &&& 63) else '='
      let c3 := if has2 then b64Char (triple &&& 63) else '='
      let acc' := acc.push c0 |>.push c1 |>.push c2 |>.push c3
      b64EncodeLoop b (i + 3) fuel acc'

/-- Standard RFC 4648 Base64 encoder (total, zero `partial def`). -/
def base64Encode (b : ByteArray) : String :=
  b64EncodeLoop b 0 ((b.size + 2) / 3 + 1) ""

private def pushLeBytes (n : Nat) (width : Nat) : ByteArray :=
  let rec go (v : Nat) : Nat → ByteArray → ByteArray
    | 0, acc => acc
    | k + 1, acc => go (v >>> 8) k (acc.push (UInt8.ofNat (v &&& 0xFF)))
  go n width .empty

private def intToTwosComp (x : Int) (bits : Nat) : Nat :=
  let modulus : Nat := 1 <<< bits
  if x ≥ 0 then x.toNat % modulus
  else
    let m := x.natAbs % modulus
    if m == 0 then 0 else modulus - m

/-- Convert IEEE 754 binary32 bits to IEEE 754 binary16 (round-to-nearest-even). -/
def float32ToHalfBits (bits : UInt32) : UInt16 :=
  let sign : UInt32 := (bits >>> 16) &&& 0x8000
  let exp : Nat := ((bits >>> 23) &&& 0xFF).toNat
  let frac : Nat := (bits &&& 0x7FFFFF).toNat
  if exp == 255 then
    if frac == 0 then (sign ||| 0x7C00).toUInt16
    else (sign ||| 0x7E00).toUInt16
  else if exp > 142 then
    (sign ||| 0x7C00).toUInt16
  else if exp < 113 then
    if exp < 102 then sign.toUInt16
    else
      let mant := 0x800000 ||| frac
      let shift := 126 - exp
      let halfMant := mant >>> shift
      let rem := mant &&& ((1 <<< shift) - 1)
      let mid := 1 <<< (shift - 1)
      let rounded := if rem > mid || (rem == mid && (halfMant &&& 1) == 1) then halfMant + 1 else halfMant
      (sign ||| rounded.toUInt32).toUInt16
  else
    let hExp := (exp - 112) <<< 10
    let hFrac := frac >>> 13
    let rem := frac &&& 0x1FFF
    let rounded := if rem > 0x1000 || (rem == 0x1000 && (hFrac &&& 1) == 1) then hFrac + 1 else hFrac
    (sign ||| (hExp + rounded).toUInt32).toUInt16

/-- Typed scalar value for a `[[function_constant]]` specialization. -/
inductive FcVal where
  | bool (b : Bool)
  | int (n : Int)
  | float (f : Float)
  deriving Repr

private def fcValToJson : FcVal → Json
  | .bool b => .bool b
  | .int n => .num n
  | .float f => match JsonNumber.fromFloat? f with
    | .inr jn => .num jn
    | .inl s => .str s

private def fcValAsBool : FcVal → Bool
  | .bool b => b
  | .int n => n != 0
  | .float f => f != 0.0

private def fcValAsInt : FcVal → Int
  | .bool b => if b then 1 else 0
  | .int n => n
  | .float f => if f < 0.0 then -((-f).toUInt64.toNat : Int) else (f.toUInt64.toNat : Int)

private def fcValAsFloat : FcVal → Float
  | .bool b => if b then 1.0 else 0.0
  | .int n => if n < 0 then -(Float.ofNat n.natAbs) else Float.ofNat n.toNat
  | .float f => f

/-- Canonical Metal function-constant type name + default value domain (mirrors `_FC_SPEC_MAP`). -/
def fcTypeSpec? (raw : String) : Option (String × List FcVal) :=
  match normalizeTypeToken raw with
  | "bool" | "i1" => some ("bool", [.bool false, .bool true])
  | "char" | "int8" | "i8" => some ("char", [.int (-1), .int 0, .int 1])
  | "uchar" | "uint8" | "u8" => some ("uchar", [.int 0, .int 1])
  | "short" | "int16" | "i16" => some ("short", [.int (-1), .int 0, .int 1])
  | "ushort" | "uint16" | "u16" => some ("ushort", [.int 0, .int 1])
  | "int" | "int32" | "i32" => some ("int", [.int 0, .int 1, .int 16])
  | "uint" | "uint32" | "u32" => some ("uint", [.int 0, .int 1, .int 16])
  | "long" | "int64" | "i64" => some ("long", [.int 0, .int 1])
  | "ulong" | "uint64" | "u64" => some ("ulong", [.int 0, .int 1])
  | "half" | "float16" | "f16" => some ("half", [.float 0.0, .float 1.0])
  | "bfloat" | "bfloat16" | "bf16" => some ("bfloat", [.float 0.0, .float 1.0])
  | "float" | "float32" | "f32" => some ("float", [.float 0.0, .float 1.0])
  | _ => none

/-- Encoded `[[function_constant]]` assignment matching `_encode_fc_value` in `harness.py`. -/
structure EncodedFc where
  mtlType : String
  value : FcVal
  rawB64 : String
  deriving Repr

/-- Encode one function-constant value into its Metal type tag and little-endian Base64 bytes. -/
def encodeFcValue (fcType : String) (v : FcVal) : Except String EncodedFc :=
  match fcTypeSpec? fcType with
  | none => .error s!"unsupported function_constant type '{fcType}'"
  | some (mtlType, _) =>
    let (normVal, rawBytes) : FcVal × ByteArray := match mtlType with
      | "bool" =>
        let b := fcValAsBool v
        (.bool b, pushLeBytes (if b then 1 else 0) 1)
      | "char" =>
        let n := fcValAsInt v
        (.int n, pushLeBytes (intToTwosComp n 8) 1)
      | "uchar" =>
        let n := fcValAsInt v
        (.int n, pushLeBytes (intToTwosComp n 8) 1)
      | "short" =>
        let n := fcValAsInt v
        (.int n, pushLeBytes (intToTwosComp n 16) 2)
      | "ushort" =>
        let n := fcValAsInt v
        (.int n, pushLeBytes (intToTwosComp n 16) 2)
      | "int" =>
        let n := fcValAsInt v
        (.int n, pushLeBytes (intToTwosComp n 32) 4)
      | "uint" =>
        let n := fcValAsInt v
        (.int n, pushLeBytes (intToTwosComp n 32) 4)
      | "long" =>
        let n := fcValAsInt v
        (.int n, pushLeBytes (intToTwosComp n 64) 8)
      | "ulong" =>
        let n := fcValAsInt v
        (.int n, pushLeBytes (intToTwosComp n 64) 8)
      | "float" =>
        let f := fcValAsFloat v
        let bits := f.toFloat32.toBits.toNat
        (.float f, pushLeBytes bits 4)
      | "bfloat" =>
        let f := fcValAsFloat v
        let bits := (f.toFloat32.toBits >>> 16).toNat
        (.float f, pushLeBytes bits 2)
      | "half" =>
        let f := fcValAsFloat v
        let bits := (float32ToHalfBits f.toFloat32.toBits).toNat
        (.float f, pushLeBytes bits 2)
      | _ =>
        let n := fcValAsInt v
        (.int n, pushLeBytes (intToTwosComp n 32) 4)
    .ok { mtlType, value := normVal, rawB64 := base64Encode rawBytes }

/-- Serialize `EncodedFc` matching `harness.py`'s `{"type", "value", "raw"}`. -/
def encodedFcToJson (e : EncodedFc) : Json :=
  Json.mkObj [
    ("type", .str e.mtlType),
    ("value", fcValToJson e.value),
    ("raw", .str e.rawB64)
  ]

/-! ## Function-Constant Specialization Matrix -/

/-- One declared `[[function_constant(index)]]` from `AirInfo`. -/
structure FcDecl where
  index : Nat
  fcType : String := "bool"
  name : String := ""
  deriving Repr, DecidableEq, Inhabited

private def resolveFcType (raw : String) : String :=
  let tok := normalizeTypeToken raw
  if (fcTypeSpec? tok).isSome then tok
  else if (tok.splitOn "int").length > 1 then "int32"
  else if (tok.splitOn "float").length > 1 then "float32"
  else "bool"

private def takeBoundedProduct {α : Type} (cap : Nat) : List (List α) → List (List α)
  | [] => if cap == 0 then [] else [[]]
  | dom :: rest =>
    if cap == 0 then []
    else
      let tail := takeBoundedProduct cap rest
      let expanded := dom.flatMap fun x => tail.map fun xs => x :: xs
      expanded.take cap

private theorem takeBoundedProduct_length_le {α : Type} (cap : Nat) :
    ∀ (doms : List (List α)), (takeBoundedProduct cap doms).length ≤ cap
  | [] => by
    unfold takeBoundedProduct
    cases cap with
    | zero => simp
    | succ n => simp
  | dom :: rest => by
    unfold takeBoundedProduct
    cases cap with
    | zero => simp
    | succ n =>
      have hne : ((n + 1) == 0) = false := by simp
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact List.length_take_le _ _

private def dedupSortedFcs (fcs : List FcDecl) : List FcDecl :=
  let sorted := fcs.mergeSort fun a b => a.index ≤ b.index
  let rec go (seen : List Nat) : List FcDecl → List FcDecl
    | [] => []
    | fc :: rest =>
      if seen.contains fc.index then go seen rest
      else fc :: go (fc.index :: seen) rest
  go [] sorted

/-- Build a bounded Cartesian-product matrix of function-constant specializations
(mirrors `build_fc_matrix` in `airlean/checks/harness.py`). Returns at most `maxComb` entries. -/
def buildFcMatrix (fcs : List FcDecl) (custom : List (Nat × List FcVal) := [])
    (maxComb : Nat := 64) : List (List (Nat × EncodedFc)) :=
  if maxComb == 0 then []
  else
    let ordered := dedupSortedFcs fcs
    if ordered.isEmpty then [[]]
    else
      let domains : List (List (Nat × EncodedFc)) := ordered.map fun fc =>
        let tok := resolveFcType fc.fcType
        let defaultVals := match fcTypeSpec? tok with
          | some (_, vs) => vs
          | none => [.bool false, .bool true]
        let vals := match custom.lookup fc.index with
          | some vs => if vs.isEmpty then defaultVals else vs
          | none => defaultVals
        vals.filterMap fun v =>
          match encodeFcValue tok v with
          | .ok enc => some (fc.index, enc)
          | .error _ => none
      takeBoundedProduct maxComb domains

/-- **Headline Theorem**: `buildFcMatrix` always returns at most `maxComb` specialization entries. -/
theorem fcMatrix_bounded_size (fcs : List FcDecl) (custom : List (Nat × List FcVal))
    (maxComb : Nat) :
    (buildFcMatrix fcs custom maxComb).length ≤ maxComb := by
  unfold buildFcMatrix
  cases maxComb with
  | zero => simp
  | succ n =>
    have hne : ((n + 1) == 0) = false := by simp
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    split
    · simp
    · exact takeBoundedProduct_length_le (n + 1) _

/-! ## Standalone Kernel `--auto` Launch-Spec Synthesizer -/

/-- One kernel argument entry from `AirInfo.kernel`. -/
structure KernelArgMeta where
  index : Nat := 0
  kind : String := "buffer"
  name : String := ""
  typeName : String := ""
  addressSpace : Option Nat := none
  locationIndex : Option Nat := none
  access : Option String := none
  unused : Bool := false
  elem : String := ""
  deriving Repr, DecidableEq, Inhabited

/-- Kernel metadata returned by `AirInfo` (`args`, `function_constants`, `max_work_group_size`). -/
structure AirKernelMeta where
  args : List KernelArgMeta := []
  functionConstants : List FcDecl := []
  maxWorkGroupSize : Option Nat := none
  deriving Repr, DecidableEq, Inhabited

/-- Configuration parameters for `--auto` harness synthesis. -/
structure HarnessConfig where
  file : String := ""
  kernel : String := ""
  grid : Nat × Nat × Nat := (64, 1, 1)
  threadgroup : Nat × Nat × Nat := (32, 1, 1)
  dispatchKind : String := "threads"
  defaultElems : Nat := 256
  fill : String := "arange"
  fastMath : Bool := true
  std : Option String := none
  deriving Repr, DecidableEq, Inhabited

/-- Synthesized buffer entry matching `harness.py`'s `spec["buffers"]`. -/
structure SynthBuffer where
  name : String
  index : Nat
  shape : List Nat
  dtype : String
  fill : String
  isConstant : Bool := false
  deriving Repr, DecidableEq

/-- Synthesized texture entry matching `harness.py`'s `spec["textures"]`. -/
structure SynthTexture where
  index : Nat
  texType : Nat := 2
  pixelFormat : Nat := 125
  width : Nat := 16
  height : Nat := 16
  depth : Nat := 1
  deriving Repr, DecidableEq

/-- Complete synthesized launch specification matching `synthesize_auto_spec` in `harness.py`. -/
structure SynthLaunchSpec where
  file : String
  kernel : String
  grid : Nat × Nat × Nat
  threadgroup : Nat × Nat × Nat
  dispatchKind : String
  fastMath : Bool
  std : Option String := none
  buffers : List SynthBuffer := []
  threadgroupMemory : List (Nat × Nat) := []
  textures : List SynthTexture := []
  functionConstants : List (Nat × EncodedFc) := []
  deriving Repr

/-- Effective positive maximum total threads per threadgroup (bounded by Apple Silicon's 1024). -/
def effectiveMaxTg (maxWg? : Option Nat) : Nat :=
  match maxWg? with
  | some m => if m > 0 then min m AIRLean.HazardRules.maxThreads else AIRLean.HazardRules.maxThreads
  | none => AIRLean.HazardRules.maxThreads

theorem effectiveMaxTg_pos (maxWg? : Option Nat) : 0 < effectiveMaxTg maxWg? := by
  unfold effectiveMaxTg AIRLean.HazardRules.maxThreads
  cases maxWg? with
  | none => dsimp only; omega
  | some m => dsimp only; split <;> omega

theorem effectiveMaxTg_le_device (maxWg? : Option Nat) :
    effectiveMaxTg maxWg? ≤ AIRLean.HazardRules.maxThreads := by
  unfold effectiveMaxTg AIRLean.HazardRules.maxThreads
  cases maxWg? with
  | none => dsimp only; omega
  | some m => dsimp only; split <;> omega

/-- Clamp a single dimension to `[1, max 1 cap]`. -/
def clampDim (v cap : Nat) : Nat :=
  min (max 1 v) (max 1 cap)

/-- Clamp a 3D threadgroup `(tx, ty, tz)` so each axis is ≥ 1 and `tx * ty * tz ≤ max 1 cap`. -/
def clampThreadgroup (tg : Nat × Nat × Nat) (cap : Nat) : Nat × Nat × Nat :=
  let c := max 1 cap
  let tx := clampDim tg.1 c
  let ty := clampDim tg.2.1 (c / tx)
  let tz := clampDim tg.2.2 (c / (tx * ty))
  (tx, ty, tz)

private theorem clampDim_bounds (v cap : Nat) (hcap : 0 < cap) :
    1 ≤ clampDim v cap ∧ clampDim v cap ≤ cap := by
  unfold clampDim
  omega

theorem clampThreadgroup_valid (tg : Nat × Nat × Nat) (cap : Nat) (hcap : 0 < cap) :
    let r := clampThreadgroup tg cap
    0 < r.1 ∧ 0 < r.2.1 ∧ 0 < r.2.2 ∧ r.1 * r.2.1 * r.2.2 ≤ cap := by
  unfold clampThreadgroup
  dsimp only
  have hc : max 1 cap = cap := Nat.max_eq_right hcap
  rw [hc]
  obtain ⟨hx1, hx2⟩ := clampDim_bounds tg.1 cap hcap
  have hdiv1 : 0 < cap / clampDim tg.1 cap := Nat.div_pos hx2 hx1
  obtain ⟨hy1, hy2⟩ := clampDim_bounds tg.2.1 (cap / clampDim tg.1 cap) hdiv1
  have hxy_le : clampDim tg.1 cap * clampDim tg.2.1 (cap / clampDim tg.1 cap) ≤ cap :=
    Nat.le_trans (Nat.mul_le_mul_left _ hy2) (Nat.mul_div_le cap _)
  have hxy_pos : 0 < clampDim tg.1 cap * clampDim tg.2.1 (cap / clampDim tg.1 cap) :=
    Nat.mul_pos hx1 hy1
  have hdiv2 : 0 < cap / (clampDim tg.1 cap * clampDim tg.2.1 (cap / clampDim tg.1 cap)) :=
    Nat.div_pos hxy_le hxy_pos
  obtain ⟨hz1, hz2⟩ := clampDim_bounds tg.2.2
    (cap / (clampDim tg.1 cap * clampDim tg.2.1 (cap / clampDim tg.1 cap))) hdiv2
  have hxyz_le : clampDim tg.1 cap * clampDim tg.2.1 (cap / clampDim tg.1 cap) *
      clampDim tg.2.2 (cap / (clampDim tg.1 cap * clampDim tg.2.1 (cap / clampDim tg.1 cap))) ≤ cap :=
    Nat.le_trans (Nat.mul_le_mul_left _ hz2) (Nat.mul_div_le cap _)
  exact ⟨hx1, hy1, hz1, hxyz_le⟩

/-- Clamp a 3D grid so every axis is strictly positive (`≥ 1`). -/
def clampGrid (g : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (max 1 g.1, max 1 g.2.1, max 1 g.2.2)

/-- Synthesize a complete concrete launch spec from `HarnessConfig` and `AirKernelMeta`
(mirrors `synthesize_auto_spec` in `airlean/checks/harness.py`, additionally clamping grid > 0
and threadgroup ≤ `effectiveMaxTg meta.maxWorkGroupSize`). -/
def synthesizeAutoSpec (cfg : HarnessConfig) (kmeta : AirKernelMeta)
    (fcOverride : Option (List (Nat × EncodedFc)) := none) : SynthLaunchSpec :=
  let g := clampGrid cfg.grid
  let maxTg := effectiveMaxTg kmeta.maxWorkGroupSize
  let tg := clampThreadgroup cfg.threadgroup maxTg
  let gridProd := g.1 * g.2.1 * g.2.2
  let tgProd := tg.1 * tg.2.1 * tg.2.2
  let totalThreads := if cfg.dispatchKind == "threads" then gridProd else gridProd * tgProd
  let baseElems := max cfg.defaultElems totalThreads
  let init : List SynthBuffer × List (Nat × Nat) × List SynthTexture × List Nat := ([], [], [], [])
  let (bufs, tgMem, texs, _) := kmeta.args.foldl (fun (bs, tms, txs, seenBuf) arg =>
    if arg.unused || arg.kind == "builtin" then (bs, tms, txs, seenBuf)
    else
      match arg.locationIndex with
      | none => (bs, tms, txs, seenBuf)
      | some loc =>
        if arg.kind == "buffer" && !seenBuf.contains loc then
          let (dtype, bsz, lanes) := inferBufferDtype arg.typeName arg.elem
          let bszPos := max 1 bsz
          let isConst := arg.addressSpace == some 2
          let accLow := (arg.access.getD "").toLower
          let nElems := if isConst then max 64 ((256 + bszPos - 1) / bszPos) else baseElems * lanes
          let bufFill :=
            if isConst then (if dtype == "uint8" then "0" else "1")
            else if accLow == "write" || accLow == "write_only" then "0"
            else cfg.fill
          let bname := if arg.name.isEmpty then s!"buf{loc}" else arg.name
          let entry : SynthBuffer := {
            name := bname, index := loc, shape := [nElems], dtype, fill := bufFill, isConstant := isConst
          }
          (bs ++ [entry], tms, txs, loc :: seenBuf)
        else if arg.kind == "threadgroup" then
          let (_, bsz, lanes) := inferBufferDtype arg.typeName arg.elem
          let bytes := max 256 (tgProd * bsz * lanes)
          let tms' := (tms.filter (fun p => p.1 != loc)) ++ [(loc, bytes)]
          (bs, tms', txs, seenBuf)
        else if arg.kind == "texture" then
          let entry : SynthTexture := { index := loc }
          (bs, tms, txs ++ [entry], seenBuf)
        else (bs, tms, txs, seenBuf)) init
  let fcs := match fcOverride with
    | some ov => ov
    | none =>
      if kmeta.functionConstants.isEmpty then []
      else (buildFcMatrix kmeta.functionConstants [] 1).headD []
  { file := cfg.file
    kernel := cfg.kernel
    grid := g
    threadgroup := tg
    dispatchKind := cfg.dispatchKind
    fastMath := cfg.fastMath
    std := cfg.std
    buffers := bufs
    threadgroupMemory := tgMem
    textures := texs
    functionConstants := fcs }

/-- **Headline Theorem**: the synthesized threadgroup always has positive axes and total thread
count within both `effectiveMaxTg kmeta.maxWorkGroupSize` and Apple Silicon's 1024-thread limit. -/
theorem autoHarness_tg_within_max (cfg : HarnessConfig) (kmeta : AirKernelMeta)
    (fcOverride : Option (List (Nat × EncodedFc))) :
    let spec := synthesizeAutoSpec cfg kmeta fcOverride
    0 < spec.threadgroup.1 ∧ 0 < spec.threadgroup.2.1 ∧ 0 < spec.threadgroup.2.2 ∧
    spec.threadgroup.1 * spec.threadgroup.2.1 * spec.threadgroup.2.2 ≤
      effectiveMaxTg kmeta.maxWorkGroupSize ∧
    spec.threadgroup.1 * spec.threadgroup.2.1 * spec.threadgroup.2.2 ≤
      AIRLean.HazardRules.maxThreads := by
  unfold synthesizeAutoSpec
  dsimp only
  have hpos := effectiveMaxTg_pos kmeta.maxWorkGroupSize
  have hv := clampThreadgroup_valid cfg.threadgroup (effectiveMaxTg kmeta.maxWorkGroupSize) hpos
  exact ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2,
    Nat.le_trans hv.2.2.2 (effectiveMaxTg_le_device kmeta.maxWorkGroupSize)⟩

/-- **Headline Theorem**: the synthesized launch grid always has strictly positive `(x, y, z)` axes. -/
theorem autoHarness_grid_positive (cfg : HarnessConfig) (kmeta : AirKernelMeta)
    (fcOverride : Option (List (Nat × EncodedFc))) :
    let spec := synthesizeAutoSpec cfg kmeta fcOverride
    0 < spec.grid.1 ∧ 0 < spec.grid.2.1 ∧ 0 < spec.grid.2.2 := by
  unfold synthesizeAutoSpec clampGrid
  dsimp only
  omega

/-! ## JSON Parsing & Serialization (matches `AirInfo` and `harness.py` 100%) -/

private def jNat? (j : Json) : Option Nat :=
  match int? j with
  | some i => if i ≥ 0 then some i.toNat else none
  | none => none

/-- Parse one `KernelArgMeta` from an `AirInfo` arg JSON object. -/
def parseKernelArgJson (j : Json) : KernelArgMeta :=
  let loc := match get j "location_index" with
    | .bool _ => none
    | v => jNat? v
  { index := (jNat? (get j "index")).getD 0
    kind := match get j "kind" with | .str s => s | _ => "buffer"
    name := match get j "name" with | .str s => s | _ => ""
    typeName := match get j "type_name" with | .str s => s | _ => ""
    addressSpace := jNat? (get j "address_space")
    locationIndex := loc
    access := match get j "access" with | .str s => some s | _ => none
    unused := truthy (get j "unused")
    elem := match get j "elem" with | .str s => s | _ => "" }

/-- Parse one `FcDecl` from an `AirInfo` `function_constants` entry JSON object. -/
def parseFcDeclJson? (j : Json) : Option FcDecl :=
  match get j "index" with
  | .bool _ => none
  | v => (jNat? v).map fun idx =>
    { index := idx
      fcType := match get j "type" with | .str s => s | _ => "bool"
      name := match get j "name" with | .str s => s | _ => "" }

/-- Parse `AirKernelMeta` from an `AirInfo` JSON object. -/
def parseAirKernelMetaJson (j : Json) : AirKernelMeta :=
  let args := match get j "args" with
    | .arr a => a.toList.map parseKernelArgJson
    | _ => []
  let fcs := match get j "function_constants" with
    | .arr a => a.toList.filterMap parseFcDeclJson?
    | _ => []
  let maxWg := jNat? (get j "max_work_group_size")
  { args, functionConstants := fcs, maxWorkGroupSize := maxWg }

/-- Parse a JSON scalar into `FcVal`. -/
def parseFcValJson? : Json → Option FcVal
  | .bool b => some (.bool b)
  | .num n =>
    match int? (.num n) with
    | some i => some (.int i)
    | none => some (.float n.toFloat)
  | .str s =>
    if s == "true" then some (.bool true)
    else if s == "false" then some (.bool false)
    else match s.toInt? with
      | some i => some (.int i)
      | none => none
  | _ => none

/-- Serialize a `function_constants` specialization map (`{"0": {...}, ...}`). -/
def fcAssignToJson (assign : List (Nat × EncodedFc)) : Json :=
  Json.mkObj (assign.map fun (idx, enc) => (toString idx, encodedFcToJson enc))

/-- Serialize `SynthLaunchSpec` matching `synthesize_auto_spec` in `airlean/checks/harness.py`. -/
def synthLaunchSpecToJson (s : SynthLaunchSpec) : Json :=
  let bufJsons := s.buffers.map fun b =>
    let base : List (String × Json) := [
      ("name", .str b.name),
      ("index", .num b.index),
      ("shape", .arr (b.shape.map fun (x : Nat) => Json.num x).toArray),
      ("dtype", .str b.dtype),
      ("fill", .str b.fill)
    ]
    Json.mkObj (if b.isConstant then base ++ [("constant", .bool true)] else base)
  let baseFields : List (String × Json) := [
    ("file", .str s.file),
    ("kernel", .str s.kernel),
    ("grid", Json.arr #[.num s.grid.1, .num s.grid.2.1, .num s.grid.2.2]),
    ("threadgroup", Json.arr #[.num s.threadgroup.1, .num s.threadgroup.2.1, .num s.threadgroup.2.2]),
    ("dispatch_kind", .str s.dispatchKind),
    ("fast_math", .bool s.fastMath),
    ("buffers", .arr bufJsons.toArray)
  ]
  let withStd := match s.std with
    | some st => if st.isEmpty then baseFields else baseFields ++ [("std", .str st)]
    | none => baseFields
  let withTg := if s.threadgroupMemory.isEmpty then withStd
    else withStd ++ [("threadgroup_memory", Json.mkObj (s.threadgroupMemory.map fun (k, v) => (toString k, .num v)))]
  let withTex := if s.textures.isEmpty then withTg
    else withTg ++ [("textures", .arr (s.textures.map fun t => Json.mkObj [
      ("index", .num t.index), ("type", .num t.texType), ("pixel_format", .num t.pixelFormat),
      ("width", .num t.width), ("height", .num t.height), ("depth", .num t.depth)
    ]).toArray)]
  let withFc := if s.functionConstants.isEmpty then withTex
    else withTex ++ [("function_constants", fcAssignToJson s.functionConstants)]
  Json.mkObj withFc

end AIRLean.Verdict.AutoHarness
