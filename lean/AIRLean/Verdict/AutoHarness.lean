import Lean.Data.Json
import AIRLean.JsonUtil
import AIRLean.Verdict.Py
import AIRLean.Hazard.HazardRules

/-! # Pure-Lean Standalone Kernel `--auto` Launch-Spec & Function-Constant Matrix Synthesizer -/

namespace AIRLean.Verdict.AutoHarness

open Lean
open AIRLean.JsonUtil (asInt? jArr jNat jNat? jNatArr jOptField jStr jStr?)
open AIRLean.Verdict (get truthy)

/-! ## Unified scalar & function-constant type table -/

inductive FcVal where
  | bool (b : Bool) | int (n : Int) | float (f : Float)
  deriving Repr

private structure ScalarSpec where
  mtl : String
  dtype : String
  bytes : Nat
  isInt : Bool
  fcAliases : List String
  extraDtypeAliases : List String := []
  fcDom : List FcVal

private def scalarSpecs : List ScalarSpec := [
  { mtl := "bool",   dtype := "bool",     bytes := 1, isInt := false, fcAliases := ["bool", "i1"], fcDom := [.bool false, .bool true] },
  { mtl := "char",   dtype := "int8",     bytes := 1, isInt := true,  fcAliases := ["char", "int8", "i8"], extraDtypeAliases := ["signed char", "int8_t"], fcDom := [.int (-1), .int 0, .int 1] },
  { mtl := "uchar",  dtype := "uint8",    bytes := 1, isInt := true,  fcAliases := ["uchar", "uint8", "u8"], extraDtypeAliases := ["unsigned char", "uint8_t"], fcDom := [.int 0, .int 1] },
  { mtl := "short",  dtype := "int16",    bytes := 2, isInt := true,  fcAliases := ["short", "int16", "i16"], extraDtypeAliases := ["int16_t"], fcDom := [.int (-1), .int 0, .int 1] },
  { mtl := "ushort", dtype := "uint16",   bytes := 2, isInt := true,  fcAliases := ["ushort", "uint16", "u16"], extraDtypeAliases := ["unsigned short", "uint16_t"], fcDom := [.int 0, .int 1] },
  { mtl := "half",   dtype := "float16",  bytes := 2, isInt := false, fcAliases := ["half", "float16", "f16"], fcDom := [.float 0.0, .float 1.0] },
  { mtl := "bfloat", dtype := "bfloat16", bytes := 2, isInt := false, fcAliases := ["bfloat", "bfloat16", "bf16"], fcDom := [.float 0.0, .float 1.0] },
  { mtl := "int",    dtype := "int32",    bytes := 4, isInt := true,  fcAliases := ["int", "int32", "i32"], extraDtypeAliases := ["int32_t"], fcDom := [.int 0, .int 1, .int 16] },
  { mtl := "uint",   dtype := "uint32",   bytes := 4, isInt := true,  fcAliases := ["uint", "uint32", "u32"], extraDtypeAliases := ["unsigned int", "uint32_t"], fcDom := [.int 0, .int 1, .int 16] },
  { mtl := "float",  dtype := "float32",  bytes := 4, isInt := false, fcAliases := ["float", "float32", "f32"], fcDom := [.float 0.0, .float 1.0] },
  { mtl := "long",   dtype := "int64",    bytes := 8, isInt := true,  fcAliases := ["long", "int64", "i64"], extraDtypeAliases := ["int64_t"], fcDom := [.int 0, .int 1] },
  { mtl := "ulong",  dtype := "uint64",   bytes := 8, isInt := true,  fcAliases := ["ulong", "uint64", "u64"], extraDtypeAliases := ["unsigned long", "uint64_t"], fcDom := [.int 0, .int 1] }
]

def scalarDtype? (s : String) : Option (String × Nat) :=
  (scalarSpecs.find? fun sp => sp.fcAliases.contains s || sp.extraDtypeAliases.contains s).map fun sp =>
    (sp.dtype, sp.bytes)

def normalizeTypeToken (raw : String) : String :=
  let cleaned := raw.toLower.replace "metal::" "" |>.replace "*" "" |>.replace "&" ""
  let quals := ["const", "volatile", "device", "constant", "threadgroup", "thread"]
  String.intercalate " " <| ((cleaned.splitOn " ").flatMap (·.splitOn "\t")).map (·.trimAscii.toString)
    |>.filter fun w => !w.isEmpty && !quals.contains w

private def parseVecSuffix? (raw : String) : Option (Bool × String × Nat) :=
  let (isPacked, body) := if raw.startsWith "packed_" then (true, (raw.drop 7).toString) else (false, raw)
  match body.toList.reverse with
  | last :: revBase =>
    let lanes? := match last with | '2' => some 2 | '3' => some 3 | '4' => some 4 | _ => none
    lanes?.bind fun n =>
      let base := String.ofList revBase.reverse
      if scalarSpecs.any (·.mtl == base) then some (isPacked, base, n) else none
  | [] => none

def inferBufferDtype (typeName elem : String) : String × Nat × Nat :=
  let raw := normalizeTypeToken typeName
  match parseVecSuffix? raw with
  | some (isPacked, base, lanes) =>
    let (dtype, bsz) := (scalarDtype? base).getD ("float32", 4)
    (dtype, bsz, if lanes == 3 && !isPacked then 4 else lanes)
  | none =>
    match scalarDtype? raw <|> scalarDtype? (normalizeTypeToken elem) with
    | some (dtype, bsz) => (dtype, bsz, 1)
    | none => ("uint8", 1, 1)

/-! ## Pure-Lean Base64 & Little-Endian Binary Encoder for `[[function_constant]]` -/

private def b64Alphabet : Array Char :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.toArray

private def b64EncodeLoop (b : ByteArray) (i : Nat) : Nat → String → String
  | 0, acc => acc
  | fuel + 1, acc =>
    if i ≥ b.size then acc
    else
      let b0 := (b.get! i).toNat
      let has1 := i + 1 < b.size; let has2 := i + 2 < b.size
      let triple := (b0 <<< 16) ||| ((if has1 then (b.get! (i + 1)).toNat else 0) <<< 8) |||
        (if has2 then (b.get! (i + 2)).toNat else 0)
      let ch (k : Nat) := b64Alphabet.getD k '='
      let acc' := acc.push (ch ((triple >>> 18) &&& 63)) |>.push (ch ((triple >>> 12) &&& 63))
        |>.push (if has1 then ch ((triple >>> 6) &&& 63) else '=')
        |>.push (if has2 then ch (triple &&& 63) else '=')
      b64EncodeLoop b (i + 3) fuel acc'

def base64Encode (b : ByteArray) : String := b64EncodeLoop b 0 ((b.size + 2) / 3 + 1) ""

private def pushLeBytes (n width : Nat) : ByteArray :=
  let rec go (v : Nat) : Nat → ByteArray → ByteArray
    | 0, acc => acc
    | k + 1, acc => go (v >>> 8) k (acc.push (UInt8.ofNat (v &&& 0xFF)))
  go n width .empty

private def intToTwosComp (x : Int) (bits : Nat) : Nat :=
  let modulus : Nat := 1 <<< bits
  if x ≥ 0 then x.toNat % modulus
  else let m := x.natAbs % modulus; if m == 0 then 0 else modulus - m

def float32ToHalfBits (bits : UInt32) : UInt16 :=
  let sign : UInt32 := (bits >>> 16) &&& 0x8000
  let exp : Nat := ((bits >>> 23) &&& 0xFF).toNat
  let frac : Nat := (bits &&& 0x7FFFFF).toNat
  if exp == 255 then (sign ||| if frac == 0 then 0x7C00 else 0x7E00).toUInt16
  else if exp > 142 then (sign ||| 0x7C00).toUInt16
  else if exp < 113 then
    if exp < 102 then sign.toUInt16
    else
      let mant := 0x800000 ||| frac; let shift := 126 - exp
      let hm := mant >>> shift; let rem := mant &&& ((1 <<< shift) - 1); let mid := 1 <<< (shift - 1)
      (sign ||| (if rem > mid || (rem == mid && (hm &&& 1) == 1) then hm + 1 else hm).toUInt32).toUInt16
  else
    let hExp := (exp - 112) <<< 10; let hFrac := frac >>> 13; let rem := frac &&& 0x1FFF
    let rounded := if rem > 0x1000 || (rem == 0x1000 && (hFrac &&& 1) == 1) then hFrac + 1 else hFrac
    (sign ||| (hExp + rounded).toUInt32).toUInt16

private def fcValToJson : FcVal → Json
  | .bool b => .bool b
  | .int n => .num n
  | .float f => match JsonNumber.fromFloat? f with | .inr jn => .num jn | .inl s => .str s

private def fcValAsBool : FcVal → Bool
  | .bool b => b | .int n => n != 0 | .float f => f != 0.0

private def fcValAsInt : FcVal → Int
  | .bool b => if b then 1 else 0
  | .int n => n
  | .float f => if f < 0.0 then -((-f).toUInt64.toNat : Int) else (f.toUInt64.toNat : Int)

private def fcValAsFloat : FcVal → Float
  | .bool b => if b then 1.0 else 0.0
  | .int n => if n < 0 then -(Float.ofNat n.natAbs) else Float.ofNat n.toNat
  | .float f => f

private def findFcSpec? (raw : String) : Option ScalarSpec :=
  let tok := normalizeTypeToken raw
  scalarSpecs.find? (·.fcAliases.contains tok)

def fcTypeSpec? (raw : String) : Option (String × List FcVal) :=
  (findFcSpec? raw).map fun sp => (sp.mtl, sp.fcDom)

structure EncodedFc where
  mtlType : String
  value : FcVal
  rawB64 : String
  deriving Repr

def encodeFcValue (fcType : String) (v : FcVal) : Except String EncodedFc :=
  match findFcSpec? fcType with
  | none => .error s!"unsupported function_constant type '{fcType}'"
  | some sp =>
    let (normVal, rawBytes) : FcVal × ByteArray :=
      if sp.mtl == "bool" then
        let b := fcValAsBool v; (.bool b, pushLeBytes (if b then 1 else 0) 1)
      else if sp.isInt then
        let n := fcValAsInt v; (.int n, pushLeBytes (intToTwosComp n (sp.bytes * 8)) sp.bytes)
      else
        let f := fcValAsFloat v; let bits := f.toFloat32.toBits
        let raw := match sp.mtl with
          | "float" => pushLeBytes bits.toNat 4
          | "bfloat" => pushLeBytes (bits >>> 16).toNat 2
          | _ => pushLeBytes (float32ToHalfBits bits).toNat 2
        (.float f, raw)
    .ok { mtlType := sp.mtl, value := normVal, rawB64 := base64Encode rawBytes }

def encodedFcToJson (e : EncodedFc) : Json :=
  Json.mkObj [("type", .str e.mtlType), ("value", fcValToJson e.value), ("raw", .str e.rawB64)]

/-! ## Function-Constant Specialization Matrix -/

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
    else (dom.flatMap fun x => (takeBoundedProduct cap rest).map (x :: ·)).take cap

private theorem takeBoundedProduct_length_le {α : Type} (cap : Nat) :
    ∀ (doms : List (List α)), (takeBoundedProduct cap doms).length ≤ cap
  | [] => by cases cap <;> simp [takeBoundedProduct]
  | _ :: _ => by cases cap <;> simp [takeBoundedProduct] <;> omega

private def dedupSortedFcs (fcs : List FcDecl) : List FcDecl :=
  let rec go (seen : List Nat) : List FcDecl → List FcDecl
    | [] => []
    | fc :: rest => if seen.contains fc.index then go seen rest else fc :: go (fc.index :: seen) rest
  go [] (fcs.mergeSort fun a b => a.index ≤ b.index)

def buildFcMatrix (fcs : List FcDecl) (custom : List (Nat × List FcVal) := [])
    (maxComb : Nat := 64) : List (List (Nat × EncodedFc)) :=
  if maxComb == 0 then []
  else
    let ordered := dedupSortedFcs fcs
    if ordered.isEmpty then [[]]
    else
      let domains := ordered.map fun fc =>
        let tok := resolveFcType fc.fcType
        let defVals := (fcTypeSpec? tok).map Prod.snd |>.getD [.bool false, .bool true]
        let vals := match custom.lookup fc.index with | some vs => if vs.isEmpty then defVals else vs | none => defVals
        vals.filterMap fun v => match encodeFcValue tok v with | .ok enc => some (fc.index, enc) | .error _ => none
      takeBoundedProduct maxComb domains

theorem fcMatrix_bounded_size (fcs : List FcDecl) (custom : List (Nat × List FcVal)) (maxComb : Nat) :
    (buildFcMatrix fcs custom maxComb).length ≤ maxComb := by
  unfold buildFcMatrix
  cases maxComb with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte]
    split
    · simp
    · exact takeBoundedProduct_length_le (n + 1) _

/-! ## Standalone Kernel `--auto` Launch-Spec Synthesizer -/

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

structure AirKernelMeta where
  args : List KernelArgMeta := []
  functionConstants : List FcDecl := []
  maxWorkGroupSize : Option Nat := none
  deriving Repr, DecidableEq, Inhabited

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

structure SynthBuffer where
  name : String
  index : Nat
  shape : List Nat
  dtype : String
  fill : String
  isConstant : Bool := false
  deriving Repr, DecidableEq

structure SynthTexture where
  index : Nat
  texType : Nat := 2
  pixelFormat : Nat := 125
  width : Nat := 16
  height : Nat := 16
  depth : Nat := 1
  deriving Repr, DecidableEq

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

def effectiveMaxTg (maxWg? : Option Nat) : Nat :=
  match maxWg? with
  | some m => if m > 0 then min m AIRLean.HazardRules.maxThreads else AIRLean.HazardRules.maxThreads
  | none => AIRLean.HazardRules.maxThreads

theorem effectiveMaxTg_pos (maxWg? : Option Nat) : 0 < effectiveMaxTg maxWg? := by
  cases maxWg? <;> simp [effectiveMaxTg, AIRLean.HazardRules.maxThreads] <;> (try split) <;> omega

theorem effectiveMaxTg_le_device (maxWg? : Option Nat) :
    effectiveMaxTg maxWg? ≤ AIRLean.HazardRules.maxThreads := by
  cases maxWg? <;> simp [effectiveMaxTg, AIRLean.HazardRules.maxThreads] <;> (try split) <;> omega

def clampDim (v cap : Nat) : Nat := min (max 1 v) (max 1 cap)

def clampThreadgroup (tg : Nat × Nat × Nat) (cap : Nat) : Nat × Nat × Nat :=
  let c := max 1 cap
  let tx := clampDim tg.1 c
  let ty := clampDim tg.2.1 (c / tx)
  (tx, ty, clampDim tg.2.2 (c / (tx * ty)))

private theorem clampDim_bounds (v cap : Nat) (hcap : 0 < cap) :
    1 ≤ clampDim v cap ∧ clampDim v cap ≤ cap := by unfold clampDim; omega

theorem clampThreadgroup_valid (tg : Nat × Nat × Nat) (cap : Nat) (hcap : 0 < cap) :
    let r := clampThreadgroup tg cap
    0 < r.1 ∧ 0 < r.2.1 ∧ 0 < r.2.2 ∧ r.1 * r.2.1 * r.2.2 ≤ cap := by
  unfold clampThreadgroup; dsimp only; rw [Nat.max_eq_right hcap]
  let tx := clampDim tg.1 cap; let ty := clampDim tg.2.1 (cap / tx)
  obtain ⟨hx1, hx2⟩ := clampDim_bounds tg.1 cap hcap
  obtain ⟨hy1, hy2⟩ := clampDim_bounds tg.2.1 (cap / tx) (Nat.div_pos hx2 hx1)
  have hxy_le : tx * ty ≤ cap := Nat.le_trans (Nat.mul_le_mul_left _ hy2) (Nat.mul_div_le cap _)
  obtain ⟨hz1, hz2⟩ := clampDim_bounds tg.2.2 (cap / (tx * ty)) (Nat.div_pos hxy_le (Nat.mul_pos hx1 hy1))
  exact ⟨hx1, hy1, hz1, Nat.le_trans (Nat.mul_le_mul_left _ hz2) (Nat.mul_div_le cap _)⟩

def clampGrid (g : Nat × Nat × Nat) : Nat × Nat × Nat := (max 1 g.1, max 1 g.2.1, max 1 g.2.2)

def synthesizeAutoSpec (cfg : HarnessConfig) (kmeta : AirKernelMeta)
    (fcOverride : Option (List (Nat × EncodedFc)) := none) : SynthLaunchSpec :=
  let g := clampGrid cfg.grid
  let tg := clampThreadgroup cfg.threadgroup (effectiveMaxTg kmeta.maxWorkGroupSize)
  let gridProd := g.1 * g.2.1 * g.2.2; let tgProd := tg.1 * tg.2.1 * tg.2.2
  let baseElems := max cfg.defaultElems (if cfg.dispatchKind == "threads" then gridProd else gridProd * tgProd)
  let (bufs, tgMem, texs, _) := kmeta.args.foldl
    (fun (acc : List SynthBuffer × List (Nat × Nat) × List SynthTexture × List Nat) arg =>
      let (bs, tms, txs, seenBuf) := acc
      if arg.unused || arg.kind == "builtin" then acc
      else match arg.locationIndex with
      | none => acc
      | some loc =>
        if arg.kind == "buffer" && !seenBuf.contains loc then
          let (dtype, bsz, lanes) := inferBufferDtype arg.typeName arg.elem
          let bszPos := max 1 bsz; let isConst := arg.addressSpace == some 2
          let accLow := (arg.access.getD "").toLower
          let nElems := if isConst then max 64 ((256 + bszPos - 1) / bszPos) else baseElems * lanes
          let bufFill := if isConst then (if dtype == "uint8" then "0" else "1")
            else if accLow == "write" || accLow == "write_only" then "0" else cfg.fill
          let entry : SynthBuffer := {
            name := if arg.name.isEmpty then s!"buf{loc}" else arg.name,
            index := loc, shape := [nElems], dtype, fill := bufFill, isConstant := isConst }
          (bs ++ [entry], tms, txs, loc :: seenBuf)
        else if arg.kind == "threadgroup" then
          let (_, bsz, lanes) := inferBufferDtype arg.typeName arg.elem
          (bs, tms.filter (·.1 != loc) ++ [(loc, max 256 (tgProd * bsz * lanes))], txs, seenBuf)
        else if arg.kind == "texture" then (bs, tms, txs ++ [{ index := loc }], seenBuf)
        else acc) ([], [], [], [])
  let fcs := fcOverride.getD (if kmeta.functionConstants.isEmpty then [] else (buildFcMatrix kmeta.functionConstants [] 1).headD [])
  { file := cfg.file, kernel := cfg.kernel, grid := g, threadgroup := tg,
    dispatchKind := cfg.dispatchKind, fastMath := cfg.fastMath, std := cfg.std,
    buffers := bufs, threadgroupMemory := tgMem, textures := texs, functionConstants := fcs }

theorem autoHarness_tg_within_max (cfg : HarnessConfig) (kmeta : AirKernelMeta)
    (fcOverride : Option (List (Nat × EncodedFc))) :
    let spec := synthesizeAutoSpec cfg kmeta fcOverride
    0 < spec.threadgroup.1 ∧ 0 < spec.threadgroup.2.1 ∧ 0 < spec.threadgroup.2.2 ∧
    spec.threadgroup.1 * spec.threadgroup.2.1 * spec.threadgroup.2.2 ≤
      effectiveMaxTg kmeta.maxWorkGroupSize ∧
    spec.threadgroup.1 * spec.threadgroup.2.1 * spec.threadgroup.2.2 ≤
      AIRLean.HazardRules.maxThreads := by
  have hv := clampThreadgroup_valid cfg.threadgroup _ (effectiveMaxTg_pos kmeta.maxWorkGroupSize)
  exact ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, Nat.le_trans hv.2.2.2 (effectiveMaxTg_le_device _)⟩

theorem autoHarness_grid_positive (cfg : HarnessConfig) (kmeta : AirKernelMeta)
    (fcOverride : Option (List (Nat × EncodedFc))) :
    let spec := synthesizeAutoSpec cfg kmeta fcOverride
    0 < spec.grid.1 ∧ 0 < spec.grid.2.1 ∧ 0 < spec.grid.2.2 := by
  unfold synthesizeAutoSpec clampGrid; dsimp only; omega

/-! ## JSON Parsing & Serialization -/

def parseKernelArgJson (j : Json) : KernelArgMeta :=
  { index := jNat j "index", kind := jStr j "kind" "buffer", name := jStr j "name",
    typeName := jStr j "type_name", addressSpace := jNat? j "address_space",
    locationIndex := jNat? j "location_index", access := jStr? j "access",
    unused := truthy (get j "unused"), elem := jStr j "elem" }

def parseFcDeclJson? (j : Json) : Option FcDecl :=
  (jNat? j "index").map fun index => { index, fcType := jStr j "type" "bool", name := jStr j "name" }

def parseAirKernelMetaJson (j : Json) : AirKernelMeta :=
  { args := (jArr j "args").map parseKernelArgJson,
    functionConstants := (jArr j "function_constants").filterMap parseFcDeclJson?,
    maxWorkGroupSize := jNat? j "max_work_group_size" }

def parseFcValJson? : Json → Option FcVal
  | .bool b => some (.bool b)
  | .num n => some ((asInt? (.num n)).map .int |>.getD (.float n.toFloat))
  | .str "true" => some (.bool true)
  | .str "false" => some (.bool false)
  | .str s => s.toInt?.map .int
  | _ => none

def fcAssignToJson (assign : List (Nat × EncodedFc)) : Json :=
  Json.mkObj (assign.map fun (idx, enc) => (toString idx, encodedFcToJson enc))

def synthLaunchSpecToJson (s : SynthLaunchSpec) : Json :=
  let bufJsons := s.buffers.map fun b =>
    Json.mkObj ([("name", .str b.name), ("index", .num b.index), ("shape", jNatArr b.shape),
      ("dtype", .str b.dtype), ("fill", .str b.fill)] ++ if b.isConstant then [("constant", .bool true)] else [])
  let optList {α : Type} (k : String) (xs : List α) (f : List α → Json) := if xs.isEmpty then [] else [(k, f xs)]
  Json.mkObj ([
    ("file", .str s.file), ("kernel", .str s.kernel),
    ("grid", jNatArr [s.grid.1, s.grid.2.1, s.grid.2.2]),
    ("threadgroup", jNatArr [s.threadgroup.1, s.threadgroup.2.1, s.threadgroup.2.2]),
    ("dispatch_kind", .str s.dispatchKind), ("fast_math", .bool s.fastMath),
    ("buffers", .arr bufJsons.toArray)]
    ++ jOptField "std" .str (s.std.filter (!·.isEmpty))
    ++ optList "threadgroup_memory" s.threadgroupMemory (fun tms => Json.mkObj (tms.map fun (k, v) => (toString k, .num v)))
    ++ optList "textures" s.textures (fun txs => .arr (txs.map fun t => Json.mkObj [
        ("index", .num t.index), ("type", .num t.texType), ("pixel_format", .num t.pixelFormat),
        ("width", .num t.width), ("height", .num t.height), ("depth", .num t.depth)]).toArray)
    ++ optList "function_constants" s.functionConstants fcAssignToJson)

end AIRLean.Verdict.AutoHarness
