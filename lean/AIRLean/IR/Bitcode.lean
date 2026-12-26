/-!
# Pure Lean 4 LLVM Bitcode Bitstream Decoder
-/

namespace AIRLean.IR.Bitcode

structure BitcodeWrapper where
  version : Nat
  offset : Nat
  size : Nat
  cpuType : Nat
  deriving Repr, BEq, Inhabited

@[inline] def readU32LE (b : ByteArray) (o : Nat) : Nat :=
  (b.get! o).toNat ||| ((b.get! (o + 1)).toNat <<< 8) |||
  ((b.get! (o + 2)).toNat <<< 16) ||| ((b.get! (o + 3)).toNat <<< 24)

private def hasMagic4 (bytes : ByteArray) (minSize : Nat) (b0 b1 b2 b3 : UInt8) : Bool :=
  decide (minSize ≤ bytes.size) && (bytes.get! 0 == b0) && (bytes.get! 1 == b1) &&
  (bytes.get! 2 == b2) && (bytes.get! 3 == b3)

def hasRawMagic (bytes : ByteArray) : Bool := hasMagic4 bytes 4 0x42 0x43 0xc0 0xde
def hasWrapperMagic (bytes : ByteArray) : Bool := hasMagic4 bytes 20 0xde 0xc0 0x17 0x0b

def unwrapBitcode (bytes : ByteArray) : Except String (ByteArray × Option BitcodeWrapper) :=
  if hasRawMagic bytes then .ok (bytes, none)
  else if hasWrapperMagic bytes then
    let version := readU32LE bytes 4; let offset := readU32LE bytes 8
    let size := readU32LE bytes 12; let cpuType := readU32LE bytes 16
    if offset + size > bytes.size then
      .error s!"bitcode wrapper range [{offset}, +{size}) exceeds input size {bytes.size}"
    else
      let inner := bytes.extract offset (offset + size)
      if hasRawMagic inner then .ok (inner, some { version, offset, size, cpuType })
      else .error "bitcode wrapper payload does not begin with BC\\xC0\\xDE magic"
  else .error "not an LLVM bitcode stream (missing BC\\xC0\\xDE or 0x0B17C0DE magic)"

/-! ## Bit-Level Reader -/

structure BitReader where
  data : ByteArray
  bitPos : Nat
  bitEnd : Nat
  deriving Inhabited

def BitReader.ofBytes (data : ByteArray) (startBit : Nat := 0) : BitReader :=
  { data, bitPos := startBit, bitEnd := data.size * 8 }

def readBitsLoop : Nat → ByteArray → Nat → Nat → Nat → Nat
  | 0, _, _, _, acc => acc
  | rem + 1, data, pos, shift, acc =>
    let bit := ((data.get! (pos >>> 3)).toNat >>> (pos &&& 7)) &&& 1
    readBitsLoop rem data (pos + 1) (shift + 1) (acc ||| (bit <<< shift))

def BitReader.readBits (br : BitReader) (n : Nat) : Except String (Nat × BitReader) :=
  if br.bitPos + n ≤ br.bitEnd ∧ br.bitEnd ≤ br.data.size * 8 then
    .ok (readBitsLoop n br.data br.bitPos 0 0, { br with bitPos := br.bitPos + n })
  else .error s!"unexpected EOF reading {n} bits at bit {br.bitPos}/{br.bitEnd}"

def BitReader.readVBRLoop : Nat → BitReader → Nat → Nat → Nat → Except String (Nat × BitReader)
  | 0, _, _, _, _ => .error "VBR integer exceeded bit budget"
  | fuel + 1, br, width, shift, acc => do
    let (piece, br') ← br.readBits width
    let payloadBits := width - 1
    let acc' := acc ||| ((piece &&& ((1 <<< payloadBits) - 1)) <<< shift)
    if ((piece >>> payloadBits) &&& 1) == 0 then .ok (acc', br')
    else BitReader.readVBRLoop fuel br' width (shift + payloadBits) acc'

def BitReader.readVBR (br : BitReader) (width : Nat) : Except String (Nat × BitReader) :=
  if width < 2 then .error s!"invalid VBR width {width}"
  else BitReader.readVBRLoop ((br.bitEnd - br.bitPos) / width + 1) br width 0 0

def BitReader.readVBR6 (br : BitReader) : Except String (Nat × BitReader) := br.readVBR 6

def BitReader.align32 (br : BitReader) : Except String BitReader :=
  let rem := br.bitPos % 32
  let next := if rem == 0 then br.bitPos else br.bitPos + (32 - rem)
  if next ≤ br.bitEnd ∧ br.bitEnd ≤ br.data.size * 8 then .ok { br with bitPos := next }
  else .error s!"unexpected EOF aligning to 32-bit boundary at bit {br.bitPos}/{br.bitEnd}"

/-! ## LLVM Bitstream Abbreviations -/

inductive ScalarAbbrevOp where
  | literal (val : Nat) | fixed (width : Nat) | vbr (width : Nat) | char6
  deriving Repr, BEq, Inhabited

inductive AbbrevOp where
  | scalar (op : ScalarAbbrevOp) | array (elem : ScalarAbbrevOp) | blob
  deriving Repr, BEq, Inhabited

abbrev Abbrev := Array AbbrevOp

def ScalarAbbrevOp.wf : ScalarAbbrevOp → Prop
  | .literal _ | .char6 => True | .fixed w => w ≤ 64 | .vbr w => 2 ≤ w

def AbbrevOp.wf : AbbrevOp → Prop
  | .scalar op | .array op => op.wf | .blob => True

def AbbrevOp.isScalar : AbbrevOp → Prop
  | .scalar _ => True | .array _ | .blob => False

def Abbrev.wf (ab : Abbrev) : Prop :=
  0 < ab.size ∧ (∀ i (h : i < ab.size), (ab[i]).wf) ∧ (∀ i (h : i + 1 < ab.size), (ab[i]).isScalar)

def decodeChar6 (v : Nat) : UInt8 :=
  if v < 26 then (97 + v).toUInt8 else if v < 52 then (65 + (v - 26)).toUInt8
  else if v < 62 then (48 + (v - 52)).toUInt8 else if v == 62 then 46 else 95

private def parseScalarAbbrevEnc (enc : Nat) (br : BitReader) : Option (Except String (ScalarAbbrevOp × BitReader)) :=
  match enc with
  | 1 => some do
      let (w, br') ← br.readVBR 5
      if w ≤ 64 then .ok (.fixed w, br') else .error s!"fixed abbreviation width {w} exceeds 64"
  | 2 => some do
      let (w, br') ← br.readVBR 5
      if 2 ≤ w then .ok (.vbr w, br') else .error s!"VBR abbreviation width {w} is less than 2"
  | 4 => some (.ok (.char6, br))
  | _ => none

def parseScalarAbbrevOp (br : BitReader) : Except String (ScalarAbbrevOp × BitReader) := do
  let (isLit, br1) ← br.readBits 1
  if isLit == 1 then let (val, br2) ← br1.readVBR 8; .ok (.literal val, br2)
  else
    let (enc, br2) ← br1.readBits 3
    (parseScalarAbbrevEnc enc br2).getD (.error s!"invalid scalar abbreviation operand encoding {enc}")

def parseAbbrevOpsLoop : Nat → BitReader → Array AbbrevOp → Except String (Abbrev × BitReader)
  | 0, br, acc => .ok (acc, br)
  | rem + 1, br, acc => do
    let (isLit, br1) ← br.readBits 1
    if isLit == 1 then
      let (val, br2) ← br1.readVBR 8
      parseAbbrevOpsLoop rem br2 (acc.push (.scalar (.literal val)))
    else
      let (enc, br2) ← br1.readBits 3
      match parseScalarAbbrevEnc enc br2 with
      | some res => let (sop, br3) ← res; parseAbbrevOpsLoop rem br3 (acc.push (.scalar sop))
      | none => match enc with
        | 3 =>
          if rem == 1 then let (elem, br3) ← parseScalarAbbrevOp br2; .ok (acc.push (.array elem), br3)
          else .error s!"array abbreviation operand must be final (remaining={rem})"
        | 5 =>
          if rem == 0 then .ok (acc.push .blob, br2)
          else .error s!"blob abbreviation operand must be final (remaining={rem})"
        | _ => .error s!"unknown abbreviation operand encoding {enc}"

def parseAbbrev (br : BitReader) : Except String (Abbrev × BitReader) := do
  let (numOps, br1) ← br.readVBR 5
  if numOps == 0 then .error "DEFINE_ABBREV with 0 operands" else parseAbbrevOpsLoop numOps br1 #[]

def readScalarOp (br : BitReader) : ScalarAbbrevOp → Except String (Nat × BitReader)
  | .literal v => .ok (v, br)
  | .fixed w => br.readBits w
  | .vbr w => br.readVBR w
  | .char6 => do let (v, br') ← br.readBits 6; .ok ((decodeChar6 v).toNat, br')

private def readItemsLoop (step : BitReader → Except String (Nat × BitReader)) :
    Nat → BitReader → Array Nat → Except String (Array Nat × BitReader)
  | 0, br, acc => .ok (acc, br)
  | n + 1, br, acc => do let (v, br') ← step br; readItemsLoop step n br' (acc.push v)

def readArrayElemsLoop (n : Nat) (br : BitReader) (elem : ScalarAbbrevOp) (acc : Array Nat) :
    Except String (Array Nat × BitReader) := readItemsLoop (readScalarOp · elem) n br acc

def readAbbrevRecordLoop (ops : Abbrev) (idx : Nat) (br : BitReader)
    (vals : Array Nat) (blob : Option ByteArray) :
    Except String (Array Nat × Option ByteArray × BitReader) :=
  if h : idx < ops.size then
    match ops[idx] with
    | .scalar sop => do let (v, br') ← readScalarOp br sop; readAbbrevRecordLoop ops (idx + 1) br' (vals.push v) blob
    | .array elem => do
      let (len, br1) ← br.readVBR6
      let (vals', br2) ← readArrayElemsLoop len br1 elem vals
      readAbbrevRecordLoop ops (idx + 1) br2 vals' blob
    | .blob => do
      let (len, br1) ← br.readVBR6
      let br2 ← br1.align32
      let byteStart := br2.bitPos / 8; let bitLen := len * 8
      if br2.bitPos + bitLen ≤ br2.bitEnd ∧ br2.bitEnd ≤ br2.data.size * 8 then
        let br4 ← ({ br2 with bitPos := br2.bitPos + bitLen } : BitReader).align32
        readAbbrevRecordLoop ops (idx + 1) br4 vals (some (br2.data.extract byteStart (byteStart + len)))
      else .error s!"blob of {len} bytes extends past bitcode end"
  else .ok (vals, blob, br)
termination_by ops.size - idx

def readAbbrevRecord (br : BitReader) (ab : Abbrev) :
    Except String (Nat × Array Nat × Option ByteArray × BitReader) := do
  let (vals, blob, br') ← readAbbrevRecordLoop ab 0 br #[] none
  if h : 0 < vals.size then .ok (vals[0], vals.extract 1 vals.size, blob, br')
  else .error "abbreviated record produced no record code"

def readUnabbrevOpsLoop (n : Nat) (br : BitReader) (acc : Array Nat) : Except String (Array Nat × BitReader) :=
  readItemsLoop BitReader.readVBR6 n br acc

def readUnabbrevRecord (br : BitReader) : Except String (Nat × Array Nat × BitReader) := do
  let (code, br1) ← br.readVBR6; let (numOps, br2) ← br1.readVBR6
  let (ops, br3) ← readUnabbrevOpsLoop numOps br2 #[]
  .ok (code, ops, br3)

/-! ## LLVM Bitcode Module Representation & Shared Record Helpers -/

inductive BitcodeType where
  | void | half | bfloat | float | double | x86Fp80 | fp128 | ppcFp128
  | label | metadata | token | opaque
  | integer (bits : Nat)
  | pointer (pointee : Nat) (addrSpace : Nat)
  | opaquePointer (addrSpace : Nat)
  | array (numElems : Nat) (elemTy : Nat)
  | vector (numElems : Nat) (elemTy : Nat)
  | structAnon (isPacked : Bool) (fields : Array Nat)
  | structNamed (name : String) (isPacked : Bool) (fields : Array Nat)
  | function (isVarArg : Bool) (retTy : Nat) (paramTys : Array Nat)
  | unknown (code : Nat)
  deriving Repr, BEq, Inhabited

structure BitcodeFunctionInfo where
  name : String
  typeId : Nat
  isProto : Bool
  numBasicBlocks : Nat
  numInstRecords : Nat
  deriving Repr, BEq, Inhabited

structure BitcodeModule where
  wrapped : Bool
  wrapper : Option BitcodeWrapper
  moduleVersion : Nat
  producer : String
  triple : String
  datalayout : String
  types : Array BitcodeType
  numTypes : Nat
  functionDecls : Array BitcodeFunctionInfo
  numFunctions : Nat
  numFunctionBlocks : Nat
  numBasicBlocks : Nat
  numInstRecords : Nat
  numTotalRecords : Nat
  numBlocks : Nat
  symbols : Array String
  strtabSize : Nat
  hasSymtab : Bool
  deriving Repr, Inhabited

structure RawFnDecl where
  strtabOff : Nat
  strtabSize : Nat
  typeId : Nat
  isProto : Bool
  deriving Inhabited

structure FnBodySummary where
  numBasicBlocks : Nat
  numInstRecords : Nat
  deriving Inhabited

structure BlockFrame where
  blockId : Nat
  abbrevWidth : Nat
  localAbbrevs : Array Abbrev
  deriving Inhabited

structure DecodeState where
  blockInfo : List (Nat × Array Abbrev) := []
  curBlockInfoBid : Option Nat := none
  moduleVersion : Nat := 0
  producer : String := ""
  triple : String := ""
  datalayout : String := ""
  types : Array BitcodeType := #[]
  pendingStructName : String := ""
  rawFns : Array RawFnDecl := #[]
  rawGlobals : Array (Nat × Nat) := #[]
  fnBodies : Array FnBodySummary := #[]
  curFnBlocks : Nat := 0
  curFnInsts : Nat := 0
  vstSymbols : Array String := #[]
  strtab : ByteArray := .empty
  hasSymtab : Bool := false
  numTotalRecords : Nat := 0
  numBlocks : Nat := 0
  deriving Inhabited

def lookupBlockInfo (bi : List (Nat × Array Abbrev)) (bid : Nat) : Array Abbrev :=
  ((bi.find? (·.1 == bid)).map (·.2)).getD #[]

def addBlockInfoAbbrev (bi : List (Nat × Array Abbrev)) (targetBid : Nat) (ab : Abbrev) :
    List (Nat × Array Abbrev) :=
  match bi with
  | [] => [(targetBid, #[ab])]
  | (k, v) :: rest => if k == targetBid then (k, v.push ab) :: rest else (k, v) :: addBlockInfoAbbrev rest targetBid ab

def natsToBytes (ops : Array Nat) : ByteArray :=
  ops.foldl (fun (acc : ByteArray) v => acc.push v.toUInt8) (ByteArray.emptyWithCapacity ops.size)

def natsToString (ops : Array Nat) : String :=
  match String.fromUTF8? (natsToBytes ops) with
  | some s => s
  | none => ops.foldl (fun (acc : String) v => let b := v % 256; if b < 128 then acc.push (Char.ofNat b) else acc) ""

def recordToString (ops : Array Nat) (blob : Option ByteArray) : String :=
  match blob with
  | some b => (String.fromUTF8? b).getD ""
  | none => natsToString ops

def blobOrBytes (ops : Array Nat) (blob : Option ByteArray) : ByteArray := blob.getD (natsToBytes ops)

def decodeFnDecl (moduleVersion : Nat) (ops : Array Nat) : Option RawFnDecl :=
  if moduleVersion ≥ 2 && ops.size ≥ 5 then
    some { strtabOff := ops[0]?.getD 0, strtabSize := ops[1]?.getD 0, typeId := ops[2]?.getD 0, isProto := (ops[4]?.getD 0) != 0 }
  else if ops.size ≥ 3 then
    some { strtabOff := 0, strtabSize := 0, typeId := ops[0]?.getD 0, isProto := (ops[2]?.getD 0) != 0 }
  else none

def decodeTypeRecord (code : Nat) (ops : Array Nat) (pendingName : String) : BitcodeType :=
  match code with
  | 2 => .void | 3 => .float | 4 => .double | 5 => .label | 6 => .opaque
  | 7 => .integer (ops[0]?.getD 0)
  | 8 => .pointer (ops[0]?.getD 0) (ops[1]?.getD 0)
  | 10 => .half
  | 11 => .array (ops[0]?.getD 0) (ops[1]?.getD 0)
  | 12 => .vector (ops[0]?.getD 0) (ops[1]?.getD 0)
  | 13 => .x86Fp80 | 14 => .fp128 | 15 => .ppcFp128 | 16 => .metadata
  | 18 => .structAnon ((ops[0]?.getD 0) != 0) (ops.extract 1 ops.size)
  | 20 => .structNamed pendingName ((ops[0]?.getD 0) != 0) (ops.extract 1 ops.size)
  | 21 => .function ((ops[0]?.getD 0) != 0) (ops[1]?.getD 0) (ops.extract 2 ops.size)
  | 22 => .token | 23 => .bfloat | 25 => .opaquePointer (ops[0]?.getD 0)
  | other => .unknown other

def decodeTypeStep (code : Nat) (ops : Array Nat) (blob : Option ByteArray)
    (types : Array BitcodeType) (pendingName : String) : Array BitcodeType × String :=
  match code with
  | 1 => (types, pendingName)
  | 19 => (types, recordToString ops blob)
  | _ => (types.push (decodeTypeRecord code ops pendingName), if code == 20 then "" else pendingName)

def handleRecord (blockId code : Nat) (ops : Array Nat) (blob : Option ByteArray)
    (st : DecodeState) : DecodeState :=
  let st := { st with numTotalRecords := st.numTotalRecords + 1 }
  let pushVstSym (off : Nat) : DecodeState :=
    if ops.size > off then
      let s := natsToString (ops.extract off ops.size)
      if s.isEmpty then st else { st with vstSymbols := st.vstSymbols.push s }
    else st
  match blockId, code with
  | 0, 1 => { st with curBlockInfoBid := ops[0]? }
  | 13, 1 => let s := recordToString ops blob; if s.isEmpty then st else { st with producer := s }
  | 8, 1 => { st with moduleVersion := ops[0]?.getD 0 }
  | 8, 2 => { st with triple := recordToString ops blob }
  | 8, 3 => { st with datalayout := recordToString ops blob }
  | 8, 7 => if st.moduleVersion ≥ 2 && ops.size ≥ 2 then { st with rawGlobals := st.rawGlobals.push (ops[0]?.getD 0, ops[1]?.getD 0) } else st
  | 8, 8 => match decodeFnDecl st.moduleVersion ops with | some d => { st with rawFns := st.rawFns.push d } | none => st
  | 17, _ => let (types, pendingStructName) := decodeTypeStep code ops blob st.types st.pendingStructName; { st with types, pendingStructName }
  | 12, 1 => { st with curFnBlocks := ops[0]?.getD 0 }
  | 12, _ => { st with curFnInsts := st.curFnInsts + 1 }
  | 14, 1 | 14, 2 => pushVstSym 1
  | 14, 3 => if st.moduleVersion < 2 then pushVstSym 2 else st
  | 23, 1 => { st with strtab := blobOrBytes ops blob }
  | 24, _ | 25, _ => { st with hasSymtab := true }
  | _, _ => st

/-! ## Generic Fuel-Bounded Bitstream Scanner (Shared by `Bitcode` & `BitcodeLift`) -/

structure StreamHooks (σ : Type) where
  getBlockInfo : σ → List (Nat × Array Abbrev)
  setBlockInfo : σ → List (Nat × Array Abbrev) → σ
  getCurBlockInfoBid : σ → Option Nat
  onEnterBlock : Nat → σ → σ
  onEndBlock : Nat → σ → σ
  onRecord : Nat → Nat → Array Nat → Option ByteArray → σ → σ
  fuelErr : String
  subAwErr : Nat → Nat → String
  undefAbbrevErr : Nat → Nat → Nat → String

def scanStreamLoop {σ : Type} (h : StreamHooks σ) :
    Nat → BitReader → List BlockFrame → σ → Except String σ
  | 0, br, stack, st => if br.bitPos ≥ br.bitEnd && stack.isEmpty then .ok st else .error h.fuelErr
  | fuel + 1, br, stack, st => do
    if br.bitPos ≥ br.bitEnd then
      if stack.isEmpty then return st
      else throw s!"bitcode stream ended inside unclosed block {stack.head!.blockId}"
    let (curBid, abbrevW, localAbbrevs) := match stack with
      | [] => (999999, 2, #[]) | f :: _ => (f.blockId, f.abbrevWidth, f.localAbbrevs)
    let (aid, br1) ← br.readBits abbrevW
    if aid == 0 then
      let f :: rest := stack | throw "unexpected END_BLOCK at top level"
      scanStreamLoop h fuel (← br1.align32) rest (h.onEndBlock f.blockId st)
    else if aid == 1 then
      let (subBid, br2) ← br1.readVBR 8
      let (subAw, br3) ← br2.readVBR 4
      if subAw < 2 then throw (h.subAwErr subAw subBid)
      let (_, br5) ← (← br3.align32).readBits 32
      let frame : BlockFrame := { blockId := subBid, abbrevWidth := subAw, localAbbrevs := lookupBlockInfo (h.getBlockInfo st) subBid }
      scanStreamLoop h fuel br5 (frame :: stack) (h.onEnterBlock subBid st)
    else if aid == 2 then
      let (ab, br2) ← parseAbbrev br1
      let f :: rest := stack | throw "DEFINE_ABBREV outside any block"
      match f.blockId, h.getCurBlockInfoBid st with
      | 0, some targetBid => scanStreamLoop h fuel br2 stack (h.setBlockInfo st (addBlockInfoAbbrev (h.getBlockInfo st) targetBid ab))
      | _, _ => scanStreamLoop h fuel br2 ({ f with localAbbrevs := f.localAbbrevs.push ab } :: rest) st
    else if aid == 3 then
      let (code, ops, br2) ← readUnabbrevRecord br1
      scanStreamLoop h fuel br2 stack (h.onRecord curBid code ops none st)
    else
      let idx := aid - 4
      if hlt : idx < localAbbrevs.size then
        let (code, ops, blob, br2) ← readAbbrevRecord br1 localAbbrevs[idx]
        scanStreamLoop h fuel br2 stack (h.onRecord curBid code ops blob st)
      else throw (h.undefAbbrevErr aid curBid localAbbrevs.size)

private def decodeHooks : StreamHooks DecodeState :=
  { getBlockInfo := (·.blockInfo)
    setBlockInfo := fun st bi => { st with blockInfo := bi }
    getCurBlockInfoBid := (·.curBlockInfoBid)
    onEnterBlock := fun subBid st =>
      { st with numBlocks := st.numBlocks + 1,
                curFnBlocks := if subBid == 12 then 0 else st.curFnBlocks,
                curFnInsts := if subBid == 12 then 0 else st.curFnInsts }
    onEndBlock := fun bid st =>
      if bid == 12 then
        { st with fnBodies := st.fnBodies.push { numBasicBlocks := st.curFnBlocks, numInstRecords := st.curFnInsts },
                  curFnBlocks := 0, curFnInsts := 0 }
      else if bid == 0 then { st with curBlockInfoBid := none } else st
    onRecord := handleRecord
    fuelErr := "bitcode bitstream decoder exceeded fuel"
    subAwErr := fun subAw subBid => s!"invalid subblock abbrev width {subAw} in block {subBid}"
    undefAbbrevErr := fun aid curBid sz => s!"undefined abbreviation id {aid} in block {curBid} (have {sz})" }

def decodeLoop : Nat → BitReader → List BlockFrame → DecodeState → Except String DecodeState :=
  scanStreamLoop decodeHooks

def extractStrtab (strtab : ByteArray) (off sz : Nat) : String :=
  if sz == 0 || off + sz > strtab.size then "" else (String.fromUTF8? (strtab.extract off (off + sz))).getD ""

def pushUniqueNonEmpty (arr : Array String) (s : String) : Array String :=
  if s.isEmpty || arr.contains s then arr else arr.push s

def finalizeModule (wrapped : Bool) (wrapper : Option BitcodeWrapper) (st : DecodeState) : BitcodeModule :=
  let (fnInfos, _) := st.rawFns.foldl (fun (out, bodyIdx) decl =>
    let name := if st.moduleVersion ≥ 2 then extractStrtab st.strtab decl.strtabOff decl.strtabSize else ""
    let (blocks, insts, nextIdx) :=
      if !decl.isProto then
        match st.fnBodies[bodyIdx]? with | some b => (b.numBasicBlocks, b.numInstRecords, bodyIdx + 1) | none => (0, 0, bodyIdx + 1)
      else (0, 0, bodyIdx)
    (out.push { name, typeId := decl.typeId, isProto := decl.isProto, numBasicBlocks := blocks, numInstRecords := insts }, nextIdx)) (#[], 0)
  let syms := fnInfos.foldl (fun acc fi => pushUniqueNonEmpty acc fi.name) #[]
  let syms := st.rawGlobals.foldl (fun acc (off, sz) => pushUniqueNonEmpty acc (extractStrtab st.strtab off sz)) syms
  let syms := st.vstSymbols.foldl pushUniqueNonEmpty syms
  { wrapped, wrapper, moduleVersion := st.moduleVersion, producer := st.producer, triple := st.triple
    datalayout := st.datalayout, types := st.types, numTypes := st.types.size, functionDecls := fnInfos
    numFunctions := fnInfos.size, numFunctionBlocks := st.fnBodies.size
    numBasicBlocks := st.fnBodies.foldl (· + ·.numBasicBlocks) 0
    numInstRecords := st.fnBodies.foldl (· + ·.numInstRecords) 0
    numTotalRecords := st.numTotalRecords, numBlocks := st.numBlocks, symbols := syms
    strtabSize := st.strtab.size, hasSymtab := st.hasSymtab }

def decode (bytes : ByteArray) : Except String BitcodeModule := do
  let (inner, wrapper) ← unwrapBitcode bytes
  let br := BitReader.ofBytes inner 32
  let st ← decodeLoop (br.bitEnd - br.bitPos + 1) br [] {}
  .ok (finalizeModule wrapper.isSome wrapper st)

/-! ## Proved Invariants & Soundness Theorems -/

theorem unwrapBitcode_magic_ok (bytes inner : ByteArray) (wrapper : Option BitcodeWrapper)
    (h : unwrapBitcode bytes = .ok (inner, wrapper)) :
    hasRawMagic inner = true ∧ (hasRawMagic bytes = true ∨ hasWrapperMagic bytes = true) := by
  unfold unwrapBitcode at h
  split at h
  · rename_i hraw; cases h; exact ⟨hraw, Or.inl hraw⟩
  · split at h
    · rename_i _ hwrap; dsimp +zetaHave only at h
      split at h; · cases h
      split at h
      · rename_i hinner; cases h; exact ⟨hinner, Or.inr hwrap⟩
      · cases h
    · cases h

theorem decodeBitcode_magic_ok (bytes : ByteArray) (m : BitcodeModule)
    (h : decode bytes = .ok m) : hasRawMagic bytes = true ∨ hasWrapperMagic bytes = true := by
  unfold decode at h
  cases hu : unwrapBitcode bytes with
  | error _ => simp [hu, bind, Except.bind] at h
  | ok pair => exact (unwrapBitcode_magic_ok bytes pair.1 pair.2 hu).2

theorem BitReader.pos_le_end (br : BitReader) (n val : Nat) (br' : BitReader)
    (h : br.readBits n = .ok (val, br')) :
    br'.bitPos = br.bitPos + n ∧ br'.bitPos ≤ br'.bitEnd ∧ br'.bitEnd = br.bitEnd ∧
    br'.data = br.data ∧ br'.bitEnd ≤ br'.data.size * 8 := by
  unfold BitReader.readBits at h; split at h
  · rename_i hc; cases h; exact ⟨rfl, hc.1, rfl, rfl, hc.2⟩
  · cases h

theorem BitReader.align32_pos_le_end (br br' : BitReader) (h : br.align32 = .ok br') :
    br.bitPos ≤ br'.bitPos ∧ br'.bitPos ≤ br'.bitEnd ∧ br'.bitEnd = br.bitEnd ∧ br'.bitEnd ≤ br'.data.size * 8 := by
  unfold BitReader.align32 at h; dsimp +zetaHave only at h
  split at h
  · split at h
    · rename_i _ hc; cases h; exact ⟨Nat.le_refl _, hc.1, rfl, hc.2⟩
    · cases h
  · split at h
    · rename_i _ hc; cases h; exact ⟨Nat.le_add_right _ _, hc.1, rfl, hc.2⟩
    · cases h

private theorem readVBRLoop_monotone (fuel : Nat) (br : BitReader) (width shift acc val : Nat) (br' : BitReader)
    (h : BitReader.readVBRLoop fuel br width shift acc = .ok (val, br')) :
    br.bitPos + width ≤ br'.bitPos ∧ br'.bitPos ≤ br'.bitEnd ∧ br'.bitEnd = br.bitEnd ∧
    br'.data = br.data ∧ br'.bitEnd ≤ br'.data.size * 8 := by
  induction fuel generalizing br shift acc with
  | zero => simp [BitReader.readVBRLoop] at h
  | succ k ih =>
    simp only [BitReader.readVBRLoop] at h
    cases hr : br.readBits width with
    | error _ => simp [hr, bind, Except.bind] at h
    | ok pair =>
      rcases pair with ⟨piece, br1⟩; simp only [hr, bind, Except.bind] at h
      have h1 := BitReader.pos_le_end br width piece br1 hr
      split at h
      · cases h; exact ⟨by omega, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩
      · have h2 := ih br1 (shift + (width - 1)) _ h
        exact ⟨by omega, h2.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2⟩

private theorem readVBRLoop_no_fuel_exhaustion (fuel : Nat) (br : BitReader) (width shift acc : Nat)
    (hw : 2 ≤ width) (hfuel : (br.bitEnd - br.bitPos) / width + 1 ≤ fuel) :
    BitReader.readVBRLoop fuel br width shift acc ≠ .error "VBR integer exceeded bit budget" := by
  induction fuel generalizing br shift acc with
  | zero => exact False.elim (Nat.not_succ_le_zero _ hfuel)
  | succ k ih =>
    simp only [BitReader.readVBRLoop]
    cases hr : br.readBits width with
    | error e =>
      unfold BitReader.readBits at hr; split at hr; · cases hr
      injection hr with he; simp only [bind, Except.bind]; intro hEq; injection hEq with hMsg
      rw [hMsg] at he
      have hhead := congrArg (fun s : String => s.toList.head?) he
      simp only [toString, String.toList_append, List.append_assoc] at hhead; cases hhead
    | ok pair =>
      rcases pair with ⟨piece, br1⟩; simp only [bind, Except.bind]
      have h1 := BitReader.pos_le_end br width piece br1 hr
      split; · intro hEq; cases hEq
      · apply ih br1 (shift + (width - 1)) _
        have hsub : br.bitEnd - br.bitPos = (br.bitEnd - (br.bitPos + width)) + width := by omega
        have hstep : (br1.bitEnd - br1.bitPos) / width + 1 ≤ (br.bitEnd - br.bitPos) / width := by
          rw [h1.2.2.1, h1.1, hsub, Nat.add_div_right _ (by omega)]; exact Nat.le_refl _
        omega

theorem bitReader_vbr_terminates (br : BitReader) (width : Nat) (hw : 2 ≤ width) :
    br.readVBR width ≠ .error "VBR integer exceeded bit budget" ∧
    (∀ val br', br.readVBR width = .ok (val, br') →
      br.bitPos + width ≤ br'.bitPos ∧ br'.bitPos ≤ br'.bitEnd ∧ br'.bitEnd = br.bitEnd) := by
  have hnotlt : ¬ (width < 2) := by omega
  refine ⟨by simp [BitReader.readVBR, hnotlt]; exact readVBRLoop_no_fuel_exhaustion _ br width 0 0 hw (Nat.le_refl _),
    fun val br' h => ?_⟩
  simp only [BitReader.readVBR, hnotlt, ↓reduceIte] at h
  have hm := readVBRLoop_monotone _ br width 0 0 val br' h
  exact ⟨hm.1, hm.2.1, hm.2.2.1⟩

private theorem parseScalarAbbrevEnc_sound (enc : Nat) (br : BitReader) (hbr : br.bitPos ≤ br.bitEnd)
    (res : Except String (ScalarAbbrevOp × BitReader)) (op : ScalarAbbrevOp) (br' : BitReader)
    (h1 : parseScalarAbbrevEnc enc br = some res) (h2 : res = .ok (op, br')) :
    op.wf ∧ br.bitPos ≤ br'.bitPos ∧ br'.bitPos ≤ br'.bitEnd ∧ br'.bitEnd = br.bitEnd := by
  subst h2; unfold parseScalarAbbrevEnc at h1
  match enc with
  | 1 =>
    simp only [Option.some.injEq] at h1
    cases hv : br.readVBR 5 with
    | error _ => simp [hv, bind, Except.bind] at h1
    | ok p =>
      simp only [hv, bind, Except.bind] at h1; split at h1
      · rename_i hw; cases h1; have hb := (bitReader_vbr_terminates br 5 (by omega)).2 p.1 p.2 hv
        exact ⟨hw, by omega, hb.2.1, hb.2.2⟩
      · cases h1
  | 2 =>
    simp only [Option.some.injEq] at h1
    cases hv : br.readVBR 5 with
    | error _ => simp [hv, bind, Except.bind] at h1
    | ok p =>
      simp only [hv, bind, Except.bind] at h1; split at h1
      · rename_i hw; cases h1; have hb := (bitReader_vbr_terminates br 5 (by omega)).2 p.1 p.2 hv
        exact ⟨hw, by omega, hb.2.1, hb.2.2⟩
      · cases h1
  | 4 => simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl⟩; exact ⟨trivial, Nat.le_refl _, hbr, rfl⟩
  | 0 | 3 | _ + 5 => cases h1

private theorem parseScalarAbbrevOp_sound (br : BitReader) (op : ScalarAbbrevOp) (br' : BitReader)
    (h : parseScalarAbbrevOp br = .ok (op, br')) :
    op.wf ∧ br.bitPos ≤ br'.bitPos ∧ br'.bitPos ≤ br'.bitEnd ∧ br'.bitEnd = br.bitEnd := by
  unfold parseScalarAbbrevOp at h
  cases h1 : br.readBits 1 with
  | error _ => simp [h1, bind, Except.bind] at h
  | ok p1 =>
    rcases p1 with ⟨isLit, br1⟩; simp only [h1, bind, Except.bind] at h
    have hb1 := BitReader.pos_le_end br 1 isLit br1 h1
    split at h
    · cases h2 : br1.readVBR 8 with
      | error _ => simp [h2] at h
      | ok p2 =>
        simp only [h2] at h; cases h; have hb2 := (bitReader_vbr_terminates br1 8 (by omega)).2 p2.1 p2.2 h2
        exact ⟨trivial, by omega, hb2.2.1, hb2.2.2.trans hb1.2.2.1⟩
    · cases h2 : br1.readBits 3 with
      | error _ => simp [h2] at h
      | ok p2 =>
        rcases p2 with ⟨enc, br2⟩; simp only [h2] at h
        have hb2 := BitReader.pos_le_end br1 3 enc br2 h2
        cases he : parseScalarAbbrevEnc enc br2 with
        | none => simp [he] at h
        | some res =>
          simp only [he, Option.getD_some] at h
          have hb3 := parseScalarAbbrevEnc_sound enc br2 hb2.2.1 res op br' he h
          exact ⟨hb3.1, by omega, hb3.2.2.1, hb3.2.2.2.trans (hb2.2.2.1.trans hb1.2.2.1)⟩

private theorem array_push_all {p : AbbrevOp → Prop} (acc : Array AbbrevOp) (op : AbbrevOp)
    (hacc : ∀ i (hi : i < acc.size), p acc[i]) (hop : p op) :
    ∀ i (hi : i < (acc.push op).size), p (acc.push op)[i] := by
  intro i hi; rw [Array.getElem_push]; split
  · exact hacc i ‹_›
  · exact hop

private theorem array_push_init_scalar (acc : Array AbbrevOp) (op : AbbrevOp)
    (hacc : ∀ i (hi : i < acc.size), (acc[i]).isScalar) :
    ∀ i (hi : i + 1 < (acc.push op).size), ((acc.push op)[i]).isScalar := by
  intro i hi; rw [Array.size_push] at hi
  have hlt : i < acc.size := by omega
  rw [Array.getElem_push_lt hlt]; exact hacc i hlt

private theorem parseAbbrevOpsLoop_sound (rem : Nat) (br : BitReader) (acc : Array AbbrevOp)
    (ab : Abbrev) (br' : BitReader) (hbr : br.bitPos ≤ br.bitEnd) (hsize : 0 < acc.size ∨ 0 < rem)
    (hwf : ∀ i (hi : i < acc.size), (acc[i]).wf) (hscal : ∀ i (hi : i < acc.size), (acc[i]).isScalar)
    (h : parseAbbrevOpsLoop rem br acc = .ok (ab, br')) :
    ab.wf ∧ br.bitPos ≤ br'.bitPos ∧ br'.bitPos ≤ br'.bitEnd ∧ br'.bitEnd = br.bitEnd := by
  induction rem generalizing br acc with
  | zero =>
    simp only [parseAbbrevOpsLoop, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hpos : 0 < acc.size := by rcases hsize with h1 | h2; exact h1; omega
    exact ⟨⟨hpos, hwf, fun i hi => hscal i (by omega)⟩, Nat.le_refl _, hbr, rfl⟩
  | succ k ih =>
    simp only [parseAbbrevOpsLoop] at h
    cases h1 : br.readBits 1 with
    | error _ => simp [h1, bind, Except.bind] at h
    | ok p1 =>
      rcases p1 with ⟨isLit, br1⟩; simp only [h1, bind, Except.bind] at h
      have hb1 := BitReader.pos_le_end br 1 isLit br1 h1
      split at h
      · cases h2 : br1.readVBR 8 with
        | error _ => simp [h2] at h
        | ok p2 =>
          simp only [h2] at h; have hb2 := (bitReader_vbr_terminates br1 8 (by omega)).2 p2.1 p2.2 h2
          have hr := ih p2.2 (acc.push (.scalar (.literal p2.1))) hb2.2.1 (Or.inl (by simp))
            (array_push_all acc _ hwf trivial) (array_push_all acc _ hscal trivial) h
          exact ⟨hr.1, by omega, hr.2.2.1, hr.2.2.2.trans (hb2.2.2.trans hb1.2.2.1)⟩
      · cases h2 : br1.readBits 3 with
        | error _ => simp [h2] at h
        | ok p2 =>
          rcases p2 with ⟨enc, br2⟩; simp only [h2] at h
          have hb2 := BitReader.pos_le_end br1 3 enc br2 h2
          cases he : parseScalarAbbrevEnc enc br2 with
          | some res =>
            simp only [he] at h
            cases hres : res with
            | error _ => simp [hres] at h
            | ok p3 =>
              simp only [hres] at h
              have hb3 := parseScalarAbbrevEnc_sound enc br2 hb2.2.1 res p3.1 p3.2 he hres
              have hr := ih p3.2 (acc.push (.scalar p3.1)) hb3.2.2.1 (Or.inl (by simp))
                (array_push_all acc _ hwf hb3.1) (array_push_all acc _ hscal trivial) h
              exact ⟨hr.1, by omega, hr.2.2.1, hr.2.2.2.trans (hb3.2.2.2.trans (hb2.2.2.1.trans hb1.2.2.1))⟩
          | none =>
            simp only [he] at h
            split at h
            · split at h
              · cases h3 : parseScalarAbbrevOp br2 with
                | error _ => simp [h3] at h
                | ok p3 =>
                  simp only [h3] at h; cases h
                  have hb3 := parseScalarAbbrevOp_sound br2 p3.1 p3.2 h3
                  exact ⟨⟨by simp, array_push_all acc _ hwf hb3.1, array_push_init_scalar acc _ hscal⟩,
                    by omega, hb3.2.2.1, hb3.2.2.2.trans (hb2.2.2.1.trans hb1.2.2.1)⟩
              · cases h
            · split at h
              · cases h
                exact ⟨⟨by simp, array_push_all acc .blob hwf trivial, array_push_init_scalar acc .blob hscal⟩,
                  by omega, hb2.2.1, hb2.2.2.1.trans hb1.2.2.1⟩
              · cases h
            · cases h

theorem parseAbbrev_sound (br : BitReader) (ab : Abbrev) (br' : BitReader)
    (h : parseAbbrev br = .ok (ab, br')) :
    ab.wf ∧ br.bitPos ≤ br'.bitPos ∧ br'.bitPos ≤ br'.bitEnd := by
  unfold parseAbbrev at h
  cases h1 : br.readVBR 5 with
  | error _ => simp [h1, bind, Except.bind] at h
  | ok p1 =>
    rcases p1 with ⟨numOps, br1⟩; simp only [h1, bind, Except.bind] at h
    have hb1 := (bitReader_vbr_terminates br 5 (by omega)).2 numOps br1 h1
    split at h; · cases h
    have hpos : 0 < numOps := by cases numOps <;> simp_all
    have hr := parseAbbrevOpsLoop_sound numOps br1 #[] ab br' hb1.2.1 (Or.inr hpos) (by intro i hi; simp at hi) (by intro i hi; simp at hi) h
    exact ⟨hr.1, by omega, hr.2.2.1⟩

end AIRLean.IR.Bitcode
