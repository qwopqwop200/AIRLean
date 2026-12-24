/-!
# Pure Lean 4 LLVM Bitcode Bitstream Decoder

Total, fuel-bounded (zero `partial def`) decoder for LLVM Bitcode binary bitstreams
(`BC\xC0\xDE`) and Darwin/Apple bitcode wrappers (`0x0B17C0DE`).

Implements:
- Bit-level reader (`BitReader`: `readBits`, `readVBR`, `readVBR6`, `align32`) with
  proved bounds and termination (`BitReader.pos_le_end`, `bitReader_vbr_terminates`).
- Full LLVM Bitstream encoding: `END_BLOCK (0)`, `ENTER_SUBBLOCK (1)`,
  `DEFINE_ABBREV (2)` (Literal, Fixed, VBR, Array, Char6, Blob),
  `UNABBREV_RECORD (3)`, and abbreviated records (`id ≥ 4`).
- `BLOCKINFO_BLOCK (0)` abbreviation inheritance, `MODULE_BLOCK (8)` metadata
  (version, target triple, datalayout, function declarations), `TYPE_BLOCK_ID_NEW (17)`
  type table, `FUNCTION_BLOCK (12)` basic-block and instruction counts,
  `VALUE_SYMTAB_BLOCK (14)`, `STRTAB_BLOCK (23)`, and `SYMTAB_BLOCK (24)` /
  `IRSYMTAB_BLOCK (25)`.

Proved invariants (`decodeBitcode_magic_ok`, `BitReader.pos_le_end`,
`bitReader_vbr_terminates`, `parseAbbrev_sound`) use zero `sorry` and only the
standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace AIRLean.IR.Bitcode

/-- Parsed 20-byte Darwin/LLVM bitcode wrapper header (`0x0B17C0DE`). -/
structure BitcodeWrapper where
  version : Nat
  offset : Nat
  size : Nat
  cpuType : Nat
  deriving Repr, BEq, Inhabited

/-- Little-endian `UInt32` read at byte offset `o` as `Nat`. -/
@[inline] def readU32LE (b : ByteArray) (o : Nat) : Nat :=
  (b.get! o).toNat |||
  ((b.get! (o + 1)).toNat <<< 8) |||
  ((b.get! (o + 2)).toNat <<< 16) |||
  ((b.get! (o + 3)).toNat <<< 24)

/-- True iff `bytes` begins with raw LLVM bitcode magic `'B', 'C', 0xC0, 0xDE`. -/
def hasRawMagic (bytes : ByteArray) : Bool :=
  decide (4 ≤ bytes.size) &&
  (bytes.get! 0 == 0x42) &&
  (bytes.get! 1 == 0x43) &&
  (bytes.get! 2 == 0xc0) &&
  (bytes.get! 3 == 0xde)

/-- True iff `bytes` begins with Darwin/LLVM bitcode wrapper magic `0x0B17C0DE` (LE). -/
def hasWrapperMagic (bytes : ByteArray) : Bool :=
  decide (20 ≤ bytes.size) &&
  (bytes.get! 0 == 0xde) &&
  (bytes.get! 1 == 0xc0) &&
  (bytes.get! 2 == 0x17) &&
  (bytes.get! 3 == 0x0b)

/-- Unwrap either raw LLVM bitcode (`BC\xC0\xDE`) or a `0x0B17C0DE` bitcode wrapper,
returning the inner raw bitcode stream (guaranteed to start with `BC\xC0\xDE`) and optional wrapper header. -/
def unwrapBitcode (bytes : ByteArray) : Except String (ByteArray × Option BitcodeWrapper) :=
  if hasRawMagic bytes then
    .ok (bytes, none)
  else if hasWrapperMagic bytes then
    let version := readU32LE bytes 4
    let offset := readU32LE bytes 8
    let size := readU32LE bytes 12
    let cpuType := readU32LE bytes 16
    if offset + size > bytes.size then
      .error s!"bitcode wrapper range [{offset}, +{size}) exceeds input size {bytes.size}"
    else
      let inner := bytes.extract offset (offset + size)
      if hasRawMagic inner then
        .ok (inner, some { version, offset, size, cpuType })
      else
        .error "bitcode wrapper payload does not begin with BC\\xC0\\xDE magic"
  else
    .error "not an LLVM bitcode stream (missing BC\\xC0\\xDE or 0x0B17C0DE magic)"

/-! ## Bit-Level Reader -/

/-- Pure LSB-first bit-level cursor over a `ByteArray`. -/
structure BitReader where
  data : ByteArray
  bitPos : Nat
  bitEnd : Nat
  deriving Inhabited

/-- Construct a `BitReader` over `data` starting at bit `startBit`. -/
def BitReader.ofBytes (data : ByteArray) (startBit : Nat := 0) : BitReader :=
  { data := data, bitPos := startBit, bitEnd := data.size * 8 }

/-- Bounds invariant for a `BitReader`. -/
def BitReader.InBounds (br : BitReader) : Prop :=
  br.bitPos ≤ br.bitEnd ∧ br.bitEnd ≤ br.data.size * 8

/-- Tail-recursive LSB-first reader of `rem` bits starting at `pos`. -/
def readBitsLoop : Nat → ByteArray → Nat → Nat → Nat → Nat
  | 0, _, _, _, acc => acc
  | rem + 1, data, pos, shift, acc =>
    let byteVal := (data.get! (pos >>> 3)).toNat
    let bit := (byteVal >>> (pos &&& 7)) &&& 1
    readBitsLoop rem data (pos + 1) (shift + 1) (acc ||| (bit <<< shift))

/-- Read `n` bits LSB-first from `br`, advancing `bitPos` by `n`. -/
def BitReader.readBits (br : BitReader) (n : Nat) : Except String (Nat × BitReader) :=
  if br.bitPos + n ≤ br.bitEnd ∧ br.bitEnd ≤ br.data.size * 8 then
    let val := readBitsLoop n br.data br.bitPos 0 0
    .ok (val, { br with bitPos := br.bitPos + n })
  else
    .error s!"unexpected EOF reading {n} bits at bit {br.bitPos}/{br.bitEnd}"

/-- Structural fuel-bounded VBR decoder (chunks of `width` bits, MSB = continuation bit). -/
def BitReader.readVBRLoop : Nat → BitReader → Nat → Nat → Nat → Except String (Nat × BitReader)
  | 0, _, _, _, _ => .error "VBR integer exceeded bit budget"
  | fuel + 1, br, width, shift, acc =>
    match br.readBits width with
    | .error e => .error e
    | .ok (piece, br') =>
      let payloadBits := width - 1
      let lowMask := (1 <<< payloadBits) - 1
      let cont := (piece >>> payloadBits) &&& 1
      let acc' := acc ||| ((piece &&& lowMask) <<< shift)
      if cont == 0 then
        .ok (acc', br')
      else
        BitReader.readVBRLoop fuel br' width (shift + payloadBits) acc'

/-- Read a variable-bit-rate unsigned integer with chunk width `width` (`width ≥ 2`). -/
def BitReader.readVBR (br : BitReader) (width : Nat) : Except String (Nat × BitReader) :=
  if width < 2 then
    .error s!"invalid VBR width {width}"
  else
    BitReader.readVBRLoop ((br.bitEnd - br.bitPos) / width + 1) br width 0 0

/-- Read a 6-bit VBR unsigned integer (`VBR6`). -/
def BitReader.readVBR6 (br : BitReader) : Except String (Nat × BitReader) :=
  br.readVBR 6

/-- Advance `bitPos` to the next 32-bit boundary (no-op if already aligned). -/
def BitReader.align32 (br : BitReader) : Except String BitReader :=
  let rem := br.bitPos % 32
  let next := if rem == 0 then br.bitPos else br.bitPos + (32 - rem)
  if next ≤ br.bitEnd ∧ br.bitEnd ≤ br.data.size * 8 then
    .ok { br with bitPos := next }
  else
    .error s!"unexpected EOF aligning to 32-bit boundary at bit {br.bitPos}/{br.bitEnd}"

/-! ## LLVM Bitstream Abbreviations -/

/-- Scalar operand encoding inside a `DEFINE_ABBREV` descriptor (non-array, non-blob). -/
inductive ScalarAbbrevOp where
  | literal (val : Nat)
  | fixed (width : Nat)
  | vbr (width : Nat)
  | char6
  deriving Repr, BEq, Inhabited

/-- Operand encoding inside a `DEFINE_ABBREV` descriptor (all 5 encodings + Literal). -/
inductive AbbrevOp where
  | scalar (op : ScalarAbbrevOp)
  | array (elem : ScalarAbbrevOp)
  | blob
  deriving Repr, BEq, Inhabited

/-- A complete abbreviation definition (operand 0 is the record code). -/
abbrev Abbrev := Array AbbrevOp

/-- Well-formedness predicate for scalar abbreviation operands. -/
def ScalarAbbrevOp.wf : ScalarAbbrevOp → Prop
  | .literal _ => True
  | .fixed w => w ≤ 64
  | .vbr w => 2 ≤ w
  | .char6 => True

/-- Well-formedness predicate for abbreviation operands. -/
def AbbrevOp.wf : AbbrevOp → Prop
  | .scalar op => op.wf
  | .array elem => elem.wf
  | .blob => True

/-- True iff `op` is a scalar (non-array, non-blob) operand. -/
def AbbrevOp.isScalar : AbbrevOp → Prop
  | .scalar _ => True
  | .array _ => False
  | .blob => False

/-- Well-formedness of an LLVM bitstream abbreviation:
non-empty, every operand has valid width, and `Array`/`Blob` appear only as the final operand. -/
def Abbrev.wf (ab : Abbrev) : Prop :=
  0 < ab.size ∧
  (∀ i (h : i < ab.size), (ab[i]).wf) ∧
  (∀ i (h : i + 1 < ab.size), (ab[i]).isScalar)

/-- Decode a 6-bit `Char6` code into its ASCII byte (`a-z`, `A-Z`, `0-9`, `.`, `_`). -/
def decodeChar6 (v : Nat) : UInt8 :=
  if v < 26 then (97 + v).toUInt8
  else if v < 52 then (65 + (v - 26)).toUInt8
  else if v < 62 then (48 + (v - 52)).toUInt8
  else if v == 62 then 46
  else 95

/-- Parse one scalar abbreviation operand descriptor from the bitstream. -/
def parseScalarAbbrevOp (br : BitReader) : Except String (ScalarAbbrevOp × BitReader) :=
  match br.readBits 1 with
  | .error e => .error e
  | .ok (isLit, br1) =>
    if isLit == 1 then
      match br1.readVBR 8 with
      | .error e => .error e
      | .ok (val, br2) => .ok (.literal val, br2)
    else
      match br1.readBits 3 with
      | .error e => .error e
      | .ok (enc, br2) =>
        if enc == 1 then -- FIXED
          match br2.readVBR 5 with
          | .error e => .error e
          | .ok (w, br3) =>
            if w ≤ 64 then .ok (.fixed w, br3)
            else .error s!"fixed abbreviation width {w} exceeds 64"
        else if enc == 2 then -- VBR
          match br2.readVBR 5 with
          | .error e => .error e
          | .ok (w, br3) =>
            if 2 ≤ w then .ok (.vbr w, br3)
            else .error s!"VBR abbreviation width {w} is less than 2"
        else if enc == 4 then -- CHAR6
          .ok (.char6, br2)
        else
          .error s!"invalid scalar abbreviation operand encoding {enc}"

/-- Structural loop reading `rem` remaining operand descriptors of a `DEFINE_ABBREV`. -/
def parseAbbrevOpsLoop : Nat → BitReader → Array AbbrevOp → Except String (Abbrev × BitReader)
  | 0, br, acc => .ok (acc, br)
  | rem + 1, br, acc =>
    match br.readBits 1 with
    | .error e => .error e
    | .ok (isLit, br1) =>
      if isLit == 1 then
        match br1.readVBR 8 with
        | .error e => .error e
        | .ok (val, br2) => parseAbbrevOpsLoop rem br2 (acc.push (.scalar (.literal val)))
      else
        match br1.readBits 3 with
        | .error e => .error e
        | .ok (enc, br2) =>
          if enc == 1 then -- FIXED
            match br2.readVBR 5 with
            | .error e => .error e
            | .ok (w, br3) =>
              if w ≤ 64 then parseAbbrevOpsLoop rem br3 (acc.push (.scalar (.fixed w)))
              else .error s!"fixed abbreviation width {w} exceeds 64"
          else if enc == 2 then -- VBR
            match br2.readVBR 5 with
            | .error e => .error e
            | .ok (w, br3) =>
              if 2 ≤ w then parseAbbrevOpsLoop rem br3 (acc.push (.scalar (.vbr w)))
              else .error s!"VBR abbreviation width {w} is less than 2"
          else if enc == 3 then -- ARRAY (consumes 1 following scalar descriptor; must be last)
            if rem == 1 then
              match parseScalarAbbrevOp br2 with
              | .error e => .error e
              | .ok (elem, br3) => .ok (acc.push (.array elem), br3)
            else
              .error s!"array abbreviation operand must be final (remaining={rem})"
          else if enc == 4 then -- CHAR6
            parseAbbrevOpsLoop rem br2 (acc.push (.scalar .char6))
          else if enc == 5 then -- BLOB (must be final operand)
            if rem == 0 then
              .ok (acc.push .blob, br2)
            else
              .error s!"blob abbreviation operand must be final (remaining={rem})"
          else
            .error s!"unknown abbreviation operand encoding {enc}"

/-- Parse a `DEFINE_ABBREV` descriptor from the bitstream. -/
def parseAbbrev (br : BitReader) : Except String (Abbrev × BitReader) :=
  match br.readVBR 5 with
  | .error e => .error e
  | .ok (numOps, br1) =>
    if numOps == 0 then
      .error "DEFINE_ABBREV with 0 operands"
    else
      parseAbbrevOpsLoop numOps br1 #[]

/-- Read one scalar operand value according to `op`. -/
def readScalarOp (br : BitReader) : ScalarAbbrevOp → Except String (Nat × BitReader)
  | .literal v => .ok (v, br)
  | .fixed w => br.readBits w
  | .vbr w => br.readVBR w
  | .char6 =>
    match br.readBits 6 with
    | .error e => .error e
    | .ok (v, br') => .ok ((decodeChar6 v).toNat, br')

/-- Structural loop reading `n` array elements of scalar operand type `elem`. -/
def readArrayElemsLoop : Nat → BitReader → ScalarAbbrevOp → Array Nat →
    Except String (Array Nat × BitReader)
  | 0, br, _, acc => .ok (acc, br)
  | n + 1, br, elem, acc =>
    match readScalarOp br elem with
    | .error e => .error e
    | .ok (v, br') => readArrayElemsLoop n br' elem (acc.push v)

/-- Read an abbreviated record's operands (`ops[idx..]`). -/
def readAbbrevRecordLoop (ops : Abbrev) (idx : Nat) (br : BitReader)
    (vals : Array Nat) (blob : Option ByteArray) :
    Except String (Array Nat × Option ByteArray × BitReader) :=
  if h : idx < ops.size then
    match ops[idx] with
    | .scalar sop =>
      match readScalarOp br sop with
      | .error e => .error e
      | .ok (v, br') => readAbbrevRecordLoop ops (idx + 1) br' (vals.push v) blob
    | .array elem =>
      match br.readVBR6 with
      | .error e => .error e
      | .ok (len, br1) =>
        match readArrayElemsLoop len br1 elem vals with
        | .error e => .error e
        | .ok (vals', br2) => readAbbrevRecordLoop ops (idx + 1) br2 vals' blob
    | .blob =>
      match br.readVBR6 with
      | .error e => .error e
      | .ok (len, br1) =>
        match br1.align32 with
        | .error e => .error e
        | .ok br2 =>
          let byteStart := br2.bitPos / 8
          let bitLen := len * 8
          if br2.bitPos + bitLen ≤ br2.bitEnd ∧ br2.bitEnd ≤ br2.data.size * 8 then
            let slice := br2.data.extract byteStart (byteStart + len)
            let br3 : BitReader := { br2 with bitPos := br2.bitPos + bitLen }
            match br3.align32 with
            | .error e => .error e
            | .ok br4 => readAbbrevRecordLoop ops (idx + 1) br4 vals (some slice)
          else
            .error s!"blob of {len} bytes extends past bitcode end"
  else
    .ok (vals, blob, br)
termination_by ops.size - idx

/-- Decode an abbreviated record using `ab`, returning `(code, operands, blob?, nextReader)`. -/
def readAbbrevRecord (br : BitReader) (ab : Abbrev) :
    Except String (Nat × Array Nat × Option ByteArray × BitReader) :=
  match readAbbrevRecordLoop ab 0 br #[] none with
  | .error e => .error e
  | .ok (vals, blob, br') =>
    if h : 0 < vals.size then
      .ok (vals[0], vals.extract 1 vals.size, blob, br')
    else
      .error "abbreviated record produced no record code"

/-- Structural loop reading `n` VBR6 operands of an unabbreviated record. -/
def readUnabbrevOpsLoop : Nat → BitReader → Array Nat → Except String (Array Nat × BitReader)
  | 0, br, acc => .ok (acc, br)
  | n + 1, br, acc =>
    match br.readVBR6 with
    | .error e => .error e
    | .ok (v, br') => readUnabbrevOpsLoop n br' (acc.push v)

/-- Decode an `UNABBREV_RECORD (3)`, returning `(code, operands, nextReader)`. -/
def readUnabbrevRecord (br : BitReader) : Except String (Nat × Array Nat × BitReader) :=
  match br.readVBR6 with
  | .error e => .error e
  | .ok (code, br1) =>
    match br1.readVBR6 with
    | .error e => .error e
    | .ok (numOps, br2) =>
      match readUnabbrevOpsLoop numOps br2 #[] with
      | .error e => .error e
      | .ok (ops, br3) => .ok (code, ops, br3)

/-! ## LLVM Bitcode Module Representation -/

/-- Decoded LLVM type entry from `TYPE_BLOCK_ID_NEW (17)`. -/
inductive BitcodeType where
  | void
  | half
  | bfloat
  | float
  | double
  | x86Fp80
  | fp128
  | ppcFp128
  | label
  | metadata
  | token
  | opaque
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

/-- Summary of a function declared or defined in the bitcode module. -/
structure BitcodeFunctionInfo where
  name : String
  typeId : Nat
  isProto : Bool
  numBasicBlocks : Nat
  numInstRecords : Nat
  deriving Repr, BEq, Inhabited

/-- Decoded LLVM Bitcode module metadata & structural counts. -/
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

/-! ## Block / Record State Machine -/

/-- Raw `MODULE_CODE_FUNCTION` record before string-table resolution. -/
structure RawFnDecl where
  strtabOff : Nat
  strtabSize : Nat
  typeId : Nat
  isProto : Bool
  deriving Inhabited

/-- Per-`FUNCTION_BLOCK` summary collected while scanning block 12. -/
structure FnBodySummary where
  numBasicBlocks : Nat
  numInstRecords : Nat
  deriving Inhabited

/-- Active block frame on the explicit decoder stack. -/
structure BlockFrame where
  blockId : Nat
  abbrevWidth : Nat
  localAbbrevs : Array Abbrev
  deriving Inhabited

/-- Mutable-free decoder state threaded through `decodeLoop`. -/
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

/-- Look up inherited `BLOCKINFO` abbreviations for `blockId`. -/
def lookupBlockInfo (bi : List (Nat × Array Abbrev)) (bid : Nat) : Array Abbrev :=
  match bi with
  | [] => #[]
  | (k, v) :: rest => if k == bid then v else lookupBlockInfo rest bid

/-- Append an abbreviation to `BLOCKINFO` for `targetBid`. -/
def addBlockInfoAbbrev (bi : List (Nat × Array Abbrev)) (targetBid : Nat) (ab : Abbrev) :
    List (Nat × Array Abbrev) :=
  match bi with
  | [] => [(targetBid, #[ab])]
  | (k, v) :: rest =>
    if k == targetBid then (k, v.push ab) :: rest
    else (k, v) :: addBlockInfoAbbrev rest targetBid ab

/-- Convert an array of byte-valued `Nat`s into a `String` (best-effort UTF-8 / ASCII). -/
def natsToString (ops : Array Nat) : String :=
  let bs := ops.foldl (fun (acc : ByteArray) v => acc.push v.toUInt8) (ByteArray.emptyWithCapacity ops.size)
  match String.fromUTF8? bs with
  | some s => s
  | none =>
    ops.foldl (fun (acc : String) v =>
      let b := v % 256
      if b < 128 then acc.push (Char.ofNat b) else acc) ""

/-- Extract a string from either a `Blob` operand or `Nat` character array. -/
def recordToString (ops : Array Nat) (blob : Option ByteArray) : String :=
  match blob with
  | some b =>
    match String.fromUTF8? b with
    | some s => s
    | none => ""
  | none => natsToString ops

/-- Decode one `TYPE_BLOCK_ID_NEW (17)` record into `BitcodeType`. -/
def decodeTypeRecord (code : Nat) (ops : Array Nat) (pendingName : String) : BitcodeType :=
  match code with
  | 2 => .void
  | 3 => .float
  | 4 => .double
  | 5 => .label
  | 6 => .opaque
  | 7 => .integer (ops[0]?.getD 0)
  | 8 => .pointer (ops[0]?.getD 0) (ops[1]?.getD 0)
  | 10 => .half
  | 11 => .array (ops[0]?.getD 0) (ops[1]?.getD 0)
  | 12 => .vector (ops[0]?.getD 0) (ops[1]?.getD 0)
  | 13 => .x86Fp80
  | 14 => .fp128
  | 15 => .ppcFp128
  | 16 => .metadata
  | 18 => .structAnon ((ops[0]?.getD 0) != 0) (ops.extract 1 ops.size)
  | 20 => .structNamed pendingName ((ops[0]?.getD 0) != 0) (ops.extract 1 ops.size)
  | 21 => .function ((ops[0]?.getD 0) != 0) (ops[1]?.getD 0) (ops.extract 2 ops.size)
  | 22 => .token
  | 23 => .bfloat
  | 25 => .opaquePointer (ops[0]?.getD 0)
  | other => .unknown other

/-- Process a decoded record `(code, ops, blob)` in block `blockId`. -/
def handleRecord (blockId : Nat) (code : Nat) (ops : Array Nat) (blob : Option ByteArray)
    (st : DecodeState) : DecodeState :=
  let st := { st with numTotalRecords := st.numTotalRecords + 1 }
  if blockId == 0 then -- BLOCKINFO_BLOCK
    if code == 1 then -- SETBID
      { st with curBlockInfoBid := ops[0]? }
    else st
  else if blockId == 13 then -- IDENTIFICATION_BLOCK
    if code == 1 then
      let s := recordToString ops blob
      if s.isEmpty then st else { st with producer := s }
    else st
  else if blockId == 8 then -- MODULE_BLOCK
    if code == 1 then -- MODULE_CODE_VERSION
      { st with moduleVersion := ops[0]?.getD 0 }
    else if code == 2 then -- MODULE_CODE_TRIPLE
      { st with triple := recordToString ops blob }
    else if code == 3 then -- MODULE_CODE_DATALAYOUT
      { st with datalayout := recordToString ops blob }
    else if code == 7 then -- MODULE_CODE_GLOBALVAR
      if st.moduleVersion ≥ 2 && ops.size ≥ 2 then
        { st with rawGlobals := st.rawGlobals.push (ops[0]?.getD 0, ops[1]?.getD 0) }
      else st
    else if code == 8 then -- MODULE_CODE_FUNCTION
      if st.moduleVersion ≥ 2 && ops.size ≥ 5 then
        let decl : RawFnDecl := {
          strtabOff := ops[0]?.getD 0
          strtabSize := ops[1]?.getD 0
          typeId := ops[2]?.getD 0
          isProto := (ops[4]?.getD 0) != 0
        }
        { st with rawFns := st.rawFns.push decl }
      else if ops.size ≥ 3 then
        let decl : RawFnDecl := {
          strtabOff := 0
          strtabSize := 0
          typeId := ops[0]?.getD 0
          isProto := (ops[2]?.getD 0) != 0
        }
        { st with rawFns := st.rawFns.push decl }
      else st
    else st
  else if blockId == 17 then -- TYPE_BLOCK_ID_NEW
    if code == 1 then -- TYPE_CODE_NUMENTRY
      st
    else if code == 19 then -- TYPE_CODE_STRUCT_NAME
      { st with pendingStructName := recordToString ops blob }
    else
      let ty := decodeTypeRecord code ops st.pendingStructName
      let nextName := if code == 20 then "" else st.pendingStructName
      { st with types := st.types.push ty, pendingStructName := nextName }
  else if blockId == 12 then -- FUNCTION_BLOCK
    if code == 1 then -- FUNC_CODE_DECLAREBLOCKS
      { st with curFnBlocks := ops[0]?.getD 0 }
    else
      { st with curFnInsts := st.curFnInsts + 1 }
  else if blockId == 14 then -- VALUE_SYMTAB_BLOCK
    if code == 1 || code == 2 then
      if ops.size > 1 then
        let s := natsToString (ops.extract 1 ops.size)
        if s.isEmpty then st else { st with vstSymbols := st.vstSymbols.push s }
      else st
    else if code == 3 then
      if st.moduleVersion < 2 && ops.size > 2 then
        let s := natsToString (ops.extract 2 ops.size)
        if s.isEmpty then st else { st with vstSymbols := st.vstSymbols.push s }
      else st
    else st
  else if blockId == 23 then -- STRTAB_BLOCK
    if code == 1 then
      match blob with
      | some b => { st with strtab := b }
      | none =>
        let bs := ops.foldl (fun (acc : ByteArray) v => acc.push v.toUInt8) ByteArray.empty
        { st with strtab := bs }
    else st
  else if blockId == 24 || blockId == 25 then -- SYMTAB_BLOCK / IRSYMTAB_BLOCK
    { st with hasSymtab := true }
  else
    st

/-- Tail-recursive, fuel-bounded LLVM bitstream decoder using an explicit block stack. -/
def decodeLoop : Nat → BitReader → List BlockFrame → DecodeState → Except String DecodeState
  | 0, br, stack, st =>
    if br.bitPos ≥ br.bitEnd && stack.isEmpty then
      .ok st
    else
      .error "bitcode bitstream decoder exceeded fuel"
  | fuel + 1, br, stack, st =>
    if br.bitPos ≥ br.bitEnd then
      if stack.isEmpty then
        .ok st
      else
        .error s!"bitcode stream ended inside unclosed block {stack.head!.blockId}"
    else
      let (curBid, abbrevW, localAbbrevs) := match stack with
        | [] => (999999, 2, #[])
        | f :: _ => (f.blockId, f.abbrevWidth, f.localAbbrevs)
      match br.readBits abbrevW with
      | .error e => .error e
      | .ok (aid, br1) =>
        if aid == 0 then -- END_BLOCK
          match stack with
          | [] => .error "unexpected END_BLOCK at top level"
          | f :: rest =>
            match br1.align32 with
            | .error e => .error e
            | .ok br2 =>
              let st' :=
                if f.blockId == 12 then
                  { st with
                    fnBodies := st.fnBodies.push {
                      numBasicBlocks := st.curFnBlocks
                      numInstRecords := st.curFnInsts
                    }
                    curFnBlocks := 0
                    curFnInsts := 0 }
                else if f.blockId == 0 then
                  { st with curBlockInfoBid := none }
                else st
              decodeLoop fuel br2 rest st'
        else if aid == 1 then -- ENTER_SUBBLOCK
          match br1.readVBR 8 with
          | .error e => .error e
          | .ok (subBid, br2) =>
            match br2.readVBR 4 with
            | .error e => .error e
            | .ok (subAw, br3) =>
              if subAw < 2 then
                .error s!"invalid subblock abbrev width {subAw} in block {subBid}"
              else
                match br3.align32 with
                | .error e => .error e
                | .ok br4 =>
                  match br4.readBits 32 with
                  | .error e => .error e
                  | .ok (_blockWords, br5) =>
                    let inherited := lookupBlockInfo st.blockInfo subBid
                    let frame : BlockFrame := {
                      blockId := subBid
                      abbrevWidth := subAw
                      localAbbrevs := inherited
                    }
                    let st' := {
                      st with
                      numBlocks := st.numBlocks + 1
                      curFnBlocks := if subBid == 12 then 0 else st.curFnBlocks
                      curFnInsts := if subBid == 12 then 0 else st.curFnInsts
                    }
                    decodeLoop fuel br5 (frame :: stack) st'
        else if aid == 2 then -- DEFINE_ABBREV
          match parseAbbrev br1 with
          | .error e => .error e
          | .ok (ab, br2) =>
            match stack with
            | [] => .error "DEFINE_ABBREV outside any block"
            | f :: rest =>
              if f.blockId == 0 then
                match st.curBlockInfoBid with
                | some targetBid =>
                  let st' := { st with blockInfo := addBlockInfoAbbrev st.blockInfo targetBid ab }
                  decodeLoop fuel br2 stack st'
                | none =>
                  let f' := { f with localAbbrevs := f.localAbbrevs.push ab }
                  decodeLoop fuel br2 (f' :: rest) st
              else
                let f' := { f with localAbbrevs := f.localAbbrevs.push ab }
                decodeLoop fuel br2 (f' :: rest) st
        else if aid == 3 then -- UNABBREV_RECORD
          match readUnabbrevRecord br1 with
          | .error e => .error e
          | .ok (code, ops, br2) =>
            let st' := handleRecord curBid code ops none st
            decodeLoop fuel br2 stack st'
        else -- Abbreviated record (id >= 4)
          let idx := aid - 4
          if h : idx < localAbbrevs.size then
            match readAbbrevRecord br1 localAbbrevs[idx] with
            | .error e => .error e
            | .ok (code, ops, blob, br2) =>
              let st' := handleRecord curBid code ops blob st
              decodeLoop fuel br2 stack st'
          else
            .error s!"undefined abbreviation id {aid} in block {curBid} (have {localAbbrevs.size})"

/-- Slice a string from `strtab` at `[off, off + sz)`. -/
def extractStrtab (strtab : ByteArray) (off sz : Nat) : String :=
  if sz == 0 || off + sz > strtab.size then ""
  else
    match String.fromUTF8? (strtab.extract off (off + sz)) with
    | some s => s
    | none => ""

/-- Push `s` into `arr` if non-empty and not already present. -/
def pushUniqueNonEmpty (arr : Array String) (s : String) : Array String :=
  if s.isEmpty || arr.contains s then arr else arr.push s

/-- Build the finalized `BitcodeModule` from the decoded stream state. -/
def finalizeModule (wrapped : Bool) (wrapper : Option BitcodeWrapper) (st : DecodeState) :
    BitcodeModule :=
  let (fnInfos, _) := st.rawFns.foldl (fun (acc : Array BitcodeFunctionInfo × Nat) decl =>
    let (out, bodyIdx) := acc
    let name :=
      if st.moduleVersion ≥ 2 then extractStrtab st.strtab decl.strtabOff decl.strtabSize
      else ""
    let (blocks, insts, nextIdx) :=
      if !decl.isProto then
        match st.fnBodies[bodyIdx]? with
        | some b => (b.numBasicBlocks, b.numInstRecords, bodyIdx + 1)
        | none => (0, 0, bodyIdx + 1)
      else
        (0, 0, bodyIdx)
    let info : BitcodeFunctionInfo := {
      name := name
      typeId := decl.typeId
      isProto := decl.isProto
      numBasicBlocks := blocks
      numInstRecords := insts
    }
    (out.push info, nextIdx)) (#[], 0)
  let syms := fnInfos.foldl (fun acc fi => pushUniqueNonEmpty acc fi.name) #[]
  let syms := st.rawGlobals.foldl (fun acc (off, sz) =>
    pushUniqueNonEmpty acc (extractStrtab st.strtab off sz)) syms
  let syms := st.vstSymbols.foldl pushUniqueNonEmpty syms
  let totalBBs := st.fnBodies.foldl (fun acc b => acc + b.numBasicBlocks) 0
  let totalInsts := st.fnBodies.foldl (fun acc b => acc + b.numInstRecords) 0
  {
    wrapped := wrapped
    wrapper := wrapper
    moduleVersion := st.moduleVersion
    producer := st.producer
    triple := st.triple
    datalayout := st.datalayout
    types := st.types
    numTypes := st.types.size
    functionDecls := fnInfos
    numFunctions := fnInfos.size
    numFunctionBlocks := st.fnBodies.size
    numBasicBlocks := totalBBs
    numInstRecords := totalInsts
    numTotalRecords := st.numTotalRecords
    numBlocks := st.numBlocks
    symbols := syms
    strtabSize := st.strtab.size
    hasSymtab := st.hasSymtab
  }

/-- Decode raw (`BC\xC0\xDE`) or wrapped (`0x0B17C0DE`) LLVM Bitcode into a `BitcodeModule`. -/
def decode (bytes : ByteArray) : Except String BitcodeModule :=
  match unwrapBitcode bytes with
  | .error e => .error e
  | .ok (inner, wrapper) =>
    let br := BitReader.ofBytes inner 32
    let fuel := br.bitEnd - br.bitPos + 1
    match decodeLoop fuel br [] {} with
    | .error e => .error e
    | .ok st => .ok (finalizeModule wrapper.isSome wrapper st)

/-- Alias for `decode`. -/
abbrev decodeBitcode := decode

/-! ## Proved Invariants & Soundness Theorems -/

/-- `unwrapBitcode` succeeds only when `bytes` has valid raw or wrapper magic, and always
yields an inner slice with raw `BC\xC0\xDE` magic. -/
theorem unwrapBitcode_magic_ok (bytes : ByteArray) (inner : ByteArray)
    (wrapper : Option BitcodeWrapper)
    (h : unwrapBitcode bytes = .ok (inner, wrapper)) :
    hasRawMagic inner = true ∧ (hasRawMagic bytes = true ∨ hasWrapperMagic bytes = true) := by
  unfold unwrapBitcode at h
  split at h
  · rename_i hraw
    injection h with hpair
    injection hpair with hinner _
    subst hinner
    exact ⟨hraw, Or.inl hraw⟩
  · split at h
    · rename_i _ hwrap
      dsimp +zetaHave only at h
      split at h
      · cases h
      · split at h
        · rename_i hinnerRaw
          injection h with hpair
          injection hpair with hinner _
          subst hinner
          exact ⟨hinnerRaw, Or.inr hwrap⟩
        · cases h
    · cases h

/-- Any successfully decoded `BitcodeModule` came from bytes with valid `BC\xC0\xDE`
or `0x0B17C0DE` bitcode wrapper magic. -/
theorem decodeBitcode_magic_ok (bytes : ByteArray) (m : BitcodeModule)
    (h : decode bytes = .ok m) :
    hasRawMagic bytes = true ∨ hasWrapperMagic bytes = true := by
  unfold decode at h
  cases hu : unwrapBitcode bytes with
  | error e => simp [hu] at h
  | ok pair =>
    rcases pair with ⟨inner, wrapper⟩
    exact (unwrapBitcode_magic_ok bytes inner wrapper hu).2

/-- `BitReader.readBits` preserves `bitPos ≤ bitEnd ≤ data.size * 8` and advances by exactly `n`. -/
theorem BitReader.pos_le_end (br : BitReader) (n : Nat) (val : Nat) (br' : BitReader)
    (h : br.readBits n = .ok (val, br')) :
    br'.bitPos = br.bitPos + n ∧
    br'.bitPos ≤ br'.bitEnd ∧
    br'.bitEnd = br.bitEnd ∧
    br'.data = br.data ∧
    br'.bitEnd ≤ br'.data.size * 8 := by
  unfold BitReader.readBits at h
  split at h
  · rename_i hcond
    dsimp +zetaHave only at h
    injection h with hpair
    injection hpair with _ hbr
    subst hbr
    exact ⟨rfl, hcond.1, rfl, rfl, hcond.2⟩
  · cases h

/-- `BitReader.align32` preserves `bitPos ≤ bitEnd ≤ data.size * 8` and never moves backwards. -/
theorem BitReader.align32_pos_le_end (br : BitReader) (br' : BitReader)
    (h : br.align32 = .ok br') :
    br.bitPos ≤ br'.bitPos ∧ br'.bitPos ≤ br'.bitEnd ∧
    br'.bitEnd = br.bitEnd ∧ br'.bitEnd ≤ br'.data.size * 8 := by
  unfold BitReader.align32 at h
  dsimp +zetaHave only at h
  split at h
  · split at h
    · rename_i _ hcond
      injection h with hbr
      subst hbr
      exact ⟨Nat.le_refl _, hcond.1, rfl, hcond.2⟩
    · cases h
  · split at h
    · rename_i _ hcond
      injection h with hbr
      subst hbr
      exact ⟨Nat.le_add_right _ _, hcond.1, rfl, hcond.2⟩
    · cases h

private theorem readVBRLoop_monotone (fuel : Nat) (br : BitReader) (width shift acc val : Nat)
    (br' : BitReader)
    (h : BitReader.readVBRLoop fuel br width shift acc = .ok (val, br')) :
    br.bitPos + width ≤ br'.bitPos ∧ br'.bitPos ≤ br'.bitEnd ∧
    br'.bitEnd = br.bitEnd ∧ br'.data = br.data ∧ br'.bitEnd ≤ br'.data.size * 8 := by
  induction fuel generalizing br shift acc with
  | zero =>
    simp [BitReader.readVBRLoop] at h
  | succ k ih =>
    simp only [BitReader.readVBRLoop] at h
    cases hr : br.readBits width with
    | error e => simp [hr] at h
    | ok pair =>
      rcases pair with ⟨piece, br1⟩
      simp only [hr] at h
      have h1 := BitReader.pos_le_end br width piece br1 hr
      split at h
      · injection h with hpair
        injection hpair with _ hbr
        subst hbr
        exact ⟨by omega, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩
      · have h2 := ih br1 (shift + (width - 1)) _ h
        exact ⟨by omega, h2.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2⟩

private theorem readVBRLoop_no_fuel_exhaustion (fuel : Nat) (br : BitReader)
    (width shift acc : Nat)
    (hw : 2 ≤ width)
    (hfuel : (br.bitEnd - br.bitPos) / width + 1 ≤ fuel) :
    BitReader.readVBRLoop fuel br width shift acc ≠ .error "VBR integer exceeded bit budget" := by
  induction fuel generalizing br shift acc with
  | zero => exact False.elim (Nat.not_succ_le_zero _ hfuel)
  | succ k ih =>
    simp only [BitReader.readVBRLoop]
    cases hr : br.readBits width with
    | error e =>
      unfold BitReader.readBits at hr
      split at hr
      · cases hr
      · injection hr with he
        intro hEq
        injection hEq with hMsg
        rw [hMsg] at he
        have hhead := congrArg (fun s : String => s.toList.head?) he
        simp only [toString, String.toList_append, List.append_assoc] at hhead
        cases hhead
    | ok pair =>
      rcases pair with ⟨piece, br1⟩
      dsimp only
      have h1 := BitReader.pos_le_end br width piece br1 hr
      split
      · intro hEq; cases hEq
      · apply ih br1 (shift + (width - 1)) _
        have hstep : (br1.bitEnd - br1.bitPos) / width + 1 ≤ (br.bitEnd - br.bitPos) / width := by
          rw [h1.2.2.1, h1.1]
          have hle : br.bitPos + width ≤ br.bitEnd := by rw [← h1.2.2.1, ← h1.1]; exact h1.2.1
          have hsub : br.bitEnd - br.bitPos = (br.bitEnd - (br.bitPos + width)) + width := by omega
          rw [hsub, Nat.add_div_right _ (by omega)]
          exact Nat.le_refl _
        omega

/-- `BitReader.readVBR` always terminates within its bit-budget fuel (never spuriously exhausts
fuel for `width ≥ 2`), and whenever it succeeds it strictly advances `bitPos` by at least
`width` bits while preserving `bitPos ≤ bitEnd`. -/
theorem bitReader_vbr_terminates (br : BitReader) (width : Nat) (hw : 2 ≤ width) :
    br.readVBR width ≠ .error "VBR integer exceeded bit budget" ∧
    (∀ val br', br.readVBR width = .ok (val, br') →
      br.bitPos + width ≤ br'.bitPos ∧ br'.bitPos ≤ br'.bitEnd ∧ br'.bitEnd = br.bitEnd) := by
  have hnotlt : ¬ (width < 2) := by omega
  constructor
  · unfold BitReader.readVBR
    simp only [hnotlt, ↓reduceIte]
    exact readVBRLoop_no_fuel_exhaustion _ br width 0 0 hw (Nat.le_refl _)
  · intro val br' h
    unfold BitReader.readVBR at h
    simp only [hnotlt, ↓reduceIte] at h
    have hm := readVBRLoop_monotone _ br width 0 0 val br' h
    exact ⟨hm.1, hm.2.1, hm.2.2.1⟩

private theorem parseScalarAbbrevOp_sound (br : BitReader) (op : ScalarAbbrevOp) (br' : BitReader)
    (h : parseScalarAbbrevOp br = .ok (op, br')) :
    op.wf ∧ br.bitPos ≤ br'.bitPos ∧ br'.bitPos ≤ br'.bitEnd ∧ br'.bitEnd = br.bitEnd := by
  unfold parseScalarAbbrevOp at h
  cases h1 : br.readBits 1 with
  | error e => simp [h1] at h
  | ok p1 =>
    rcases p1 with ⟨isLit, br1⟩
    simp only [h1] at h
    have hb1 := BitReader.pos_le_end br 1 isLit br1 h1
    split at h
    · cases h2 : br1.readVBR 8 with
      | error e => simp [h2] at h
      | ok p2 =>
        rcases p2 with ⟨val, br2⟩
        simp only [h2] at h
        injection h with hpair
        injection hpair with hop hbr
        subst hop; subst hbr
        have hb2 := (bitReader_vbr_terminates br1 8 (by omega)).2 val br2 h2
        exact ⟨trivial, by omega, hb2.2.1, hb2.2.2.trans hb1.2.2.1⟩
    · cases h2 : br1.readBits 3 with
      | error e => simp [h2] at h
      | ok p2 =>
        rcases p2 with ⟨enc, br2⟩
        simp only [h2] at h
        have hb2 := BitReader.pos_le_end br1 3 enc br2 h2
        split at h
        · cases h3 : br2.readVBR 5 with
          | error e => simp [h3] at h
          | ok p3 =>
            rcases p3 with ⟨w, br3⟩
            simp only [h3] at h
            split at h
            · rename_i hw
              injection h with hpair
              injection hpair with hop hbr
              subst hop; subst hbr
              have hb3 := (bitReader_vbr_terminates br2 5 (by omega)).2 w br3 h3
              exact ⟨hw, by omega, hb3.2.1, hb3.2.2.trans (hb2.2.2.1.trans hb1.2.2.1)⟩
            · cases h
        · split at h
          · cases h3 : br2.readVBR 5 with
            | error e => simp [h3] at h
            | ok p3 =>
              rcases p3 with ⟨w, br3⟩
              simp only [h3] at h
              split at h
              · rename_i hw
                injection h with hpair
                injection hpair with hop hbr
                subst hop; subst hbr
                have hb3 := (bitReader_vbr_terminates br2 5 (by omega)).2 w br3 h3
                exact ⟨hw, by omega, hb3.2.1, hb3.2.2.trans (hb2.2.2.1.trans hb1.2.2.1)⟩
              · cases h
          · split at h
            · injection h with hpair
              injection hpair with hop hbr
              subst hop; subst hbr
              exact ⟨trivial, by omega, hb2.2.1, hb2.2.2.1.trans hb1.2.2.1⟩
            · cases h

private theorem array_push_wf_all (acc : Array AbbrevOp) (op : AbbrevOp)
    (hacc : ∀ i (hi : i < acc.size), (acc[i]).wf)
    (hop : op.wf) :
    ∀ i (hi : i < (acc.push op).size), ((acc.push op)[i]).wf := by
  intro i hi
  rw [Array.size_push] at hi
  rw [Array.getElem_push]
  split
  · rename_i hlt; exact hacc i hlt
  · exact hop

private theorem array_push_scalar_all (acc : Array AbbrevOp) (op : AbbrevOp)
    (hacc : ∀ i (hi : i < acc.size), (acc[i]).isScalar)
    (hop : op.isScalar) :
    ∀ i (hi : i < (acc.push op).size), ((acc.push op)[i]).isScalar := by
  intro i hi
  rw [Array.size_push] at hi
  rw [Array.getElem_push]
  split
  · rename_i hlt; exact hacc i hlt
  · exact hop

private theorem array_push_init_scalar (acc : Array AbbrevOp) (op : AbbrevOp)
    (hacc : ∀ i (hi : i < acc.size), (acc[i]).isScalar) :
    ∀ i (hi : i + 1 < (acc.push op).size), ((acc.push op)[i]).isScalar := by
  intro i hi
  rw [Array.size_push] at hi
  have hlt : i < acc.size := by omega
  rw [Array.getElem_push_lt hlt]
  exact hacc i hlt

private theorem parseAbbrevOpsLoop_sound (rem : Nat) (br : BitReader) (acc : Array AbbrevOp)
    (ab : Abbrev) (br' : BitReader)
    (hbr : br.bitPos ≤ br.bitEnd)
    (hsize : 0 < acc.size ∨ 0 < rem)
    (hwf : ∀ i (hi : i < acc.size), (acc[i]).wf)
    (hscal : ∀ i (hi : i < acc.size), (acc[i]).isScalar)
    (h : parseAbbrevOpsLoop rem br acc = .ok (ab, br')) :
    ab.wf ∧ br.bitPos ≤ br'.bitPos ∧ br'.bitPos ≤ br'.bitEnd ∧ br'.bitEnd = br.bitEnd := by
  induction rem generalizing br acc with
  | zero =>
    simp only [parseAbbrevOpsLoop, Except.ok.injEq] at h
    injection h with hab hbrEq
    subst hab; subst hbrEq
    have hpos : 0 < acc.size := by rcases hsize with h1 | h2; exact h1; omega
    refine ⟨⟨hpos, hwf, ?_⟩, Nat.le_refl _, hbr, rfl⟩
    intro i hi
    exact hscal i (by omega)
  | succ k ih =>
    simp only [parseAbbrevOpsLoop] at h
    cases h1 : br.readBits 1 with
    | error e => simp [h1] at h
    | ok p1 =>
      rcases p1 with ⟨isLit, br1⟩
      simp only [h1] at h
      have hb1 := BitReader.pos_le_end br 1 isLit br1 h1
      split at h
      · cases h2 : br1.readVBR 8 with
        | error e => simp [h2] at h
        | ok p2 =>
          rcases p2 with ⟨val, br2⟩
          simp only [h2] at h
          have hb2 := (bitReader_vbr_terminates br1 8 (by omega)).2 val br2 h2
          have hres := ih br2 (acc.push (.scalar (.literal val))) hb2.2.1
            (Or.inl (by simp))
            (array_push_wf_all acc (.scalar (.literal val)) hwf trivial)
            (array_push_scalar_all acc (.scalar (.literal val)) hscal trivial)
            h
          exact ⟨hres.1, by omega, hres.2.2.1, hres.2.2.2.trans (hb2.2.2.trans hb1.2.2.1)⟩
      · cases h2 : br1.readBits 3 with
        | error e => simp [h2] at h
        | ok p2 =>
          rcases p2 with ⟨enc, br2⟩
          simp only [h2] at h
          have hb2 := BitReader.pos_le_end br1 3 enc br2 h2
          split at h
          · -- FIXED
            cases h3 : br2.readVBR 5 with
            | error e => simp [h3] at h
            | ok p3 =>
              rcases p3 with ⟨w, br3⟩
              simp only [h3] at h
              split at h
              · rename_i hw
                have hb3 := (bitReader_vbr_terminates br2 5 (by omega)).2 w br3 h3
                have hres := ih br3 (acc.push (.scalar (.fixed w))) hb3.2.1
                  (Or.inl (by simp))
                  (array_push_wf_all acc (.scalar (.fixed w)) hwf hw)
                  (array_push_scalar_all acc (.scalar (.fixed w)) hscal trivial)
                  h
                exact ⟨hres.1, by omega, hres.2.2.1,
                  hres.2.2.2.trans (hb3.2.2.trans (hb2.2.2.1.trans hb1.2.2.1))⟩
              · cases h
          · split at h
            · -- VBR
              cases h3 : br2.readVBR 5 with
              | error e => simp [h3] at h
              | ok p3 =>
                rcases p3 with ⟨w, br3⟩
                simp only [h3] at h
                split at h
                · rename_i hw
                  have hb3 := (bitReader_vbr_terminates br2 5 (by omega)).2 w br3 h3
                  have hres := ih br3 (acc.push (.scalar (.vbr w))) hb3.2.1
                    (Or.inl (by simp))
                    (array_push_wf_all acc (.scalar (.vbr w)) hwf hw)
                    (array_push_scalar_all acc (.scalar (.vbr w)) hscal trivial)
                    h
                  exact ⟨hres.1, by omega, hres.2.2.1,
                    hres.2.2.2.trans (hb3.2.2.trans (hb2.2.2.1.trans hb1.2.2.1))⟩
                · cases h
            · split at h
              · -- ARRAY
                split at h
                · cases h3 : parseScalarAbbrevOp br2 with
                  | error e => simp [h3] at h
                  | ok p3 =>
                    rcases p3 with ⟨elem, br3⟩
                    simp only [h3] at h
                    injection h with hpair
                    injection hpair with hab hbrEq
                    subst hab; subst hbrEq
                    have hb3 := parseScalarAbbrevOp_sound br2 elem br3 h3
                    refine ⟨⟨by simp, array_push_wf_all acc (.array elem) hwf hb3.1,
                      array_push_init_scalar acc (.array elem) hscal⟩,
                      by omega, hb3.2.2.1, hb3.2.2.2.trans (hb2.2.2.1.trans hb1.2.2.1)⟩
                · cases h
              · split at h
                · -- CHAR6
                  have hres := ih br2 (acc.push (.scalar .char6)) hb2.2.1
                    (Or.inl (by simp))
                    (array_push_wf_all acc (.scalar .char6) hwf trivial)
                    (array_push_scalar_all acc (.scalar .char6) hscal trivial)
                    h
                  exact ⟨hres.1, by omega, hres.2.2.1,
                    hres.2.2.2.trans (hb2.2.2.1.trans hb1.2.2.1)⟩
                · split at h
                  · -- BLOB
                    split at h
                    · injection h with hpair
                      injection hpair with hab hbrEq
                      subst hab; subst hbrEq
                      refine ⟨⟨by simp, array_push_wf_all acc .blob hwf trivial,
                        array_push_init_scalar acc .blob hscal⟩,
                        by omega, hb2.2.1, hb2.2.2.1.trans hb1.2.2.1⟩
                    · cases h
                  · cases h

/-- Any abbreviation decoded by `parseAbbrev` is well-formed (`Abbrev.wf`: non-empty,
all operand widths valid, `Array`/`Blob` only in final position) and advances `BitReader`
monotonically within `bitEnd`. -/
theorem parseAbbrev_sound (br : BitReader) (ab : Abbrev) (br' : BitReader)
    (h : parseAbbrev br = .ok (ab, br')) :
    ab.wf ∧ br.bitPos ≤ br'.bitPos ∧ br'.bitPos ≤ br'.bitEnd := by
  unfold parseAbbrev at h
  cases h1 : br.readVBR 5 with
  | error e => simp [h1] at h
  | ok p1 =>
    rcases p1 with ⟨numOps, br1⟩
    simp only [h1] at h
    have hb1 := (bitReader_vbr_terminates br 5 (by omega)).2 numOps br1 h1
    split at h
    · cases h
    · rename_i hne
      have hpos : 0 < numOps := by
        cases numOps with
        | zero => simp at hne
        | succ _ => omega
      have hres := parseAbbrevOpsLoop_sound numOps br1 #[] ab br' hb1.2.1
        (Or.inr hpos) (by intro i hi; simp at hi) (by intro i hi; simp at hi) h
      exact ⟨hres.1, by omega, hres.2.2.1⟩

end AIRLean.IR.Bitcode
