import AIRLean.IR.Bitcode
import AIRLean.IR.Syntax

/-!
# Direct Binary LLVM Bitcode → `AIRLean.IR.Module` Lifter (`IR/BitcodeLift.lean`)

Layered directly on `AIRLean.IR.Bitcode` (`BitReader`, `BitcodeType`, `BitcodeModule`,
`unwrapBitcode`, `parseAbbrev`, `readAbbrevRecord`, `readUnabbrevRecord`), this module provides a
total, fuel-bounded (zero `partial def`), strictly fail-closed binary LLVM Bitcode lifter producing
`AIRLean.IR.Module`.

## Headline Theorems
* `liftType_total_sound`
* `liftBitcode_failClosed_unknownOp`
* `liftBitcode_deterministic`
-/

namespace AIRLean.IR.BitcodeLift

open AIRLean.IR
open AIRLean.IR.Bitcode

/-! ## LLVM Bitcode Constants & Opcode Tables -/

/-- Decode an LLVM signed-VBR integer (bit 0 = sign bit: `0` → `+v`, `1` → `-v`, special `1` → min). -/
def decodeSignedVBR (raw : Nat) : Int :=
  if (raw &&& 1) == 0 then Int.ofNat (raw >>> 1)
  else if raw == 1 then -(Int.ofNat (1 <<< 63))
  else -(Int.ofNat (raw >>> 1))

private def floatBinOps : Array BinOp := #[.fadd, .fsub, .fmul, .fdiv, .frem]

private def intBinOps : Array BinOp :=
  #[.add, .sub, .mul, .udiv, .sdiv, .urem, .srem, .shl, .lshr, .ashr, .and, .or, .xor]

private def castOps : Array CastOp :=
  #[.trunc, .zext, .sext, .fptoui, .fptosi, .uitofp, .sitofp,
    .fptrunc, .fpext, .ptrtoint, .inttoptr, .bitcast, .addrspacecast]

private def fcmpPreds : Array FCmp :=
  #[.false, .oeq, .ogt, .oge, .olt, .ole, .one, .ord,
    .uno, .ueq, .ugt, .uge, .ult, .ule, .une, .true]

private def icmpPreds : Array ICmp :=
  #[.eq, .ne, .ugt, .uge, .ult, .ule, .sgt, .sge, .slt, .sle]

private def lookupCode {α : Type} (tbl : Array α) (idx : Nat) (label : String) (raw : Nat) :
    Except String α :=
  match tbl[idx]? with
  | some v => .ok v
  | none => .error s!"unknown {label} {raw}"

/-- Map an LLVM bitcode binary opcode code (plus floating-point flag) to `AIRLean.IR.BinOp`. -/
def decodeBinOp (isFloat : Bool) (opc : Nat) : Except String BinOp :=
  if isFloat then lookupCode floatBinOps opc "floating-point binop opcode" opc
  else lookupCode intBinOps opc "integer binop opcode" opc

/-- Map an LLVM bitcode cast opcode code to `AIRLean.IR.CastOp`. -/
def decodeCastOp (opc : Nat) : Except String CastOp :=
  lookupCode castOps opc "cast opcode" opc

/-- Map an LLVM `FCmp` predicate code (`0..15`) to `AIRLean.IR.FCmp`. -/
def decodeFCmpPred (pred : Nat) : Except String FCmp :=
  lookupCode fcmpPreds pred "fcmp predicate" pred

/-- Map an LLVM `ICmp` predicate code (`32..41`) to `AIRLean.IR.ICmp`. -/
def decodeICmpPred (pred : Nat) : Except String ICmp :=
  if pred ≥ 32 then lookupCode icmpPreds (pred - 32) "icmp predicate" pred
  else .error s!"unknown icmp predicate {pred}"

/-- Predicate recognizing a floating-point `IR.Ty` (or vector of floats). -/
def isFloatTy : Ty → Bool
  | .float _ | .vec _ (.float _) => true
  | _ => false

/-- Supported `FUNC_CODE_INST_*` record codes in `FUNCTION_BLOCK (12)`. -/
def isSupportedInstCode : Nat → Bool
  | 1 | 2 | 3 | 4 | 5 | 10 | 11 | 16 | 19 | 20 | 24 | 28 | 29 | 34 | 43 | 44 => true
  | _ => false

/-! ## Total Fuel-Bounded Type Resolution (`BitcodeType → AIRLean.IR.Ty`) -/

/-- Lift a list of type IDs using `liftOne` in order, failing closed on the first error. -/
def liftTypeIdList (liftOne : Nat → Except String Ty) (tids : List Nat) : Except String (List Ty) :=
  tids.mapM liftOne

/-- Total, fuel-bounded conversion from a `BitcodeType` table entry `types[tid]` to `AIRLean.IR.Ty`.
Fails closed on out-of-bounds type IDs, unsupported/unknown bitcode types, or fuel exhaustion. -/
def liftType (types : Array BitcodeType) (tid : Nat) : Nat → Except String Ty
  | 0 => .error s!"type resolution exceeded fuel for type id {tid}"
  | fuel + 1 =>
    if h : tid < types.size then
      match types[tid] with
      | .void => .ok .void
      | .half => .ok (.float .half)
      | .bfloat => .ok (.float .bfloat)
      | .float => .ok (.float .float)
      | .double => .ok (.float .double)
      | .label => .ok .label
      | .metadata => .ok .metadata
      | .integer bits =>
        if bits == 0 then .error s!"invalid 0-bit integer type at id {tid}" else .ok (.int bits)
      | .pointer pointee aspace => do .ok (.ptr (← liftType types pointee fuel) aspace)
      | .opaquePointer aspace => .ok (.ptr (.int 8) aspace)
      | .array n elemTy => do .ok (.arr n (← liftType types elemTy fuel))
      | .vector n elemTy => do .ok (.vec n (← liftType types elemTy fuel))
      | .structAnon isPacked fields => do
        .ok (.struct (← liftTypeIdList (fun fid => liftType types fid fuel) fields.toList) isPacked)
      | .structNamed name _ _ =>
        if name.isEmpty then .error s!"unnamed structNamed entry at type id {tid}"
        else .ok (.named name)
      | .function isVarArg retTy paramTys => do
        let rty ← liftType types retTy fuel
        let ptys ← liftTypeIdList (fun pid => liftType types pid fuel) paramTys.toList
        .ok (.func rty ptys isVarArg)
      | .x86Fp80 => .error s!"unsupported bitcode type x86_fp80 at id {tid}"
      | .fp128 => .error s!"unsupported bitcode type fp128 at id {tid}"
      | .ppcFp128 => .error s!"unsupported bitcode type ppc_fp128 at id {tid}"
      | .token => .error s!"unsupported bitcode type token at id {tid}"
      | .opaque => .error s!"unsupported opaque bitcode type at id {tid}"
      | .unknown code => .error s!"unknown bitcode type record code {code} at id {tid}"
    else
      .error s!"type id {tid} out of bounds (table size {types.size})"

/-- Predicate stating that a `BitcodeType` is supported by the AIR lifter. -/
def isSupportedBitcodeType : BitcodeType → Prop
  | .void | .half | .bfloat | .float | .double | .label | .metadata
  | .integer _ | .pointer _ _ | .opaquePointer _ | .array _ _ | .vector _ _
  | .structAnon _ _ | .structNamed _ _ _ | .function _ _ _ => True
  | .x86Fp80 | .fp128 | .ppcFp128 | .token | .opaque | .unknown _ => False

/-- **Theorem `liftType_total_sound`**: whenever `liftType types tid fuel` succeeds with `.ok ty`,
`tid` is strictly in-bounds (`tid < types.size`), `types[tid]` is a supported AIR `BitcodeType`
(never `.unknown _`), and `fuel > 0`. -/
theorem liftType_total_sound (types : Array BitcodeType) (tid fuel : Nat) (ty : Ty)
    (h : liftType types tid fuel = .ok ty) :
    ∃ (hlt : tid < types.size), isSupportedBitcodeType (types[tid]'hlt) ∧ 0 < fuel := by
  cases fuel with
  | zero => simp [liftType] at h
  | succ f =>
    unfold liftType at h
    split at h
    · rename_i hlt
      refine ⟨hlt, ?_, Nat.zero_lt_succ f⟩
      cases ht : types[tid] with
      | void | half | bfloat | float | double | label | metadata
      | integer _ | pointer _ _ | opaquePointer _ | array _ _ | vector _ _
      | structAnon _ _ | structNamed _ _ _ | function _ _ _ => trivial
      | x86Fp80 | fp128 | ppcFp128 | token | unknown _ | «opaque» => simp [ht] at h
    · cases h

/-! ## `CONSTANTS_BLOCK (11)` Decoding -/

/-- Decoded constant entry with its lifted `IR.Ty` and `IR.Value`. -/
structure LiftedConst where
  ty : Ty
  val : Value
  deriving Repr, Inhabited

/-- Decode a single `CONSTANTS_BLOCK (11)` record given the active type `curTy`.
Returns `(nextCurTy, optionalNewConst)`. Strictly fail-closed on unknown constant codes. -/
def decodeConstantRecord (types : Array BitcodeType) (typeFuel : Nat)
    (curTy : Option Ty) (code : Nat) (ops : Array Nat) :
    Except String (Option Ty × Option LiftedConst) :=
  let withTy (tag : String) (f : Ty → Except String Value) :
      Except String (Option Ty × Option LiftedConst) := do
    let some ty := curTy | .error s!"{tag} without active CST_CODE_SETTYPE"
    .ok (some ty, some { ty, val := ← f ty })
  match code with
  | 1 => do -- CST_CODE_SETTYPE
    let some tid := ops[0]? | .error "CST_CODE_SETTYPE missing type id operand"
    .ok (some (← liftType types tid typeFuel), none)
  | 2 => withTy "CST_CODE_NULL" fun ty => .ok (.null ty)
  | 3 => withTy "CST_CODE_UNDEF" fun ty => .ok (.undef ty)
  | 4 | 5 =>
    let tag := if code == 4 then "CST_CODE_INTEGER" else "CST_CODE_WIDE_INTEGER"
    withTy tag fun ty => do
      let some raw := ops[0]? | .error s!"{tag} missing value operand"
      .ok (.int ty (decodeSignedVBR raw))
  | 6 => withTy "CST_CODE_FLOAT" fun ty => do
      let some bits := ops[0]? | .error "CST_CODE_FLOAT missing bits operand"
      .ok (.float ty bits)
  | 24 => withTy "CST_CODE_POISON" fun ty => .ok (.poison ty)
  | other => .error s!"unsupported CONSTANTS_BLOCK record code {other}"

/-! ## `FUNCTION_BLOCK (12)` Instruction Lifting -/

/-- A raw bitcode instruction record `(code, ops)` inside `FUNCTION_BLOCK (12)`. -/
structure RawInstRecord where
  code : Nat
  ops : Array Nat
  deriving Repr, BEq, Inhabited

/-- Function-lifting state holding the value table, completed basic blocks, and active block. -/
structure FnLiftState where
  valTable : Array (Value × Ty) := #[]
  blocks : Array Block := #[]
  curBlockIdx : Nat := 0
  curInstrs : Array Instr := #[]
  declaredBlocks : Nat := 0
  instCounter : Nat := 0
  deriving Repr, Inhabited

/-- Resolve a relative value ID (`relId = curId - targetId`) in `valTable`, failing closed when out of range. -/
def resolveValRel (valTable : Array (Value × Ty)) (relId : Nat) : Except String (Value × Ty) :=
  if relId == 0 || relId > valTable.size then
    .error s!"unresolved relative value id {relId} (value table size {valTable.size})"
  else
    let absIdx := valTable.size - relId
    if h : absIdx < valTable.size then .ok valTable[absIdx]
    else .error s!"unresolved value index {absIdx}"

/-- Resolve an absolute value ID directly in `valTable`, failing closed when out of range. -/
def resolveValAbs (valTable : Array (Value × Ty)) (absId : Nat) : Except String (Value × Ty) :=
  if h : absId < valTable.size then .ok valTable[absId]
  else .error s!"unresolved absolute value id {absId} (value table size {valTable.size})"

/-- Format canonical block label `"bb<n>"`. -/
def bbLabel (idx : Nat) : String := s!"bb{idx}"

/-- Commit the active block's instructions into `st.blocks` and advance to the next block. -/
def finishBlock (st : FnLiftState) (term : Instr) : FnLiftState :=
  { st with
    blocks := st.blocks.push { label := bbLabel st.curBlockIdx, instrs := st.curInstrs.push term }
    curBlockIdx := st.curBlockIdx + 1
    curInstrs := #[]
    instCounter := st.instCounter + 1 }

/-- Append a non-terminator instruction; if `resTy ≠ .void`, register its SSA result in `valTable`. -/
def pushNonTerm (st : FnLiftState) (ty : Ty) (op : Op) (flags : Flags := []) : FnLiftState :=
  let line := st.instCounter + 1
  match ty with
  | .void =>
    { st with curInstrs := st.curInstrs.push { res := none, ty := .void, op, flags, line }, instCounter := line }
  | _ =>
    let name := s!"v{st.valTable.size}"
    { st with
      valTable := st.valTable.push (.local name ty, ty)
      curInstrs := st.curInstrs.push { res := some name, ty, op, flags, line }
      instCounter := line }

/-- Resolve a list of relative value IDs for GEP indices or call arguments. -/
def resolveRelValList (valTable : Array (Value × Ty)) (rids : List Nat) : Except String (List Value) :=
  rids.mapM fun rid => (·.1) <$> resolveValRel valTable rid

/-- Resolve pairs `(signedRelValId, bbIdx)` for `FUNC_CODE_INST_PHI (16)`. -/
def resolvePhiPairs (valTable : Array (Value × Ty)) :
    List Nat → Except String (List (Value × String))
  | [] => .ok []
  | [_] => .error "FUNC_CODE_INST_PHI has trailing unpaired operand"
  | rawVal :: bbIdx :: rest => do
    let targetIdx : Int := Int.ofNat valTable.size - decodeSignedVBR rawVal
    if targetIdx < 0 then .error s!"FUNC_CODE_INST_PHI unresolved value index {targetIdx}"
    else
      let (v, _) ← resolveValAbs valTable targetIdx.toNat
      let pairs ← resolvePhiPairs valTable rest
      .ok ((v, bbLabel bbIdx) :: pairs)

private def decodeAlign (raw : Nat) : Option Nat :=
  if raw == 0 then none else some (1 <<< (raw - 1))

/-- Lift a single `FUNCTION_BLOCK (12)` instruction record into `FnLiftState`.
Strictly fail-closed: any unsupported `code`, missing operand, out-of-bounds type ID, or
unresolved value ID returns `.error`. -/
def liftInstRecord (types : Array BitcodeType) (typeFuel : Nat)
    (st : FnLiftState) (rec : RawInstRecord) : Except String FnLiftState :=
  let ops := rec.ops
  let line := st.instCounter + 1
  let finishOp (op : Op) : FnLiftState := finishBlock st { res := none, ty := .void, op, line }
  match rec.code with
  | 1 => do -- FUNC_CODE_DECLAREBLOCKS
    let some n := ops[0]? | .error "FUNC_CODE_DECLAREBLOCKS missing block count"
    .ok { st with declaredBlocks := n }
  | 2 => do -- FUNC_CODE_INST_BINOP: [lhsRel, rhsRel, opcode, (flags?)]
    let (some lhsR, some rhsR, some opc) := (ops[0]?, ops[1]?, ops[2]?)
      | .error "FUNC_CODE_INST_BINOP missing operands"
    let (lv, lty) ← resolveValRel st.valTable lhsR
    let (rv, _) ← resolveValRel st.valTable rhsR
    let bop ← decodeBinOp (isFloatTy lty) opc
    .ok (pushNonTerm st lty (.bin bop lv rv))
  | 3 => do -- FUNC_CODE_INST_CAST: [valRel, dstTypeId, castOpc]
    let (some valR, some dstTid, some opc) := (ops[0]?, ops[1]?, ops[2]?)
      | .error "FUNC_CODE_INST_CAST missing operands"
    let (v, _) ← resolveValRel st.valTable valR
    let dstTy ← liftType types dstTid typeFuel
    let cop ← decodeCastOp opc
    .ok (pushNonTerm st dstTy (.cast cop v dstTy))
  | 4 | 43 => do -- FUNC_CODE_INST_GEP_OLD / GEP: [inbounds, srcTyId, baseRel, idx0Rel, ...]
    let (some inb, some srcTid, some baseR) := (ops[0]?, ops[1]?, ops[2]?)
      | .error "FUNC_CODE_INST_GEP missing operands"
    let srcTy ← liftType types srcTid typeFuel
    let (baseV, baseTy) ← resolveValRel st.valTable baseR
    let idxs ← resolveRelValList st.valTable (ops.extract 3 ops.size).toList
    let aspace := match baseTy with | .ptr _ a => a | _ => 0
    let flags := if inb != 0 then ["inbounds"] else []
    .ok (pushNonTerm st (.ptr srcTy aspace) (.gep srcTy baseV idxs) flags)
  | 5 | 29 => do -- FUNC_CODE_INST_SELECT / VSELECT: [trueRel, falseRel, condRel]
    let (some tR, some fR, some cR) := (ops[0]?, ops[1]?, ops[2]?)
      | .error "FUNC_CODE_INST_SELECT missing operands"
    let (tv, tty) ← resolveValRel st.valTable tR
    let (fv, _) ← resolveValRel st.valTable fR
    let (cv, _) ← resolveValRel st.valTable cR
    .ok (pushNonTerm st tty (.select cv tv fv))
  | 10 => do -- FUNC_CODE_INST_RET: [] or [valRel]
    if ops.isEmpty then .ok (finishOp (.ret none))
    else
      let some vR := ops[0]? | .error "FUNC_CODE_INST_RET missing value operand"
      let (v, _) ← resolveValRel st.valTable vR
      .ok (finishOp (.ret (some v)))
  | 11 => do -- FUNC_CODE_INST_BR: [bbTrue] or [bbTrue, bbFalse, condRel]
    if ops.size == 1 then .ok (finishOp (.br (bbLabel (ops[0]?.getD 0))))
    else if ops.size ≥ 3 then
      let (some tBb, some fBb, some cR) := (ops[0]?, ops[1]?, ops[2]?)
        | .error "FUNC_CODE_INST_BR missing conditional operands"
      let (cv, _) ← resolveValRel st.valTable cR
      .ok (finishOp (.condbr cv (bbLabel tBb) (bbLabel fBb)))
    else .error s!"FUNC_CODE_INST_BR invalid operand count {ops.size}"
  | 16 => do -- FUNC_CODE_INST_PHI: [tyId, val0, bb0, ...]
    let some tid := ops[0]? | .error "FUNC_CODE_INST_PHI missing type operand"
    let pty ← liftType types tid typeFuel
    let incoming ← resolvePhiPairs st.valTable (ops.extract 1 ops.size).toList
    .ok (pushNonTerm st pty (.phi incoming))
  | 19 => do -- FUNC_CODE_INST_ALLOCA: [allocTyId, countTyId, countRel, alignInfo]
    let (some allocTid, some cntR) := (ops[0]?, ops[2]?)
      | .error "FUNC_CODE_INST_ALLOCA missing operands"
    let allocTy ← liftType types allocTid typeFuel
    let (cntV, _) ← resolveValRel st.valTable cntR
    let align := decodeAlign ((ops[3]?.getD 0) &&& 0x1f)
    .ok (pushNonTerm st (.ptr allocTy 0) (.alloca allocTy (some cntV) align))
  | 20 => do -- FUNC_CODE_INST_LOAD: [ptrRel, (resTyId), align, volatile]
    let some ptrR := ops[0]? | .error "FUNC_CODE_INST_LOAD missing pointer operand"
    let (ptrV, ptrTy) ← resolveValRel st.valTable ptrR
    let lty ← if ops.size ≥ 4 then liftType types (ops[1]?.getD 0) typeFuel
      else match ptrTy with
        | .ptr pty _ => .ok pty
        | _ => .error "FUNC_CODE_INST_LOAD on non-pointer without explicit type"
    let align := decodeAlign (ops[if ops.size ≥ 4 then 2 else 1]?.getD 0)
    .ok (pushNonTerm st lty (.load lty ptrV align))
  | 24 | 44 => do -- FUNC_CODE_INST_STORE_OLD / STORE: [ptrRel, valRel, align, volatile]
    let (some ptrR, some valR) := (ops[0]?, ops[1]?)
      | .error "FUNC_CODE_INST_STORE missing operands"
    let (ptrV, _) ← resolveValRel st.valTable ptrR
    let (valV, _) ← resolveValRel st.valTable valR
    let align := decodeAlign (ops[2]?.getD 0)
    .ok (pushNonTerm st .void (.store valV ptrV align))
  | 28 => do -- FUNC_CODE_INST_CMP2: [lhsRel, rhsRel, pred]
    let (some lhsR, some rhsR, some pred) := (ops[0]?, ops[1]?, ops[2]?)
      | .error "FUNC_CODE_INST_CMP2 missing operands"
    let (lv, lty) ← resolveValRel st.valTable lhsR
    let (rv, _) ← resolveValRel st.valTable rhsR
    let op ← if isFloatTy lty then (.fcmp · lv rv) <$> decodeFCmpPred pred
             else (.icmp · lv rv) <$> decodeICmpPred pred
    .ok (pushNonTerm st (.int 1) op)
  | 34 => do -- FUNC_CODE_INST_CALL: [paramAttrs, ccInfo, (fnTyId?), calleeRel, arg0Rel, ...]
    let some ccInfo := ops[1]? | .error "FUNC_CODE_INST_CALL missing calling-convention info"
    let hasExplicitFnTy := ((ccInfo >>> 15) &&& 1) != 0
    let calleeIdx := if hasExplicitFnTy then 3 else 2
    let some calleeR := ops[calleeIdx]? | .error "FUNC_CODE_INST_CALL missing callee operand"
    let (calleeV, calleeTy) ← resolveValRel st.valTable calleeR
    let fnTy ← if hasExplicitFnTy then liftType types (ops[2]?.getD 0) typeFuel
      else match calleeTy with
        | .ptr (.func r ps va) _ | .func r ps va => .ok (.func r ps va)
        | _ => .error "FUNC_CODE_INST_CALL callee does not have function type"
    let retTy := match fnTy with | .func r _ _ => r | _ => .void
    let args ← resolveRelValList st.valTable (ops.extract (calleeIdx + 1) ops.size).toList
    let calleeName := match calleeV with | .global n _ | .local n _ => n | _ => "callee"
    .ok (pushNonTerm st retTy (.call calleeName fnTy args []))
  | other => .error s!"unsupported FUNC_CODE_INST record code {other}"

/-- Lift a list of `RawInstRecord`s sequentially, failing closed on the first error. -/
def liftInstRecords (types : Array BitcodeType) (typeFuel : Nat)
    (st : FnLiftState) : List RawInstRecord → Except String FnLiftState
  | [] => .ok st
  | r :: rs => do liftInstRecords types typeFuel (← liftInstRecord types typeFuel st r) rs

/-! ## Full Bitstream-to-`AIRLean.IR.Module` Lifter -/

/-- Decoded function body records captured during bitstream scanning. -/
structure RawFnBody where
  consts : List (Nat × Array Nat) := []
  insts : List RawInstRecord := []
  deriving Repr, Inhabited

/-- Extended bitstream lifting state reusing `Bitcode.DecodeState` conventions. -/
structure LiftStreamState where
  blockInfo : List (Nat × Array Abbrev) := []
  curBlockInfoBid : Option Nat := none
  moduleVersion : Nat := 0
  triple : String := ""
  datalayout : String := ""
  types : Array BitcodeType := #[]
  pendingStructName : String := ""
  rawFns : Array RawFnDecl := #[]
  modConsts : Array (Nat × Array Nat) := #[]
  fnBodies : Array RawFnBody := #[]
  inFnBlock : Bool := false
  curFnConsts : Array (Nat × Array Nat) := #[]
  curFnInsts : Array RawInstRecord := #[]
  strtab : ByteArray := .empty
  deriving Inhabited

/-- Handle one decoded bitstream record during full bitcode lifting. -/
def handleLiftRecord (blockId : Nat) (code : Nat) (ops : Array Nat) (blob : Option ByteArray)
    (st : LiftStreamState) : LiftStreamState :=
  match blockId, code with
  | 0, 1 => { st with curBlockInfoBid := ops[0]? }
  | 8, 1 => { st with moduleVersion := ops[0]?.getD 0 }
  | 8, 2 => { st with triple := recordToString ops blob }
  | 8, 3 => { st with datalayout := recordToString ops blob }
  | 8, 8 =>
    if st.moduleVersion ≥ 2 && ops.size ≥ 5 then
      { st with rawFns := st.rawFns.push {
          strtabOff := ops[0]?.getD 0, strtabSize := ops[1]?.getD 0,
          typeId := ops[2]?.getD 0, isProto := (ops[4]?.getD 0) != 0 } }
    else if ops.size ≥ 3 then
      { st with rawFns := st.rawFns.push {
          strtabOff := 0, strtabSize := 0,
          typeId := ops[0]?.getD 0, isProto := (ops[2]?.getD 0) != 0 } }
    else st
  | 17, 1 => st
  | 17, 19 => { st with pendingStructName := recordToString ops blob }
  | 17, _ =>
    let ty := decodeTypeRecord code ops st.pendingStructName
    { st with types := st.types.push ty, pendingStructName := if code == 20 then "" else st.pendingStructName }
  | 11, _ =>
    if st.inFnBlock then { st with curFnConsts := st.curFnConsts.push (code, ops) }
    else { st with modConsts := st.modConsts.push (code, ops) }
  | 12, _ => { st with curFnInsts := st.curFnInsts.push { code, ops } }
  | 23, 1 =>
    let bs := blob.getD (ops.foldl (fun (acc : ByteArray) v => acc.push v.toUInt8) ByteArray.empty)
    { st with strtab := bs }
  | _, _ => st

/-- Total fuel-bounded bitstream collector for `liftBitcode`. -/
def scanLiftLoop : Nat → BitReader → List BlockFrame → LiftStreamState →
    Except String LiftStreamState
  | 0, br, stack, st =>
    if br.bitPos ≥ br.bitEnd && stack.isEmpty then .ok st
    else .error "bitcode lifter exceeded fuel"
  | fuel + 1, br, stack, st => do
    if br.bitPos ≥ br.bitEnd then
      if stack.isEmpty then return st
      else throw s!"bitcode stream ended inside unclosed block {stack.head!.blockId}"
    let (curBid, abbrevW, localAbbrevs) := match stack with
      | [] => (999999, 2, #[])
      | f :: _ => (f.blockId, f.abbrevWidth, f.localAbbrevs)
    let (aid, br1) ← br.readBits abbrevW
    if aid == 0 then -- END_BLOCK
      let f :: rest := stack | throw "unexpected END_BLOCK at top level"
      let br2 ← br1.align32
      let st' :=
        if f.blockId == 12 then
          { st with
            inFnBlock := false
            fnBodies := st.fnBodies.push { consts := st.curFnConsts.toList, insts := st.curFnInsts.toList }
            curFnConsts := #[], curFnInsts := #[] }
        else if f.blockId == 0 then { st with curBlockInfoBid := none }
        else st
      scanLiftLoop fuel br2 rest st'
    else if aid == 1 then -- ENTER_SUBBLOCK
      let (subBid, br2) ← br1.readVBR 8
      let (subAw, br3) ← br2.readVBR 4
      if subAw < 2 then throw s!"invalid subblock abbrev width {subAw}"
      let br4 ← br3.align32
      let (_, br5) ← br4.readBits 32
      let frame : BlockFrame := {
        blockId := subBid, abbrevWidth := subAw, localAbbrevs := lookupBlockInfo st.blockInfo subBid
      }
      let st' := if subBid == 12 then { st with inFnBlock := true, curFnConsts := #[], curFnInsts := #[] } else st
      scanLiftLoop fuel br5 (frame :: stack) st'
    else if aid == 2 then -- DEFINE_ABBREV
      let (ab, br2) ← parseAbbrev br1
      let f :: rest := stack | throw "DEFINE_ABBREV outside any block"
      match f.blockId, st.curBlockInfoBid with
      | 0, some targetBid =>
        scanLiftLoop fuel br2 stack { st with blockInfo := addBlockInfoAbbrev st.blockInfo targetBid ab }
      | _, _ =>
        scanLiftLoop fuel br2 ({ f with localAbbrevs := f.localAbbrevs.push ab } :: rest) st
    else if aid == 3 then -- UNABBREV_RECORD
      let (code, ops, br2) ← readUnabbrevRecord br1
      scanLiftLoop fuel br2 stack (handleLiftRecord curBid code ops none st)
    else
      let idx := aid - 4
      if h : idx < localAbbrevs.size then
        let (code, ops, blob, br2) ← readAbbrevRecord br1 localAbbrevs[idx]
        scanLiftLoop fuel br2 stack (handleLiftRecord curBid code ops blob st)
      else throw s!"undefined abbreviation id {aid} in block {curBid}"

/-- Decode a list of `CONSTANTS_BLOCK` records into `(Value × Ty)` entries. -/
def liftConstantsLoop (types : Array BitcodeType) (typeFuel : Nat)
    (curTy : Option Ty) (acc : Array (Value × Ty)) :
    List (Nat × Array Nat) → Except String (Array (Value × Ty))
  | [] => .ok acc
  | (code, ops) :: rest => do
    let (nextTy, c?) ← decodeConstantRecord types typeFuel curTy code ops
    let acc' := match c? with | some c => acc.push (c.val, c.ty) | none => acc
    liftConstantsLoop types typeFuel nextTy acc' rest

/-- Build parameter declarations and initial value-table entries for a lifted function. -/
def buildParams (paramTys : List Ty) (idx : Nat := 0) : List Param × Array (Value × Ty) :=
  match paramTys with
  | [] => ([], #[])
  | pty :: rest =>
    let name := s!"arg{idx}"
    let (ps, vt) := buildParams rest (idx + 1)
    ({ ty := pty, name } :: ps, #[(.local name pty, pty)] ++ vt)

private def fnNameOf (st : LiftStreamState) (decl : RawFnDecl) (fallbackIdx : Nat) : String :=
  let raw := if st.moduleVersion ≥ 2 then extractStrtab st.strtab decl.strtabOff decl.strtabSize else ""
  if raw.isEmpty then s!"fn_{fallbackIdx}" else raw

/-- Lift all function declarations and bodies into `List AIRLean.IR.Function`. -/
def liftFunctionsLoop (st : LiftStreamState) (typeFuel : Nat)
    (baseVals : Array (Value × Ty)) (bodyIdx : Nat) :
    List RawFnDecl → Except String (List AIRLean.IR.Function)
  | [] => .ok []
  | decl :: rest => do
    let fnName := fnNameOf st decl bodyIdx
    let rawTy ← liftType st.types decl.typeId typeFuel
    let (retTy, paramTys) := match rawTy with
      | .func r ps _ | .ptr (.func r ps _) _ => (r, ps)
      | other => (other, [])
    let (params, paramVals) := buildParams paramTys
    if decl.isProto then
      let fns ← liftFunctionsLoop st typeFuel baseVals bodyIdx rest
      .ok ({ name := fnName, ret := retTy, params, blocks := #[] } :: fns)
    else
      let some body := st.fnBodies[bodyIdx]?
        | .error s!"missing FUNCTION_BLOCK body for defined function {fnName}"
      let fnVals ← liftConstantsLoop st.types typeFuel none (baseVals ++ paramVals) body.consts
      let fnSt1 ← liftInstRecords st.types typeFuel { valTable := fnVals } body.insts
      let fns ← liftFunctionsLoop st typeFuel baseVals (bodyIdx + 1) rest
      .ok ({ name := fnName, ret := retTy, params, blocks := fnSt1.blocks } :: fns)

/-- Lift a collected `LiftStreamState` into an `AIRLean.IR.Module` (fail-closed). -/
def liftStreamState (st : LiftStreamState) : Except String AIRLean.IR.Module := do
  let typeFuel := st.types.size + 2
  let fnGlobals ← st.rawFns.foldlM (fun acc decl => do
    let fty ← liftType st.types decl.typeId typeFuel
    let nm := fnNameOf st decl acc.size
    .ok (acc.push (.global nm fty, fty))) #[]
  let baseVals ← liftConstantsLoop st.types typeFuel none fnGlobals st.modConsts.toList
  let fns ← liftFunctionsLoop st typeFuel baseVals 0 st.rawFns.toList
  .ok { triple := st.triple, datalayout := st.datalayout, functions := fns }

/-- Direct binary LLVM Bitcode (`BC\xC0\xDE` or `0x0B17C0DE`) → `AIRLean.IR.Module` lifter. -/
def liftBitcode (bytes : ByteArray) : Except String AIRLean.IR.Module := do
  let (inner, _) ← unwrapBitcode bytes
  let br := BitReader.ofBytes inner 32
  let st ← scanLiftLoop (br.bitEnd - br.bitPos + 1) br [] {}
  liftStreamState st

/-! ## Headline Proved Theorems -/

/-- **Theorem `liftBitcode_failClosed_unknownOp`**: any unsupported `FUNC_CODE_INST_*` record
code (`isSupportedInstCode rec.code = false`) causes `liftInstRecord` to return `.error` (fail-closed),
and propagates `.error` through `liftInstRecords`. -/
theorem liftBitcode_failClosed_unknownOp (types : Array BitcodeType) (typeFuel : Nat)
    (st : FnLiftState) (rec : RawInstRecord)
    (hunk : isSupportedInstCode rec.code = false) :
    ∃ msg, liftInstRecord types typeFuel st rec = .error msg := by
  unfold liftInstRecord
  unfold isSupportedInstCode at hunk
  split
  all_goals first
    | exact ⟨_, rfl⟩
    | (simp_all)

/-- Corollary: `liftInstRecords` fails closed when the head record has an unsupported opcode. -/
theorem liftInstRecords_failClosed_unknownOp (types : Array BitcodeType) (typeFuel : Nat)
    (st : FnLiftState) (rec : RawInstRecord) (rest : List RawInstRecord)
    (hunk : isSupportedInstCode rec.code = false) :
    ∃ msg, liftInstRecords types typeFuel st (rec :: rest) = .error msg := by
  obtain ⟨msg, hmsg⟩ := liftBitcode_failClosed_unknownOp types typeFuel st rec hunk
  exact ⟨msg, by simp [liftInstRecords, hmsg, bind, Except.bind]⟩

/-- **Theorem `liftBitcode_deterministic`**: `liftBitcode` is completely deterministic and
wrapper-invariant — any two bitcode byte arrays `b1, b2` unwrapping to the same inner `BC\xC0\xDE`
stream produce identical lifting results (in particular, `b1 = b2 → liftBitcode b1 = liftBitcode b2`). -/
theorem liftBitcode_deterministic (b1 b2 inner : ByteArray)
    (w1 w2 : Option BitcodeWrapper)
    (h1 : unwrapBitcode b1 = .ok (inner, w1))
    (h2 : unwrapBitcode b2 = .ok (inner, w2)) :
    liftBitcode b1 = liftBitcode b2 := by
  unfold liftBitcode
  simp [h1, h2, bind, Except.bind]

end AIRLean.IR.BitcodeLift
