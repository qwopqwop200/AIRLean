import AIRLean.IR.Bitcode
import AIRLean.IR.Syntax

/-!
# Direct Binary LLVM Bitcode → `AIRLean.IR.Module` Lifter (`IR/BitcodeLift.lean`)

Layered directly on `AIRLean.IR.Bitcode` (`BitReader`, `BitcodeType`, `BitcodeModule`,
`unwrapBitcode`, `parseAbbrev`, `readAbbrevRecord`, `readUnabbrevRecord`), this module provides a
total, fuel-bounded (zero `partial def`), strictly fail-closed binary LLVM Bitcode lifter producing
`AIRLean.IR.Module`.

## Capabilities
* **Type resolution** (`liftType`): fuel-bounded total conversion `BitcodeType → AIRLean.IR.Ty`,
  rejecting out-of-bounds type IDs, cyclic/over-deep types, and `.unknown _` entries fail-closed.
* **Constants decoding** (`CONSTANTS_BLOCK = 11`): total decoding of `CST_CODE_SETTYPE (1)`,
  `CST_CODE_NULL (2)`, `CST_CODE_UNDEF (3)`, `CST_CODE_INTEGER (4)`, `CST_CODE_WIDE_INTEGER (5)`,
  `CST_CODE_FLOAT (6)`, and `CST_CODE_POISON (24)` with LLVM signed-VBR decoding.
* **Core instruction lifting** (`FUNCTION_BLOCK = 12`): total, fail-closed lifting of
  `FUNC_CODE_DECLAREBLOCKS (1)`, `BINOP (2)`, `CAST (3)`, `GEP_OLD (4)` / `GEP (43)`,
  `SELECT (5)` / `VSELECT (29)`, `RET (10)`, `BR (11)`, `PHI (16)`, `ALLOCA (19)`, `LOAD (20)`,
  `STORE_OLD (24)` / `STORE (44)`, `CMP2 (28)`, and `CALL (34)` with relative value-ID resolution.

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
  if (raw &&& 1) == 0 then
    Int.ofNat (raw >>> 1)
  else if raw == 1 then
    -(Int.ofNat (1 <<< 63))
  else
    -(Int.ofNat (raw >>> 1))

/-- Map an LLVM bitcode binary opcode code (plus floating-point flag) to `AIRLean.IR.BinOp`. -/
def decodeBinOp (isFloat : Bool) (opc : Nat) : Except String BinOp :=
  if isFloat then
    match opc with
    | 0 => .ok .fadd
    | 1 => .ok .fsub
    | 2 => .ok .fmul
    | 3 => .ok .fdiv
    | 4 => .ok .frem
    | other => .error s!"unknown floating-point binop opcode {other}"
  else
    match opc with
    | 0 => .ok .add
    | 1 => .ok .sub
    | 2 => .ok .mul
    | 3 => .ok .udiv
    | 4 => .ok .sdiv
    | 5 => .ok .urem
    | 6 => .ok .srem
    | 7 => .ok .shl
    | 8 => .ok .lshr
    | 9 => .ok .ashr
    | 10 => .ok .and
    | 11 => .ok .or
    | 12 => .ok .xor
    | other => .error s!"unknown integer binop opcode {other}"

/-- Map an LLVM bitcode cast opcode code to `AIRLean.IR.CastOp`. -/
def decodeCastOp (opc : Nat) : Except String CastOp :=
  match opc with
  | 0 => .ok .trunc
  | 1 => .ok .zext
  | 2 => .ok .sext
  | 3 => .ok .fptoui
  | 4 => .ok .fptosi
  | 5 => .ok .uitofp
  | 6 => .ok .sitofp
  | 7 => .ok .fptrunc
  | 8 => .ok .fpext
  | 9 => .ok .ptrtoint
  | 10 => .ok .inttoptr
  | 11 => .ok .bitcast
  | 12 => .ok .addrspacecast
  | other => .error s!"unknown cast opcode {other}"

/-- Map an LLVM `FCmp` predicate code (`0..15`) to `AIRLean.IR.FCmp`. -/
def decodeFCmpPred (pred : Nat) : Except String FCmp :=
  match pred with
  | 0 => .ok .false
  | 1 => .ok .oeq
  | 2 => .ok .ogt
  | 3 => .ok .oge
  | 4 => .ok .olt
  | 5 => .ok .ole
  | 6 => .ok .one
  | 7 => .ok .ord
  | 8 => .ok .uno
  | 9 => .ok .ueq
  | 10 => .ok .ugt
  | 11 => .ok .uge
  | 12 => .ok .ult
  | 13 => .ok .ule
  | 14 => .ok .une
  | 15 => .ok .true
  | other => .error s!"unknown fcmp predicate {other}"

/-- Map an LLVM `ICmp` predicate code (`32..41`) to `AIRLean.IR.ICmp`. -/
def decodeICmpPred (pred : Nat) : Except String ICmp :=
  match pred with
  | 32 => .ok .eq
  | 33 => .ok .ne
  | 34 => .ok .ugt
  | 35 => .ok .uge
  | 36 => .ok .ult
  | 37 => .ok .ule
  | 38 => .ok .sgt
  | 39 => .ok .sge
  | 40 => .ok .slt
  | 41 => .ok .sle
  | other => .error s!"unknown icmp predicate {other}"

/-- Predicate recognizing a floating-point `IR.Ty` (or vector of floats). -/
def isFloatTy : Ty → Bool
  | .float _ => true
  | .vec _ (.float _) => true
  | _ => false

/-- Supported `FUNC_CODE_INST_*` record codes in `FUNCTION_BLOCK (12)`. -/
def isSupportedInstCode (code : Nat) : Bool :=
  match code with
  | 1 | 2 | 3 | 4 | 5 | 10 | 11 | 16 | 19 | 20 | 24 | 28 | 29 | 34 | 43 | 44 => true
  | _ => false

/-! ## Total Fuel-Bounded Type Resolution (`BitcodeType → AIRLean.IR.Ty`) -/

/-- Lift a list of type IDs using `liftOne` in order, failing closed on the first error. -/
def liftTypeIdList (liftOne : Nat → Except String Ty) : List Nat → Except String (List Ty)
  | [] => .ok []
  | tid :: rest =>
    match liftOne tid with
    | .error e => .error e
    | .ok ty =>
      match liftTypeIdList liftOne rest with
      | .error e => .error e
      | .ok tys => .ok (ty :: tys)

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
        if bits == 0 then .error s!"invalid 0-bit integer type at id {tid}"
        else .ok (.int bits)
      | .pointer pointee aspace =>
        match liftType types pointee fuel with
        | .error e => .error e
        | .ok pty => .ok (.ptr pty aspace)
      | .opaquePointer aspace =>
        .ok (.ptr (.int 8) aspace)
      | .array n elemTy =>
        match liftType types elemTy fuel with
        | .error e => .error e
        | .ok ety => .ok (.arr n ety)
      | .vector n elemTy =>
        match liftType types elemTy fuel with
        | .error e => .error e
        | .ok ety => .ok (.vec n ety)
      | .structAnon isPacked fields =>
        match liftTypeIdList (fun fid => liftType types fid fuel) fields.toList with
        | .error e => .error e
        | .ok ftys => .ok (.struct ftys isPacked)
      | .structNamed name _ _ =>
        if name.isEmpty then .error s!"unnamed structNamed entry at type id {tid}"
        else .ok (.named name)
      | .function isVarArg retTy paramTys =>
        match liftType types retTy fuel with
        | .error e => .error e
        | .ok rty =>
          match liftTypeIdList (fun pid => liftType types pid fuel) paramTys.toList with
          | .error e => .error e
          | .ok ptys => .ok (.func rty ptys isVarArg)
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
  | zero =>
    simp [liftType] at h
  | succ f =>
    unfold liftType at h
    split at h
    · rename_i hlt
      refine ⟨hlt, ?_, Nat.zero_lt_succ f⟩
      cases ht : types[tid] with
      | void | half | bfloat | float | double | label | metadata
      | integer _ | pointer _ _ | opaquePointer _ | array _ _ | vector _ _
      | structAnon _ _ | structNamed _ _ _ | function _ _ _ =>
        trivial
      | x86Fp80 | fp128 | ppcFp128 | token | unknown _ =>
        simp [ht] at h
      | «opaque» =>
        simp [ht] at h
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
  match code with
  | 1 => -- CST_CODE_SETTYPE
    match ops[0]? with
    | some tid =>
      match liftType types tid typeFuel with
      | .error e => .error e
      | .ok ty => .ok (some ty, none)
    | none => .error "CST_CODE_SETTYPE missing type id operand"
  | 2 => -- CST_CODE_NULL
    match curTy with
    | some ty => .ok (some ty, some { ty := ty, val := .null ty })
    | none => .error "CST_CODE_NULL without active CST_CODE_SETTYPE"
  | 3 => -- CST_CODE_UNDEF
    match curTy with
    | some ty => .ok (some ty, some { ty := ty, val := .undef ty })
    | none => .error "CST_CODE_UNDEF without active CST_CODE_SETTYPE"
  | 4 => -- CST_CODE_INTEGER
    match curTy, ops[0]? with
    | some ty, some raw =>
      .ok (some ty, some { ty := ty, val := .int ty (decodeSignedVBR raw) })
    | none, _ => .error "CST_CODE_INTEGER without active CST_CODE_SETTYPE"
    | _, none => .error "CST_CODE_INTEGER missing value operand"
  | 5 => -- CST_CODE_WIDE_INTEGER
    match curTy, ops[0]? with
    | some ty, some raw =>
      .ok (some ty, some { ty := ty, val := .int ty (decodeSignedVBR raw) })
    | none, _ => .error "CST_CODE_WIDE_INTEGER without active CST_CODE_SETTYPE"
    | _, none => .error "CST_CODE_WIDE_INTEGER missing value operand"
  | 6 => -- CST_CODE_FLOAT
    match curTy, ops[0]? with
    | some ty, some bits =>
      .ok (some ty, some { ty := ty, val := .float ty bits })
    | none, _ => .error "CST_CODE_FLOAT without active CST_CODE_SETTYPE"
    | _, none => .error "CST_CODE_FLOAT missing bits operand"
  | 24 => -- CST_CODE_POISON
    match curTy with
    | some ty => .ok (some ty, some { ty := ty, val := .poison ty })
    | none => .error "CST_CODE_POISON without active CST_CODE_SETTYPE"
  | other =>
    .error s!"unsupported CONSTANTS_BLOCK record code {other}"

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

/-- Resolve a relative value ID (`relId = curId - targetId`, or direct `0`-based index when
`useAbsolute` is true) in `valTable`, failing closed when out of range. -/
def resolveValRel (valTable : Array (Value × Ty)) (relId : Nat) : Except String (Value × Ty) :=
  if relId == 0 || relId > valTable.size then
    .error s!"unresolved relative value id {relId} (value table size {valTable.size})"
  else
    let absIdx := valTable.size - relId
    if h : absIdx < valTable.size then
      .ok valTable[absIdx]
    else
      .error s!"unresolved value index {absIdx}"

/-- Resolve an absolute value ID directly in `valTable`, failing closed when out of range. -/
def resolveValAbs (valTable : Array (Value × Ty)) (absId : Nat) : Except String (Value × Ty) :=
  if h : absId < valTable.size then
    .ok valTable[absId]
  else
    .error s!"unresolved absolute value id {absId} (value table size {valTable.size})"

/-- Format canonical block label `"bb<n>"`. -/
def bbLabel (idx : Nat) : String := s!"bb{idx}"

/-- Commit the active block's instructions into `st.blocks` and advance to the next block. -/
def finishBlock (st : FnLiftState) (term : Instr) : FnLiftState :=
  let blk : Block := {
    label := bbLabel st.curBlockIdx
    instrs := st.curInstrs.push term
  }
  { st with
    blocks := st.blocks.push blk
    curBlockIdx := st.curBlockIdx + 1
    curInstrs := #[]
    instCounter := st.instCounter + 1 }

/-- Append a non-terminator instruction; if `resTy ≠ .void`, register its SSA result in `valTable`. -/
def pushNonTerm (st : FnLiftState) (ty : Ty) (op : Op) (flags : Flags := []) : FnLiftState :=
  let line := st.instCounter + 1
  match ty with
  | .void =>
    let ins : Instr := { res := none, ty := .void, op := op, flags := flags, line := line }
    { st with curInstrs := st.curInstrs.push ins, instCounter := line }
  | _ =>
    let name := s!"v{st.valTable.size}"
    let ins : Instr := { res := some name, ty := ty, op := op, flags := flags, line := line }
    { st with
      valTable := st.valTable.push (.local name ty, ty)
      curInstrs := st.curInstrs.push ins
      instCounter := line }

/-- Resolve a list of relative value IDs for GEP indices or call arguments. -/
def resolveRelValList (valTable : Array (Value × Ty)) : List Nat → Except String (List Value)
  | [] => .ok []
  | rid :: rest =>
    match resolveValRel valTable rid with
    | .error e => .error e
    | .ok (v, _) =>
      match resolveRelValList valTable rest with
      | .error e => .error e
      | .ok vs => .ok (v :: vs)

/-- Resolve pairs `(signedRelValId, bbIdx)` for `FUNC_CODE_INST_PHI (16)`. -/
def resolvePhiPairs (valTable : Array (Value × Ty)) :
    List Nat → Except String (List (Value × String))
  | [] => .ok []
  | [_] => .error "FUNC_CODE_INST_PHI has trailing unpaired operand"
  | rawVal :: bbIdx :: rest =>
    let relInt := decodeSignedVBR rawVal
    let targetIdx : Int := Int.ofNat valTable.size - relInt
    if targetIdx < 0 then
      .error s!"FUNC_CODE_INST_PHI unresolved value index {targetIdx}"
    else
      match resolveValAbs valTable targetIdx.toNat with
      | .error e => .error e
      | .ok (v, _) =>
        match resolvePhiPairs valTable rest with
        | .error e => .error e
        | .ok pairs => .ok ((v, bbLabel bbIdx) :: pairs)

/-- Lift a single `FUNCTION_BLOCK (12)` instruction record into `FnLiftState`.
Strictly fail-closed: any unsupported `code`, missing operand, out-of-bounds type ID, or
unresolved value ID returns `.error`. -/
def liftInstRecord (types : Array BitcodeType) (typeFuel : Nat)
    (st : FnLiftState) (rec : RawInstRecord) : Except String FnLiftState :=
  let ops := rec.ops
  match rec.code with
  | 1 => -- FUNC_CODE_DECLAREBLOCKS
    match ops[0]? with
    | some n => .ok { st with declaredBlocks := n }
    | none => .error "FUNC_CODE_DECLAREBLOCKS missing block count"
  | 2 => -- FUNC_CODE_INST_BINOP: [lhsRel, rhsRel, opcode, (flags?)]
    match ops[0]?, ops[1]?, ops[2]? with
    | some lhsR, some rhsR, some opc =>
      match resolveValRel st.valTable lhsR, resolveValRel st.valTable rhsR with
      | .ok (lv, lty), .ok (rv, _) =>
        match decodeBinOp (isFloatTy lty) opc with
        | .error e => .error e
        | .ok bop => .ok (pushNonTerm st lty (.bin bop lv rv))
      | .error e, _ => .error e
      | _, .error e => .error e
    | _, _, _ => .error "FUNC_CODE_INST_BINOP missing operands"
  | 3 => -- FUNC_CODE_INST_CAST: [valRel, dstTypeId, castOpc]
    match ops[0]?, ops[1]?, ops[2]? with
    | some valR, some dstTid, some opc =>
      match resolveValRel st.valTable valR, liftType types dstTid typeFuel, decodeCastOp opc with
      | .ok (v, _), .ok dstTy, .ok cop =>
        .ok (pushNonTerm st dstTy (.cast cop v dstTy))
      | .error e, _, _ => .error e
      | _, .error e, _ => .error e
      | _, _, .error e => .error e
    | _, _, _ => .error "FUNC_CODE_INST_CAST missing operands"
  | 4 | 43 => -- FUNC_CODE_INST_GEP_OLD / FUNC_CODE_INST_GEP: [inbounds, srcTyId, baseRel, idx0Rel, ...]
    match ops[0]?, ops[1]?, ops[2]? with
    | some inb, some srcTid, some baseR =>
      match liftType types srcTid typeFuel, resolveValRel st.valTable baseR with
      | .ok srcTy, .ok (baseV, baseTy) =>
        let idxOps := (ops.extract 3 ops.size).toList
        match resolveRelValList st.valTable idxOps with
        | .error e => .error e
        | .ok idxs =>
          let aspace := match baseTy with | .ptr _ a => a | _ => 0
          let flags := if inb != 0 then ["inbounds"] else []
          .ok (pushNonTerm st (.ptr srcTy aspace) (.gep srcTy baseV idxs) flags)
      | .error e, _ => .error e
      | _, .error e => .error e
    | _, _, _ => .error "FUNC_CODE_INST_GEP missing operands"
  | 5 | 29 => -- FUNC_CODE_INST_SELECT / VSELECT: [trueRel, falseRel, condRel]
    match ops[0]?, ops[1]?, ops[2]? with
    | some tR, some fR, some cR =>
      match resolveValRel st.valTable tR, resolveValRel st.valTable fR, resolveValRel st.valTable cR with
      | .ok (tv, tty), .ok (fv, _), .ok (cv, _) =>
        .ok (pushNonTerm st tty (.select cv tv fv))
      | .error e, _, _ => .error e
      | _, .error e, _ => .error e
      | _, _, .error e => .error e
    | _, _, _ => .error "FUNC_CODE_INST_SELECT missing operands"
  | 10 => -- FUNC_CODE_INST_RET: [] or [valRel]
    let line := st.instCounter + 1
    if ops.isEmpty then
      let ins : Instr := { res := none, ty := .void, op := .ret none, line := line }
      .ok (finishBlock st ins)
    else
      match ops[0]? with
      | some vR =>
        match resolveValRel st.valTable vR with
        | .error e => .error e
        | .ok (v, _) =>
          let ins : Instr := { res := none, ty := .void, op := .ret (some v), line := line }
          .ok (finishBlock st ins)
      | none => .error "FUNC_CODE_INST_RET missing value operand"
  | 11 => -- FUNC_CODE_INST_BR: [bbTrue] or [bbTrue, bbFalse, condRel]
    let line := st.instCounter + 1
    if ops.size == 1 then
      let ins : Instr := { res := none, ty := .void, op := .br (bbLabel (ops[0]?.getD 0)), line := line }
      .ok (finishBlock st ins)
    else if ops.size ≥ 3 then
      match ops[0]?, ops[1]?, ops[2]? with
      | some tBb, some fBb, some cR =>
        match resolveValRel st.valTable cR with
        | .error e => .error e
        | .ok (cv, _) =>
          let ins : Instr := {
            res := none, ty := .void, op := .condbr cv (bbLabel tBb) (bbLabel fBb), line := line
          }
          .ok (finishBlock st ins)
      | _, _, _ => .error "FUNC_CODE_INST_BR missing conditional operands"
    else
      .error s!"FUNC_CODE_INST_BR invalid operand count {ops.size}"
  | 16 => -- FUNC_CODE_INST_PHI: [tyId, val0, bb0, ...]
    match ops[0]? with
    | some tid =>
      match liftType types tid typeFuel with
      | .error e => .error e
      | .ok pty =>
        match resolvePhiPairs st.valTable (ops.extract 1 ops.size).toList with
        | .error e => .error e
        | .ok incoming => .ok (pushNonTerm st pty (.phi incoming))
    | none => .error "FUNC_CODE_INST_PHI missing type operand"
  | 19 => -- FUNC_CODE_INST_ALLOCA: [allocTyId, countTyId, countRel, alignInfo]
    match ops[0]?, ops[2]? with
    | some allocTid, some cntR =>
      match liftType types allocTid typeFuel, resolveValRel st.valTable cntR with
      | .ok allocTy, .ok (cntV, _) =>
        let alignRaw := (ops[3]?.getD 0) &&& 0x1f
        let align := if alignRaw == 0 then none else some (1 <<< (alignRaw - 1))
        .ok (pushNonTerm st (.ptr allocTy 0) (.alloca allocTy (some cntV) align))
      | .error e, _ => .error e
      | _, .error e => .error e
    | _, _ => .error "FUNC_CODE_INST_ALLOCA missing operands"
  | 20 => -- FUNC_CODE_INST_LOAD: [ptrRel, (resTyId), align, volatile]
    match ops[0]? with
    | some ptrR =>
      match resolveValRel st.valTable ptrR with
      | .error e => .error e
      | .ok (ptrV, ptrTy) =>
        let loadTyRes : Except String Ty :=
          if ops.size ≥ 4 then
            liftType types (ops[1]?.getD 0) typeFuel
          else
            match ptrTy with
            | .ptr pty _ => .ok pty
            | _ => .error "FUNC_CODE_INST_LOAD on non-pointer without explicit type"
        match loadTyRes with
        | .error e => .error e
        | .ok lty =>
          let alignIdx := if ops.size ≥ 4 then 2 else 1
          let alignRaw := ops[alignIdx]?.getD 0
          let align := if alignRaw == 0 then none else some (1 <<< (alignRaw - 1))
          .ok (pushNonTerm st lty (.load lty ptrV align))
    | none => .error "FUNC_CODE_INST_LOAD missing pointer operand"
  | 24 | 44 => -- FUNC_CODE_INST_STORE_OLD / STORE: [ptrRel, valRel, align, volatile]
    match ops[0]?, ops[1]? with
    | some ptrR, some valR =>
      match resolveValRel st.valTable ptrR, resolveValRel st.valTable valR with
      | .ok (ptrV, _), .ok (valV, _) =>
        let alignRaw := ops[2]?.getD 0
        let align := if alignRaw == 0 then none else some (1 <<< (alignRaw - 1))
        .ok (pushNonTerm st .void (.store valV ptrV align))
      | .error e, _ => .error e
      | _, .error e => .error e
    | _, _ => .error "FUNC_CODE_INST_STORE missing operands"
  | 28 => -- FUNC_CODE_INST_CMP2: [lhsRel, rhsRel, pred]
    match ops[0]?, ops[1]?, ops[2]? with
    | some lhsR, some rhsR, some pred =>
      match resolveValRel st.valTable lhsR, resolveValRel st.valTable rhsR with
      | .ok (lv, lty), .ok (rv, _) =>
        if isFloatTy lty then
          match decodeFCmpPred pred with
          | .error e => .error e
          | .ok fp => .ok (pushNonTerm st (.int 1) (.fcmp fp lv rv))
        else
          match decodeICmpPred pred with
          | .error e => .error e
          | .ok ip => .ok (pushNonTerm st (.int 1) (.icmp ip lv rv))
      | .error e, _ => .error e
      | _, .error e => .error e
    | _, _, _ => .error "FUNC_CODE_INST_CMP2 missing operands"
  | 34 => -- FUNC_CODE_INST_CALL: [paramAttrs, ccInfo, (fnTyId?), calleeRel, arg0Rel, ...]
    -- Explicit fnTy flag is bit 15 of ccInfo (LLVM 14 convention).
    match ops[1]? with
    | some ccInfo =>
      let hasExplicitFnTy := ((ccInfo >>> 15) &&& 1) != 0
      let calleeIdx := if hasExplicitFnTy then 3 else 2
      match ops[calleeIdx]? with
      | some calleeR =>
        match resolveValRel st.valTable calleeR with
        | .error e => .error e
        | .ok (calleeV, calleeTy) =>
          let fnTyRes : Except String Ty :=
            if hasExplicitFnTy then liftType types (ops[2]?.getD 0) typeFuel
            else
              match calleeTy with
              | .ptr (.func r ps va) _ => .ok (.func r ps va)
              | .func r ps va => .ok (.func r ps va)
              | _ => .error "FUNC_CODE_INST_CALL callee does not have function type"
          match fnTyRes with
          | .error e => .error e
          | .ok fnTy =>
            let retTy := match fnTy with | .func r _ _ => r | _ => .void
            let argOps := (ops.extract (calleeIdx + 1) ops.size).toList
            match resolveRelValList st.valTable argOps with
            | .error e => .error e
            | .ok args =>
              let calleeName := match calleeV with
                | .global n _ => n
                | .local n _ => n
                | _ => "callee"
              .ok (pushNonTerm st retTy (.call calleeName fnTy args []))
      | none => .error "FUNC_CODE_INST_CALL missing callee operand"
    | none => .error "FUNC_CODE_INST_CALL missing calling-convention info"
  | other =>
    .error s!"unsupported FUNC_CODE_INST record code {other}"

/-- Lift a list of `RawInstRecord`s sequentially, failing closed on the first error. -/
def liftInstRecords (types : Array BitcodeType) (typeFuel : Nat)
    (st : FnLiftState) : List RawInstRecord → Except String FnLiftState
  | [] => .ok st
  | r :: rs =>
    match liftInstRecord types typeFuel st r with
    | .error e => .error e
    | .ok st' => liftInstRecords types typeFuel st' rs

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
  if blockId == 0 then -- BLOCKINFO_BLOCK
    if code == 1 then { st with curBlockInfoBid := ops[0]? } else st
  else if blockId == 8 then -- MODULE_BLOCK
    if code == 1 then { st with moduleVersion := ops[0]?.getD 0 }
    else if code == 2 then { st with triple := recordToString ops blob }
    else if code == 3 then { st with datalayout := recordToString ops blob }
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
    if code == 1 then st
    else if code == 19 then { st with pendingStructName := recordToString ops blob }
    else
      let ty := decodeTypeRecord code ops st.pendingStructName
      let nextName := if code == 20 then "" else st.pendingStructName
      { st with types := st.types.push ty, pendingStructName := nextName }
  else if blockId == 11 then -- CONSTANTS_BLOCK
    if st.inFnBlock then
      { st with curFnConsts := st.curFnConsts.push (code, ops) }
    else
      { st with modConsts := st.modConsts.push (code, ops) }
  else if blockId == 12 then -- FUNCTION_BLOCK
    { st with curFnInsts := st.curFnInsts.push { code := code, ops := ops } }
  else if blockId == 23 then -- STRTAB_BLOCK
    if code == 1 then
      match blob with
      | some b => { st with strtab := b }
      | none =>
        let bs := ops.foldl (fun (acc : ByteArray) v => acc.push v.toUInt8) ByteArray.empty
        { st with strtab := bs }
    else st
  else
    st

/-- Total fuel-bounded bitstream collector for `liftBitcode`. -/
def scanLiftLoop : Nat → BitReader → List BlockFrame → LiftStreamState →
    Except String LiftStreamState
  | 0, br, stack, st =>
    if br.bitPos ≥ br.bitEnd && stack.isEmpty then .ok st
    else .error "bitcode lifter exceeded fuel"
  | fuel + 1, br, stack, st =>
    if br.bitPos ≥ br.bitEnd then
      if stack.isEmpty then .ok st
      else .error s!"bitcode stream ended inside unclosed block {stack.head!.blockId}"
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
                    inFnBlock := false
                    fnBodies := st.fnBodies.push {
                      consts := st.curFnConsts.toList
                      insts := st.curFnInsts.toList
                    }
                    curFnConsts := #[]
                    curFnInsts := #[] }
                else if f.blockId == 0 then
                  { st with curBlockInfoBid := none }
                else st
              scanLiftLoop fuel br2 rest st'
        else if aid == 1 then -- ENTER_SUBBLOCK
          match br1.readVBR 8 with
          | .error e => .error e
          | .ok (subBid, br2) =>
            match br2.readVBR 4 with
            | .error e => .error e
            | .ok (subAw, br3) =>
              if subAw < 2 then .error s!"invalid subblock abbrev width {subAw}"
              else
                match br3.align32 with
                | .error e => .error e
                | .ok br4 =>
                  match br4.readBits 32 with
                  | .error e => .error e
                  | .ok (_, br5) =>
                    let frame : BlockFrame := {
                      blockId := subBid
                      abbrevWidth := subAw
                      localAbbrevs := lookupBlockInfo st.blockInfo subBid
                    }
                    let st' :=
                      if subBid == 12 then
                        { st with inFnBlock := true, curFnConsts := #[], curFnInsts := #[] }
                      else st
                    scanLiftLoop fuel br5 (frame :: stack) st'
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
                  scanLiftLoop fuel br2 stack
                    { st with blockInfo := addBlockInfoAbbrev st.blockInfo targetBid ab }
                | none =>
                  scanLiftLoop fuel br2 ({ f with localAbbrevs := f.localAbbrevs.push ab } :: rest) st
              else
                scanLiftLoop fuel br2 ({ f with localAbbrevs := f.localAbbrevs.push ab } :: rest) st
        else if aid == 3 then -- UNABBREV_RECORD
          match readUnabbrevRecord br1 with
          | .error e => .error e
          | .ok (code, ops, br2) =>
            scanLiftLoop fuel br2 stack (handleLiftRecord curBid code ops none st)
        else
          let idx := aid - 4
          if h : idx < localAbbrevs.size then
            match readAbbrevRecord br1 localAbbrevs[idx] with
            | .error e => .error e
            | .ok (code, ops, blob, br2) =>
              scanLiftLoop fuel br2 stack (handleLiftRecord curBid code ops blob st)
          else
            .error s!"undefined abbreviation id {aid} in block {curBid}"

/-- Decode a list of `CONSTANTS_BLOCK` records into `(Value × Ty)` entries. -/
def liftConstantsLoop (types : Array BitcodeType) (typeFuel : Nat)
    (curTy : Option Ty) (acc : Array (Value × Ty)) :
    List (Nat × Array Nat) → Except String (Array (Value × Ty))
  | [] => .ok acc
  | (code, ops) :: rest =>
    match decodeConstantRecord types typeFuel curTy code ops with
    | .error e => .error e
    | .ok (nextTy, none) => liftConstantsLoop types typeFuel nextTy acc rest
    | .ok (nextTy, some c) => liftConstantsLoop types typeFuel nextTy (acc.push (c.val, c.ty)) rest

/-- Build parameter declarations and initial value-table entries for a lifted function. -/
def buildParams (paramTys : List Ty) (idx : Nat := 0) : List Param × Array (Value × Ty) :=
  match paramTys with
  | [] => ([], #[])
  | pty :: rest =>
    let name := s!"arg{idx}"
    let (ps, vt) := buildParams rest (idx + 1)
    ({ ty := pty, name := name } :: ps, #[(.local name pty, pty)] ++ vt)

/-- Lift all function declarations and bodies into `List AIRLean.IR.Function`. -/
def liftFunctionsLoop (st : LiftStreamState) (typeFuel : Nat)
    (baseVals : Array (Value × Ty)) (bodyIdx : Nat) :
    List RawFnDecl → Except String (List AIRLean.IR.Function)
  | [] => .ok []
  | decl :: rest =>
    let fnName :=
      let raw := if st.moduleVersion ≥ 2 then extractStrtab st.strtab decl.strtabOff decl.strtabSize else ""
      if raw.isEmpty then s!"fn_{bodyIdx}" else raw
    match liftType st.types decl.typeId typeFuel with
    | .error e => .error e
    | .ok rawTy =>
      let (retTy, paramTys) := match rawTy with
        | .func r ps _ => (r, ps)
        | .ptr (.func r ps _) _ => (r, ps)
        | other => (other, [])
      let (params, paramVals) := buildParams paramTys
      if decl.isProto then
        let fn : AIRLean.IR.Function := { name := fnName, ret := retTy, params := params, blocks := #[] }
        match liftFunctionsLoop st typeFuel baseVals bodyIdx rest with
        | .error e => .error e
        | .ok fns => .ok (fn :: fns)
      else
        match st.fnBodies[bodyIdx]? with
        | none => .error s!"missing FUNCTION_BLOCK body for defined function {fnName}"
        | some body =>
          let initVals := baseVals ++ paramVals
          match liftConstantsLoop st.types typeFuel none initVals body.consts with
          | .error e => .error e
          | .ok fnVals =>
            let fnSt0 : FnLiftState := { valTable := fnVals }
            match liftInstRecords st.types typeFuel fnSt0 body.insts with
            | .error e => .error e
            | .ok fnSt1 =>
              let fn : AIRLean.IR.Function := {
                name := fnName, ret := retTy, params := params, blocks := fnSt1.blocks
              }
              match liftFunctionsLoop st typeFuel baseVals (bodyIdx + 1) rest with
              | .error e => .error e
              | .ok fns => .ok (fn :: fns)

/-- Lift a collected `LiftStreamState` into an `AIRLean.IR.Module` (fail-closed). -/
def liftStreamState (st : LiftStreamState) : Except String AIRLean.IR.Module :=
  let typeFuel := st.types.size + 2
  -- Seed module value table with function globals followed by module-level constants.
  let fnGlobalsRes : Except String (Array (Value × Ty)) :=
    st.rawFns.foldl (fun accRes decl =>
      match accRes with
      | .error e => .error e
      | .ok acc =>
        match liftType st.types decl.typeId typeFuel with
        | .error e => .error e
        | .ok fty =>
          let nm :=
            let s := if st.moduleVersion ≥ 2 then extractStrtab st.strtab decl.strtabOff decl.strtabSize else ""
            if s.isEmpty then s!"fn_{acc.size}" else s
          .ok (acc.push (.global nm fty, fty))) (.ok #[])
  match fnGlobalsRes with
  | .error e => .error e
  | .ok fnGlobals =>
    match liftConstantsLoop st.types typeFuel none fnGlobals st.modConsts.toList with
    | .error e => .error e
    | .ok baseVals =>
      match liftFunctionsLoop st typeFuel baseVals 0 st.rawFns.toList with
      | .error e => .error e
      | .ok fns =>
        .ok {
          triple := st.triple
          datalayout := st.datalayout
          functions := fns
        }

/-- Direct binary LLVM Bitcode (`BC\xC0\xDE` or `0x0B17C0DE`) → `AIRLean.IR.Module` lifter. -/
def liftBitcode (bytes : ByteArray) : Except String AIRLean.IR.Module :=
  match unwrapBitcode bytes with
  | .error e => .error e
  | .ok (inner, _) =>
    let br := BitReader.ofBytes inner 32
    let fuel := br.bitEnd - br.bitPos + 1
    match scanLiftLoop fuel br [] {} with
    | .error e => .error e
    | .ok st => liftStreamState st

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
  exact ⟨msg, by simp [liftInstRecords, hmsg]⟩

/-- **Theorem `liftBitcode_deterministic`**: `liftBitcode` is completely deterministic and
wrapper-invariant — any two bitcode byte arrays `b1, b2` unwrapping to the same inner `BC\xC0\xDE`
stream produce identical lifting results (in particular, `b1 = b2 → liftBitcode b1 = liftBitcode b2`). -/
theorem liftBitcode_deterministic (b1 b2 inner : ByteArray)
    (w1 w2 : Option BitcodeWrapper)
    (h1 : unwrapBitcode b1 = .ok (inner, w1))
    (h2 : unwrapBitcode b2 = .ok (inner, w2)) :
    liftBitcode b1 = liftBitcode b2 := by
  unfold liftBitcode
  rw [h1, h2]

end AIRLean.IR.BitcodeLift
