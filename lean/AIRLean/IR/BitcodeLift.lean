import AIRLean.IR.Bitcode
import AIRLean.IR.Syntax

/-!
# Direct Binary LLVM Bitcode → `AIRLean.IR.Module` Lifter (`IR/BitcodeLift.lean`)
-/

namespace AIRLean.IR.BitcodeLift
open AIRLean.IR AIRLean.IR.Bitcode

def decodeSignedVBR (raw : Nat) : Int :=
  if (raw &&& 1) == 0 then Int.ofNat (raw >>> 1)
  else if raw == 1 then -(Int.ofNat (1 <<< 63))
  else -(Int.ofNat (raw >>> 1))

private def floatBinOps : Array BinOp := #[.fadd, .fsub, .fmul, .fdiv, .frem]
private def intBinOps : Array BinOp := #[.add, .sub, .mul, .udiv, .sdiv, .urem, .srem, .shl, .lshr, .ashr, .and, .or, .xor]
private def castOps : Array CastOp := #[.trunc, .zext, .sext, .fptoui, .fptosi, .uitofp, .sitofp, .fptrunc, .fpext, .ptrtoint, .inttoptr, .bitcast, .addrspacecast]
private def fcmpPreds : Array FCmp := #[.false, .oeq, .ogt, .oge, .olt, .ole, .one, .ord, .uno, .ueq, .ugt, .uge, .ult, .ule, .une, .true]
private def icmpPreds : Array ICmp := #[.eq, .ne, .ugt, .uge, .ult, .ule, .sgt, .sge, .slt, .sle]

private def lookupCode {α : Type} (tbl : Array α) (idx : Nat) (label : String) (raw : Nat) : Except String α :=
  (tbl[idx]?).elim (.error s!"unknown {label} {raw}") .ok

def decodeBinOp (isFloat : Bool) (opc : Nat) : Except String BinOp :=
  if isFloat then lookupCode floatBinOps opc "floating-point binop opcode" opc
  else lookupCode intBinOps opc "integer binop opcode" opc

def decodeCastOp (opc : Nat) : Except String CastOp := lookupCode castOps opc "cast opcode" opc
def decodeFCmpPred (pred : Nat) : Except String FCmp := lookupCode fcmpPreds pred "fcmp predicate" pred
def decodeICmpPred (pred : Nat) : Except String ICmp :=
  if pred ≥ 32 then lookupCode icmpPreds (pred - 32) "icmp predicate" pred else .error s!"unknown icmp predicate {pred}"

def isFloatTy : Ty → Bool
  | .float _ | .vec _ (.float _) => true | _ => false

def isSupportedInstCode : Nat → Bool
  | 1 | 2 | 3 | 4 | 5 | 10 | 11 | 16 | 19 | 20 | 24 | 28 | 29 | 34 | 43 | 44 => true | _ => false

def liftTypeIdList (liftOne : Nat → Except String Ty) (tids : List Nat) : Except String (List Ty) := tids.mapM liftOne

def liftType (types : Array BitcodeType) (tid : Nat) : Nat → Except String Ty
  | 0 => .error s!"type resolution exceeded fuel for type id {tid}"
  | fuel + 1 =>
    if h : tid < types.size then
      match types[tid] with
      | .void => .ok .void | .half => .ok (.float .half) | .bfloat => .ok (.float .bfloat)
      | .float => .ok (.float .float) | .double => .ok (.float .double)
      | .label => .ok .label | .metadata => .ok .metadata
      | .integer bits => if bits == 0 then .error s!"invalid 0-bit integer type at id {tid}" else .ok (.int bits)
      | .pointer pointee aspace => do .ok (.ptr (← liftType types pointee fuel) aspace)
      | .opaquePointer aspace => .ok (.ptr (.int 8) aspace)
      | .array n elemTy => do .ok (.arr n (← liftType types elemTy fuel))
      | .vector n elemTy => do .ok (.vec n (← liftType types elemTy fuel))
      | .structAnon isPacked fields => do .ok (.struct (← liftTypeIdList (liftType types · fuel) fields.toList) isPacked)
      | .structNamed name _ _ => if name.isEmpty then .error s!"unnamed structNamed entry at type id {tid}" else .ok (.named name)
      | .function isVarArg retTy paramTys => do
        .ok (.func (← liftType types retTy fuel) (← liftTypeIdList (liftType types · fuel) paramTys.toList) isVarArg)
      | .x86Fp80 => .error s!"unsupported bitcode type x86_fp80 at id {tid}"
      | .fp128 => .error s!"unsupported bitcode type fp128 at id {tid}"
      | .ppcFp128 => .error s!"unsupported bitcode type ppc_fp128 at id {tid}"
      | .token => .error s!"unsupported bitcode type token at id {tid}"
      | .opaque => .error s!"unsupported opaque bitcode type at id {tid}"
      | .unknown code => .error s!"unknown bitcode type record code {code} at id {tid}"
    else .error s!"type id {tid} out of bounds (table size {types.size})"

def isSupportedBitcodeType : BitcodeType → Prop
  | .void | .half | .bfloat | .float | .double | .label | .metadata
  | .integer _ | .pointer _ _ | .opaquePointer _ | .array _ _ | .vector _ _
  | .structAnon _ _ | .structNamed _ _ _ | .function _ _ _ => True
  | .x86Fp80 | .fp128 | .ppcFp128 | .token | .opaque | .unknown _ => False

theorem liftType_total_sound (types : Array BitcodeType) (tid fuel : Nat) (ty : Ty)
    (h : liftType types tid fuel = .ok ty) :
    ∃ (hlt : tid < types.size), isSupportedBitcodeType (types[tid]'hlt) ∧ 0 < fuel := by
  cases fuel with
  | zero => simp [liftType] at h
  | succ f =>
    unfold liftType at h; split at h
    · rename_i hlt; refine ⟨hlt, ?_, Nat.zero_lt_succ f⟩
      cases ht : types[tid] <;> first | trivial | simp [ht] at h
    · cases h

structure LiftedConst where
  ty : Ty
  val : Value
  deriving Repr, Inhabited

def decodeConstantRecord (types : Array BitcodeType) (typeFuel : Nat)
    (curTy : Option Ty) (code : Nat) (ops : Array Nat) :
    Except String (Option Ty × Option LiftedConst) :=
  let withTy (tag : String) (f : Ty → Except String Value) := do
    let some ty := curTy | .error s!"{tag} without active CST_CODE_SETTYPE"
    .ok (some ty, some { ty, val := ← f ty })
  match code with
  | 1 => (ops[0]?).elim (.error "CST_CODE_SETTYPE missing type id operand") fun tid => do
      .ok (some (← liftType types tid typeFuel), none)
  | 2 => withTy "CST_CODE_NULL" fun ty => .ok (.null ty)
  | 3 => withTy "CST_CODE_UNDEF" fun ty => .ok (.undef ty)
  | 4 | 5 =>
    let tag := if code == 4 then "CST_CODE_INTEGER" else "CST_CODE_WIDE_INTEGER"
    withTy tag fun ty => (ops[0]?).elim (.error s!"{tag} missing value operand") fun raw => .ok (.int ty (decodeSignedVBR raw))
  | 6 => withTy "CST_CODE_FLOAT" fun ty => (ops[0]?).elim (.error "CST_CODE_FLOAT missing bits operand") fun bits => .ok (.float ty bits)
  | 24 => withTy "CST_CODE_POISON" fun ty => .ok (.poison ty)
  | other => .error s!"unsupported CONSTANTS_BLOCK record code {other}"

structure RawInstRecord where
  code : Nat
  ops : Array Nat
  deriving Repr, BEq, Inhabited

structure FnLiftState where
  valTable : Array (Value × Ty) := #[]
  blocks : Array Block := #[]
  curBlockIdx : Nat := 0
  curInstrs : Array Instr := #[]
  declaredBlocks : Nat := 0
  instCounter : Nat := 0
  deriving Repr, Inhabited

def resolveValRel (valTable : Array (Value × Ty)) (relId : Nat) : Except String (Value × Ty) :=
  if relId == 0 || relId > valTable.size then
    .error s!"unresolved relative value id {relId} (value table size {valTable.size})"
  else
    let absIdx := valTable.size - relId
    if h : absIdx < valTable.size then .ok valTable[absIdx] else .error s!"unresolved value index {absIdx}"

def resolveValAbs (valTable : Array (Value × Ty)) (absId : Nat) : Except String (Value × Ty) :=
  if h : absId < valTable.size then .ok valTable[absId]
  else .error s!"unresolved absolute value id {absId} (value table size {valTable.size})"

def bbLabel (idx : Nat) : String := s!"bb{idx}"

def finishBlock (st : FnLiftState) (term : Instr) : FnLiftState :=
  { st with blocks := st.blocks.push { label := bbLabel st.curBlockIdx, instrs := st.curInstrs.push term },
            curBlockIdx := st.curBlockIdx + 1, curInstrs := #[], instCounter := st.instCounter + 1 }

def pushNonTerm (st : FnLiftState) (ty : Ty) (op : Op) (flags : Flags := []) : FnLiftState :=
  let line := st.instCounter + 1
  match ty with
  | .void => { st with curInstrs := st.curInstrs.push { res := none, ty := .void, op, flags, line }, instCounter := line }
  | _ =>
    let name := s!"v{st.valTable.size}"
    { st with valTable := st.valTable.push (.local name ty, ty),
              curInstrs := st.curInstrs.push { res := some name, ty, op, flags, line }, instCounter := line }

def resolveRelValList (valTable : Array (Value × Ty)) (rids : List Nat) : Except String (List Value) :=
  rids.mapM fun rid => (·.1) <$> resolveValRel valTable rid

def resolvePhiPairs (valTable : Array (Value × Ty)) : List Nat → Except String (List (Value × String))
  | [] => .ok []
  | [_] => .error "FUNC_CODE_INST_PHI has trailing unpaired operand"
  | rawVal :: bbIdx :: rest => do
    let targetIdx : Int := Int.ofNat valTable.size - decodeSignedVBR rawVal
    if targetIdx < 0 then .error s!"FUNC_CODE_INST_PHI unresolved value index {targetIdx}"
    else .ok (((← resolveValAbs valTable targetIdx.toNat).1, bbLabel bbIdx) :: (← resolvePhiPairs valTable rest))

private def decodeAlign (raw : Nat) : Option Nat := if raw == 0 then none else some (1 <<< (raw - 1))

def liftInstRecord (types : Array BitcodeType) (typeFuel : Nat)
    (st : FnLiftState) (rec : RawInstRecord) : Except String FnLiftState :=
  let ops := rec.ops; let line := st.instCounter + 1
  let finishOp (op : Op) := finishBlock st { res := none, ty := .void, op, line }
  let valRel (r : Nat) := (·.1) <$> resolveValRel st.valTable r
  let req1 (i : Nat) (msg : String) := (ops[i]?).elim (.error msg) .ok
  let req2 (i j : Nat) (msg : String) := match ops[i]?, ops[j]? with | some a, some b => .ok (a, b) | _, _ => .error msg
  let req3 (msg : String) := match ops[0]?, ops[1]?, ops[2]? with | some a, some b, some c => .ok (a, b, c) | _, _, _ => .error msg
  match rec.code with
  | 1 => do .ok { st with declaredBlocks := ← req1 0 "FUNC_CODE_DECLAREBLOCKS missing block count" }
  | 2 => do
    let (lhsR, rhsR, opc) ← req3 "FUNC_CODE_INST_BINOP missing operands"
    let (lv, lty) ← resolveValRel st.valTable lhsR
    .ok (pushNonTerm st lty (.bin (← decodeBinOp (isFloatTy lty) opc) lv (← valRel rhsR)))
  | 3 => do
    let (valR, dstTid, opc) ← req3 "FUNC_CODE_INST_CAST missing operands"
    let v ← valRel valR; let dstTy ← liftType types dstTid typeFuel
    .ok (pushNonTerm st dstTy (.cast (← decodeCastOp opc) v dstTy))
  | 4 | 43 => do
    let (inb, srcTid, baseR) ← req3 "FUNC_CODE_INST_GEP missing operands"
    let srcTy ← liftType types srcTid typeFuel
    let (baseV, baseTy) ← resolveValRel st.valTable baseR
    let idxs ← resolveRelValList st.valTable (ops.extract 3 ops.size).toList
    let aspace := match baseTy with | .ptr _ a => a | _ => 0
    .ok (pushNonTerm st (.ptr srcTy aspace) (.gep srcTy baseV idxs) (if inb != 0 then ["inbounds"] else []))
  | 5 | 29 => do
    let (tR, fR, cR) ← req3 "FUNC_CODE_INST_SELECT missing operands"
    let (tv, tty) ← resolveValRel st.valTable tR
    .ok (pushNonTerm st tty (.select (← valRel cR) tv (← valRel fR)))
  | 10 => do
    if ops.isEmpty then .ok (finishOp (.ret none))
    else .ok (finishOp (.ret (some (← valRel (← req1 0 "FUNC_CODE_INST_RET missing value operand")))))
  | 11 => do
    if ops.size == 1 then .ok (finishOp (.br (bbLabel (ops[0]?.getD 0))))
    else if ops.size ≥ 3 then
      let (tBb, fBb, cR) ← req3 "FUNC_CODE_INST_BR missing conditional operands"
      .ok (finishOp (.condbr (← valRel cR) (bbLabel tBb) (bbLabel fBb)))
    else .error s!"FUNC_CODE_INST_BR invalid operand count {ops.size}"
  | 16 => do
    let pty ← liftType types (← req1 0 "FUNC_CODE_INST_PHI missing type operand") typeFuel
    .ok (pushNonTerm st pty (.phi (← resolvePhiPairs st.valTable (ops.extract 1 ops.size).toList)))
  | 19 => do
    let (allocTid, cntR) ← req2 0 2 "FUNC_CODE_INST_ALLOCA missing operands"
    let allocTy ← liftType types allocTid typeFuel
    .ok (pushNonTerm st (.ptr allocTy 0) (.alloca allocTy (some (← valRel cntR)) (decodeAlign ((ops[3]?.getD 0) &&& 0x1f))))
  | 20 => do
    let (ptrV, ptrTy) ← resolveValRel st.valTable (← req1 0 "FUNC_CODE_INST_LOAD missing pointer operand")
    let lty ← if ops.size ≥ 4 then liftType types (ops[1]?.getD 0) typeFuel
      else match ptrTy with | .ptr pty _ => .ok pty | _ => .error "FUNC_CODE_INST_LOAD on non-pointer without explicit type"
    .ok (pushNonTerm st lty (.load lty ptrV (decodeAlign (ops[if ops.size ≥ 4 then 2 else 1]?.getD 0))))
  | 24 | 44 => do
    let (ptrR, valR) ← req2 0 1 "FUNC_CODE_INST_STORE missing operands"
    .ok (pushNonTerm st .void (.store (← valRel valR) (← valRel ptrR) (decodeAlign (ops[2]?.getD 0))))
  | 28 => do
    let (lhsR, rhsR, pred) ← req3 "FUNC_CODE_INST_CMP2 missing operands"
    let (lv, lty) ← resolveValRel st.valTable lhsR; let rv ← valRel rhsR
    let op ← if isFloatTy lty then (.fcmp · lv rv) <$> decodeFCmpPred pred else (.icmp · lv rv) <$> decodeICmpPred pred
    .ok (pushNonTerm st (.int 1) op)
  | 34 => do
    let ccInfo ← req1 1 "FUNC_CODE_INST_CALL missing calling-convention info"
    let hasExplicitFnTy := ((ccInfo >>> 15) &&& 1) != 0
    let calleeIdx := if hasExplicitFnTy then 3 else 2
    let (calleeV, calleeTy) ← resolveValRel st.valTable (← req1 calleeIdx "FUNC_CODE_INST_CALL missing callee operand")
    let fnTy ← if hasExplicitFnTy then liftType types (ops[2]?.getD 0) typeFuel
      else match calleeTy with
        | .ptr (.func r ps va) _ | .func r ps va => .ok (.func r ps va)
        | _ => .error "FUNC_CODE_INST_CALL callee does not have function type"
    let retTy := match fnTy with | .func r _ _ => r | _ => .void
    let args ← resolveRelValList st.valTable (ops.extract (calleeIdx + 1) ops.size).toList
    let calleeName := match calleeV with | .global n _ | .local n _ => n | _ => "callee"
    .ok (pushNonTerm st retTy (.call calleeName fnTy args []))
  | other => .error s!"unsupported FUNC_CODE_INST record code {other}"

def liftInstRecords (types : Array BitcodeType) (typeFuel : Nat) (st : FnLiftState) :
    List RawInstRecord → Except String FnLiftState
  | [] => .ok st
  | r :: rs => do liftInstRecords types typeFuel (← liftInstRecord types typeFuel st r) rs

structure RawFnBody where
  consts : List (Nat × Array Nat) := []
  insts : List RawInstRecord := []
  deriving Repr, Inhabited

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

def handleLiftRecord (blockId code : Nat) (ops : Array Nat) (blob : Option ByteArray)
    (st : LiftStreamState) : LiftStreamState :=
  match blockId, code with
  | 0, 1 => { st with curBlockInfoBid := ops[0]? }
  | 8, 1 => { st with moduleVersion := ops[0]?.getD 0 }
  | 8, 2 => { st with triple := recordToString ops blob }
  | 8, 3 => { st with datalayout := recordToString ops blob }
  | 8, 8 => match decodeFnDecl st.moduleVersion ops with | some d => { st with rawFns := st.rawFns.push d } | none => st
  | 17, _ => let (types, pendingStructName) := decodeTypeStep code ops blob st.types st.pendingStructName; { st with types, pendingStructName }
  | 11, _ => if st.inFnBlock then { st with curFnConsts := st.curFnConsts.push (code, ops) } else { st with modConsts := st.modConsts.push (code, ops) }
  | 12, _ => { st with curFnInsts := st.curFnInsts.push { code, ops } }
  | 23, 1 => { st with strtab := blobOrBytes ops blob }
  | _, _ => st

private def liftHooks : StreamHooks LiftStreamState :=
  { getBlockInfo := (·.blockInfo)
    setBlockInfo := fun st bi => { st with blockInfo := bi }
    getCurBlockInfoBid := (·.curBlockInfoBid)
    onEnterBlock := fun subBid st => if subBid == 12 then { st with inFnBlock := true, curFnConsts := #[], curFnInsts := #[] } else st
    onEndBlock := fun bid st =>
      if bid == 12 then
        { st with inFnBlock := false, fnBodies := st.fnBodies.push { consts := st.curFnConsts.toList, insts := st.curFnInsts.toList },
                  curFnConsts := #[], curFnInsts := #[] }
      else if bid == 0 then { st with curBlockInfoBid := none } else st
    onRecord := handleLiftRecord
    fuelErr := "bitcode lifter exceeded fuel"
    subAwErr := fun subAw _ => s!"invalid subblock abbrev width {subAw}"
    undefAbbrevErr := fun aid curBid _ => s!"undefined abbreviation id {aid} in block {curBid}" }

def scanLiftLoop : Nat → BitReader → List BlockFrame → LiftStreamState → Except String LiftStreamState :=
  scanStreamLoop liftHooks

def liftConstantsLoop (types : Array BitcodeType) (typeFuel : Nat) (curTy : Option Ty) (acc : Array (Value × Ty)) :
    List (Nat × Array Nat) → Except String (Array (Value × Ty))
  | [] => .ok acc
  | (code, ops) :: rest => do
    let (nextTy, c?) ← decodeConstantRecord types typeFuel curTy code ops
    liftConstantsLoop types typeFuel nextTy (match c? with | some c => acc.push (c.val, c.ty) | none => acc) rest

def buildParams (paramTys : List Ty) (idx : Nat := 0) : List Param × Array (Value × Ty) :=
  match paramTys with
  | [] => ([], #[])
  | pty :: rest =>
    let name := s!"arg{idx}"; let (ps, vt) := buildParams rest (idx + 1)
    ({ ty := pty, name } :: ps, #[(.local name pty, pty)] ++ vt)

private def fnNameOf (st : LiftStreamState) (decl : RawFnDecl) (fallbackIdx : Nat) : String :=
  let raw := if st.moduleVersion ≥ 2 then extractStrtab st.strtab decl.strtabOff decl.strtabSize else ""
  if raw.isEmpty then s!"fn_{fallbackIdx}" else raw

def liftFunctionsLoop (st : LiftStreamState) (typeFuel : Nat) (baseVals : Array (Value × Ty)) (bodyIdx : Nat) :
    List RawFnDecl → Except String (List AIRLean.IR.Function)
  | [] => .ok []
  | decl :: rest => do
    let fnName := fnNameOf st decl bodyIdx
    let (retTy, paramTys) := match ← liftType st.types decl.typeId typeFuel with
      | .func r ps _ | .ptr (.func r ps _) _ => (r, ps) | other => (other, [])
    let (params, paramVals) := buildParams paramTys
    if decl.isProto then
      .ok ({ name := fnName, ret := retTy, params, blocks := #[] } :: (← liftFunctionsLoop st typeFuel baseVals bodyIdx rest))
    else
      let some body := st.fnBodies[bodyIdx]? | .error s!"missing FUNCTION_BLOCK body for defined function {fnName}"
      let fnVals ← liftConstantsLoop st.types typeFuel none (baseVals ++ paramVals) body.consts
      let fnSt1 ← liftInstRecords st.types typeFuel { valTable := fnVals } body.insts
      .ok ({ name := fnName, ret := retTy, params, blocks := fnSt1.blocks } :: (← liftFunctionsLoop st typeFuel baseVals (bodyIdx + 1) rest))

def liftStreamState (st : LiftStreamState) : Except String AIRLean.IR.Module := do
  let typeFuel := st.types.size + 2
  let fnGlobals ← st.rawFns.foldlM (fun acc decl => do
    let fty ← liftType st.types decl.typeId typeFuel
    .ok (acc.push (.global (fnNameOf st decl acc.size) fty, fty))) #[]
  let baseVals ← liftConstantsLoop st.types typeFuel none fnGlobals st.modConsts.toList
  .ok { triple := st.triple, datalayout := st.datalayout, functions := ← liftFunctionsLoop st typeFuel baseVals 0 st.rawFns.toList }

def liftBitcode (bytes : ByteArray) : Except String AIRLean.IR.Module := do
  let (inner, _) ← unwrapBitcode bytes
  let br := BitReader.ofBytes inner 32
  liftStreamState (← scanLiftLoop (br.bitEnd - br.bitPos + 1) br [] {})

/-! ## Headline Proved Theorems -/

theorem liftBitcode_failClosed_unknownOp (types : Array BitcodeType) (typeFuel : Nat)
    (st : FnLiftState) (rec : RawInstRecord) (hunk : isSupportedInstCode rec.code = false) :
    ∃ msg, liftInstRecord types typeFuel st rec = .error msg := by
  unfold liftInstRecord; unfold isSupportedInstCode at hunk
  split; all_goals first | exact ⟨_, rfl⟩ | simp_all

theorem liftInstRecords_failClosed_unknownOp (types : Array BitcodeType) (typeFuel : Nat)
    (st : FnLiftState) (rec : RawInstRecord) (rest : List RawInstRecord)
    (hunk : isSupportedInstCode rec.code = false) :
    ∃ msg, liftInstRecords types typeFuel st (rec :: rest) = .error msg := by
  obtain ⟨msg, hmsg⟩ := liftBitcode_failClosed_unknownOp types typeFuel st rec hunk
  exact ⟨msg, by simp [liftInstRecords, hmsg, bind, Except.bind]⟩

theorem liftBitcode_deterministic (b1 b2 inner : ByteArray) (w1 w2 : Option BitcodeWrapper)
    (h1 : unwrapBitcode b1 = .ok (inner, w1)) (h2 : unwrapBitcode b2 = .ok (inner, w2)) :
    liftBitcode b1 = liftBitcode b2 := by
  unfold liftBitcode; simp [h1, h2, bind, Except.bind]

end AIRLean.IR.BitcodeLift
