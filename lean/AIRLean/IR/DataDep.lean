import AIRLean.IR.Kernel
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Static data-dependency of kernel addresses and branches

`dataDepBuffers m kernel` computes the sorted list of `[[buffer(k)]]` slots whose loaded data
can flow into a memory address (`gep` index, `inttoptr`, indirect pointer) or control flow
(`condbr`, `switch`) of `kernel`. Used by stage B (`airlean/analyze.py`), controllability
(`airlean/checks/controllability.py`), and recorder deduplication (`MTLREC_KEEP_KERNELS` /
`g_keepsigs`) so data-dependent kernels (gather, scatter, embedding, ...) are not collapsed into
one "represented" launch when their index data differs.
-/

namespace AIRLean.IR.DataDep
open AIRLean.IR Std

private abbrev SlotSet := List Nat

private def unionSlots (a b : SlotSet) : SlotSet :=
  b.foldl (fun acc x => if acc.contains x then acc else x :: acc) a

private def slotsOfVal (m : HashMap String SlotSet) : Value → SlotSet
  | .local n _ => m.getD n []
  | .agg _ es => es.foldl (fun acc v => unionSlots acc (slotsOfVal m v)) []
  | .cexpr _ e =>
    match e with
    | .gep _ _ b idx => idx.foldl (fun acc v => unionSlots acc (slotsOfVal m v)) (slotsOfVal m b)
    | .cast _ v => slotsOfVal m v
    | .bin _ _ a b | .icmp _ a b | .fcmp _ a b => unionSlots (slotsOfVal m a) (slotsOfVal m b)
    | .select c a b => unionSlots (slotsOfVal m c) (unionSlots (slotsOfVal m a) (slotsOfVal m b))
  | _ => []

private def slotsOfVals (m : HashMap String SlotSet) (vs : List Value) : SlotSet :=
  vs.foldl (fun acc v => unionSlots acc (slotsOfVal m v)) []

private def mergeEntry (m : HashMap String SlotSet) (k : String) (s : SlotSet) :
    HashMap String SlotSet × Bool :=
  if s.isEmpty then (m, false)
  else
    let cur := m.getD k []
    let nxt := unionSlots cur s
    if nxt.length == cur.length then (m, false) else (m.insert k nxt, true)

private def mergeNatEntry (m : HashMap Nat SlotSet) (k : Nat) (s : SlotSet) :
    HashMap Nat SlotSet × Bool :=
  if s.isEmpty then (m, false)
  else
    let cur := m.getD k []
    let nxt := unionSlots cur s
    if nxt.length == cur.length then (m, false) else (m.insert k nxt, true)

private def mergeBool (m : HashMap String Bool) (k : String) (b : Bool) :
    HashMap String Bool × Bool :=
  if !b || m.getD k false then (m, false) else (m.insert k true, true)

private def mergeNatBool (m : HashMap Nat Bool) (k : Nat) (b : Bool) :
    HashMap Nat Bool × Bool :=
  if !b || m.getD k false then (m, false) else (m.insert k true, true)

private def mergeFlag (cur b : Bool) : Bool × Bool :=
  if !b || cur then (cur, false) else (true, true)

private def isPtrTy : Ty → Bool
  | .ptr _ _ => true
  | _ => false

private structure State where
  ptr : HashMap String SlotSet := {}
  data : HashMap String SlotSet := {}
  alloca : HashMap String SlotSet := {}
  allocaBuf : HashMap String SlotSet := {}
  allocaTg : HashMap String Bool := {}
  allocaAlloca : HashMap String (List String) := {}
  writtenAlloca : HashMap String SlotSet := {}
  writtenAllocaBuf : HashMap String SlotSet := {}
  writtenAllocaTg : HashMap String Bool := {}
  allocaPtr : HashMap String (List String) := {}
  mayTg : HashMap String Bool := {}
  bufData : HashMap Nat SlotSet := {}
  bufPtr : HashMap Nat SlotSet := {}
  bufMayTg : HashMap Nat Bool := {}
  bufAlloca : HashMap Nat (List String) := {}
  tgData : SlotSet := []
  tgPtr : SlotSet := []
  tgMayTg : Bool := false
  tgAlloca : List String := []
  callDeps : SlotSet := []

private def unionStrs (a b : List String) : List String :=
  b.foldl (fun acc x => if acc.contains x then acc else x :: acc) a

private def mergeStrs (m : HashMap String (List String)) (k : String) (s : List String) :
    HashMap String (List String) × Bool :=
  if s.isEmpty then (m, false)
  else
    let cur := m.getD k []
    let nxt := unionStrs cur s
    if nxt.length == cur.length then (m, false) else (m.insert k nxt, true)

private def mergeNatStrs (m : HashMap Nat (List String)) (k : Nat) (s : List String) :
    HashMap Nat (List String) × Bool :=
  if s.isEmpty then (m, false)
  else
    let cur := m.getD k []
    let nxt := unionStrs cur s
    if nxt.length == cur.length then (m, false) else (m.insert k nxt, true)

private def mergeStrList (cur s : List String) : List String × Bool :=
  if s.isEmpty then (cur, false)
  else
    let nxt := unionStrs cur s
    if nxt.length == cur.length then (cur, false) else (nxt, true)

private def allocasOfVal (m : HashMap String (List String)) : Value → List String
  | .local n _ => m.getD n []
  | .agg _ es => es.foldl (fun acc v => unionStrs acc (allocasOfVal m v)) []
  | .cexpr _ (.gep _ _ b _) => allocasOfVal m b
  | .cexpr _ (.cast op v) =>
    if op == "bitcast" || op == "addrspacecast" then allocasOfVal m v else []
  | .cexpr _ (.select _ a b) => unionStrs (allocasOfVal m a) (allocasOfVal m b)
  | _ => []

private def allocasOfVals (m : HashMap String (List String)) (vs : List Value) : List String :=
  vs.foldl (fun acc v => unionStrs acc (allocasOfVal m v)) []

private def mayTgOfVal (m : HashMap String Bool) : Value → Bool
  | .local n _ => m.getD n false
  | .global _ (.ptr _ as) => as != 2
  | .global _ _ => true
  | .agg _ es => es.foldl (fun acc v => acc || mayTgOfVal m v) false
  | .cexpr _ (.gep _ _ b _) => mayTgOfVal m b
  | .cexpr _ (.cast op v) =>
    if op == "bitcast" || op == "addrspacecast" then mayTgOfVal m v
    else op == "inttoptr"
  | .cexpr _ (.select _ a b) => mayTgOfVal m a || mayTgOfVal m b
  | _ => false

private def mayTgOfVals (m : HashMap String Bool) (vs : List Value) : Bool :=
  vs.foldl (fun acc v => acc || mayTgOfVal m v) false

private def mergeSlotList (cur s : SlotSet) : SlotSet × Bool :=
  if s.isEmpty then (cur, false)
  else
    let nxt := unionSlots cur s
    if nxt.length == cur.length then (cur, false) else (nxt, true)

private structure CallInput where
  argPtrs : List SlotSet
  argDatas : List SlotSet
  argMayTgs : List Bool
  argPointeeData : List SlotSet
  argPointeePtr : List SlotSet
  argPointeeTg : List Bool
  tgData : SlotSet
  tgPtr : SlotSet
  tgMayTg : Bool
  bufData : HashMap Nat SlotSet
  bufPtr : HashMap Nat SlotSet
  bufMayTg : HashMap Nat Bool

private structure CallSummary where
  deps : SlotSet := []
  retPtr : SlotSet := []
  retData : SlotSet := []
  retMayTg : Bool := false
  retParamAllocaIdxs : List Nat := []
  tgData : SlotSet := []
  tgPtr : SlotSet := []
  tgMayTg : Bool := false
  bufData : HashMap Nat SlotSet := {}
  bufPtr : HashMap Nat SlotSet := {}
  bufMayTg : HashMap Nat Bool := {}
  paramWritten : Array (SlotSet × SlotSet × Bool) := #[]

private def isCoherentLoad (callee : String) : Bool :=
  callee.startsWith "air.load." && (callee.splitOn "_coherent").length > 1

private def isCoherentStore (callee : String) : Bool :=
  callee.startsWith "air.store." && (callee.splitOn "_coherent").length > 1

private def isSimdMatrixLoad (callee : String) : Bool :=
  callee.startsWith "air.simdgroup_matrix_" && (callee.splitOn "_load").length > 1

private def isSimdMatrixStore (callee : String) : Bool :=
  callee.startsWith "air.simdgroup_matrix_" && (callee.splitOn "_store").length > 1

private def isAirAtomic (callee : String) : Bool :=
  callee.startsWith "air.atomic." && !callee.startsWith "air.atomic.fence"

private def readPointee (st : State) (p : Value) : SlotSet × SlotSet × Bool × List String :=
  let pSlots := slotsOfVal st.ptr p
  let aNames := allocasOfVal st.allocaPtr p
  let pMayTg := mayTgOfVal st.mayTg p
  let fromBufStored := pSlots.foldl (fun acc k => unionSlots acc (st.bufData.getD k [])) []
  let fromBuf := unionSlots (unionSlots pSlots fromBufStored) (slotsOfVal st.data p)
  let fromAlloca := aNames.foldl (fun acc a => unionSlots acc (st.alloca.getD a [])) []
  let fromTg := if pMayTg then st.tgData else []
  let d := unionSlots (unionSlots fromBuf fromAlloca) fromTg
  let pFromAlloca := aNames.foldl (fun acc a => unionSlots acc (st.allocaBuf.getD a [])) []
  let pFromBuf := pSlots.foldl (fun acc k => unionSlots acc (st.bufPtr.getD k [])) []
  let pFromTg := if pMayTg then st.tgPtr else []
  let pr := unionSlots (unionSlots pFromAlloca pFromBuf) pFromTg
  let tgFromAlloca := aNames.any (fun a => st.allocaTg.getD a false)
  let tgFromBuf := pSlots.any (fun k => st.bufMayTg.getD k false)
  let tgFromTg := pMayTg && st.tgMayTg
  let aFromAlloca := aNames.foldl (fun acc a => unionStrs acc (st.allocaAlloca.getD a [])) []
  let aFromBuf := pSlots.foldl (fun acc k => unionStrs acc (st.bufAlloca.getD k [])) []
  let aFromTg := if pMayTg then st.tgAlloca else []
  let al := unionStrs (unionStrs aFromAlloca aFromBuf) aFromTg
  (d, pr, tgFromAlloca || tgFromBuf || tgFromTg, al)

private def writePointee (st : State) (p : Value) (dv pv : SlotSet) (tv : Bool)
    (av : List String := []) : State × Bool :=
  let aNames := allocasOfVal st.allocaPtr p
  let pSlots := slotsOfVal st.ptr p
  let pMayTg := mayTgOfVal st.mayTg p
  let (alloca', c1) := aNames.foldl (fun (mp, chg) a =>
    let (mp', c') := mergeEntry mp a dv; (mp', chg || c')) (st.alloca, false)
  let (allocaBuf', c2) := aNames.foldl (fun (mp, chg) a =>
    let (mp', c') := mergeEntry mp a pv; (mp', chg || c')) (st.allocaBuf, false)
  let (allocaTg', c3) := aNames.foldl (fun (mp, chg) a =>
    let (mp', c') := mergeBool mp a tv; (mp', chg || c')) (st.allocaTg, false)
  let (wAlloca', c4) := aNames.foldl (fun (mp, chg) a =>
    let (mp', c') := mergeEntry mp a dv; (mp', chg || c')) (st.writtenAlloca, false)
  let (wAllocaBuf', c5) := aNames.foldl (fun (mp, chg) a =>
    let (mp', c') := mergeEntry mp a pv; (mp', chg || c')) (st.writtenAllocaBuf, false)
  let (wAllocaTg', c6) := aNames.foldl (fun (mp, chg) a =>
    let (mp', c') := mergeBool mp a tv; (mp', chg || c')) (st.writtenAllocaTg, false)
  let (bufData', c7) := pSlots.foldl (fun (mp, chg) k =>
    let (mp', c') := mergeNatEntry mp k dv; (mp', chg || c')) (st.bufData, false)
  let (bufPtr', c8) := pSlots.foldl (fun (mp, chg) k =>
    let (mp', c') := mergeNatEntry mp k pv; (mp', chg || c')) (st.bufPtr, false)
  let (bufMayTg', c9) := pSlots.foldl (fun (mp, chg) k =>
    let (mp', c') := mergeNatBool mp k tv; (mp', chg || c')) (st.bufMayTg, false)
  let (tgData', c10) := if pMayTg then mergeSlotList st.tgData dv else (st.tgData, false)
  let (tgPtr', c11) := if pMayTg then mergeSlotList st.tgPtr pv else (st.tgPtr, false)
  let (tgMayTg', c12) := if pMayTg then mergeFlag st.tgMayTg tv else (st.tgMayTg, false)
  let (allocaAlloca', c13) := aNames.foldl (fun (mp, chg) a =>
    let (mp', c') := mergeStrs mp a av; (mp', chg || c')) (st.allocaAlloca, false)
  let (bufAlloca', c14) := pSlots.foldl (fun (mp, chg) k =>
    let (mp', c') := mergeNatStrs mp k av; (mp', chg || c')) (st.bufAlloca, false)
  let (tgAlloca', c15) := if pMayTg then mergeStrList st.tgAlloca av else (st.tgAlloca, false)
  ({ st with alloca := alloca', allocaBuf := allocaBuf', allocaTg := allocaTg',
             allocaAlloca := allocaAlloca',
             writtenAlloca := wAlloca', writtenAllocaBuf := wAllocaBuf', writtenAllocaTg := wAllocaTg',
             bufData := bufData', bufPtr := bufPtr', bufMayTg := bufMayTg', bufAlloca := bufAlloca',
             tgData := tgData', tgPtr := tgPtr', tgMayTg := tgMayTg', tgAlloca := tgAlloca' },
   c1 || c2 || c3 || c4 || c5 || c6 || c7 || c8 || c9 || c10 || c11 || c12 || c13 || c14 || c15)

private def collectDeps (f : Function) (st : State) : SlotSet :=
  f.blocks.foldl (fun acc b =>
    b.instrs.foldl (fun a ins =>
      let s : SlotSet := match ins.op with
        | .gep _ _ idxs => slotsOfVals st.data idxs
        | .cast .inttoptr v _ => slotsOfVal st.data v
        | .condbr c _ _ => slotsOfVal st.data c
        | .switch c _ _ => slotsOfVal st.data c
        | .load _ p _ | .store _ p _ | .atomicrmw _ p _ _ | .cmpxchg p _ _ _ _ _ =>
          slotsOfVal st.data p
        | .call callee _ args _ =>
          if isCoherentLoad callee then
            match args[0]? with | some p => slotsOfVal st.data p | none => []
          else if isCoherentStore callee then
            match args[1]? with | some p => slotsOfVal st.data p | none => []
          else if isSimdMatrixLoad callee then
            slotsOfVals st.data args
          else if isSimdMatrixStore callee then
            slotsOfVals st.data (args.drop 1)
          else if isAirAtomic callee then
            let op := (callee.splitOn ".")[3]?.getD ""
            if op == "cmpxchg" then
              slotsOfVals st.data (args.take 2)
            else
              match args[0]? with | some p => slotsOfVal st.data p | none => []
          else if callee.startsWith "llvm.memcpy" || callee.startsWith "llvm.memmove" then
            slotsOfVals st.data (args.take 3)
          else if callee.startsWith "llvm.memset" then
            let ptrs := match args with
              | dst :: _ :: len :: _ => [dst, len]
              | dst :: _ => [dst]
              | [] => []
            slotsOfVals st.data ptrs
          else []
        | _ => []
      unionSlots a s) acc) st.callDeps

private def retSlots (f : Function) (st : State) : SlotSet × SlotSet × Bool × List Nat :=
  f.blocks.foldl (fun (rp, rd, rt, rpa) b =>
    b.instrs.foldl (fun (p, d, t, pa) ins =>
      match ins.op with
      | .ret (some v) =>
        let aNames := allocasOfVal st.allocaPtr v
        let idxs := (f.params.zipIdx).foldl (fun acc (param, i) =>
          if aNames.contains param.name then unionSlots acc [i] else acc) pa
        (unionSlots p (slotsOfVal st.ptr v), unionSlots d (slotsOfVal st.data v),
         t || mayTgOfVal st.mayTg v, idxs)
      | _ => (p, d, t, pa)) (rp, rd, rt, rpa)) ([], [], false, [])

private def normSlots (s : SlotSet) : List Nat :=
  s.mergeSort (· ≤ ·)

private def normNatSlots (m : HashMap Nat SlotSet) : List (Nat × List Nat) :=
  (m.toList.filterMap fun (k, s) => if s.isEmpty then none else some (k, normSlots s)).mergeSort
    (fun a b => decide (a.1 ≤ b.1))

private def normNatBool (m : HashMap Nat Bool) : List Nat :=
  (m.toList.filterMap fun (k, b) => if b then some k else none).mergeSort (· ≤ ·)

private structure CallKey where
  depth : Nat
  callee : String
  argPtrs : List (List Nat)
  argDatas : List (List Nat)
  argMayTgs : List Bool
  argPointeeData : List (List Nat)
  argPointeePtr : List (List Nat)
  argPointeeTg : List Bool
  tgData : List Nat
  tgPtr : List Nat
  tgMayTg : Bool
  bufData : List (Nat × List Nat)
  bufPtr : List (Nat × List Nat)
  bufMayTg : List Nat
  deriving BEq, Hashable

private abbrev CallCache := HashMap CallKey CallSummary

private def callKey (depth : Nat) (callee : String) (inp : CallInput) : CallKey :=
  { depth
    callee
    argPtrs := inp.argPtrs.map normSlots
    argDatas := inp.argDatas.map normSlots
    argMayTgs := inp.argMayTgs
    argPointeeData := inp.argPointeeData.map normSlots
    argPointeePtr := inp.argPointeePtr.map normSlots
    argPointeeTg := inp.argPointeeTg
    tgData := normSlots inp.tgData
    tgPtr := normSlots inp.tgPtr
    tgMayTg := inp.tgMayTg
    bufData := normNatSlots inp.bufData
    bufPtr := normNatSlots inp.bufPtr
    bufMayTg := normNatBool inp.bufMayTg }

private def stepInstr (m : Module)
    (callSummary : String → CallInput → CallCache → CallSummary × CallCache)
    (st : State) (cache : CallCache) (ins : Instr) : State × Bool × CallCache :=
  let ptr := st.ptr
  let data := st.data
  let alloca := st.alloca
  let allocaBuf := st.allocaBuf
  let allocaTg := st.allocaTg
  let allocaPtr := st.allocaPtr
  let mayTg := st.mayTg
  let bufData := st.bufData
  let bufPtr := st.bufPtr
  let bufMayTg := st.bufMayTg
  let tgData := st.tgData
  let tgPtr := st.tgPtr
  let tgMayTg := st.tgMayTg
  let callDeps := st.callDeps
  let addPtr (r : Option String) (s : SlotSet) (mp : HashMap String SlotSet) :=
    match r with | some n => mergeEntry mp n s | none => (mp, false)
  let addData (r : Option String) (s : SlotSet) (mp : HashMap String SlotSet) :=
    match r with | some n => mergeEntry mp n s | none => (mp, false)
  let addAPtr (r : Option String) (s : List String) (mp : HashMap String (List String)) :=
    match r with | some n => mergeStrs mp n s | none => (mp, false)
  let addMayTg (r : Option String) (b : Bool) (mp : HashMap String Bool) :=
    match r with | some n => mergeBool mp n b | none => (mp, false)
  match ins.op with
  | .alloca _ _ _ =>
    match ins.res with
    | some n =>
      let (ap', c) := mergeStrs allocaPtr n [n]
      ({ st with allocaPtr := ap' }, c, cache)
    | none => (st, false, cache)
  | .gep _ base _ =>
    let (ptr', c1) := addPtr ins.res (slotsOfVal ptr base) ptr
    let (data', c2) := addData ins.res (slotsOfVals data (Kernel.opVals ins.op)) data
    let (ap', c3) := addAPtr ins.res (allocasOfVal allocaPtr base) allocaPtr
    let (mt', c4) := addMayTg ins.res (mayTgOfVal mayTg base) mayTg
    ({ st with ptr := ptr', data := data', allocaPtr := ap', mayTg := mt' }, c1 || c2 || c3 || c4, cache)
  | .cast op v _ =>
    let (ptr', c1) := match op with
      | .bitcast | .addrspacecast => addPtr ins.res (slotsOfVal ptr v) ptr
      | _ => (ptr, false)
    let (ap', c3) := match op with
      | .bitcast | .addrspacecast => addAPtr ins.res (allocasOfVal allocaPtr v) allocaPtr
      | _ => (allocaPtr, false)
    let (mt', c4) := match op with
      | .bitcast | .addrspacecast => addMayTg ins.res (mayTgOfVal mayTg v) mayTg
      | .inttoptr => addMayTg ins.res true mayTg
      | _ => (mayTg, false)
    let (data', c2) := addData ins.res (slotsOfVal data v) data
    ({ st with ptr := ptr', data := data', allocaPtr := ap', mayTg := mt' }, c1 || c2 || c3 || c4, cache)
  | .freeze a =>
    let (ptr', c1) := addPtr ins.res (slotsOfVal ptr a) ptr
    let (data', c2) := addData ins.res (slotsOfVal data a) data
    let (ap', c3) := addAPtr ins.res (allocasOfVal allocaPtr a) allocaPtr
    let (mt', c4) := addMayTg ins.res (mayTgOfVal mayTg a) mayTg
    ({ st with ptr := ptr', data := data', allocaPtr := ap', mayTg := mt' }, c1 || c2 || c3 || c4, cache)
  | .phi inc =>
    let vs := inc.map (·.1)
    let (ptr', c1) := addPtr ins.res (slotsOfVals ptr vs) ptr
    let (data', c2) := addData ins.res (slotsOfVals data vs) data
    let (ap', c3) := addAPtr ins.res (allocasOfVals allocaPtr vs) allocaPtr
    let (mt', c4) := addMayTg ins.res (mayTgOfVals mayTg vs) mayTg
    ({ st with ptr := ptr', data := data', allocaPtr := ap', mayTg := mt' }, c1 || c2 || c3 || c4, cache)
  | .select c t f =>
    let (ptr', c1) := addPtr ins.res (unionSlots (slotsOfVal ptr t) (slotsOfVal ptr f)) ptr
    let (data', c2) := addData ins.res (slotsOfVals data [c, t, f]) data
    let (ap', c3) := addAPtr ins.res (unionStrs (allocasOfVal allocaPtr t) (allocasOfVal allocaPtr f)) allocaPtr
    let (mt', c4) := addMayTg ins.res (mayTgOfVal mayTg t || mayTgOfVal mayTg f) mayTg
    ({ st with ptr := ptr', data := data', allocaPtr := ap', mayTg := mt' }, c1 || c2 || c3 || c4, cache)
  | .insertvalue agg elt _ =>
    let (ptr', c1) := addPtr ins.res (unionSlots (slotsOfVal ptr agg) (slotsOfVal ptr elt)) ptr
    let (data', c2) := addData ins.res (unionSlots (slotsOfVal data agg) (slotsOfVal data elt)) data
    let (ap', c3) := addAPtr ins.res (unionStrs (allocasOfVal allocaPtr agg) (allocasOfVal allocaPtr elt)) allocaPtr
    let (mt', c4) := addMayTg ins.res (mayTgOfVal mayTg agg || mayTgOfVal mayTg elt) mayTg
    ({ st with ptr := ptr', data := data', allocaPtr := ap', mayTg := mt' }, c1 || c2 || c3 || c4, cache)
  | .extractvalue agg _ =>
    let (ptr', c1) := addPtr ins.res (slotsOfVal ptr agg) ptr
    let (data', c2) := addData ins.res (slotsOfVal data agg) data
    let (ap', c3) := addAPtr ins.res (allocasOfVal allocaPtr agg) allocaPtr
    let (mt', c4) := addMayTg ins.res (mayTgOfVal mayTg agg) mayTg
    ({ st with ptr := ptr', data := data', allocaPtr := ap', mayTg := mt' }, c1 || c2 || c3 || c4, cache)
  | .insertelement vec elt idx =>
    let (ptr', c1) := addPtr ins.res (unionSlots (slotsOfVal ptr vec) (slotsOfVal ptr elt)) ptr
    let (data', c2) := addData ins.res (slotsOfVals data [vec, elt, idx]) data
    let (ap', c3) := addAPtr ins.res (unionStrs (allocasOfVal allocaPtr vec) (allocasOfVal allocaPtr elt)) allocaPtr
    let (mt', c4) := addMayTg ins.res (mayTgOfVal mayTg vec || mayTgOfVal mayTg elt) mayTg
    ({ st with ptr := ptr', data := data', allocaPtr := ap', mayTg := mt' }, c1 || c2 || c3 || c4, cache)
  | .extractelement vec idx =>
    let (ptr', c1) := addPtr ins.res (slotsOfVal ptr vec) ptr
    let (data', c2) := addData ins.res (slotsOfVals data [vec, idx]) data
    let (ap', c3) := addAPtr ins.res (allocasOfVal allocaPtr vec) allocaPtr
    let (mt', c4) := addMayTg ins.res (mayTgOfVal mayTg vec) mayTg
    ({ st with ptr := ptr', data := data', allocaPtr := ap', mayTg := mt' }, c1 || c2 || c3 || c4, cache)
  | .shufflevector a b _ =>
    let (ptr', c1) := addPtr ins.res (unionSlots (slotsOfVal ptr a) (slotsOfVal ptr b)) ptr
    let (data', c2) := addData ins.res (slotsOfVals data [a, b]) data
    let (ap', c3) := addAPtr ins.res (unionStrs (allocasOfVal allocaPtr a) (allocasOfVal allocaPtr b)) allocaPtr
    let (mt', c4) := addMayTg ins.res (mayTgOfVal mayTg a || mayTgOfVal mayTg b) mayTg
    ({ st with ptr := ptr', data := data', allocaPtr := ap', mayTg := mt' }, c1 || c2 || c3 || c4, cache)
  | .load _ p _ =>
    let (d, pr, mt, al) := readPointee st p
    let (data', c1) := addData ins.res d data
    let (ptr', c2) := addPtr ins.res pr ptr
    let (mt', c3) := addMayTg ins.res mt mayTg
    let (ap', c4) := addAPtr ins.res al allocaPtr
    ({ st with ptr := ptr', data := data', mayTg := mt', allocaPtr := ap' }, c1 || c2 || c3 || c4, cache)
  | .atomicrmw _ p v _ =>
    let dv := slotsOfVal data v
    let pv := slotsOfVal ptr v
    let tv := mayTgOfVal mayTg v
    let av := allocasOfVal allocaPtr v
    let (dRead, pRead, mtRead, aRead) := readPointee st p
    let (data', c1) := addData ins.res (unionSlots dRead dv) data
    let (ptr', c2) := addPtr ins.res (unionSlots pRead pv) ptr
    let (mt', c3) := addMayTg ins.res (mtRead || tv) mayTg
    let (ap', c4) := addAPtr ins.res (unionStrs aRead av) allocaPtr
    let (st1, c5) := writePointee { st with ptr := ptr', data := data', mayTg := mt', allocaPtr := ap' } p dv pv tv av
    (st1, c1 || c2 || c3 || c4 || c5, cache)
  | .cmpxchg p cmp nw _ _ _ =>
    let dv := slotsOfVals data [cmp, nw]
    let pv := slotsOfVal ptr nw
    let tv := mayTgOfVal mayTg nw
    let av := allocasOfVal allocaPtr nw
    let (dRead, pRead, mtRead, aRead) := readPointee st p
    let (data', c1) := addData ins.res (unionSlots dRead dv) data
    let (ptr', c2) := addPtr ins.res (unionSlots pRead pv) ptr
    let (mt', c3) := addMayTg ins.res (mtRead || tv) mayTg
    let (ap', c4) := addAPtr ins.res (unionStrs aRead av) allocaPtr
    let (st1, c5) := writePointee { st with ptr := ptr', data := data', mayTg := mt', allocaPtr := ap' } p dv pv tv av
    (st1, c1 || c2 || c3 || c4 || c5, cache)
  | .store v p _ =>
    let (st1, c) := writePointee st p (slotsOfVal data v) (slotsOfVal ptr v) (mayTgOfVal mayTg v)
      (allocasOfVal allocaPtr v)
    (st1, c, cache)
  | .call callee _ args _ =>
    if isCoherentLoad callee || isSimdMatrixLoad callee then
      match args[0]? with
      | some p =>
        let (dRead, pRead, mtRead, aRead) := readPointee st p
        let (data', c1) := addData ins.res (unionSlots dRead (slotsOfVals data args)) data
        let (ptr', c2) := addPtr ins.res pRead ptr
        let (mt', c3) := addMayTg ins.res mtRead mayTg
        let (ap', c4) := addAPtr ins.res aRead allocaPtr
        ({ st with ptr := ptr', data := data', mayTg := mt', allocaPtr := ap' }, c1 || c2 || c3 || c4, cache)
      | none =>
        let (data', c1) := addData ins.res (slotsOfVals data args) data
        ({ st with data := data' }, c1, cache)
    else if isCoherentStore callee || isSimdMatrixStore callee then
      match args with
      | v :: p :: _ =>
        let (st1, c) := writePointee st p (slotsOfVal data v) (slotsOfVal ptr v) (mayTgOfVal mayTg v)
          (allocasOfVal allocaPtr v)
        (st1, c, cache)
      | _ => (st, false, cache)
    else if isAirAtomic callee then
      let op := (callee.splitOn ".")[3]?.getD ""
      if op == "load" then
        match args[0]? with
        | some p =>
          let (dRead, pRead, mtRead, aRead) := readPointee st p
          let (data', c1) := addData ins.res (unionSlots dRead (slotsOfVals data args)) data
          let (ptr', c2) := addPtr ins.res pRead ptr
          let (mt', c3) := addMayTg ins.res mtRead mayTg
          let (ap', c4) := addAPtr ins.res aRead allocaPtr
          ({ st with ptr := ptr', data := data', mayTg := mt', allocaPtr := ap' }, c1 || c2 || c3 || c4, cache)
        | none =>
          let (data', c1) := addData ins.res (slotsOfVals data args) data
          ({ st with data := data' }, c1, cache)
      else if op == "store" then
        match args with
        | p :: v :: _ =>
          let (st1, c) := writePointee st p (slotsOfVal data v) (slotsOfVal ptr v) (mayTgOfVal mayTg v)
            (allocasOfVal allocaPtr v)
          (st1, c, cache)
        | _ => (st, false, cache)
      else if op == "cmpxchg" then
        match args with
        | p :: expPtr :: nw :: _ =>
          let (dRead, pRead, mtRead, aRead) := readPointee st p
          let (dExp, _, _, _) := readPointee st expPtr
          let dv := unionSlots (slotsOfVal data nw) dExp
          let pv := slotsOfVal ptr nw
          let tv := mayTgOfVal mayTg nw
          let av := allocasOfVal allocaPtr nw
          let (data', c1) := addData ins.res (unionSlots (unionSlots dRead dExp) (slotsOfVals data args)) data
          let (ptr', c2) := addPtr ins.res (unionSlots pRead pv) ptr
          let (mt', c3) := addMayTg ins.res (mtRead || tv) mayTg
          let (ap', c4) := addAPtr ins.res (unionStrs aRead av) allocaPtr
          let st0 := { st with ptr := ptr', data := data', mayTg := mt', allocaPtr := ap' }
          let (st1, c5) := writePointee st0 p dv pv tv av
          let (st2, c6) := writePointee st1 expPtr (unionSlots dRead dExp) pRead mtRead aRead
          (st2, c1 || c2 || c3 || c4 || c5 || c6, cache)
        | p :: _ =>
          let (dRead, pRead, mtRead, aRead) := readPointee st p
          let (data', c1) := addData ins.res (unionSlots dRead (slotsOfVals data args)) data
          let (ptr', c2) := addPtr ins.res pRead ptr
          let (mt', c3) := addMayTg ins.res mtRead mayTg
          let (ap', c4) := addAPtr ins.res aRead allocaPtr
          ({ st with ptr := ptr', data := data', mayTg := mt', allocaPtr := ap' }, c1 || c2 || c3 || c4, cache)
        | [] => (st, false, cache)
      else
        match args with
        | p :: v :: _ =>
          let dv := slotsOfVal data v
          let pv := slotsOfVal ptr v
          let tv := mayTgOfVal mayTg v
          let av := allocasOfVal allocaPtr v
          let (dRead, pRead, mtRead, aRead) := readPointee st p
          let (data', c1) := addData ins.res (unionSlots dRead (slotsOfVals data args)) data
          let (ptr', c2) := addPtr ins.res (unionSlots pRead pv) ptr
          let (mt', c3) := addMayTg ins.res (mtRead || tv) mayTg
          let (ap', c4) := addAPtr ins.res (unionStrs aRead av) allocaPtr
          let (st1, c5) := writePointee { st with ptr := ptr', data := data', mayTg := mt', allocaPtr := ap' } p dv pv tv av
          (st1, c1 || c2 || c3 || c4 || c5, cache)
        | p :: [] =>
          let (dRead, pRead, mtRead, aRead) := readPointee st p
          let (data', c1) := addData ins.res (unionSlots dRead (slotsOfVals data args)) data
          let (ptr', c2) := addPtr ins.res pRead ptr
          let (mt', c3) := addMayTg ins.res mtRead mayTg
          let (ap', c4) := addAPtr ins.res aRead allocaPtr
          ({ st with ptr := ptr', data := data', mayTg := mt', allocaPtr := ap' }, c1 || c2 || c3 || c4, cache)
        | [] => (st, false, cache)
    else if callee.startsWith "llvm.memcpy" || callee.startsWith "llvm.memmove" then
      match args with
      | dst :: src :: rest =>
        let (dSrc, pSrc, mtSrc, aSrc) := readPointee st src
        let dLen := match rest[0]? with | some len => slotsOfVal data len | none => []
        let (st1, c) := writePointee st dst (unionSlots dSrc dLen) pSrc mtSrc aSrc
        (st1, c, cache)
      | _ => (st, false, cache)
    else if callee.startsWith "llvm.memset" then
      match args with
      | dst :: val :: rest =>
        let dLen := match rest[0]? with | some len => slotsOfVal data len | none => []
        let (st1, c) := writePointee st dst (unionSlots (slotsOfVal data val) dLen) [] false
        (st1, c, cache)
      | _ => (st, false, cache)
    else if (m.functions.find? fun f => f.name == callee && !f.isDecl).isSome then
      let argPtrs := args.map (slotsOfVal ptr)
      let argDatas := args.map (slotsOfVal data)
      let argMayTgs := args.map (mayTgOfVal mayTg)
      let argPointeeData := args.map fun a =>
        (allocasOfVal allocaPtr a).foldl (fun acc an => unionSlots acc (alloca.getD an [])) []
      let argPointeePtr := args.map fun a =>
        (allocasOfVal allocaPtr a).foldl (fun acc an => unionSlots acc (allocaBuf.getD an [])) []
      let argPointeeTg := args.map fun a =>
        (allocasOfVal allocaPtr a).any (fun an => allocaTg.getD an false)
      let (res, cache') := callSummary callee {
        argPtrs, argDatas, argMayTgs, argPointeeData, argPointeePtr, argPointeeTg,
        tgData, tgPtr, tgMayTg, bufData, bufPtr, bufMayTg } cache
      let (cd', c1) := mergeSlotList callDeps res.deps
      let (ptr', c2) := addPtr ins.res res.retPtr ptr
      let (data', c3) := addData ins.res (unionSlots res.retData (slotsOfVals data args)) data
      let (mt', c4) := addMayTg ins.res res.retMayTg mayTg
      let retAllocas := res.retParamAllocaIdxs.foldl (fun acc idx =>
        match args[idx]? with
        | some a => unionStrs acc (allocasOfVal allocaPtr a)
        | none => acc) []
      let (ap', c5) := addAPtr ins.res retAllocas allocaPtr
      let (tg0, c6) := mergeSlotList tgData res.tgData
      let (tp0, c7) := mergeSlotList tgPtr res.tgPtr
      let (tm0, c8) := mergeFlag tgMayTg res.tgMayTg
      let (bd0, c9) := res.bufData.fold (fun (mp, chg) k s =>
        let (mp', c') := mergeNatEntry mp k s; (mp', chg || c')) (bufData, false)
      let (bp0, c10) := res.bufPtr.fold (fun (mp, chg) k s =>
        let (mp', c') := mergeNatEntry mp k s; (mp', chg || c')) (bufPtr, false)
      let (bm0, c11) := res.bufMayTg.fold (fun (mp, chg) k b =>
        let (mp', c') := mergeNatBool mp k b; (mp', chg || c')) (bufMayTg, false)
      let st0 := { st with
        ptr := ptr', data := data', allocaPtr := ap', mayTg := mt', callDeps := cd',
        bufData := bd0, bufPtr := bp0, bufMayTg := bm0,
        tgData := tg0, tgPtr := tp0, tgMayTg := tm0 }
      let (st1, c12) := (args.zipIdx).foldl (fun (accSt, chg) (arg, i) =>
        match res.paramWritten[i]? with
        | none => (accSt, chg)
        | some (wd, wp, wt) =>
          let (accSt', c') := writePointee accSt arg wd wp wt
          (accSt', chg || c')) (st0, false)
      (st1, c1 || c2 || c3 || c4 || c5 || c6 || c7 || c8 || c9 || c10 || c11 || c12, cache')
    else
      let (data', c1) := addData ins.res (slotsOfVals data args) data
      let retMayTg := isPtrTy ins.ty && (args.any (mayTgOfVal mayTg) ||
        args.all fun a => (slotsOfVal ptr a).isEmpty && (allocasOfVal allocaPtr a).isEmpty)
      let (mt', c2) := addMayTg ins.res retMayTg mayTg
      ({ st with data := data', mayTg := mt' }, c1 || c2, cache)
  | _ =>
    let (data', c) := addData ins.res (slotsOfVals data (Kernel.opVals ins.op)) data
    ({ st with data := data' }, c, cache)

private def stepFn (m : Module)
    (callSummary : String → CallInput → CallCache → CallSummary × CallCache)
    (f : Function) (st : State) (cache : CallCache) : State × Bool × CallCache :=
  f.blocks.foldl (fun (acc, chg, c0) b =>
    b.instrs.foldl (fun (s, c, ca) ins =>
      let (s', c', ca') := stepInstr m callSummary s ca ins
      (s', c || c', ca')) (acc, chg, c0)) (st, false, cache)

private def fixFn (m : Module)
    (callSummary : String → CallInput → CallCache → CallSummary × CallCache)
    (f : Function) : Nat → State → CallCache → State × CallCache
  | 0, st, cache => (st, cache)
  | n + 1, st, cache =>
    let (st', chg, cache') := stepFn m callSummary f st cache
    if chg then fixFn m callSummary f n st' cache' else (st', cache')

private def analyzeFn (m : Module) : Nat → Function → State → CallCache → CallSummary × CallCache
  | depth, f, initSt, cache =>
    let callSummary : String → CallInput → CallCache → CallSummary × CallCache :=
      match depth with
      | 0 => fun _ _ c => ({}, c)
      | d + 1 => fun callee inp c =>
        let key := callKey d callee inp
        match c[key]? with
        | some cached => (cached, c)
        | none =>
          match m.functions.find? fun cf => cf.name == callee && !cf.isDecl with
          | some cf =>
            let (cPtr, cData, cMayTg, cAllocaPtr, cAlloca, cAllocaBuf, cAllocaTg) :
                HashMap String SlotSet × HashMap String SlotSet × HashMap String Bool ×
                HashMap String (List String) × HashMap String SlotSet × HashMap String SlotSet ×
                HashMap String Bool :=
              (cf.params.zipIdx).foldl (fun (mp, md, mt, map, ma, mab, mat) (p, i) =>
                let mp' := match inp.argPtrs[i]? with | some s => if s.isEmpty then mp else mp.insert p.name s | none => mp
                let md' := match inp.argDatas[i]? with | some s => if s.isEmpty then md else md.insert p.name s | none => md
                let mt' := if inp.argMayTgs[i]?.getD false then mt.insert p.name true else mt
                let map' := if isPtrTy p.ty then map.insert p.name [p.name] else map
                let ma' := match inp.argPointeeData[i]? with | some s => if s.isEmpty then ma else ma.insert p.name s | none => ma
                let mab' := match inp.argPointeePtr[i]? with | some s => if s.isEmpty then mab else mab.insert p.name s | none => mab
                let mat' := if inp.argPointeeTg[i]?.getD false then mat.insert p.name true else mat
                (mp', md', mt', map', ma', mab', mat')) ({}, {}, {}, {}, {}, {}, {})
            let (res, c') := analyzeFn m d cf {
              ptr := cPtr, data := cData, mayTg := cMayTg,
              allocaPtr := cAllocaPtr, alloca := cAlloca, allocaBuf := cAllocaBuf, allocaTg := cAllocaTg,
              tgData := inp.tgData, tgPtr := inp.tgPtr, tgMayTg := inp.tgMayTg,
              bufData := inp.bufData, bufPtr := inp.bufPtr, bufMayTg := inp.bufMayTg } c
            (res, c'.insert key res)
          | none => ({}, c)
    let fuel := max 16 (f.blocks.size * 4 + 32)
    let (st, cache') := fixFn m callSummary f fuel initSt cache
    let (rp, rd, rt, rpa) := retSlots f st
    let paramWritten := f.params.toArray.map fun p =>
      (st.writtenAlloca.getD p.name [], st.writtenAllocaBuf.getD p.name [], st.writtenAllocaTg.getD p.name false)
    ({ deps := collectDeps f st, retPtr := rp, retData := rd, retMayTg := rt,
       retParamAllocaIdxs := rpa,
       tgData := st.tgData, tgPtr := st.tgPtr, tgMayTg := st.tgMayTg,
       bufData := st.bufData, bufPtr := st.bufPtr, bufMayTg := st.bufMayTg,
       paramWritten }, cache')

/-- Sorted list of `[[buffer(slot)]]` indices whose loaded data reaches an address calculation
(`gep` index, `inttoptr`, data-dependent pointer) or branch (`condbr`, `switch`) in `kernel`
(including through local `alloca` arrays/GEPs, threadgroup scratch memory, device-buffer
store-then-load flows, loops, and user-defined helper/linked functions up to call depth 4). -/
def dataDepBuffers (m : Module) (kernel : String) : List Nat :=
  match m.functions.find? (·.name == kernel), m.kernels.find? (·.name == kernel) with
  | some f, some ki =>
    let (initPtr, initMayTg) : HashMap String SlotSet × HashMap String Bool :=
      (f.params.zipIdx).foldl (fun (mp, mt) (p, i) =>
        match ki.args.find? (·.index == i) with
        | some ka =>
          match ka.kind, ka.location with
          | .buffer, some slot => (mp.insert p.name [slot], mt)
          | _, _ => if isPtrTy p.ty then (mp, mt.insert p.name true) else (mp, mt)
        | none => if isPtrTy p.ty then (mp, mt.insert p.name true) else (mp, mt)) ({}, {})
    let (res, _) := analyzeFn m 4 f { ptr := initPtr, mayTg := initMayTg } {}
    res.deps.mergeSort (· ≤ ·)
  | _, _ => []

end AIRLean.IR.DataDep
