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

private def isPtrTy : Ty → Bool
  | .ptr _ _ => true
  | _ => false

private structure State where
  ptr : HashMap String SlotSet := {}
  data : HashMap String SlotSet := {}
  alloca : HashMap String SlotSet := {}
  allocaBuf : HashMap String SlotSet := {}
  allocaTg : HashMap String Bool := {}
  writtenAlloca : HashMap String SlotSet := {}
  writtenAllocaBuf : HashMap String SlotSet := {}
  writtenAllocaTg : HashMap String Bool := {}
  allocaPtr : HashMap String (List String) := {}
  mayTg : HashMap String Bool := {}
  bufData : HashMap Nat SlotSet := {}
  tgData : SlotSet := []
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
  bufData : HashMap Nat SlotSet

private structure CallSummary where
  deps : SlotSet := []
  retPtr : SlotSet := []
  retData : SlotSet := []
  retMayTg : Bool := false
  retParamAllocaIdxs : List Nat := []
  tgData : SlotSet := []
  bufData : HashMap Nat SlotSet := {}
  paramWritten : Array (SlotSet × SlotSet × Bool) := #[]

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

private def stepInstr (m : Module)
    (callSummary : String → CallInput → CallSummary)
    (st : State) (ins : Instr) : State × Bool :=
  let ptr := st.ptr
  let data := st.data
  let alloca := st.alloca
  let allocaBuf := st.allocaBuf
  let allocaTg := st.allocaTg
  let wAlloca := st.writtenAlloca
  let wAllocaBuf := st.writtenAllocaBuf
  let wAllocaTg := st.writtenAllocaTg
  let allocaPtr := st.allocaPtr
  let mayTg := st.mayTg
  let bufData := st.bufData
  let tgData := st.tgData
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
      ({ st with allocaPtr := ap' }, c)
    | none => (st, false)
  | .gep _ base _ =>
    let (ptr', c1) := addPtr ins.res (slotsOfVal ptr base) ptr
    let (data', c2) := addData ins.res (slotsOfVals data (Kernel.opVals ins.op)) data
    let (ap', c3) := addAPtr ins.res (allocasOfVal allocaPtr base) allocaPtr
    let (mt', c4) := addMayTg ins.res (mayTgOfVal mayTg base) mayTg
    ({ st with ptr := ptr', data := data', allocaPtr := ap', mayTg := mt' }, c1 || c2 || c3 || c4)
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
    ({ st with ptr := ptr', data := data', allocaPtr := ap', mayTg := mt' }, c1 || c2 || c3 || c4)
  | .freeze a =>
    let (ptr', c1) := addPtr ins.res (slotsOfVal ptr a) ptr
    let (data', c2) := addData ins.res (slotsOfVal data a) data
    let (ap', c3) := addAPtr ins.res (allocasOfVal allocaPtr a) allocaPtr
    let (mt', c4) := addMayTg ins.res (mayTgOfVal mayTg a) mayTg
    ({ st with ptr := ptr', data := data', allocaPtr := ap', mayTg := mt' }, c1 || c2 || c3 || c4)
  | .phi inc =>
    let vs := inc.map (·.1)
    let (ptr', c1) := addPtr ins.res (slotsOfVals ptr vs) ptr
    let (data', c2) := addData ins.res (slotsOfVals data vs) data
    let (ap', c3) := addAPtr ins.res (allocasOfVals allocaPtr vs) allocaPtr
    let (mt', c4) := addMayTg ins.res (mayTgOfVals mayTg vs) mayTg
    ({ st with ptr := ptr', data := data', allocaPtr := ap', mayTg := mt' }, c1 || c2 || c3 || c4)
  | .select c t f =>
    let (ptr', c1) := addPtr ins.res (unionSlots (slotsOfVal ptr t) (slotsOfVal ptr f)) ptr
    let (data', c2) := addData ins.res (slotsOfVals data [c, t, f]) data
    let (ap', c3) := addAPtr ins.res (unionStrs (allocasOfVal allocaPtr t) (allocasOfVal allocaPtr f)) allocaPtr
    let (mt', c4) := addMayTg ins.res (mayTgOfVal mayTg t || mayTgOfVal mayTg f) mayTg
    ({ st with ptr := ptr', data := data', allocaPtr := ap', mayTg := mt' }, c1 || c2 || c3 || c4)
  | .insertvalue agg elt _ =>
    let (ptr', c1) := addPtr ins.res (unionSlots (slotsOfVal ptr agg) (slotsOfVal ptr elt)) ptr
    let (data', c2) := addData ins.res (unionSlots (slotsOfVal data agg) (slotsOfVal data elt)) data
    let (ap', c3) := addAPtr ins.res (unionStrs (allocasOfVal allocaPtr agg) (allocasOfVal allocaPtr elt)) allocaPtr
    let (mt', c4) := addMayTg ins.res (mayTgOfVal mayTg agg || mayTgOfVal mayTg elt) mayTg
    ({ st with ptr := ptr', data := data', allocaPtr := ap', mayTg := mt' }, c1 || c2 || c3 || c4)
  | .extractvalue agg _ =>
    let (ptr', c1) := addPtr ins.res (slotsOfVal ptr agg) ptr
    let (data', c2) := addData ins.res (slotsOfVal data agg) data
    let (ap', c3) := addAPtr ins.res (allocasOfVal allocaPtr agg) allocaPtr
    let (mt', c4) := addMayTg ins.res (mayTgOfVal mayTg agg) mayTg
    ({ st with ptr := ptr', data := data', allocaPtr := ap', mayTg := mt' }, c1 || c2 || c3 || c4)
  | .insertelement vec elt idx =>
    let (ptr', c1) := addPtr ins.res (unionSlots (slotsOfVal ptr vec) (slotsOfVal ptr elt)) ptr
    let (data', c2) := addData ins.res (slotsOfVals data [vec, elt, idx]) data
    let (ap', c3) := addAPtr ins.res (unionStrs (allocasOfVal allocaPtr vec) (allocasOfVal allocaPtr elt)) allocaPtr
    let (mt', c4) := addMayTg ins.res (mayTgOfVal mayTg vec || mayTgOfVal mayTg elt) mayTg
    ({ st with ptr := ptr', data := data', allocaPtr := ap', mayTg := mt' }, c1 || c2 || c3 || c4)
  | .extractelement vec idx =>
    let (ptr', c1) := addPtr ins.res (slotsOfVal ptr vec) ptr
    let (data', c2) := addData ins.res (slotsOfVals data [vec, idx]) data
    let (ap', c3) := addAPtr ins.res (allocasOfVal allocaPtr vec) allocaPtr
    let (mt', c4) := addMayTg ins.res (mayTgOfVal mayTg vec) mayTg
    ({ st with ptr := ptr', data := data', allocaPtr := ap', mayTg := mt' }, c1 || c2 || c3 || c4)
  | .shufflevector a b _ =>
    let (ptr', c1) := addPtr ins.res (unionSlots (slotsOfVal ptr a) (slotsOfVal ptr b)) ptr
    let (data', c2) := addData ins.res (slotsOfVals data [a, b]) data
    let (ap', c3) := addAPtr ins.res (unionStrs (allocasOfVal allocaPtr a) (allocasOfVal allocaPtr b)) allocaPtr
    let (mt', c4) := addMayTg ins.res (mayTgOfVal mayTg a || mayTgOfVal mayTg b) mayTg
    ({ st with ptr := ptr', data := data', allocaPtr := ap', mayTg := mt' }, c1 || c2 || c3 || c4)
  | .load _ p _ =>
    let pSlots := slotsOfVal ptr p
    let aNames := allocasOfVal allocaPtr p
    let pMayTg := mayTgOfVal mayTg p
    let fromBufStored := pSlots.foldl (fun acc k => unionSlots acc (bufData.getD k [])) []
    let fromBuf := unionSlots (unionSlots pSlots fromBufStored) (slotsOfVal data p)
    let fromAlloca := aNames.foldl (fun acc a => unionSlots acc (alloca.getD a [])) []
    let fromTg := if pMayTg then tgData else []
    let (data', c1) := addData ins.res (unionSlots (unionSlots fromBuf fromAlloca) fromTg) data
    let pFromAlloca := aNames.foldl (fun acc a => unionSlots acc (allocaBuf.getD a [])) []
    let (ptr', c2) := addPtr ins.res pFromAlloca ptr
    let tgFromAlloca := aNames.any (fun a => allocaTg.getD a false)
    let (mt', c3) := addMayTg ins.res tgFromAlloca mayTg
    ({ st with ptr := ptr', data := data', mayTg := mt' }, c1 || c2 || c3)
  | .atomicrmw _ p v _ =>
    let pSlots := slotsOfVal ptr p
    let aNames := allocasOfVal allocaPtr p
    let pMayTg := mayTgOfVal mayTg p
    let dv := slotsOfVal data v
    let fromBufStored := pSlots.foldl (fun acc k => unionSlots acc (bufData.getD k [])) []
    let fromAlloca := aNames.foldl (fun acc a => unionSlots acc (alloca.getD a [])) []
    let fromTg := if pMayTg then tgData else []
    let s := unionSlots (unionSlots (unionSlots (unionSlots (unionSlots pSlots fromBufStored)
      (slotsOfVal data p)) dv) fromAlloca) fromTg
    let (data', c1) := addData ins.res s data
    let (alloca', c2) := aNames.foldl (fun (mp, chg) a =>
      let (mp', c') := mergeEntry mp a dv; (mp', chg || c')) (alloca, false)
    let (wAlloca', c3) := aNames.foldl (fun (mp, chg) a =>
      let (mp', c') := mergeEntry mp a dv; (mp', chg || c')) (wAlloca, false)
    let (bufData', c4) := pSlots.foldl (fun (mp, chg) k =>
      let (mp', c') := mergeNatEntry mp k dv; (mp', chg || c')) (bufData, false)
    let (tg', c5) := if pMayTg then mergeSlotList tgData dv else (tgData, false)
    ({ st with data := data', alloca := alloca', writtenAlloca := wAlloca',
               bufData := bufData', tgData := tg' }, c1 || c2 || c3 || c4 || c5)
  | .cmpxchg p cmp nw _ _ _ =>
    let pSlots := slotsOfVal ptr p
    let aNames := allocasOfVal allocaPtr p
    let pMayTg := mayTgOfVal mayTg p
    let dv := slotsOfVal data nw
    let fromBufStored := pSlots.foldl (fun acc k => unionSlots acc (bufData.getD k [])) []
    let fromAlloca := aNames.foldl (fun acc a => unionSlots acc (alloca.getD a [])) []
    let fromTg := if pMayTg then tgData else []
    let s := unionSlots (unionSlots (unionSlots (unionSlots pSlots fromBufStored)
      (slotsOfVals data [p, cmp, nw])) fromAlloca) fromTg
    let (data', c1) := addData ins.res s data
    let (alloca', c2) := aNames.foldl (fun (mp, chg) a =>
      let (mp', c') := mergeEntry mp a dv; (mp', chg || c')) (alloca, false)
    let (wAlloca', c3) := aNames.foldl (fun (mp, chg) a =>
      let (mp', c') := mergeEntry mp a dv; (mp', chg || c')) (wAlloca, false)
    let (bufData', c4) := pSlots.foldl (fun (mp, chg) k =>
      let (mp', c') := mergeNatEntry mp k dv; (mp', chg || c')) (bufData, false)
    let (tg', c5) := if pMayTg then mergeSlotList tgData dv else (tgData, false)
    ({ st with data := data', alloca := alloca', writtenAlloca := wAlloca',
               bufData := bufData', tgData := tg' }, c1 || c2 || c3 || c4 || c5)
  | .store v p _ =>
    let dv := slotsOfVal data v
    let pv := slotsOfVal ptr v
    let tv := mayTgOfVal mayTg v
    let aNames := allocasOfVal allocaPtr p
    let pSlots := slotsOfVal ptr p
    let pMayTg := mayTgOfVal mayTg p
    let (alloca', c1) := aNames.foldl (fun (mp, chg) a =>
      let (mp', c') := mergeEntry mp a dv; (mp', chg || c')) (alloca, false)
    let (allocaBuf', c2) := aNames.foldl (fun (mp, chg) a =>
      let (mp', c') := mergeEntry mp a pv; (mp', chg || c')) (allocaBuf, false)
    let (allocaTg', c3) := aNames.foldl (fun (mp, chg) a =>
      let (mp', c') := mergeBool mp a tv; (mp', chg || c')) (allocaTg, false)
    let (wAlloca', c4) := aNames.foldl (fun (mp, chg) a =>
      let (mp', c') := mergeEntry mp a dv; (mp', chg || c')) (wAlloca, false)
    let (wAllocaBuf', c5) := aNames.foldl (fun (mp, chg) a =>
      let (mp', c') := mergeEntry mp a pv; (mp', chg || c')) (wAllocaBuf, false)
    let (wAllocaTg', c6) := aNames.foldl (fun (mp, chg) a =>
      let (mp', c') := mergeBool mp a tv; (mp', chg || c')) (wAllocaTg, false)
    let (bufData', c7) := pSlots.foldl (fun (mp, chg) k =>
      let (mp', c') := mergeNatEntry mp k dv; (mp', chg || c')) (bufData, false)
    let (tg', c8) := if pMayTg then mergeSlotList tgData dv else (tgData, false)
    ({ st with alloca := alloca', allocaBuf := allocaBuf', allocaTg := allocaTg',
               writtenAlloca := wAlloca', writtenAllocaBuf := wAllocaBuf', writtenAllocaTg := wAllocaTg',
               bufData := bufData', tgData := tg' },
     c1 || c2 || c3 || c4 || c5 || c6 || c7 || c8)
  | .call callee _ args _ =>
    if (m.functions.find? (·.name == callee)).isSome then
      let argPtrs := args.map (slotsOfVal ptr)
      let argDatas := args.map (slotsOfVal data)
      let argMayTgs := args.map (mayTgOfVal mayTg)
      let argPointeeData := args.map fun a =>
        (allocasOfVal allocaPtr a).foldl (fun acc an => unionSlots acc (alloca.getD an [])) []
      let argPointeePtr := args.map fun a =>
        (allocasOfVal allocaPtr a).foldl (fun acc an => unionSlots acc (allocaBuf.getD an [])) []
      let argPointeeTg := args.map fun a =>
        (allocasOfVal allocaPtr a).any (fun an => allocaTg.getD an false)
      let res := callSummary callee {
        argPtrs, argDatas, argMayTgs, argPointeeData, argPointeePtr, argPointeeTg, tgData, bufData }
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
      let (bd0, c7) := res.bufData.fold (fun (mp, chg) k s =>
        let (mp', c') := mergeNatEntry mp k s; (mp', chg || c')) (bufData, false)
      let (alloca', allocaBuf', allocaTg', wAlloca', wAllocaBuf', wAllocaTg', bd', tg', c8) :=
        (args.zipIdx).foldl (fun (al, ab, atg, wal, wab, watg, bd, tg, chg) (arg, i) =>
          match res.paramWritten[i]? with
          | none => (al, ab, atg, wal, wab, watg, bd, tg, chg)
          | some (wd, wp, wt) =>
            let aNames := allocasOfVal allocaPtr arg
            let pSlots := slotsOfVal ptr arg
            let pMayTg := mayTgOfVal mayTg arg
            let (al', ca1) := aNames.foldl (fun (mp, c) a =>
              let (mp', c') := mergeEntry mp a wd; (mp', c || c')) (al, false)
            let (ab', ca2) := aNames.foldl (fun (mp, c) a =>
              let (mp', c') := mergeEntry mp a wp; (mp', c || c')) (ab, false)
            let (atg', ca3) := aNames.foldl (fun (mp, c) a =>
              let (mp', c') := mergeBool mp a wt; (mp', c || c')) (atg, false)
            let (wal', ca4) := aNames.foldl (fun (mp, c) a =>
              let (mp', c') := mergeEntry mp a wd; (mp', c || c')) (wal, false)
            let (wab', ca5) := aNames.foldl (fun (mp, c) a =>
              let (mp', c') := mergeEntry mp a wp; (mp', c || c')) (wab, false)
            let (watg', ca6) := aNames.foldl (fun (mp, c) a =>
              let (mp', c') := mergeBool mp a wt; (mp', c || c')) (watg, false)
            let (bd', ca7) := pSlots.foldl (fun (mp, c) k =>
              let (mp', c') := mergeNatEntry mp k wd; (mp', c || c')) (bd, false)
            let (tg', ca8) := if pMayTg then mergeSlotList tg wd else (tg, false)
            (al', ab', atg', wal', wab', watg', bd', tg',
             chg || ca1 || ca2 || ca3 || ca4 || ca5 || ca6 || ca7 || ca8))
          (alloca, allocaBuf, allocaTg, wAlloca, wAllocaBuf, wAllocaTg, bd0, tg0, false)
      ({ st with ptr := ptr', data := data', allocaPtr := ap', mayTg := mt', callDeps := cd',
                 alloca := alloca', allocaBuf := allocaBuf', allocaTg := allocaTg',
                 writtenAlloca := wAlloca', writtenAllocaBuf := wAllocaBuf', writtenAllocaTg := wAllocaTg',
                 bufData := bd', tgData := tg' },
       c1 || c2 || c3 || c4 || c5 || c6 || c7 || c8)
    else
      let (data', c1) := addData ins.res (slotsOfVals data args) data
      let retMayTg := isPtrTy ins.ty && (args.any (mayTgOfVal mayTg) ||
        args.all fun a => (slotsOfVal ptr a).isEmpty && (allocasOfVal allocaPtr a).isEmpty)
      let (mt', c2) := addMayTg ins.res retMayTg mayTg
      ({ st with data := data', mayTg := mt' }, c1 || c2)
  | _ =>
    let (data', c) := addData ins.res (slotsOfVals data (Kernel.opVals ins.op)) data
    ({ st with data := data' }, c)

private def stepFn (m : Module)
    (callSummary : String → CallInput → CallSummary)
    (f : Function) (st : State) : State × Bool :=
  f.blocks.foldl (fun (acc, chg) b =>
    b.instrs.foldl (fun (s, c) ins =>
      let (s', c') := stepInstr m callSummary s ins
      (s', c || c')) (acc, chg)) (st, false)

private def fixFn (m : Module)
    (callSummary : String → CallInput → CallSummary)
    (f : Function) : Nat → State → State
  | 0, st => st
  | n + 1, st =>
    let (st', chg) := stepFn m callSummary f st
    if chg then fixFn m callSummary f n st' else st'

private def analyzeFn (m : Module) : Nat → Function → State → CallSummary
  | depth, f, initSt =>
    let callSummary : String → CallInput → CallSummary :=
      match depth with
      | 0 => fun _ _ => {}
      | d + 1 => fun callee inp =>
        match m.functions.find? (·.name == callee) with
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
          analyzeFn m d cf {
            ptr := cPtr, data := cData, mayTg := cMayTg,
            allocaPtr := cAllocaPtr, alloca := cAlloca, allocaBuf := cAllocaBuf, allocaTg := cAllocaTg,
            tgData := inp.tgData, bufData := inp.bufData }
        | none => {}
    let fuel := max 16 (f.blocks.size * 4 + 32)
    let st := fixFn m callSummary f fuel initSt
    let (rp, rd, rt, rpa) := retSlots f st
    let paramWritten := f.params.toArray.map fun p =>
      (st.writtenAlloca.getD p.name [], st.writtenAllocaBuf.getD p.name [], st.writtenAllocaTg.getD p.name false)
    { deps := collectDeps f st, retPtr := rp, retData := rd, retMayTg := rt,
      retParamAllocaIdxs := rpa, tgData := st.tgData, bufData := st.bufData, paramWritten }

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
    let res := analyzeFn m 4 f { ptr := initPtr, mayTg := initMayTg }
    res.deps.mergeSort (· ≤ ·)
  | _, _ => []

end AIRLean.IR.DataDep
