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

private structure State where
  ptr : HashMap String SlotSet := {}
  data : HashMap String SlotSet := {}
  alloca : HashMap String SlotSet := {}
  allocaBuf : HashMap String SlotSet := {}
  allocaPtr : HashMap String (List String) := {}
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
  | .cexpr _ (.gep _ _ b _) => allocasOfVal m b
  | .cexpr _ (.cast op v) =>
    if op == "bitcast" || op == "addrspacecast" then allocasOfVal m v else []
  | .cexpr _ (.select _ a b) => unionStrs (allocasOfVal m a) (allocasOfVal m b)
  | _ => []

private def allocasOfVals (m : HashMap String (List String)) (vs : List Value) : List String :=
  vs.foldl (fun acc v => unionStrs acc (allocasOfVal m v)) []

private def mergeSlotList (cur s : SlotSet) : SlotSet × Bool :=
  if s.isEmpty then (cur, false)
  else
    let nxt := unionSlots cur s
    if nxt.length == cur.length then (cur, false) else (nxt, true)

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

private def retSlots (f : Function) (st : State) : SlotSet × SlotSet :=
  f.blocks.foldl (fun (rp, rd) b =>
    b.instrs.foldl (fun (p, d) ins =>
      match ins.op with
      | .ret (some v) => (unionSlots p (slotsOfVal st.ptr v), unionSlots d (slotsOfVal st.data v))
      | _ => (p, d)) (rp, rd)) ([], [])

private def stepInstr (m : Module)
    (callSummary : String → List SlotSet → List SlotSet → SlotSet × SlotSet × SlotSet)
    (st : State) (ins : Instr) : State × Bool :=
  let (ptr, data, alloca, allocaBuf, allocaPtr, tgData, callDeps) :=
    (st.ptr, st.data, st.alloca, st.allocaBuf, st.allocaPtr, st.tgData, st.callDeps)
  let addPtr (r : Option String) (s : SlotSet) (mp : HashMap String SlotSet) :=
    match r with | some n => mergeEntry mp n s | none => (mp, false)
  let addData (r : Option String) (s : SlotSet) (mp : HashMap String SlotSet) :=
    match r with | some n => mergeEntry mp n s | none => (mp, false)
  let addAPtr (r : Option String) (s : List String) (mp : HashMap String (List String)) :=
    match r with | some n => mergeStrs mp n s | none => (mp, false)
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
    ({ st with ptr := ptr', data := data', allocaPtr := ap' }, c1 || c2 || c3)
  | .cast op v _ =>
    let (ptr', c1) := match op with
      | .bitcast | .addrspacecast => addPtr ins.res (slotsOfVal ptr v) ptr
      | _ => (ptr, false)
    let (ap', c3) := match op with
      | .bitcast | .addrspacecast => addAPtr ins.res (allocasOfVal allocaPtr v) allocaPtr
      | _ => (allocaPtr, false)
    let (data', c2) := addData ins.res (slotsOfVal data v) data
    ({ st with ptr := ptr', data := data', allocaPtr := ap' }, c1 || c2 || c3)
  | .phi inc =>
    let vs := inc.map (·.1)
    let (ptr', c1) := addPtr ins.res (slotsOfVals ptr vs) ptr
    let (data', c2) := addData ins.res (slotsOfVals data vs) data
    let (ap', c3) := addAPtr ins.res (allocasOfVals allocaPtr vs) allocaPtr
    ({ st with ptr := ptr', data := data', allocaPtr := ap' }, c1 || c2 || c3)
  | .select c t f =>
    let (ptr', c1) := addPtr ins.res (unionSlots (slotsOfVal ptr t) (slotsOfVal ptr f)) ptr
    let (data', c2) := addData ins.res (slotsOfVals data [c, t, f]) data
    let (ap', c3) := addAPtr ins.res (unionStrs (allocasOfVal allocaPtr t) (allocasOfVal allocaPtr f)) allocaPtr
    ({ st with ptr := ptr', data := data', allocaPtr := ap' }, c1 || c2 || c3)
  | .load _ p _ =>
    let pSlots := slotsOfVal ptr p
    let aNames := allocasOfVal allocaPtr p
    let fromBuf := unionSlots pSlots (slotsOfVal data p)
    let fromAlloca := aNames.foldl (fun acc a => unionSlots acc (alloca.getD a [])) []
    let fromTg := if pSlots.isEmpty && aNames.isEmpty then tgData else []
    let (data', c1) := addData ins.res (unionSlots (unionSlots fromBuf fromAlloca) fromTg) data
    let pFromAlloca := aNames.foldl (fun acc a => unionSlots acc (allocaBuf.getD a [])) []
    let (ptr', c2) := addPtr ins.res pFromAlloca ptr
    ({ st with ptr := ptr', data := data' }, c1 || c2)
  | .atomicrmw _ p v _ =>
    let pSlots := slotsOfVal ptr p
    let aNames := allocasOfVal allocaPtr p
    let fromTg := if pSlots.isEmpty && aNames.isEmpty then tgData else []
    let s := unionSlots (unionSlots (unionSlots pSlots (slotsOfVal data p)) (slotsOfVal data v)) fromTg
    let (data', c1) := addData ins.res s data
    let (tg', c2) := if pSlots.isEmpty && aNames.isEmpty then mergeSlotList tgData (slotsOfVal data v) else (tgData, false)
    ({ st with data := data', tgData := tg' }, c1 || c2)
  | .cmpxchg p cmp nw _ _ _ =>
    let pSlots := slotsOfVal ptr p
    let aNames := allocasOfVal allocaPtr p
    let fromTg := if pSlots.isEmpty && aNames.isEmpty then tgData else []
    let s := unionSlots (unionSlots pSlots (slotsOfVals data [p, cmp, nw])) fromTg
    let (data', c1) := addData ins.res s data
    let (tg', c2) := if pSlots.isEmpty && aNames.isEmpty then mergeSlotList tgData (slotsOfVal data nw) else (tgData, false)
    ({ st with data := data', tgData := tg' }, c1 || c2)
  | .store v p _ =>
    let dv := slotsOfVal data v
    let pv := slotsOfVal ptr v
    let aNames := allocasOfVal allocaPtr p
    if !aNames.isEmpty then
      let (alloca', c1) := aNames.foldl (fun (mp, chg) a =>
        let (mp', c') := mergeEntry mp a dv; (mp', chg || c')) (alloca, false)
      let (allocaBuf', c2) := aNames.foldl (fun (mp, chg) a =>
        let (mp', c') := mergeEntry mp a pv; (mp', chg || c')) (allocaBuf, false)
      ({ st with alloca := alloca', allocaBuf := allocaBuf' }, c1 || c2)
    else if (slotsOfVal ptr p).isEmpty then
      -- Threadgroup / scratch global store (neither a tracked buffer nor a local alloca)
      let (tg', c1) := mergeSlotList tgData dv
      ({ st with tgData := tg' }, c1)
    else
      (st, false)
  | .call callee _ args _ =>
    if (m.functions.find? (·.name == callee)).isSome then
      let argPtrs := args.map (slotsOfVal ptr)
      let argDatas := args.map (slotsOfVal data)
      let (cDeps, rPtr, rData) := callSummary callee argPtrs argDatas
      let (cd', c1) := mergeSlotList callDeps cDeps
      let (ptr', c2) := addPtr ins.res rPtr ptr
      let (data', c3) := addData ins.res (unionSlots rData (slotsOfVals data args)) data
      ({ st with ptr := ptr', data := data', callDeps := cd' }, c1 || c2 || c3)
    else
      let (data', c) := addData ins.res (slotsOfVals data args) data
      ({ st with data := data' }, c)
  | _ =>
    let (data', c) := addData ins.res (slotsOfVals data (Kernel.opVals ins.op)) data
    ({ st with data := data' }, c)

private def stepFn (m : Module)
    (callSummary : String → List SlotSet → List SlotSet → SlotSet × SlotSet × SlotSet)
    (f : Function) (st : State) : State × Bool :=
  f.blocks.foldl (fun (acc, chg) b =>
    b.instrs.foldl (fun (s, c) ins =>
      let (s', c') := stepInstr m callSummary s ins
      (s', c || c')) (acc, chg)) (st, false)

private def fixFn (m : Module)
    (callSummary : String → List SlotSet → List SlotSet → SlotSet × SlotSet × SlotSet)
    (f : Function) : Nat → State → State
  | 0, st => st
  | n + 1, st =>
    let (st', chg) := stepFn m callSummary f st
    if chg then fixFn m callSummary f n st' else st'

private def analyzeFn (m : Module) : Nat → Function → HashMap String SlotSet → HashMap String SlotSet →
    SlotSet × SlotSet × SlotSet
  | depth, f, initPtr, initData =>
    let callSummary : String → List SlotSet → List SlotSet → SlotSet × SlotSet × SlotSet :=
      match depth with
      | 0 => fun _ _ _ => ([], [], [])
      | d + 1 => fun callee argPtrs argDatas =>
        match m.functions.find? (·.name == callee) with
        | some cf =>
          let (cPtr, cData) := (cf.params.zipIdx).foldl (fun (mp, md) (p, i) =>
            let mp' := match argPtrs[i]? with | some s => if s.isEmpty then mp else mp.insert p.name s | none => mp
            let md' := match argDatas[i]? with | some s => if s.isEmpty then md else md.insert p.name s | none => md
            (mp', md')) ({}, {})
          analyzeFn m d cf cPtr cData
        | none => ([], [], [])
    let fuel := max 16 (f.blocks.size * 4 + 32)
    let st := fixFn m callSummary f fuel { ptr := initPtr, data := initData }
    let (rp, rd) := retSlots f st
    (collectDeps f st, rp, rd)

/-- Sorted list of `[[buffer(slot)]]` indices whose loaded data reaches an address calculation
(`gep` index, `inttoptr`, data-dependent pointer) or branch (`condbr`, `switch`) in `kernel`
(including through local `alloca` arrays/GEPs, threadgroup scratch memory, loops, and
user-defined helper/linked functions up to call depth 4). -/
def dataDepBuffers (m : Module) (kernel : String) : List Nat :=
  match m.functions.find? (·.name == kernel), m.kernels.find? (·.name == kernel) with
  | some f, some ki =>
    let initPtr : HashMap String SlotSet :=
      (f.params.zipIdx).foldl (fun acc (p, i) =>
        match ki.args.find? (·.index == i) with
        | some ka =>
          match ka.kind, ka.location with
          | .buffer, some slot => acc.insert p.name [slot]
          | _, _ => acc
        | none => acc) {}
    let (deps, _, _) := analyzeFn m 4 f initPtr {}
    deps.mergeSort (· ≤ ·)
  | _, _ => []

end AIRLean.IR.DataDep
