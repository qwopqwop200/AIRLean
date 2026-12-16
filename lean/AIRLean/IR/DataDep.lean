import AIRLean.IR.Kernel
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Static data-dependency of kernel addresses and branches

`dataDepBuffers m kernel` computes the sorted list of `[[buffer(k)]]` slots whose loaded data
can flow into a memory address (`gep` index, `inttoptr`, indirect pointer) or control flow
(`condbr`, `switch`) of `kernel`. Used by stage B (`airlean/analyze.py`) and the recorder's
keep-list (`MTLREC_KEEP_KERNELS` -> `g_keepsigs`) so data-dependent kernels (gather, scatter,
embedding, ...) are not collapsed into one "represented" launch when their index data differs.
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

private def stepInstr (st : State) (ins : Instr) : State × Bool :=
  let (ptr, data, alloca) := (st.ptr, st.data, st.alloca)
  let addPtr (r : Option String) (s : SlotSet) (m : HashMap String SlotSet) :=
    match r with | some n => mergeEntry m n s | none => (m, false)
  let addData (r : Option String) (s : SlotSet) (m : HashMap String SlotSet) :=
    match r with | some n => mergeEntry m n s | none => (m, false)
  match ins.op with
  | .gep _ base _ =>
    let (ptr', c1) := addPtr ins.res (slotsOfVal ptr base) ptr
    let (data', c2) := addData ins.res (slotsOfVals data (Kernel.opVals ins.op)) data
    ({ ptr := ptr', data := data', alloca }, c1 || c2)
  | .cast op v _ =>
    let (ptr', c1) := match op with
      | .bitcast | .addrspacecast => addPtr ins.res (slotsOfVal ptr v) ptr
      | _ => (ptr, false)
    let (data', c2) := addData ins.res (slotsOfVal data v) data
    ({ ptr := ptr', data := data', alloca }, c1 || c2)
  | .phi inc =>
    let vs := inc.map (·.1)
    let (ptr', c1) := addPtr ins.res (slotsOfVals ptr vs) ptr
    let (data', c2) := addData ins.res (slotsOfVals data vs) data
    ({ ptr := ptr', data := data', alloca }, c1 || c2)
  | .select c t f =>
    let (ptr', c1) := addPtr ins.res (unionSlots (slotsOfVal ptr t) (slotsOfVal ptr f)) ptr
    let (data', c2) := addData ins.res (slotsOfVals data [c, t, f]) data
    ({ ptr := ptr', data := data', alloca }, c1 || c2)
  | .load _ p _ =>
    let fromBuf := unionSlots (slotsOfVal ptr p) (slotsOfVal data p)
    let fromAlloca := match p with | .local n _ => alloca.getD n [] | _ => []
    let (data', c) := addData ins.res (unionSlots fromBuf fromAlloca) data
    ({ ptr, data := data', alloca }, c)
  | .atomicrmw _ p v _ =>
    let s := unionSlots (unionSlots (slotsOfVal ptr p) (slotsOfVal data p)) (slotsOfVal data v)
    let (data', c) := addData ins.res s data
    ({ ptr, data := data', alloca }, c)
  | .cmpxchg p cmp nw _ _ _ =>
    let s := unionSlots (slotsOfVal ptr p) (slotsOfVals data [p, cmp, nw])
    let (data', c) := addData ins.res s data
    ({ ptr, data := data', alloca }, c)
  | .store v p _ =>
    match p with
    | .local n _ =>
      let (alloca', c) := mergeEntry alloca n (slotsOfVal data v)
      ({ ptr, data, alloca := alloca' }, c)
    | _ => (st, false)
  | _ =>
    let (data', c) := addData ins.res (slotsOfVals data (Kernel.opVals ins.op)) data
    ({ ptr, data := data', alloca }, c)

private def stepFn (f : Function) (st : State) : State × Bool :=
  f.blocks.foldl (fun (acc, chg) b =>
    b.instrs.foldl (fun (s, c) ins =>
      let (s', c') := stepInstr s ins
      (s', c || c')) (acc, chg)) (st, false)

private def fixFn (f : Function) : Nat → State → State
  | 0, st => st
  | n + 1, st =>
    let (st', chg) := stepFn f st
    if chg then fixFn f n st' else st'

/-- Sorted list of `[[buffer(slot)]]` indices whose loaded data reaches an address calculation
(`gep` index, `inttoptr`, data-dependent pointer) or branch (`condbr`, `switch`) in `kernel`. -/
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
    let fuel := max 8 (f.blocks.size * 2 + 8)
    let st := fixFn f fuel { ptr := initPtr }
    let deps : SlotSet := f.blocks.foldl (fun acc b =>
      b.instrs.foldl (fun a ins =>
        let s : SlotSet := match ins.op with
          | .gep _ _ idxs => slotsOfVals st.data idxs
          | .cast .inttoptr v _ => slotsOfVal st.data v
          | .condbr c _ _ => slotsOfVal st.data c
          | .switch c _ _ => slotsOfVal st.data c
          | .load _ p _ | .store _ p _ | .atomicrmw _ p _ _ | .cmpxchg p _ _ _ _ _ =>
            slotsOfVal st.data p
          | _ => []
        unionSlots a s) acc) []
    deps.mergeSort (· ≤ ·)
  | _, _ => []

end AIRLean.IR.DataDep
