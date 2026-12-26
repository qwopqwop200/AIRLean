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

private def unionDedup {α : Type} [BEq α] (a b : List α) : List α :=
  b.foldl (fun acc x => if acc.contains x then acc else x :: acc) a

private def mergeList {α : Type} [BEq α] (cur s : List α) : List α × Bool :=
  if s.isEmpty then (cur, false)
  else
    let nxt := unionDedup cur s
    if nxt.length == cur.length then (cur, false) else (nxt, true)

private def mergeMapList {κ α : Type} [BEq κ] [Hashable κ] [BEq α]
    (m : HashMap κ (List α)) (k : κ) (s : List α) : HashMap κ (List α) × Bool :=
  if s.isEmpty then (m, false)
  else
    let cur := m.getD k []
    let nxt := unionDedup cur s
    if nxt.length == cur.length then (m, false) else (m.insert k nxt, true)

private def mergeMapBool {κ : Type} [BEq κ] [Hashable κ]
    (m : HashMap κ Bool) (k : κ) (b : Bool) : HashMap κ Bool × Bool :=
  if !b || m.getD k false then (m, false) else (m.insert k true, true)

private def mergeFlag (cur b : Bool) : Bool × Bool :=
  if !b || cur then (cur, false) else (true, true)

private def mergeAll {κ σ : Type} (ks : List κ) (init : σ) (f : σ → κ → σ × Bool) : σ × Bool :=
  ks.foldl (fun (mp, chg) k => let (mp', c') := f mp k; (mp', chg || c')) (init, false)

private def slotsOfVal (m : HashMap String SlotSet) : Value → SlotSet
  | .local n _ => m.getD n []
  | .agg _ es => es.foldl (fun acc v => unionDedup acc (slotsOfVal m v)) []
  | .cexpr _ e =>
    match e with
    | .gep _ _ b idx => idx.foldl (fun acc v => unionDedup acc (slotsOfVal m v)) (slotsOfVal m b)
    | .cast _ v => slotsOfVal m v
    | .bin _ _ a b | .icmp _ a b | .fcmp _ a b => unionDedup (slotsOfVal m a) (slotsOfVal m b)
    | .select c a b => unionDedup (slotsOfVal m c) (unionDedup (slotsOfVal m a) (slotsOfVal m b))
  | _ => []

private def slotsOfVals (m : HashMap String SlotSet) (vs : List Value) : SlotSet :=
  vs.foldl (fun acc v => unionDedup acc (slotsOfVal m v)) []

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

private def allocasOfVal (m : HashMap String (List String)) : Value → List String
  | .local n _ => m.getD n []
  | .agg _ es => es.foldl (fun acc v => unionDedup acc (allocasOfVal m v)) []
  | .cexpr _ (.gep _ _ b _) => allocasOfVal m b
  | .cexpr _ (.cast op v) =>
    if op == "bitcast" || op == "addrspacecast" then allocasOfVal m v else []
  | .cexpr _ (.select _ a b) => unionDedup (allocasOfVal m a) (allocasOfVal m b)
  | _ => []

private def allocasOfVals (m : HashMap String (List String)) (vs : List Value) : List String :=
  vs.foldl (fun acc v => unionDedup acc (allocasOfVal m v)) []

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
  let gather {κ α : Type} [BEq κ] [Hashable κ] [BEq α] (ks : List κ) (m : HashMap κ (List α)) :=
    ks.foldl (fun acc k => unionDedup acc (m.getD k [])) []
  let fromBuf := unionDedup (unionDedup pSlots (gather pSlots st.bufData)) (slotsOfVal st.data p)
  let d := unionDedup (unionDedup fromBuf (gather aNames st.alloca)) (if pMayTg then st.tgData else [])
  let pr := unionDedup (unionDedup (gather aNames st.allocaBuf) (gather pSlots st.bufPtr))
    (if pMayTg then st.tgPtr else [])
  let tg := aNames.any (st.allocaTg.getD · false) || pSlots.any (st.bufMayTg.getD · false) ||
    (pMayTg && st.tgMayTg)
  let al := unionDedup (unionDedup (gather aNames st.allocaAlloca) (gather pSlots st.bufAlloca))
    (if pMayTg then st.tgAlloca else [])
  (d, pr, tg, al)

private def writePointee (st : State) (p : Value) (dv pv : SlotSet) (tv : Bool)
    (av : List String := []) : State × Bool :=
  let aNames := allocasOfVal st.allocaPtr p
  let pSlots := slotsOfVal st.ptr p
  let pMayTg := mayTgOfVal st.mayTg p
  let (alloca', c1) := mergeAll aNames st.alloca (mergeMapList · · dv)
  let (allocaBuf', c2) := mergeAll aNames st.allocaBuf (mergeMapList · · pv)
  let (allocaTg', c3) := mergeAll aNames st.allocaTg (mergeMapBool · · tv)
  let (wAlloca', c4) := mergeAll aNames st.writtenAlloca (mergeMapList · · dv)
  let (wAllocaBuf', c5) := mergeAll aNames st.writtenAllocaBuf (mergeMapList · · pv)
  let (wAllocaTg', c6) := mergeAll aNames st.writtenAllocaTg (mergeMapBool · · tv)
  let (bufData', c7) := mergeAll pSlots st.bufData (mergeMapList · · dv)
  let (bufPtr', c8) := mergeAll pSlots st.bufPtr (mergeMapList · · pv)
  let (bufMayTg', c9) := mergeAll pSlots st.bufMayTg (mergeMapBool · · tv)
  let (tgData', c10) := if pMayTg then mergeList st.tgData dv else (st.tgData, false)
  let (tgPtr', c11) := if pMayTg then mergeList st.tgPtr pv else (st.tgPtr, false)
  let (tgMayTg', c12) := if pMayTg then mergeFlag st.tgMayTg tv else (st.tgMayTg, false)
  let (allocaAlloca', c13) := mergeAll aNames st.allocaAlloca (mergeMapList · · av)
  let (bufAlloca', c14) := mergeAll pSlots st.bufAlloca (mergeMapList · · av)
  let (tgAlloca', c15) := if pMayTg then mergeList st.tgAlloca av else (st.tgAlloca, false)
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
        | .cast .inttoptr v _ | .condbr v _ _ | .switch v _ _
        | .load _ v _ | .store _ v _ | .atomicrmw _ v _ _ | .cmpxchg v _ _ _ _ _ =>
          slotsOfVal st.data v
        | .call callee _ args _ =>
          if isCoherentLoad callee then
            args[0]?.map (slotsOfVal st.data) |>.getD []
          else if isCoherentStore callee then
            args[1]?.map (slotsOfVal st.data) |>.getD []
          else if isSimdMatrixLoad callee then
            slotsOfVals st.data args
          else if isSimdMatrixStore callee then
            slotsOfVals st.data (args.drop 1)
          else if isAirAtomic callee then
            if (callee.splitOn ".")[3]?.getD "" == "cmpxchg" then
              slotsOfVals st.data (args.take 2)
            else
              args[0]?.map (slotsOfVal st.data) |>.getD []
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
      unionDedup a s) acc) st.callDeps

private def retSlots (f : Function) (st : State) : SlotSet × SlotSet × Bool × List Nat :=
  f.blocks.foldl (fun (rp, rd, rt, rpa) b =>
    b.instrs.foldl (fun (p, d, t, pa) ins =>
      match ins.op with
      | .ret (some v) =>
        let aNames := allocasOfVal st.allocaPtr v
        let idxs := (f.params.zipIdx).foldl (fun acc (param, i) =>
          if aNames.contains param.name then unionDedup acc [i] else acc) pa
        (unionDedup p (slotsOfVal st.ptr v), unionDedup d (slotsOfVal st.data v),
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
  { depth, callee
    argPtrs := inp.argPtrs.map normSlots, argDatas := inp.argDatas.map normSlots
    argMayTgs := inp.argMayTgs
    argPointeeData := inp.argPointeeData.map normSlots, argPointeePtr := inp.argPointeePtr.map normSlots
    argPointeeTg := inp.argPointeeTg
    tgData := normSlots inp.tgData, tgPtr := normSlots inp.tgPtr, tgMayTg := inp.tgMayTg
    bufData := normNatSlots inp.bufData, bufPtr := normNatSlots inp.bufPtr
    bufMayTg := normNatBool inp.bufMayTg }

private def updRes (st : State) (r : Option String)
    (p d : SlotSet) (mt : Bool) (al : List String) : State × Bool :=
  match r with
  | none => (st, false)
  | some n =>
    let (ptr', c1) := mergeMapList st.ptr n p
    let (data', c2) := mergeMapList st.data n d
    let (mt', c3) := mergeMapBool st.mayTg n mt
    let (ap', c4) := mergeMapList st.allocaPtr n al
    ({ st with ptr := ptr', data := data', mayTg := mt', allocaPtr := ap' }, c1 || c2 || c3 || c4)

private def writeVal (st : State) (p v : Value) : State × Bool :=
  writePointee st p (slotsOfVal st.data v) (slotsOfVal st.ptr v)
    (mayTgOfVal st.mayTg v) (allocasOfVal st.allocaPtr v)

private def stepInstr (m : Module)
    (callSummary : String → CallInput → CallCache → CallSummary × CallCache)
    (st : State) (cache : CallCache) (ins : Instr) : State × Bool × CallCache :=
  let propagate (pVals dVals : List Value) : State × Bool × CallCache :=
    let (st', c) := updRes st ins.res (slotsOfVals st.ptr pVals) (slotsOfVals st.data dVals)
      (mayTgOfVals st.mayTg pVals) (allocasOfVals st.allocaPtr pVals)
    (st', c, cache)
  let readLoad (p : Value) (extraArgs : List Value) : State × Bool × CallCache :=
    let (dR, pR, mtR, aR) := readPointee st p
    let (st', c) := updRes st ins.res pR (unionDedup dR (slotsOfVals st.data extraArgs)) mtR aR
    (st', c, cache)
  let rmwStep (p : Value) (dv pv : SlotSet) (tv : Bool) (av : List String)
      (resD : SlotSet) : State × Bool × CallCache :=
    let (dR, pR, mtR, aR) := readPointee st p
    let (st0, c1) := updRes st ins.res (unionDedup pR pv) (unionDedup dR resD)
      (mtR || tv) (unionDedup aR av)
    let (st1, c2) := writePointee st0 p dv pv tv av
    (st1, c1 || c2, cache)
  match ins.op with
  | .alloca _ _ _ =>
    match ins.res with
    | some n => let (st', c) := updRes st (some n) [] [] false [n]; (st', c, cache)
    | none => (st, false, cache)
  | .gep _ base _ => propagate [base] (Kernel.opVals ins.op)
  | .cast op v _ =>
    let keepPtr := op matches .bitcast | .addrspacecast
    let (st', c) := updRes st ins.res
      (if keepPtr then slotsOfVal st.ptr v else []) (slotsOfVal st.data v)
      (if keepPtr then mayTgOfVal st.mayTg v else op matches .inttoptr)
      (if keepPtr then allocasOfVal st.allocaPtr v else [])
    (st', c, cache)
  | .freeze a | .extractvalue a _ => propagate [a] [a]
  | .phi inc => let vs := inc.map (·.1); propagate vs vs
  | .select c t f => propagate [t, f] [c, t, f]
  | .insertvalue a b _ | .shufflevector a b _ => propagate [a, b] [a, b]
  | .insertelement vec elt idx => propagate [vec, elt] [vec, elt, idx]
  | .extractelement vec idx => propagate [vec] [vec, idx]
  | .load _ p _ => readLoad p []
  | .atomicrmw _ p v _ =>
    let dv := slotsOfVal st.data v
    rmwStep p dv (slotsOfVal st.ptr v) (mayTgOfVal st.mayTg v) (allocasOfVal st.allocaPtr v) dv
  | .cmpxchg p cmp nw _ _ _ =>
    let dv := slotsOfVals st.data [cmp, nw]
    rmwStep p dv (slotsOfVal st.ptr nw) (mayTgOfVal st.mayTg nw) (allocasOfVal st.allocaPtr nw) dv
  | .store v p _ => let (st1, c) := writeVal st p v; (st1, c, cache)
  | .call callee _ args _ =>
    if isCoherentLoad callee || isSimdMatrixLoad callee then
      match args[0]? with
      | some p => readLoad p args
      | none => let (st', c) := updRes st ins.res [] (slotsOfVals st.data args) false []; (st', c, cache)
    else if isCoherentStore callee || isSimdMatrixStore callee then
      match args with
      | v :: p :: _ => let (st1, c) := writeVal st p v; (st1, c, cache)
      | _ => (st, false, cache)
    else if isAirAtomic callee then
      let op := (callee.splitOn ".")[3]?.getD ""
      if op == "load" then
        match args[0]? with
        | some p => readLoad p args
        | none => let (st', c) := updRes st ins.res [] (slotsOfVals st.data args) false []; (st', c, cache)
      else if op == "store" then
        match args with
        | p :: v :: _ => let (st1, c) := writeVal st p v; (st1, c, cache)
        | _ => (st, false, cache)
      else if op == "cmpxchg" then
        match args with
        | p :: expPtr :: nw :: _ =>
          let (dR, pR, mtR, aR) := readPointee st p
          let (dExp, _, _, _) := readPointee st expPtr
          let dv := unionDedup (slotsOfVal st.data nw) dExp
          let pv := slotsOfVal st.ptr nw
          let tv := mayTgOfVal st.mayTg nw
          let av := allocasOfVal st.allocaPtr nw
          let (st0, c1) := updRes st ins.res (unionDedup pR pv)
            (unionDedup (unionDedup dR dExp) (slotsOfVals st.data args)) (mtR || tv) (unionDedup aR av)
          let (st1, c2) := writePointee st0 p dv pv tv av
          let (st2, c3) := writePointee st1 expPtr (unionDedup dR dExp) pR mtR aR
          (st2, c1 || c2 || c3, cache)
        | p :: _ => readLoad p args
        | [] => (st, false, cache)
      else
        match args with
        | p :: v :: _ =>
          rmwStep p (slotsOfVal st.data v) (slotsOfVal st.ptr v)
            (mayTgOfVal st.mayTg v) (allocasOfVal st.allocaPtr v) (slotsOfVals st.data args)
        | p :: [] => readLoad p args
        | [] => (st, false, cache)
    else if callee.startsWith "llvm.memcpy" || callee.startsWith "llvm.memmove" then
      match args with
      | dst :: src :: rest =>
        let (dSrc, pSrc, mtSrc, aSrc) := readPointee st src
        let dLen := rest[0]?.map (slotsOfVal st.data) |>.getD []
        let (st1, c) := writePointee st dst (unionDedup dSrc dLen) pSrc mtSrc aSrc
        (st1, c, cache)
      | _ => (st, false, cache)
    else if callee.startsWith "llvm.memset" then
      match args with
      | dst :: val :: rest =>
        let dLen := rest[0]?.map (slotsOfVal st.data) |>.getD []
        let (st1, c) := writePointee st dst (unionDedup (slotsOfVal st.data val) dLen) [] false
        (st1, c, cache)
      | _ => (st, false, cache)
    else if (m.functions.find? fun f => f.name == callee && !f.isDecl).isSome then
      let argPointeeData := args.map fun a =>
        (allocasOfVal st.allocaPtr a).foldl (fun acc an => unionDedup acc (st.alloca.getD an [])) []
      let argPointeePtr := args.map fun a =>
        (allocasOfVal st.allocaPtr a).foldl (fun acc an => unionDedup acc (st.allocaBuf.getD an [])) []
      let argPointeeTg := args.map fun a =>
        (allocasOfVal st.allocaPtr a).any (st.allocaTg.getD · false)
      let (res, cache') := callSummary callee {
        argPtrs := args.map (slotsOfVal st.ptr), argDatas := args.map (slotsOfVal st.data),
        argMayTgs := args.map (mayTgOfVal st.mayTg), argPointeeData, argPointeePtr, argPointeeTg,
        tgData := st.tgData, tgPtr := st.tgPtr, tgMayTg := st.tgMayTg,
        bufData := st.bufData, bufPtr := st.bufPtr, bufMayTg := st.bufMayTg } cache
      let (cd', c1) := mergeList st.callDeps res.deps
      let retAllocas := res.retParamAllocaIdxs.foldl (fun acc idx =>
        match args[idx]? with | some a => unionDedup acc (allocasOfVal st.allocaPtr a) | none => acc) []
      let (stR, c2) := updRes st ins.res res.retPtr (unionDedup res.retData (slotsOfVals st.data args))
        res.retMayTg retAllocas
      let (tg0, c3) := mergeList st.tgData res.tgData
      let (tp0, c4) := mergeList st.tgPtr res.tgPtr
      let (tm0, c5) := mergeFlag st.tgMayTg res.tgMayTg
      let (bd0, c6) := res.bufData.fold (fun (mp, chg) k s => let (mp', c') := mergeMapList mp k s; (mp', chg || c')) (st.bufData, false)
      let (bp0, c7) := res.bufPtr.fold (fun (mp, chg) k s => let (mp', c') := mergeMapList mp k s; (mp', chg || c')) (st.bufPtr, false)
      let (bm0, c8) := res.bufMayTg.fold (fun (mp, chg) k b => let (mp', c') := mergeMapBool mp k b; (mp', chg || c')) (st.bufMayTg, false)
      let st0 := { stR with callDeps := cd', bufData := bd0, bufPtr := bp0, bufMayTg := bm0,
                            tgData := tg0, tgPtr := tp0, tgMayTg := tm0 }
      let (st1, c9) := mergeAll args.zipIdx st0 fun accSt (arg, i) =>
        match res.paramWritten[i]? with
        | none => (accSt, false)
        | some (wd, wp, wt) => writePointee accSt arg wd wp wt
      (st1, c1 || c2 || c3 || c4 || c5 || c6 || c7 || c8 || c9, cache')
    else
      let retMayTg := isPtrTy ins.ty && (args.any (mayTgOfVal st.mayTg) ||
        args.all fun a => (slotsOfVal st.ptr a).isEmpty && (allocasOfVal st.allocaPtr a).isEmpty)
      let (st', c) := updRes st ins.res [] (slotsOfVals st.data args) retMayTg []
      (st', c, cache)
  | _ =>
    let (st', c) := updRes st ins.res [] (slotsOfVals st.data (Kernel.opVals ins.op)) false []
    (st', c, cache)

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
