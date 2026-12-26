import AIRLean.IR.Kernel
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Static data-dependency of kernel addresses and branches
-/

namespace AIRLean.IR.DataDep
open AIRLean.IR Std

private abbrev SlotSet := List Nat
private abbrev ChgM := StateM Bool

private def track {α : Type} (p : α × Bool) : ChgM α := fun c => (p.1, c || p.2)

private def unionDedup {α : Type} [BEq α] (a b : List α) : List α :=
  b.foldl (fun acc x => if acc.contains x then acc else x :: acc) a

private def unionMap {α β : Type} [BEq β] (xs : List α) (f : α → List β) (init : List β := []) : List β :=
  xs.foldl (fun acc x => unionDedup acc (f x)) init

private def mergeList {α : Type} [BEq α] (cur s : List α) : List α × Bool :=
  if s.isEmpty then (cur, false)
  else let nxt := unionDedup cur s; if nxt.length == cur.length then (cur, false) else (nxt, true)

private def mergeMapList {κ α : Type} [BEq κ] [Hashable κ] [BEq α]
    (m : HashMap κ (List α)) (k : κ) (s : List α) : HashMap κ (List α) × Bool :=
  let (nxt, c) := mergeList (m.getD k []) s; (if c then m.insert k nxt else m, c)

private def mergeMapBool {κ : Type} [BEq κ] [Hashable κ]
    (m : HashMap κ Bool) (k : κ) (b : Bool) : HashMap κ Bool × Bool :=
  if !b || m.getD k false then (m, false) else (m.insert k true, true)

private def mergeFlag (cur b : Bool) : Bool × Bool := if !b || cur then (cur, false) else (true, true)

private def mergeAll {κ σ : Type} (ks : List κ) (init : σ) (f : σ → κ → σ × Bool) : σ × Bool :=
  ks.foldl (fun (mp, chg) k => let (mp', c') := f mp k; (mp', chg || c')) (init, false)

private def slotsOfVal (m : HashMap String SlotSet) : Value → SlotSet
  | .local n _ => m.getD n []
  | .agg _ es => es.foldl (fun acc v => unionDedup acc (slotsOfVal m v)) []
  | .cexpr _ e => match e with
    | .gep _ _ b idx => idx.foldl (fun acc v => unionDedup acc (slotsOfVal m v)) (slotsOfVal m b)
    | .cast _ v => slotsOfVal m v
    | .bin _ _ a b | .icmp _ a b | .fcmp _ a b => unionDedup (slotsOfVal m a) (slotsOfVal m b)
    | .select c a b => unionDedup (slotsOfVal m c) (unionDedup (slotsOfVal m a) (slotsOfVal m b))
  | _ => []

private def slotsOfVals (m : HashMap String SlotSet) (vs : List Value) : SlotSet := unionMap vs (slotsOfVal m)
private def isPtrTy : Ty → Bool | .ptr _ _ => true | _ => false

private structure MemSummary where
  tgData : SlotSet := []
  tgPtr : SlotSet := []
  tgMayTg : Bool := false
  bufData : HashMap Nat SlotSet := {}
  bufPtr : HashMap Nat SlotSet := {}
  bufMayTg : HashMap Nat Bool := {}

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
  mem : MemSummary := {}
  bufAlloca : HashMap Nat (List String) := {}
  tgAlloca : List String := []
  callDeps : SlotSet := []

private def allocasOfVal (m : HashMap String (List String)) : Value → List String
  | .local n _ => m.getD n []
  | .agg _ es => es.foldl (fun acc v => unionDedup acc (allocasOfVal m v)) []
  | .cexpr _ (.gep _ _ b _) => allocasOfVal m b
  | .cexpr _ (.cast op v) => if op == "bitcast" || op == "addrspacecast" then allocasOfVal m v else []
  | .cexpr _ (.select _ a b) => unionDedup (allocasOfVal m a) (allocasOfVal m b)
  | _ => []

private def allocasOfVals (m : HashMap String (List String)) (vs : List Value) : List String := unionMap vs (allocasOfVal m)

private def mayTgOfVal (m : HashMap String Bool) : Value → Bool
  | .local n _ => m.getD n false
  | .global _ (.ptr _ as) => as != 2
  | .global _ _ => true
  | .agg _ es => es.foldl (fun acc v => acc || mayTgOfVal m v) false
  | .cexpr _ (.gep _ _ b _) => mayTgOfVal m b
  | .cexpr _ (.cast op v) => if op == "bitcast" || op == "addrspacecast" then mayTgOfVal m v else op == "inttoptr"
  | .cexpr _ (.select _ a b) => mayTgOfVal m a || mayTgOfVal m b
  | _ => false

private def mayTgOfVals (m : HashMap String Bool) (vs : List Value) : Bool := vs.any (mayTgOfVal m)

private structure CallInput where
  argPtrs : List SlotSet
  argDatas : List SlotSet
  argMayTgs : List Bool
  argPointeeData : List SlotSet
  argPointeePtr : List SlotSet
  argPointeeTg : List Bool
  mem : MemSummary

private structure CallSummary where
  deps : SlotSet := []
  retPtr : SlotSet := []
  retData : SlotSet := []
  retMayTg : Bool := false
  retParamAllocaIdxs : List Nat := []
  mem : MemSummary := {}
  paramWritten : Array (SlotSet × SlotSet × Bool) := #[]

private inductive BuiltinKind
  | cohLoad | cohStore | simdLoad | simdStore | atomic (op : String) | memcpy | memset

private def hasPrefixAndSub (s pfx sub : String) : Bool :=
  s.startsWith pfx && (s.splitOn sub).length > 1

private def classifyBuiltin (callee : String) : Option BuiltinKind :=
  if hasPrefixAndSub callee "air.load." "_coherent" then some .cohLoad
  else if hasPrefixAndSub callee "air.store." "_coherent" then some .cohStore
  else if hasPrefixAndSub callee "air.simdgroup_matrix_" "_load" then some .simdLoad
  else if hasPrefixAndSub callee "air.simdgroup_matrix_" "_store" then some .simdStore
  else if callee.startsWith "air.atomic." && !callee.startsWith "air.atomic.fence" then
    some (.atomic ((callee.splitOn ".")[3]?.getD ""))
  else if callee.startsWith "llvm.memcpy" || callee.startsWith "llvm.memmove" then some .memcpy
  else if callee.startsWith "llvm.memset" then some .memset
  else none

private def readPointee (st : State) (p : Value) : SlotSet × SlotSet × Bool × List String :=
  let pSlots := slotsOfVal st.ptr p; let aNames := allocasOfVal st.allocaPtr p; let pMayTg := mayTgOfVal st.mayTg p
  let gather {κ α} [BEq κ] [Hashable κ] [BEq α] (ks : List κ) (m : HashMap κ (List α)) := unionMap ks (m.getD · [])
  let fromBuf := unionDedup (unionDedup pSlots (gather pSlots st.mem.bufData)) (slotsOfVal st.data p)
  let d := unionDedup (unionDedup fromBuf (gather aNames st.alloca)) (if pMayTg then st.mem.tgData else [])
  let pr := unionDedup (unionDedup (gather aNames st.allocaBuf) (gather pSlots st.mem.bufPtr)) (if pMayTg then st.mem.tgPtr else [])
  let tg := aNames.any (st.allocaTg.getD · false) || pSlots.any (st.mem.bufMayTg.getD · false) || (pMayTg && st.mem.tgMayTg)
  let al := unionDedup (unionDedup (gather aNames st.allocaAlloca) (gather pSlots st.bufAlloca)) (if pMayTg then st.tgAlloca else [])
  (d, pr, tg, al)

private def writePointee (st : State) (p : Value) (dv pv : SlotSet) (tv : Bool)
    (av : List String := []) : State × Bool :=
  let aNames := allocasOfVal st.allocaPtr p; let pSlots := slotsOfVal st.ptr p; let pMayTg := mayTgOfVal st.mayTg p
  let run : ChgM State := do
    let alloca ← track (mergeAll aNames st.alloca (mergeMapList · · dv))
    let allocaBuf ← track (mergeAll aNames st.allocaBuf (mergeMapList · · pv))
    let allocaTg ← track (mergeAll aNames st.allocaTg (mergeMapBool · · tv))
    let allocaAlloca ← track (mergeAll aNames st.allocaAlloca (mergeMapList · · av))
    let writtenAlloca ← track (mergeAll aNames st.writtenAlloca (mergeMapList · · dv))
    let writtenAllocaBuf ← track (mergeAll aNames st.writtenAllocaBuf (mergeMapList · · pv))
    let writtenAllocaTg ← track (mergeAll aNames st.writtenAllocaTg (mergeMapBool · · tv))
    let bufData ← track (mergeAll pSlots st.mem.bufData (mergeMapList · · dv))
    let bufPtr ← track (mergeAll pSlots st.mem.bufPtr (mergeMapList · · pv))
    let bufMayTg ← track (mergeAll pSlots st.mem.bufMayTg (mergeMapBool · · tv))
    let bufAlloca ← track (mergeAll pSlots st.bufAlloca (mergeMapList · · av))
    let tgData ← if pMayTg then track (mergeList st.mem.tgData dv) else pure st.mem.tgData
    let tgPtr ← if pMayTg then track (mergeList st.mem.tgPtr pv) else pure st.mem.tgPtr
    let tgMayTg ← if pMayTg then track (mergeFlag st.mem.tgMayTg tv) else pure st.mem.tgMayTg
    let tgAlloca ← if pMayTg then track (mergeList st.tgAlloca av) else pure st.tgAlloca
    return { st with
      alloca, allocaBuf, allocaTg, allocaAlloca, writtenAlloca, writtenAllocaBuf, writtenAllocaTg,
      bufAlloca, tgAlloca, mem := { tgData, tgPtr, tgMayTg, bufData, bufPtr, bufMayTg } }
  run.run false

private def collectDeps (f : Function) (st : State) : SlotSet :=
  f.blocks.foldl (fun acc b =>
    b.instrs.foldl (fun a ins =>
      let s : SlotSet := match ins.op with
        | .gep _ _ idxs => slotsOfVals st.data idxs
        | .cast .inttoptr v _ | .condbr v _ _ | .switch v _ _
        | .load _ v _ | .store _ v _ | .atomicrmw _ v _ _ | .cmpxchg v _ _ _ _ _ => slotsOfVal st.data v
        | .call callee _ args _ => match classifyBuiltin callee with
          | some .cohLoad => args[0]?.map (slotsOfVal st.data) |>.getD []
          | some .cohStore => args[1]?.map (slotsOfVal st.data) |>.getD []
          | some .simdLoad => slotsOfVals st.data args
          | some .simdStore => slotsOfVals st.data (args.drop 1)
          | some (.atomic op) =>
            if op == "cmpxchg" then slotsOfVals st.data (args.take 2)
            else args[0]?.map (slotsOfVal st.data) |>.getD []
          | some .memcpy => slotsOfVals st.data (args.take 3)
          | some .memset => slotsOfVals st.data (match args with | d :: _ :: l :: _ => [d, l] | d :: _ => [d] | [] => [])
          | none => []
        | _ => []
      unionDedup a s) acc) st.callDeps

private def retSlots (f : Function) (st : State) : SlotSet × SlotSet × Bool × List Nat :=
  f.blocks.foldl (fun acc b =>
    b.instrs.foldl (fun (p, d, t, pa) ins =>
      match ins.op with
      | .ret (some v) =>
        let aNames := allocasOfVal st.allocaPtr v
        let idxs := f.params.zipIdx.foldl (fun a (param, i) => if aNames.contains param.name then unionDedup a [i] else a) pa
        (unionDedup p (slotsOfVal st.ptr v), unionDedup d (slotsOfVal st.data v), t || mayTgOfVal st.mayTg v, idxs)
      | _ => (p, d, t, pa)) acc) ([], [], false, [])

private def normSlots (s : SlotSet) : List Nat := s.mergeSort (· ≤ ·)
private def normNatSlots (m : HashMap Nat SlotSet) : List (Nat × List Nat) :=
  (m.toList.filterMap fun (k, s) => if s.isEmpty then none else some (k, normSlots s)).mergeSort (fun a b => decide (a.1 ≤ b.1))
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
  { depth, callee, argPtrs := inp.argPtrs.map normSlots, argDatas := inp.argDatas.map normSlots,
    argMayTgs := inp.argMayTgs, argPointeeData := inp.argPointeeData.map normSlots,
    argPointeePtr := inp.argPointeePtr.map normSlots, argPointeeTg := inp.argPointeeTg,
    tgData := normSlots inp.mem.tgData, tgPtr := normSlots inp.mem.tgPtr, tgMayTg := inp.mem.tgMayTg,
    bufData := normNatSlots inp.mem.bufData, bufPtr := normNatSlots inp.mem.bufPtr,
    bufMayTg := normNatBool inp.mem.bufMayTg }

private def updRes (st : State) (r : Option String) (p d : SlotSet) (mt : Bool) (al : List String) : State × Bool :=
  match r with
  | none => (st, false)
  | some n =>
    let run : ChgM State := do
      let ptr ← track (mergeMapList st.ptr n p); let data ← track (mergeMapList st.data n d)
      let mayTg ← track (mergeMapBool st.mayTg n mt); let allocaPtr ← track (mergeMapList st.allocaPtr n al)
      return { st with ptr, data, mayTg, allocaPtr }
    run.run false

private def writeVal (st : State) (p v : Value) : State × Bool :=
  writePointee st p (slotsOfVal st.data v) (slotsOfVal st.ptr v) (mayTgOfVal st.mayTg v) (allocasOfVal st.allocaPtr v)

private def stepInstr (m : Module)
    (callSummary : String → CallInput → CallCache → CallSummary × CallCache)
    (st : State) (cache : CallCache) (ins : Instr) : State × Bool × CallCache :=
  let ret (p : State × Bool) := (p.1, p.2, cache)
  let propagate (pVals dVals : List Value) :=
    ret (updRes st ins.res (slotsOfVals st.ptr pVals) (slotsOfVals st.data dVals)
      (mayTgOfVals st.mayTg pVals) (allocasOfVals st.allocaPtr pVals))
  let readLoad (p : Value) (extraArgs : List Value) :=
    let (dR, pR, mtR, aR) := readPointee st p
    ret (updRes st ins.res pR (unionDedup dR (slotsOfVals st.data extraArgs)) mtR aR)
  let loadArg0 (args : List Value) :=
    match args[0]? with | some p => readLoad p args | none => ret (updRes st ins.res [] (slotsOfVals st.data args) false [])
  let rmwStep (p : Value) (dv pv : SlotSet) (tv : Bool) (av : List String) (resD : SlotSet) :=
    let (dR, pR, mtR, aR) := readPointee st p
    let run : ChgM State := do
      let st0 ← track (updRes st ins.res (unionDedup pR pv) (unionDedup dR resD) (mtR || tv) (unionDedup aR av))
      track (writePointee st0 p dv pv tv av)
    ret (run.run false)
  match ins.op with
  | .alloca _ _ _ => match ins.res with | some n => ret (updRes st (some n) [] [] false [n]) | none => (st, false, cache)
  | .gep _ base _ => propagate [base] (Kernel.opVals ins.op)
  | .cast op v _ =>
    let keepPtr := op matches .bitcast | .addrspacecast
    ret (updRes st ins.res (if keepPtr then slotsOfVal st.ptr v else []) (slotsOfVal st.data v)
      (if keepPtr then mayTgOfVal st.mayTg v else op matches .inttoptr)
      (if keepPtr then allocasOfVal st.allocaPtr v else []))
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
  | .store v p _ => ret (writeVal st p v)
  | .call callee _ args _ =>
    match classifyBuiltin callee with
    | some .cohLoad | some .simdLoad => loadArg0 args
    | some .cohStore | some .simdStore => match args with | v :: p :: _ => ret (writeVal st p v) | _ => (st, false, cache)
    | some (.atomic op) =>
      if op == "load" then loadArg0 args
      else if op == "store" then match args with | p :: v :: _ => ret (writeVal st p v) | _ => (st, false, cache)
      else if op == "cmpxchg" then match args with
        | p :: expPtr :: nw :: _ =>
          let (dR, pR, mtR, aR) := readPointee st p; let (dExp, _, _, _) := readPointee st expPtr
          let dv := unionDedup (slotsOfVal st.data nw) dExp; let pv := slotsOfVal st.ptr nw
          let tv := mayTgOfVal st.mayTg nw; let av := allocasOfVal st.allocaPtr nw
          let run : ChgM State := do
            let st0 ← track (updRes st ins.res (unionDedup pR pv) (unionDedup (unionDedup dR dExp) (slotsOfVals st.data args)) (mtR || tv) (unionDedup aR av))
            let st1 ← track (writePointee st0 p dv pv tv av)
            track (writePointee st1 expPtr (unionDedup dR dExp) pR mtR aR)
          ret (run.run false)
        | p :: _ => readLoad p args | [] => (st, false, cache)
      else match args with
        | p :: v :: _ => rmwStep p (slotsOfVal st.data v) (slotsOfVal st.ptr v) (mayTgOfVal st.mayTg v) (allocasOfVal st.allocaPtr v) (slotsOfVals st.data args)
        | p :: [] => readLoad p args | [] => (st, false, cache)
    | some .memcpy => match args with
      | dst :: src :: rest =>
        let (dSrc, pSrc, mtSrc, aSrc) := readPointee st src
        ret (writePointee st dst (unionDedup dSrc (rest[0]?.map (slotsOfVal st.data) |>.getD [])) pSrc mtSrc aSrc)
      | _ => (st, false, cache)
    | some .memset => match args with
      | dst :: val :: rest =>
        ret (writePointee st dst (unionDedup (slotsOfVal st.data val) (rest[0]?.map (slotsOfVal st.data) |>.getD [])) [] false)
      | _ => (st, false, cache)
    | none =>
      if (m.functions.find? fun f => f.name == callee && !f.isDecl).isSome then
        let argAllocas := args.map (allocasOfVal st.allocaPtr)
        let (res, cache') := callSummary callee {
          argPtrs := args.map (slotsOfVal st.ptr), argDatas := args.map (slotsOfVal st.data),
          argMayTgs := args.map (mayTgOfVal st.mayTg),
          argPointeeData := argAllocas.map (unionMap · (st.alloca.getD · [])),
          argPointeePtr := argAllocas.map (unionMap · (st.allocaBuf.getD · [])),
          argPointeeTg := argAllocas.map (·.any (st.allocaTg.getD · false)), mem := st.mem } cache
        let retAllocas := unionMap res.retParamAllocaIdxs fun idx => (args[idx]?.map (allocasOfVal st.allocaPtr)).getD []
        let run : ChgM State := do
          let callDeps ← track (mergeList st.callDeps res.deps)
          let stR ← track (updRes st ins.res res.retPtr (unionDedup res.retData (slotsOfVals st.data args)) res.retMayTg retAllocas)
          let tgData ← track (mergeList st.mem.tgData res.mem.tgData)
          let tgPtr ← track (mergeList st.mem.tgPtr res.mem.tgPtr)
          let tgMayTg ← track (mergeFlag st.mem.tgMayTg res.mem.tgMayTg)
          let bufData ← track (mergeAll res.mem.bufData.toList st.mem.bufData fun mp (k, s) => mergeMapList mp k s)
          let bufPtr ← track (mergeAll res.mem.bufPtr.toList st.mem.bufPtr fun mp (k, s) => mergeMapList mp k s)
          let bufMayTg ← track (mergeAll res.mem.bufMayTg.toList st.mem.bufMayTg fun mp (k, b) => mergeMapBool mp k b)
          let st0 := { stR with callDeps, mem := { tgData, tgPtr, tgMayTg, bufData, bufPtr, bufMayTg } }
          track (mergeAll args.zipIdx st0 fun accSt (arg, i) =>
            (res.paramWritten[i]?.map fun (wd, wp, wt) => writePointee accSt arg wd wp wt).getD (accSt, false))
        let (st1, chg) := run.run false; (st1, chg, cache')
      else
        let retMayTg := isPtrTy ins.ty && (args.any (mayTgOfVal st.mayTg) ||
          args.all fun a => (slotsOfVal st.ptr a).isEmpty && (allocasOfVal st.allocaPtr a).isEmpty)
        ret (updRes st ins.res [] (slotsOfVals st.data args) retMayTg [])
  | _ => ret (updRes st ins.res [] (slotsOfVals st.data (Kernel.opVals ins.op)) false [])

private def stepFn (m : Module) (callSummary : String → CallInput → CallCache → CallSummary × CallCache)
    (f : Function) (st : State) (cache : CallCache) : State × Bool × CallCache :=
  f.blocks.foldl (fun acc b =>
    b.instrs.foldl (fun (s, c, ca) ins =>
      let (s', c', ca') := stepInstr m callSummary s ca ins; (s', c || c', ca')) acc) (st, false, cache)

private def fixFn (m : Module) (callSummary : String → CallInput → CallCache → CallSummary × CallCache)
    (f : Function) : Nat → State → CallCache → State × CallCache
  | 0, st, cache => (st, cache)
  | n + 1, st, cache =>
    let (st', chg, cache') := stepFn m callSummary f st cache
    if chg then fixFn m callSummary f n st' cache' else (st', cache')

private def insNonEmpty (m : HashMap String SlotSet) (k : String) (o : Option SlotSet) : HashMap String SlotSet :=
  match o with | some s => if s.isEmpty then m else m.insert k s | none => m

private def insTrue (m : HashMap String Bool) (k : String) (o : Option Bool) : HashMap String Bool :=
  if o.getD false then m.insert k true else m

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
            let st0 := cf.params.zipIdx.foldl (fun (s : State) ((p, i) : Param × Nat) =>
              { s with ptr := insNonEmpty s.ptr p.name inp.argPtrs[i]?,
                       data := insNonEmpty s.data p.name inp.argDatas[i]?,
                       mayTg := insTrue s.mayTg p.name inp.argMayTgs[i]?,
                       allocaPtr := if isPtrTy p.ty then s.allocaPtr.insert p.name [p.name] else s.allocaPtr,
                       alloca := insNonEmpty s.alloca p.name inp.argPointeeData[i]?,
                       allocaBuf := insNonEmpty s.allocaBuf p.name inp.argPointeePtr[i]?,
                       allocaTg := insTrue s.allocaTg p.name inp.argPointeeTg[i]? }) { mem := inp.mem }
            let (res, c') := analyzeFn m d cf st0 c
            (res, c'.insert key res)
          | none => ({}, c)
    let (st, cache') := fixFn m callSummary f (max 16 (f.blocks.size * 4 + 32)) initSt cache
    let (rp, rd, rt, rpa) := retSlots f st
    let paramWritten := f.params.toArray.map fun p =>
      (st.writtenAlloca.getD p.name [], st.writtenAllocaBuf.getD p.name [], st.writtenAllocaTg.getD p.name false)
    ({ deps := collectDeps f st, retPtr := rp, retData := rd, retMayTg := rt,
       retParamAllocaIdxs := rpa, mem := st.mem, paramWritten }, cache')

/-- Sorted list of `[[buffer(slot)]]` indices whose loaded data reaches an address or branch in `kernel`. -/
def dataDepBuffers (m : Module) (kernel : String) : List Nat :=
  match m.functions.find? (·.name == kernel), m.kernels.find? (·.name == kernel) with
  | some f, some ki =>
    let (initPtr, initMayTg) : HashMap String SlotSet × HashMap String Bool :=
      f.params.zipIdx.foldl (fun (mp, mt) (p, i) =>
        match ki.args.find? (·.index == i) with
        | some { kind := .buffer, location := some slot, .. } => (mp.insert p.name [slot], mt)
        | _ => if isPtrTy p.ty then (mp, mt.insert p.name true) else (mp, mt)) ({}, {})
    (analyzeFn m 4 f { ptr := initPtr, mayTg := initMayTg } {}).1.deps.mergeSort (· ≤ ·)
  | _, _ => []

end AIRLean.IR.DataDep
