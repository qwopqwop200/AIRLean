import Std.Data.HashMap
import Std.Data.HashSet
import AIRLean.IR.Parse
import AIRLean.IR.Kernel
import AIRLean.IR.Dump
import AIRLean.IR.CFG
import AIRLean.JsonUtil

/-! # The barrier-uniformity lint (`Cmd.VerdictCheck` / `Cmd.NativeChecks`) -/

namespace AIRLean.Verdict.BarrierLint
open AIRLean.IR

def varyingBuiltins : List String :=
  ["air.thread_position_in_grid", "air.thread_position_in_threadgroup",
   "air.thread_index_in_threadgroup", "air.thread_index_in_simdgroup",
   "air.simdgroup_index_in_threadgroup", "air.thread_index_in_quadgroup",
   "air.quadgroup_index_in_threadgroup"]

def barrierName : String := "air.wg.barrier"
def isBarrierName (name : String) : Bool := name == barrierName || name.startsWith "air.simdgroup.barrier"

def isVar (vs : Std.HashSet String) : Value → Bool
  | .local n _ => vs.contains n
  | _ => false

def valAddrSpace? (v : Value) : Option AddrSpace :=
  match Dump.valTy v with | .ptr _ as => some as | _ => none

/-- Fueled iterative DFS over `CFG.Graph`; `visit st x` returns `(st', stopAll, expandSuccs)`. -/
private def cfgDfs {α : Type} (g : CFG.Graph) (init : Array Nat) (st0 : α)
    (visit : α → Nat → α × Bool × Bool) : α := Id.run do
  let n := g.size
  let mut seen := Array.replicate n false
  let mut st := st0
  let mut todo := init
  let mut fuel := n + g.foldl (fun a ss => a + ss.size) 0 + 1
  while h : todo.size > 0 do
    if fuel = 0 then break
    fuel := fuel - 1
    let x := todo[todo.size - 1]
    todo := todo.pop
    let (st', stop, expand) := visit st x
    st := st'
    if stop then return st
    if x ≥ n || seen[x]! then continue
    seen := seen.set! x true
    if expand then todo := todo ++ g[x]!
  return st

def inLoop (g : CFG.Graph) (b : Nat) : Bool :=
  if b ≥ g.size then false
  else cfgDfs g g[b]! false fun st x => if x == b then (true, true, false) else (st, false, true)

def barrierIn (fns : Std.HashMap String Function) :
    Nat → Std.HashSet String → String → StateM (Std.HashMap String Bool) (Bool × Bool)
  | fuel, active, name => do
    if isBarrierName name then return (true, true)
    let some f := fns.get? name | return (false, true)
    if f.blocks.isEmpty then return (false, true)
    if let some b := (← getThe (Std.HashMap String Bool))[name]? then return (b, true)
    match fuel with
    | 0 => return (false, false)
    | fuel' + 1 =>
      if active.contains name then return (false, false)
      let active' := active.insert name
      let mut hit := false; let mut exact := true
      for blk in f.blocks do
        for i in blk.instrs do
          if !hit then
            if let .call c _ _ _ := i.op then
              let (h, ex) ← barrierIn fns fuel' active' c
              if h then hit := true else if !ex then exact := false
      if hit then modify (·.insert name true); return (true, true)
      else if exact then modify (·.insert name false)
      return (false, exact)

structure Lead where
  line : Nat
  barriers : List Nat
  deriving Repr, BEq

def leads (m : Module) (kernel : String) : List Lead := Id.run do
  let fns : Std.HashMap String Function := m.functions.foldl (fun acc f => acc.insert f.name f) {}
  let some fn := fns.get? kernel | return []
  let some info := m.kernels.find? (·.name == kernel) | return []
  if fn.blocks.isEmpty then return []
  let some g := CFG.graph fn | return []
  let n := g.size; let params := fn.params.toArray
  let mut varying : Std.HashSet String := {}
  for a in info.args do
    if a.kind == .builtin && varyingBuiltins.contains (a.builtin.getD "") then
      if let some p := params[a.index]? then varying := varying.insert p.name
  let loopBlocks := (Array.range n).map (inLoop g)
  for h : b in [0:fn.blocks.size] do
    let inL := loopBlocks.getD b false
    for i in fn.blocks[b].instrs do
      let some r := i.res | continue
      let seed : Bool := match i.op with
        | .atomicrmw .. | .cmpxchg .. => true
        | .call c _ _ _ => c.startsWith "air.atomic." && !c.startsWith "air.atomic.fence"
        | .load _ ptr _ => i.flags.contains "volatile" || (inL && valAddrSpace? ptr == some 1)
        | _ => false
      if seed then varying := varying.insert r
  if varying.isEmpty then return []
  let ip := CFG.ipdoms g
  let branchVar (vs : Std.HashSet String) (b : Nat) : Bool :=
    match (fn.blocks[b]!.instrs.back?.map (·.op)).getD .unreachable with
    | .condbr c _ _ | .switch c _ _ => isVar vs c
    | _ => false
  let mut changed := true
  let mut fuel := fn.blocks.foldl (fun a b => a + b.instrs.size) 0 + 2
  while changed && fuel > 0 do
    changed := false; fuel := fuel - 1
    let mut joins := Array.replicate n false
    for b in [0:n] do
      if branchVar varying b then
        let r := CFG.region g b ip[b]!
        for x in [0:n] do if r[x]! then joins := joins.set! x true
        if let some j := ip[b]! then joins := joins.set! j true
    for h : b in [0:fn.blocks.size] do
      for i in fn.blocks[b].instrs do
        let some r := i.res | continue
        if varying.contains r then continue
        let var : Bool := match i.op with
          | .phi inc =>
            inc.any (isVar varying ·.1) ||
              (joins[b]! && decide ((inc.map fun p => (reprPrec p.1 0).pretty).eraseDups.length > 1))
          | op => (Kernel.opVals op).any (isVar varying)
        if var then varying := varying.insert r; changed := true
  let mut memo : Std.HashMap String Bool := {}
  let mut hits : Array (Option Nat) := #[]
  for blk in fn.blocks do
    let mut hit := none
    for i in blk.instrs do
      if hit.isNone then
        if let .call c _ _ _ := i.op then
          let ((b, _), memo') := (barrierIn fns 9 {} c).run memo
          memo := memo'
          if b then hit := some i.line
    hits := hits.push hit
  let first (s : Nat) : List Nat :=
    (cfgDfs g #[s] ([] : List Nat) fun out x =>
      if x ≥ n then (out, false, false)
      else match hits[x]! with
        | some l => (if out.contains l then out else l :: out, false, false)
        | none => (out, false, true)).mergeSort
  let mut found : List Lead := []
  for b in [0:n] do
    if !branchVar varying b then continue
    let sets := (g[b]!.toList.eraseDups.map first).eraseDups
    if sets.length < 2 || !sets.any (!·.isEmpty) then continue
    let line := (fn.blocks[b]!.instrs.back?.map (·.line)).getD 0
    found := found ++ [⟨line, (sets.flatten.eraseDups).mergeSort⟩]
  return found

def leadJson (x : Lead) : Lean.Json :=
  Lean.Json.mkObj [("line", .num x.line), ("barriers", AIRLean.JsonUtil.jNatArr x.barriers)]

def answer (j : Lean.Json) : Except String Lean.Json := do
  let .str text := AIRLean.JsonUtil.jGet j "text" | throw "text is not a string"
  let names ← match AIRLean.JsonUtil.jGet j "kernel" with
    | .str k => pure (some [k]) | .null => pure none | _ => throw "kernel is not a string or null"
  match AIRLean.IR.Parse.parseModule text.toUTF8 with
  | .error e => throw s!"the Lean parser rejects the module: line {e.line}: {e.msg}"
  | .ok m =>
    let ks := names.getD (m.kernels.map (·.name))
    pure (Lean.Json.mkObj [("kernels", .arr (ks.map fun k => Lean.Json.mkObj [("name", .str k),
      ("leads", .arr ((leads m k).map leadJson).toArray)]).toArray)])

end AIRLean.Verdict.BarrierLint
