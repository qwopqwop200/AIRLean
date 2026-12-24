import Std.Data.HashMap
import Std.Data.HashSet
import AIRLean.IR.Parse
import AIRLean.IR.CFG
import AIRLean.Verdict.Py

/-!
# The barrier-uniformity lint (`python -m airlean.air.lint`)

A lead for a person, never a finding of a launch (SUSPECT `lint-lead`): a branch on a
thread-dependent value whose successors reach different threadgroup barriers first. A launch with
threads of one threadgroup on both sides diverges at the barrier; whether one does is the stage B
finder's `barrier-divergence` verdict on a recorded launch.

`leads` is the rule over the module the Lean parser reads (`AIRLean.IR.Parse.parseModule`), for
one kernel:

* thread-dependent: the parameters of the kernel's position builtins (`varyingBuiltins`), every
  result one of whose operands is thread-dependent, and a phi at a join of a thread-dependent
  branch whose incoming values are not all the same; to the least fixed point. The join region
  of a branch is the blocks reachable from its successors before its immediate post-dominator,
  and that block (`AIRLean.IR.CFG.ipdoms`, `region`);
* a barrier: a call to `air.wg.barrier` or `air.simdgroup.barrier*`, or to a function that calls
  one (followed through at most 8 calls, as the Python lint did);
* from each successor of a thread-dependent `br`/`switch`, the first barrier on every path (a
  path that returns adds none); a lead when two successors reach different non-empty sets.

The rule was the former Python lint's (frozen in `tests/fixtures/lean_answers/air_lint.json`, checked by
`tests/symb/test_air_lint.py`). Difference: a branch block from which no path returns has no immediate
post-dominator here, while the Python lint took one of its post-dominators in set order.
-/

namespace AIRLean.Verdict.BarrierLint
open AIRLean.IR

/-- Position builtins that differ between threads of one threadgroup. -/
def varyingBuiltins : List String :=
  ["air.thread_position_in_grid", "air.thread_position_in_threadgroup",
   "air.thread_index_in_threadgroup", "air.thread_index_in_simdgroup",
   "air.simdgroup_index_in_threadgroup", "air.thread_index_in_quadgroup",
   "air.quadgroup_index_in_threadgroup"]

def barrierName : String := "air.wg.barrier"

/-- Threadgroup (`air.wg.barrier`) and SIMD-group (`air.simdgroup.barrier*`) barriers. -/
def isBarrierName (name : String) : Bool :=
  name == barrierName || name.startsWith "air.simdgroup.barrier"

/-- The operands of an instruction (a phi's incoming values are handled apart). -/
def operands : Op → List Value
  | .bin _ a b | .icmp _ a b | .fcmp _ a b | .extractelement a b | .shufflevector a b _
  | .insertvalue a b _ | .atomicrmw _ a b _ => [a, b]
  | .fneg a | .freeze a | .cast _ a _ | .extractvalue a _ | .load _ a _ => [a]
  | .select c t f | .insertelement c t f | .cmpxchg c t f _ _ _ => [c, t, f]
  | .gep _ b idx => b :: idx
  | .store v p _ => [v, p]
  | .alloca _ c _ => c.toList
  | .call _ _ args _ => args
  | .condbr c _ _ | .switch c _ _ => [c]
  | .ret v => v.toList
  | _ => []

def isVar (vs : Std.HashSet String) : Value → Bool
  | .local n _ => vs.contains n
  | _ => false

/-- Address space of a pointer value, if directly typed as `.ptr _ as`. -/
def valAddrSpace? : Value → Option AddrSpace
  | .local _ (.ptr _ as) | .global _ (.ptr _ as) | .null (.ptr _ as)
  | .undef (.ptr _ as) | .poison (.ptr _ as) | .zero (.ptr _ as)
  | .cexpr (.ptr _ as) _ => some as
  | _ => none

/-- Block `b` lies on a CFG cycle (a loop): `b` is reachable from one of its successors. -/
def inLoop (g : CFG.Graph) (b : Nat) : Bool := Id.run do
  let n := g.size
  if b ≥ n then return false
  let mut seen := Array.replicate n false
  let mut todo := g[b]!
  let mut fuel := n + g.foldl (fun a ss => a + ss.size) 0 + 1
  while h : todo.size > 0 do
    if fuel = 0 then break
    fuel := fuel - 1
    let x := todo[todo.size - 1]
    todo := todo.pop
    if x == b then return true
    if x ≥ n || seen[x]! then continue
    seen := seen.set! x true
    todo := todo ++ g[x]!
  return false

/-- Whether calling `name` reaches a barrier, memoized per kernel: `fuel` is 9 minus the call
depth (a function past depth 8 counts as inexact `false`; a call back into a function in
`active` counts as inexact `false`). Returns `(hit, exact)`: `true` results are cached
immediately, while `false` results are cached only when `exact = true`. -/
def barrierIn (fns : Std.HashMap String Function) :
    Nat → Std.HashSet String → String → StateM (Std.HashMap String Bool) (Bool × Bool)
  | 0, _, name => do
    if isBarrierName name then return (true, true)
    match fns.get? name with
    | none => return (false, true)
    | some f =>
      if f.blocks.isEmpty then return (false, true)
      if let some b := (← getThe (Std.HashMap String Bool))[name]? then return (b, true)
      return (false, false)
  | fuel' + 1, active, name => do
    if isBarrierName name then return (true, true)
    match fns.get? name with
    | none => return (false, true)
    | some f =>
      if f.blocks.isEmpty then return (false, true)
      if let some b := (← getThe (Std.HashMap String Bool))[name]? then return (b, true)
      if active.contains name then return (false, false)
      let active' := active.insert name
      let mut hit := false
      let mut exact := true
      for blk in f.blocks do
        for i in blk.instrs do
          if !hit then
            if let .call c _ _ _ := i.op then
              let (h, ex) ← barrierIn fns fuel' active' c
              if h then hit := true
              else if !ex then exact := false
      if hit then
        modify (·.insert name true)
        return (true, true)
      else
        if exact then
          modify (·.insert name false)
        return (false, exact)

/-- One lead: the branch's line and the lines of the barriers its successors reach first. -/
structure Lead where
  line : Nat
  barriers : List Nat
  deriving Repr, BEq

/-- The leads of kernel `kernel` of module `m`. -/
def leads (m : Module) (kernel : String) : List Lead := Id.run do
  let fns : Std.HashMap String Function :=
    m.functions.foldl (fun acc f => acc.insert f.name f) {}
  let some fn := fns.get? kernel | return []
  let some info := m.kernels.find? (·.name == kernel) | return []
  if fn.blocks.isEmpty then return []
  let some g := CFG.graph fn | return []
  let n := g.size
  let params := fn.params.toArray
  let mut varying : Std.HashSet String := {}
  for a in info.args do
    if a.kind == .builtin && varyingBuiltins.contains (a.builtin.getD "") then
      if let some p := params[a.index]? then varying := varying.insert p.name
  -- Also seed thread-varying values from atomics (`atomicrmw`, `cmpxchg`, `air.atomic.*`),
  -- volatile loads, and loop-carried device (`addrspace(1)`) loads.
  let loopBlocks := (Array.range n).map (inLoop g)
  for h : b in [0:fn.blocks.size] do
    let inL := loopBlocks.getD b false
    for i in fn.blocks[b].instrs do
      let some r := i.res | continue
      let seed : Bool := match i.op with
        | .atomicrmw .. | .cmpxchg .. => true
        | .call c _ _ _ => c.startsWith "air.atomic." && !c.startsWith "air.atomic.fence"
        | .load _ ptr _ =>
          i.flags.contains "volatile" || (inL && valAddrSpace? ptr == some 1)
        | _ => false
      if seed then varying := varying.insert r
  if varying.isEmpty then return []
  let ip := CFG.ipdoms g
  let term (b : Nat) : Op := (fn.blocks[b]!.instrs.back?.map (·.op)).getD .unreachable
  let branchVar (vs : Std.HashSet String) (b : Nat) : Bool :=
    match term b with
    | .condbr c _ _ | .switch c _ _ => isVar vs c
    | _ => false
  -- thread-dependent values, to the least fixed point
  let mut changed := true
  let mut fuel := fn.blocks.foldl (fun a b => a + b.instrs.size) 0 + 2
  while changed && fuel > 0 do
    changed := false
    fuel := fuel - 1
    let mut joins := Array.replicate n false
    for b in [0:n] do
      if branchVar varying b then
        let r := CFG.region g b ip[b]!
        for x in [0:n] do
          if r[x]! then joins := joins.set! x true
        if let some j := ip[b]! then joins := joins.set! j true
    for h : b in [0:fn.blocks.size] do
      for i in fn.blocks[b].instrs do
        let some r := i.res | continue
        if varying.contains r then continue
        let var : Bool := match i.op with
          | .phi inc =>
            inc.any (isVar varying ·.1) ||
              (joins[b]! && decide ((inc.map fun p => (reprPrec p.1 0).pretty).eraseDups.length > 1))
          | op => (operands op).any (isVar varying)
        if var then
          varying := varying.insert r
          changed := true
  -- the first barrier on each path from a block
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
  let first (s : Nat) : List Nat := Id.run do
    let mut seen := Array.replicate n false
    let mut out : List Nat := []
    let mut todo := #[s]
    let mut f := n + g.foldl (fun a ss => a + ss.size) 0 + 1
    while h : todo.size > 0 do
      if f = 0 then break
      f := f - 1
      let x := todo[todo.size - 1]
      todo := todo.pop
      if x ≥ n || seen[x]! then continue
      seen := seen.set! x true
      match hits[x]! with
      | some l => if !out.contains l then out := l :: out
      | none => todo := todo ++ g[x]!
    return out.mergeSort
  let mut found : List Lead := []
  for b in [0:n] do
    if !branchVar varying b then continue
    let sets := (g[b]!.toList.eraseDups.map first).eraseDups
    if sets.length < 2 || !sets.any (!·.isEmpty) then continue
    let line := (fn.blocks[b]!.instrs.back?.map (·.line)).getD 0
    found := found ++ [⟨line, (sets.flatten.eraseDups).mergeSort⟩]
  return found

def leadJson (x : Lead) : Lean.Json :=
  Lean.Json.mkObj [("line", .num x.line), ("barriers", .arr (x.barriers.map fun l => .num l).toArray)]

/-- `barrier-leads` `{text, kernel}` -> `{kernels: [{name, leads: [{line, barriers}]}]}`: the
leads of `kernel`, or of every kernel of the module when `kernel` is null. -/
def answer (j : Lean.Json) : Except String Lean.Json := do
  let .str text := AIRLean.Verdict.get j "text" | throw "text is not a string"
  let names ← match AIRLean.Verdict.get j "kernel" with
    | .str k => pure (some [k])
    | .null => pure none
    | _ => throw "kernel is not a string or null"
  match AIRLean.IR.Parse.parseModule text.toUTF8 with
  | .error e => throw s!"the Lean parser rejects the module: line {e.line}: {e.msg}"
  | .ok m =>
    let ks := names.getD (m.kernels.map (·.name))
    pure (Lean.Json.mkObj [("kernels", .arr (ks.map fun k => Lean.Json.mkObj [("name", .str k),
      ("leads", .arr ((leads m k).map leadJson).toArray)]).toArray)])

end AIRLean.Verdict.BarrierLint
