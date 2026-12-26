import Std.Data.HashMap
import Std.Data.HashSet
import AIRLean.IR.Syntax
import AIRLean.IR.LowerDefs

/-!
# Inter-procedural call inlining for the overflow audit

`inlineCalls` performs bounded, cycle-safe IR-level inlining of defined module helpers into a
target kernel before `lowerKernel` and `OvfSearch.analyzeKernel`, preserving AIR line numbers,
flags, and metadata. External, recursive, variadic, return-mismatched, or budget-exceeded calls
are left intact as conservative opaque calls.
-/

namespace AIRLean.Overflow
open AIRLean.IR

private def renameLabel (pfx lbl : String) : String := pfx ++ lbl

mutual
def substVal (pmap : Std.HashMap String Value) (pfx : String) : Value → Value
  | .local name ty => (pmap.get? name).getD (.local (pfx ++ name) ty)
  | .agg ty elems => .agg ty (substVals pmap pfx elems)
  | .cexpr ty e => .cexpr ty (substCExpr pmap pfx e)
  | v => v

def substVals (pmap : Std.HashMap String Value) (pfx : String) : List Value → List Value
  | [] => []
  | v :: vs => substVal pmap pfx v :: substVals pmap pfx vs

def substCExpr (pmap : Std.HashMap String Value) (pfx : String) : ConstExpr → ConstExpr
  | .gep srcTy ib base idx => .gep srcTy ib (substVal pmap pfx base) (substVals pmap pfx idx)
  | .cast op v => .cast op (substVal pmap pfx v)
  | .bin op fl a b => .bin op fl (substVal pmap pfx a) (substVal pmap pfx b)
  | .icmp p a b => .icmp p (substVal pmap pfx a) (substVal pmap pfx b)
  | .fcmp p a b => .fcmp p (substVal pmap pfx a) (substVal pmap pfx b)
  | .select c a b => .select (substVal pmap pfx c) (substVal pmap pfx a) (substVal pmap pfx b)
end

private def substOp (pmap : Std.HashMap String Value) (pfx : String) (op : Op) : Op :=
  let sv := substVal pmap pfx; let svs := substVals pmap pfx; let rl := renameLabel pfx
  match op with
  | .bin op a b => .bin op (sv a) (sv b)
  | .fneg a => .fneg (sv a)
  | .freeze a => .freeze (sv a)
  | .icmp p a b => .icmp p (sv a) (sv b)
  | .fcmp p a b => .fcmp p (sv a) (sv b)
  | .select c t f => .select (sv c) (sv t) (sv f)
  | .cast op v dst => .cast op (sv v) dst
  | .phi inc => .phi (inc.map fun (v, l) => (sv v, rl l))
  | .gep srcTy base idx => .gep srcTy (sv base) (svs idx)
  | .load ty ptr align => .load ty (sv ptr) align
  | .store v ptr align => .store (sv v) (sv ptr) align
  | .alloca ty cnt align => .alloca ty (cnt.map sv) align
  | .call callee fnTy args attrs => .call callee fnTy (svs args) attrs
  | .br tgt => .br (rl tgt)
  | .condbr c t f => .condbr (sv c) (rl t) (rl f)
  | .switch c dflt cs => .switch (sv c) (rl dflt) (cs.map fun (k, l) => (k, rl l))
  | .ret v => .ret (v.map sv)
  | .unreachable => .unreachable
  | .extractelement v idx => .extractelement (sv v) (sv idx)
  | .insertelement v elt idx => .insertelement (sv v) (sv elt) (sv idx)
  | .shufflevector a b mask => .shufflevector (sv a) (sv b) mask
  | .extractvalue agg idx => .extractvalue (sv agg) idx
  | .insertvalue agg elt idx => .insertvalue (sv agg) (sv elt) idx
  | .atomicrmw op ptr v ord => .atomicrmw op (sv ptr) (sv v) ord
  | .cmpxchg ptr cmp new s fl w => .cmpxchg (sv ptr) (sv cmp) (sv new) s fl w
  | .fence ord => .fence ord

private def hasEntryPhi (g : Function) : Bool :=
  match g.blocks[0]? with
  | none => true
  | some b => b.instrs.any fun i => i.op matches .phi _

private def returnsCompatible (g : Function) (needsVal : Bool) : Bool :=
  let rets := g.blocks.toList.filterMap fun b =>
    b.instrs.back?.bind fun i => match i.op with | .ret v => some v | _ => none
  !rets.isEmpty && (!needsVal || rets.all Option.isSome)

private def cloneCallee (g : Function) (args : List Value) (pfx contLbl : String) :
    Array Block × List (Value × String) := Id.run do
  let pmap := (g.params.zip args).foldl (fun m (p, a) => m.insert p.name a) {}
  let mut out : Array Block := #[]
  let mut rets : List (Value × String) := []
  for b in g.blocks do
    let lbl := renameLabel pfx b.label
    let mut ins : Array Instr := #[]
    for i in b.instrs do
      match i.op with
      | .ret v =>
        if let some rv := v then rets := rets ++ [(substVal pmap pfx rv, lbl)]
        ins := ins.push { res := none, ty := .void, op := .br contLbl, line := i.line }
      | _ =>
        ins := ins.push { i with res := i.res.map (pfx ++ ·), op := substOp pmap pfx i.op }
    out := out.push { label := lbl, instrs := ins }
  return (out, rets)

private def rewritePhiLabels (tmap : Std.HashMap String String) (b : Block) : Block :=
  { b with instrs := b.instrs.map fun i =>
      match i.op with
      | .phi inc => { i with op := .phi (inc.map fun (v, l) => (v, tmap.getD l l)) }
      | _ => i }

private def isVariadic : Ty → Bool | .func _ _ true => true | _ => false

/-- Depth-bounded, cycle-safe inlining of defined module helpers into `f`. -/
def inlineFn (fns : Std.HashMap String Function) (maxCalls maxBlocks : Nat) :
    Nat → List String → Function → Function
  | 0, _, f => f
  | depth + 1, active, f =>
    { f with
      blocks := Id.run do
        let mut newBlocks : Array Block := #[]
        let mut termMap : Std.HashMap String String := {}
        let mut callsDone : Nat := 0
        let mut addedBlocks : Nat := 0
        let mut anyInlined : Bool := false
        let mut rejected : Std.HashSet (String × Nat × Bool) := {}
        let mut cache : Std.HashMap String Function := {}
        for origBlk in f.blocks do
          let mut curLabel := origBlk.label
          let mut curIns : Array Instr := #[]
          for i in origBlk.instrs do
            let mut inlinedHere := false
            if let .call callee fnTy args _ := i.op then
              let needsVal := i.res.isSome
              if !isVariadic fnTy && callsDone < maxCalls && !active.contains callee &&
                 !rejected.contains (callee, depth, needsVal) then
                if let some rawCallee := fns.get? callee then
                  if rawCallee.blocks.isEmpty || hasEntryPhi rawCallee ||
                     !returnsCompatible rawCallee needsVal ||
                     !(addedBlocks + rawCallee.blocks.size + 1 ≤ maxBlocks) then
                    rejected := rejected.insert (callee, depth, needsVal)
                  else if rawCallee.params.length == args.length &&
                          (rawCallee.params.zip args).all (fun (p, a) => p.ty == IR.Lower.valueTy a) &&
                          (i.res.isNone || rawCallee.ret == i.ty) then
                    let gInl := match cache.get? callee with
                      | some cached => cached
                      | none => inlineFn fns maxCalls maxBlocks depth (callee :: active) rawCallee
                    if !cache.contains callee then cache := cache.insert callee gInl
                    if addedBlocks + gInl.blocks.size + 1 ≤ maxBlocks &&
                       returnsCompatible gInl needsVal then
                      let pfx := s!"__inl_{depth + 1}_{callsDone}_"
                      let contLbl := s!"{pfx}cont"
                      let entryLbl := renameLabel pfx gInl.blocks[0]!.label
                      let (cloned, rets) := cloneCallee gInl args pfx contLbl
                      newBlocks := newBlocks.push {
                        label := curLabel
                        instrs := curIns.push { res := none, ty := .void, op := .br entryLbl, line := i.line }
                      }
                      newBlocks := newBlocks ++ cloned
                      curLabel := contLbl
                      curIns := match i.res with
                        | some dst => #[{ res := some dst, ty := i.ty, op := .phi rets, line := i.line }]
                        | none => #[]
                      callsDone := callsDone + 1
                      addedBlocks := addedBlocks + gInl.blocks.size + 1
                      anyInlined := true
                      inlinedHere := true
                    else
                      rejected := rejected.insert (callee, depth, needsVal)
            if !inlinedHere then curIns := curIns.push i
          newBlocks := newBlocks.push { label := curLabel, instrs := curIns }
          if curLabel != origBlk.label then termMap := termMap.insert origBlk.label curLabel
        if !anyInlined then return f.blocks
        return if termMap.isEmpty then newBlocks else newBlocks.map (rewritePhiLabels termMap) }

/-- Inline defined helper functions in `m` into kernel `kname` up to `maxDepth`, `maxCalls`, and
`maxBlocks`. All other functions, globals, types, and kernel metadata in `m` are preserved. -/
def inlineCalls (m : Module) (kname : String)
    (maxDepth : Nat := 4) (maxCalls : Nat := 32) (maxBlocks : Nat := 256) : Module :=
  if maxDepth == 0 then m
  else
    let fns := m.functions.foldl (fun acc f => acc.insert f.name f) {}
    { m with
      functions := m.functions.map fun f =>
        if f.name == kname then inlineFn fns maxCalls maxBlocks maxDepth [kname] f else f }

theorem inlineCalls_zero_depth (m : Module) (kname : String) (maxCalls maxBlocks : Nat) :
    inlineCalls m kname 0 maxCalls maxBlocks = m := by simp [inlineCalls]

theorem inlineCalls_preserves_kernels (m : Module) (kname : String)
    (maxDepth maxCalls maxBlocks : Nat) :
    (inlineCalls m kname maxDepth maxCalls maxBlocks).kernels = m.kernels := by
  unfold inlineCalls; split <;> rfl

theorem inlineCalls_preserves_globals (m : Module) (kname : String)
    (maxDepth maxCalls maxBlocks : Nat) :
    (inlineCalls m kname maxDepth maxCalls maxBlocks).globals = m.globals := by
  unfold inlineCalls; split <;> rfl

private theorem find_map_other (fs : List Function) (kname other : String)
    (g : Function → Function) (hname : ∀ f, (g f).name = f.name) (hne : other ≠ kname) :
    (fs.map fun f => if f.name == kname then g f else f).find? (·.name == other) =
      fs.find? (·.name == other) := by
  induction fs with
  | nil => rfl
  | cons f rest ih =>
    simp only [List.map_cons, List.find?_cons]
    by_cases hk : f.name == kname
    · have hfn : f.name = kname := by simpa using hk
      have hno : (f.name == other) = false := beq_false_of_ne (fun h => hne (h.symm.trans hfn))
      simp only [hk, ↓reduceIte, hname, hno]; exact ih
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]; cases (f.name == other) <;> first | exact ih | rfl

private theorem inlineFn_name (fns : Std.HashMap String Function) (maxCalls maxBlocks : Nat)
    (d : Nat) (active : List String) (f : Function) :
    (inlineFn fns maxCalls maxBlocks d active f).name = f.name := by cases d <;> rfl

theorem inlineCalls_other_fn (m : Module) (kname other : String)
    (maxDepth maxCalls maxBlocks : Nat) (hne : other ≠ kname) :
    (inlineCalls m kname maxDepth maxCalls maxBlocks).function? other = m.function? other := by
  unfold inlineCalls Module.function?
  split
  · rfl
  · exact find_map_other m.functions kname other _ (fun f => inlineFn_name _ _ _ _ _ f) hne

end AIRLean.Overflow
