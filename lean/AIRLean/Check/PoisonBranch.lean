import AIRLean.Sem.Eval

/-!
# A branch on poison whose paths rejoin with no effect

The replay's poison is a value it does not know (a fault's result, bytes never written, an
approximate result). A branch on it stops the thread (`Fault.poisonUse`), since the paths may
differ in what they access. When they cannot, it need not: `merge` runs every path from the
branch to a pc `j` that all of them reach, each instruction on the way computing a register
from registers only (`pureOp`; a call of a declared function with no pointer operand or result,
`pureCall`), a branch on a known value taken as the evaluator takes it, one on poison or undef
taking both edges. The thread then goes on at `j` with each register the paths write joined
(`join`): kept where every path gives it the same value, poison (or undef) where they differ.

Why this is sound (docs/lean.md, "Witness replay"): on the GPU the condition is some bit,
so the thread takes one of the paths `merge` ran (a known condition is the GPU's, as everywhere
in the replay). No path accesses memory, waits at a barrier, joins a collective or faults
(`step_pure`: such a step changes neither the memory nor makes an event, and a path that faults
or makes an event fails the merge), so the GPU's memory and the other threads' runs are the
same whichever path it takes, and its registers at `j` are those of its path. A joined register
is that value where the paths agree, else unknown (`join_cases`), so every use of it after `j`
is a use the replay already treats as unknown: poison stops a thread that uses it as an address
or branch condition, undef is a noted choice. A register no path writes keeps its value.
-/

namespace AIRLean.Check.PoisonBranch
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval

/-- An instruction that computes its register from registers only: no memory access, call of a
defined function, event (barrier, collective, atomic, fence), fault or control transfer. Integer
division is left out (it may fault). -/
def pureOp : POp → Bool
  | .ibin op .. => !isDiv op
  | .fbin .. | .fneg .. | .icmp .. | .fcmp .. | .freeze .. | .select .. | .cast .. | .gep ..
  | .extractelement .. | .insertelement .. | .shufflevector .. | .extractvalue .. | .insertvalue .. => true
  | _ => false

/-- Strip `fast_` or `precise_` precision prefix from an AIR intrinsic family name. -/
def stripAirPrec (fam : String) : String :=
  if fam.startsWith "fast_" then (fam.drop 5).toString
  else if fam.startsWith "precise_" then (fam.drop 8).toString
  else fam

/-- Positive allowlist of genuinely pure, side-effect-free external intrinsics (`llvm.*` / `air.*`)
that never read or write memory, never synchronize, and never depend on external mutable state.
Every memory intrinsic (`llvm.memcpy`/`memmove`/`memset`/`lifetime`), out-pointer math intrinsic
(`air.frexp`, `air.sincos`, `___metal_frexp_*`), `simdgroup_matrix` load/store, indirect-call
sentinel (`airlean.*`), `llvm.assume`, texture/raytracing call, and unknown declaration is rejected. -/
def isPureExt (name : String) : Bool :=
  if name == "airlean.function_table_entry_not_set" || name == "airlean.indirect_call" then false
  else match name.splitOn "." with
  | "llvm" :: base :: rest =>
    match base, rest with
    -- Pure float math intrinsics (`Sem.Float.llvmFloat` and `Concrete.llvmPowi`)
    | "fma", _ | "fmuladd", _ | "minnum", _ | "maxnum", _ | "minimum", _ | "maximum", _
    | "fabs", _ | "copysign", _ | "sqrt", _ | "floor", _ | "ceil", _ | "trunc", _
    | "rint", _ | "round", _ | "nearbyint", _ | "roundeven", _
    | "exp", _ | "exp2", _ | "log", _ | "log2", _ | "log10", _ | "sin", _ | "cos", _
    | "pow", _ | "powi", _ => true
    -- Pure vector reductions (`Concrete.vectorReduce`)
    | "vector", "reduce" :: _ => true
    -- Pure integer / bit intrinsics (`Sem.Int.V.llvmIntr`)
    | "smax", _ | "smin", _ | "umax", _ | "umin", _ | "abs", _
    | "ctpop", _ | "ctlz", _ | "cttz", _ | "bitreverse", _ | "bswap", _
    | "fshl", _ | "fshr", _ | "expect", _ => true
    | b, "with" :: "overflow" :: _ =>
      b == "sadd" || b == "uadd" || b == "ssub" || b == "usub" || b == "smul" || b == "umul"
    | b, "sat" :: _ =>
      b == "sadd" || b == "uadd" || b == "ssub" || b == "usub"
    | _, _ => false
  | "air" :: fam :: _ =>
    let nm := stripAirPrec fam
    -- Pure conversions, bool reductions, predicates, dot product, and simdgroup_matrix register inits
    fam == "convert" || fam == "is_uniform" || fam == "any" || fam == "all" ||
    fam == "normalize_function_constant_predicate" || fam == "dot" ||
    fam == "simdgroup_matrix_8x8_init_filled" || fam == "simdgroup_matrix_8x8_init_diag" ||
    fam == "simdgroup_matrix_8x8_init_diagonal" ||
    -- Pure read-only thread-context builtin queries (`Concrete.getBuiltin` & simdgroup queries)
    fam == "get_simdgroup_size" || fam == "get_threads_per_simdgroup" ||
    fam == "get_thread_index_in_simdgroup" || fam == "get_global_id" || fam == "get_local_id" ||
    fam == "get_group_id" || fam == "get_local_size" || fam == "get_dispatch_local_size" ||
    fam == "get_global_size" || fam == "get_num_groups" || fam == "get_local_linear_id" ||
    fam == "get_simdgroup_index_in_threadgroup" || fam == "get_simdgroups_per_threadgroup" ||
    fam == "get_dispatch_simdgroups_per_threadgroup" || fam == "get_thread_index_in_quadgroup" ||
    fam == "get_quadgroup_index_in_threadgroup" || fam == "get_quadgroups_per_threadgroup" ||
    fam == "get_dispatch_quadgroups_per_threadgroup" ||
    -- Pure integer / bit intrinsics (`Sem.Int.V.airIntr`)
    fam == "max" || fam == "min" || fam == "max3" || fam == "min3" || fam == "median3" ||
    fam == "clamp" || fam == "abs" || fam == "abs_diff" || fam == "popcount" ||
    fam == "clz" || fam == "ctz" || fam == "reverse_bits" || fam == "mul_hi" ||
    fam == "mad_hi" || fam == "add_sat" || fam == "sub_sat" || fam == "mad_sat" ||
    fam == "hadd" || fam == "rhadd" || fam == "rotate" || fam == "mul24" || fam == "mad24" ||
    fam == "extract_bits" || fam == "insert_bits" ||
    -- Pure float math intrinsics (`Sem.Float.airFloat`)
    nm == "fmax" || nm == "fmin" || nm == "fabs" || nm == "copysign" || nm == "round" ||
    nm == "fmod" || nm == "floor" || nm == "ceil" || nm == "trunc" || nm == "rint" ||
    nm == "sqrt" || nm == "rsqrt" || nm == "sign" || nm == "fdim" || nm == "fract" ||
    nm == "fma" || nm == "nextafter" || nm == "divide" || nm == "ldexp" ||
    nm == "fmax3" || nm == "fmin3" || nm == "fmedian3" || nm == "saturate" ||
    nm == "clamp" || nm == "step" || nm == "mix" ||
    nm == "exp" || nm == "exp2" || nm == "exp10" || nm == "log" || nm == "log2" ||
    nm == "log10" || nm == "sin" || nm == "cos" || nm == "tan" || nm == "asin" ||
    nm == "acos" || nm == "atan" || nm == "sinh" || nm == "cosh" || nm == "tanh" ||
    nm == "asinh" || nm == "acosh" || nm == "atanh" || nm == "sinpi" || nm == "cospi" ||
    nm == "tanpi" || nm == "pow" || nm == "powr" || nm == "atan2" ||
    -- Pure geometry and packing intrinsics (`Concrete.isGeomOrPackFam` / `PackedFloat`)
    nm == "pack" || nm == "unpack" || nm == "length" || nm == "length_squared" ||
    nm == "distance" || nm == "distance_squared" || nm == "normalize" || nm == "cross" ||
    nm == "reflect" || nm == "refract" || nm == "faceforward"
  | _ => false

/-- Does type `t` contain a pointer anywhere (directly or nested in a vector, array, or struct)?
Unresolved named types and function types are rejected conservatively. -/
def hasPtrTy : Ty → Bool
  | .ptr .. => true
  | .vec _ e => hasPtrTy e
  | .arr _ e => hasPtrTy e
  | .struct fs _ => fs.attach.any fun ⟨f, _⟩ => hasPtrTy f
  | .named _ | .func .. => true
  | _ => false

/-- Does value `v` hold a pointer anywhere (directly, in a poison/undef type, or nested in a
vector or aggregate)? -/
def hasPtr : Val → Bool
  | .ptr .. => true
  | .poison t | .undef t => hasPtrTy t
  | .vec es | .agg es => es.attach.any fun ⟨e, _⟩ => hasPtr e
  | _ => false

/-- A call of an allowlisted pure declared function (`isPureExt`) with no pointer operands
(recursively) and no pointer result type (recursively). -/
def pureCall (name : String) (vs : Array Val) (rty : Ty) : Bool :=
  isPureExt name && !vs.any hasPtr && !hasPtrTy rty

/-- Thread `t` past a control-flow edge `e`, as `Eval.step` takes it. -/
def jumpTo (t : Thread) (e : Edge) : Thread :=
  { t with pc := e.pc, regs := applyMoves t.regs e.moves, steps := t.steps + 1 }

/-- The registers an edge or instruction writes. -/
def edgeDsts (e : Edge) : List Nat := e.moves.map (·.1)

/-- The block entries (edge targets) reached from `pc` through instructions that `explore`
may run, breadth first, at most `cap` instructions visited. -/
def entries (code : Array PI) (pc : Nat) (cap : Nat := 512) : Array Nat := Id.run do
  let mut out : Array Nat := #[pc]
  let mut todo : List Nat := [pc]
  for _ in [0:cap] do
    let q :: rest := todo | break
    todo := rest
    let op := (code.getD q default).op
    if pureOp op || (match op with | .ext name rty _ => isPureExt name && !hasPtrTy rty | _ => false) then
      todo := (q + 1) :: todo
    let next : List Nat := match op with
      | .br e => [e.pc]
      | .condbr _ a b => [a.pc, b.pc]
      | _ => []
    for x in next do
      if !out.contains x then
        out := out.push x
        todo := todo ++ [x]
  return out

/-- Paths at most, and steps in all, that `explore` takes. -/
def maxPaths : Nat := 16
def fuel : Nat := 4096

section
variable {σ : Type} (ops : Ops σ) (p : Prog) (m : σ) (j : Nat) (forbidNote : UInt8)

/-- Run the paths `todo` to pc `j` (see the module doc); `done`: the threads that reached it,
`ws`: the registers written. None if a path faults, makes an event, runs an instruction that is
not pure or carries any note bit in `forbidNote`, or the paths or steps run out. -/
def explore : Nat → List Thread → Array Thread → List Nat → Option (Array Thread × List Nat)
  | 0, _, _, _ => none
  | _, [], done, ws => some (done, ws)
  | k + 1, t :: todo, done, ws =>
    if t.pc == j then explore k todo (done.push t) ws else
    let ins := (p.fns.getD t.fn default).code.getD t.pc default
    if ins.note &&& forbidNote != 0 then none else
    let stepIt (ws : List Nat) : Option (Array Thread × List Nat) :=
      match step ops p (fun (_ : Unit) _ _ _ => ()) t m () with
      | .next t' _ _ => explore k (t' :: todo) done ws
      | .stop .. => none
    match ins.op with
    | .condbr c te fe =>
      match fetch t.regs c with
      | .poison _ | .undef (.int _) =>
        if done.size + todo.length + 2 > maxPaths then none
        else explore k (jumpTo t te :: jumpTo t fe :: todo) done (edgeDsts te ++ edgeDsts fe ++ ws)
      | .int _ b => stepIt (edgeDsts (if b &&& 1 != 0 then te else fe) ++ ws)
      | _ => none
    | .br e => stepIt (edgeDsts e ++ ws)
    | .ext name rty args =>
      if pureCall name (args.map (fetch t.regs)) rty then stepIt (ins.dst :: ws) else none
    | op => if pureOp op then stepIt (ins.dst :: ws) else none

end

/-- Two values of one register joined: the value where they are equal, poison of its type
where scalars differ (lane by lane in a vector) or either scalar/undef is poison (LLVM 14
poison-over-undef precedence), undef if either is undef and neither is poison (a register a
path left unset stays unset); none for values of different shapes or aggregates. -/
def joinLeaf : Val → Val → Option Val
  | .int w a, .int w' b => if w = w' then some (if a = b then .int w a else .poison (.int w)) else none
  | .flt k a, .flt k' b => if k = k' then some (if a = b then .flt k a else .poison (.float k)) else none
  | .ptr as a, .ptr as' b =>
    if as = as' then some (if a = b then .ptr as a else .poison (.ptr .void as)) else none
  | .poison t, .int .. | .poison t, .flt .. | .poison t, .ptr .. | .poison t, .poison _ | .poison t, .undef _ =>
    some (.poison t)
  | .int .., .poison t | .flt .., .poison t | .ptr .., .poison t | .undef _, .poison t => some (.poison t)
  | .undef t, _ => some (.undef t)
  | _, .undef t => some (.undef t)
  | _, _ => none

/-- `joinLeaf` lane by lane. -/
def joinLanes : List Val → List Val → Option (List Val)
  | [], [] => some []
  | a :: as, b :: bs => do pure ((← joinLeaf a b) :: (← joinLanes as bs))
  | _, _ => none

def join : Val → Val → Option Val
  | .vec as, .vec bs => (joinLanes as.toList bs.toList).map (.vec ·.toArray)
  | a, b => joinLeaf a b

/-- Thread `t`, at a branch on poison or undef (`condbr`), past it: every path to a pc both
successors reach (`entries`), joined there (`join`); none when that is not possible. -/
def merge {σ : Type} (ops : Ops σ) (p : Prog) (t : Thread) (m : σ)
    (forbidNote : UInt8 := 0) : Option Thread := do
  let code := (p.fns.getD t.fn default).code
  let .condbr _ te fe := (code.getD t.pc default).op | none
  let fs := entries code fe.pc
  let j ← (entries code te.pc).find? fs.contains
  let (ts, ws) ← explore ops p m j forbidNote fuel [jumpTo t te, jumpTo t fe] #[] (edgeDsts te ++ edgeDsts fe)
  let t0 ← ts[0]?
  if ts.any (fun u => u.fn != t.fn || u.depth != t.depth) then none
  let mut regs := t0.regs
  for r in ws.eraseDups do
    if r == 0 then continue
    let mut v := t0.regs.getD r unset
    for u in ts do
      v ← join v (u.regs.getD r unset)
    regs := regs.setIfInBounds r v
  pure { t0 with regs, notes := ts.foldl (· ||| ·.notes) t.notes, steps := ts.foldl (max · ·.steps) t0.steps }

/-! ## Theorems -/

/-- A joined scalar is the value of both where they are equal. -/
theorem joinLeaf_self (v : Val) (h : v matches .int .. | .flt .. | .ptr .. | .poison _ | .undef _) :
    joinLeaf v v = some v := by
  cases v <;> simp_all [joinLeaf]

/-- **A joined value is the paths' value or unknown.** Where `joinLeaf` gives a value, it is
the value of both (they are equal), or poison or undef. -/
theorem joinLeaf_cases {a b c : Val} (h : joinLeaf a b = some c) :
    (c = a ∧ c = b) ∨ (∃ t, c = .poison t) ∨ (∃ t, c = .undef t) := by
  unfold joinLeaf at h
  split at h <;> (repeat' split at h) <;> simp only [Option.some.injEq, reduceCtorEq] at h <;>
    subst h <;> simp_all

/-- `joinLanes` joins lane by lane. -/
theorem joinLanes_get {as bs cs : List Val} (h : joinLanes as bs = some cs) :
    cs.length = as.length ∧ bs.length = as.length ∧
      ∀ i (ha : i < as.length) (hb : i < bs.length) (hc : i < cs.length),
        joinLeaf as[i] bs[i] = some cs[i] := by
  induction as generalizing bs cs with
  | nil => cases bs <;> simp_all [joinLanes]
  | cons a as ih =>
    cases bs with
    | nil => simp [joinLanes] at h
    | cons b bs =>
      simp only [joinLanes] at h
      cases ha : joinLeaf a b with
      | none => simp [ha] at h
      | some c =>
        cases hr : joinLanes as bs with
        | none => simp [ha, hr] at h
        | some cs' =>
          simp [ha, hr] at h
          subst h
          obtain ⟨h1, h2, h3⟩ := ih hr
          refine ⟨by simp [h1], by simp [h2], fun i hi hb hc => ?_⟩
          cases i with
          | zero => simpa using ha
          | succ i => simpa using h3 i (by simpa using hi) (by simpa using hb) (by simpa using hc)

/-- **A joined value is the paths' value or unknown, lane by lane.** `join` gives a scalar as
`joinLeaf` does (`joinLeaf_cases`), or a vector whose every lane `joinLeaf` gives from the two
vectors' lanes. -/
theorem join_cases {a b c : Val} (h : join a b = some c) :
    joinLeaf a b = some c ∨ ∃ (as bs : Array Val) (cs : List Val), a = .vec as ∧ b = .vec bs ∧ c = .vec cs.toArray ∧
      cs.length = as.size ∧ bs.size = as.size ∧
      ∀ i (ha : i < as.size) (hb : i < bs.size) (hc : i < cs.length), joinLeaf as[i] bs[i] = some cs[i] := by
  unfold join at h
  split at h
  · rename_i as bs
    cases hl : joinLanes as.toList bs.toList with
    | none => simp [hl] at h
    | some cs =>
      simp [hl] at h
      obtain ⟨h1, h2, h3⟩ := joinLanes_get hl
      refine Or.inr ⟨as, bs, cs, rfl, rfl, h.symm, by simpa using h1, by simpa using h2, fun i ha hb hc => ?_⟩
      have := h3 i (by simpa using ha) (by simpa using hb) hc
      rwa [Array.getElem_toList, Array.getElem_toList] at this
  · exact Or.inl h

/-- **A pure step makes no event and keeps the memory.** An instruction `pureOp` takes either
faults (the merge then fails) or goes on with the same memory, function and callers. -/
theorem step_pure {σ α : Type} (ops : Ops σ) (p : Prog) (hook : Hook α) (t : Thread) (m : σ) (acc : α)
    (h : pureOp ((p.fns.getD t.fn default).code.getD t.pc default).op = true) :
    (∃ t' acc', step ops p hook t m acc = .next t' m acc' ∧ t'.fn = t.fn ∧ t'.stack = t.stack ∧
      t'.depth = t.depth) ∨
    (∃ f l t' acc', step ops p hook t m acc = .stop (.fault f l) t' m acc') := by
  obtain ⟨ctx, fi, pc, regs, allocs, rdst, stack, depth, steps, notes, pend⟩ := t
  simp only at h
  unfold step
  simp only
  generalize (p.fns.getD fi default).code.getD pc default = ins at h ⊢
  cases hop : ins.op <;> simp only [hop, pureOp, Bool.false_eq_true] at h <;> simp only <;>
    (repeat' split) <;> simp

/-- `pureCall` guarantees the callee is on the `isPureExt` allowlist, no operand contains a
pointer, and the return type contains no pointer. -/
theorem pureCall_no_ptr {name : String} {vs : Array Val} {rty : Ty}
    (h : pureCall name vs rty = true) :
    isPureExt name = true ∧ (∀ v ∈ vs, hasPtr v = false) ∧ hasPtrTy rty = false := by
  simp only [pureCall, Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨h.1.1, fun v hv => ?_, h.2⟩
  cases hp : hasPtr v with
  | false => rfl
  | true =>
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hv
    have : vs.any hasPtr = true := Array.any_eq_true.mpr ⟨i, hi, hp⟩
    rw [this] at h
    cases h.1.2

/-- A value with no pointer cannot be a shared-memory pointer. -/
theorem hasPtr_false_not_shared (p : Prog) {v : Val} (h : hasPtr v = false) :
    p.shared v = false := by
  cases v <;> simp_all [hasPtr, Prog.shared]

/-- **An allowlisted pure external call makes no event, calls no defined function, and keeps the
memory** (given that `ops.call` preserves memory on `isPureExt` names). -/
theorem step_pure_ext {σ α : Type} (ops : Ops σ) (p : Prog) (hook : Hook α) (t : Thread) (m : σ) (acc : α)
    {name : String} {rty : Ty} {args : Array Opnd}
    (hop : ((p.fns.getD t.fn default).code.getD t.pc default).op = .ext name rty args)
    (hp : pureCall name (args.map (fetch t.regs)) rty = true)
    (hCallPure : ∀ ctx args' v m', ops.call ctx name rty args' m = .ok (v, m') → m' = m) :
    (∃ t' acc', step ops p hook t m acc = .next t' m acc' ∧ t'.fn = t.fn ∧ t'.stack = t.stack ∧
      t'.depth = t.depth) ∨
    (∃ f l t' acc', step ops p hook t m acc = .stop (.fault f l) t' m acc') := by
  obtain ⟨hExt, hNoPtr, _⟩ := pureCall_no_ptr hp
  have hNotFtbl : (name == "airlean.function_table_entry_not_set") = false := by
    cases h : (name == "airlean.function_table_entry_not_set") with
    | false => rfl
    | true =>
      have : name = "airlean.function_table_entry_not_set" := beq_iff_eq.mp h
      subst this
      simp [isPureExt] at hExt
  have hNotIcall : (name == "airlean.indirect_call") = false := by
    cases h : (name == "airlean.indirect_call") with
    | false => rfl
    | true =>
      have : name = "airlean.indirect_call" := beq_iff_eq.mp h
      subst this
      simp [isPureExt] at hExt
  have hNotShared : (args.map (fetch t.regs)).any p.shared = false := by
    cases hs : (args.map (fetch t.regs)).any p.shared with
    | false => rfl
    | true =>
      obtain ⟨i, hi, hsh⟩ := Array.any_eq_true.mp hs
      have hnp := hNoPtr _ (Array.getElem_mem hi)
      rw [hasPtr_false_not_shared p hnp] at hsh
      cases hsh
  obtain ⟨ctx, fi, pc, regs, allocs, rdst, stack, depth, steps, notes, pend⟩ := t
  simp only at hop hNotShared
  unfold step
  simp only [hop, hNotFtbl, hNotIcall, hNotShared, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  split
  · exact Or.inr ⟨_, _, _, _, rfl⟩
  · cases hcall : ops.call ctx name rty _ m with
    | error f => exact Or.inr ⟨_, _, _, _, rfl⟩
    | ok vm =>
      obtain ⟨ov, m'⟩ := vm
      have hm' : m' = m := hCallPure _ _ _ _ hcall
      subst hm'
      cases ov with
      | none => exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl⟩
      | some v => exact Or.inl ⟨_, _, rfl, rfl, rfl, rfl⟩

end AIRLean.Check.PoisonBranch
