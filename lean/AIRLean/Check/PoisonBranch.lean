import AIRLean.Sem.Eval

/-!
# A branch on poison whose paths rejoin with no effect

Runs every pure path from a branch on poison/undef to a common join pc `j` (`merge`), joining
written registers (`join`) so unchanged values stay exact and differing paths become poison/undef.
-/

namespace AIRLean.Check.PoisonBranch
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval

/-- An instruction computing registers from registers only (no memory, calls, sync, div, or faults). -/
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

private def llvmPureFns : List String :=
  ["fma", "fmuladd", "minnum", "maxnum", "minimum", "maximum", "fabs", "copysign", "sqrt",
   "floor", "ceil", "trunc", "rint", "round", "nearbyint", "roundeven", "exp", "exp2", "log",
   "log2", "log10", "sin", "cos", "pow", "powi", "smax", "smin", "umax", "umin", "abs",
   "ctpop", "ctlz", "cttz", "bitreverse", "bswap", "fshl", "fshr", "expect"]

private def llvmSatBases : List String := ["sadd", "uadd", "ssub", "usub"]
private def llvmOverflowExtra : List String := ["smul", "umul"]

private def airExactPureFams : List String :=
  ["convert", "is_uniform", "any", "all", "normalize_function_constant_predicate", "dot",
   "simdgroup_matrix_8x8_init_filled", "simdgroup_matrix_8x8_init_diag",
   "simdgroup_matrix_8x8_init_diagonal",
   "get_simdgroup_size", "get_threads_per_simdgroup", "get_thread_index_in_simdgroup",
   "get_global_id", "get_local_id", "get_group_id", "get_local_size", "get_dispatch_local_size",
   "get_global_size", "get_num_groups", "get_local_linear_id",
   "get_simdgroup_index_in_threadgroup", "get_simdgroups_per_threadgroup",
   "get_dispatch_simdgroups_per_threadgroup", "get_thread_index_in_quadgroup",
   "get_quadgroup_index_in_threadgroup", "get_quadgroups_per_threadgroup",
   "get_dispatch_quadgroups_per_threadgroup",
   "max", "min", "max3", "min3", "median3", "clamp", "abs", "abs_diff", "popcount",
   "clz", "ctz", "reverse_bits", "mul_hi", "mad_hi", "add_sat", "sub_sat", "mad_sat",
   "hadd", "rhadd", "rotate", "mul24", "mad24", "extract_bits", "insert_bits"]

private def airPrecPureFams : List String :=
  ["fmax", "fmin", "fabs", "copysign", "round", "fmod", "floor", "ceil", "trunc", "rint",
   "sqrt", "rsqrt", "sign", "fdim", "fract", "fma", "nextafter", "divide", "ldexp",
   "fmax3", "fmin3", "fmedian3", "saturate", "clamp", "step", "mix",
   "exp", "exp2", "exp10", "log", "log2", "log10", "sin", "cos", "tan", "asin", "acos", "atan",
   "sinh", "cosh", "tanh", "asinh", "acosh", "atanh", "sinpi", "cospi", "tanpi", "pow", "powr",
   "atan2", "pack", "unpack", "length", "length_squared", "distance", "distance_squared",
   "normalize", "cross", "reflect", "refract", "faceforward"]

/-- Positive allowlist of genuinely pure, side-effect-free external intrinsics (`llvm.*` / `air.*`). -/
def isPureExt (name : String) : Bool :=
  if name == "airlean.function_table_entry_not_set" || name == "airlean.indirect_call" then false
  else match name.splitOn "." with
  | "llvm" :: base :: rest =>
    llvmPureFns.contains base ||
    (base == "vector" && rest.head? == some "reduce") ||
    match rest with
    | "with" :: "overflow" :: _ => llvmSatBases.contains base || llvmOverflowExtra.contains base
    | "sat" :: _ => llvmSatBases.contains base
    | _ => false
  | "air" :: fam :: _ =>
    airExactPureFams.contains fam || airPrecPureFams.contains (stripAirPrec fam)
  | _ => false

/-- Does type `t` contain a pointer anywhere (conservative on unresolved named/func types)? -/
def hasPtrTy : Ty → Bool
  | .ptr .. | .named _ | .func .. => true
  | .vec _ e | .arr _ e => hasPtrTy e
  | .struct fs _ => fs.attach.any fun ⟨f, _⟩ => hasPtrTy f
  | _ => false

/-- Does value `v` hold a pointer anywhere? -/
def hasPtr : Val → Bool
  | .ptr .. => true
  | .poison t | .undef t => hasPtrTy t
  | .vec es | .agg es => es.attach.any fun ⟨e, _⟩ => hasPtr e
  | _ => false

/-- Allowlisted pure external call with no pointer operands or pointer result type. -/
def pureCall (name : String) (vs : Array Val) (rty : Ty) : Bool :=
  isPureExt name && !vs.any hasPtr && !hasPtrTy rty

def jumpTo (t : Thread) (e : Edge) : Thread :=
  { t with pc := e.pc, regs := applyMoves t.regs e.moves, steps := t.steps + 1 }

def edgeDsts (e : Edge) : List Nat := e.moves.map (·.1)

/-- Block entries reachable from `pc` through pure instructions, bounded by `cap`. -/
def entries (code : Array PI) (pc : Nat) (cap : Nat := 512) : Array Nat := Id.run do
  let mut out : Array Nat := #[pc]
  let mut todo : List Nat := [pc]
  for _ in [0:cap] do
    let q :: rest := todo | break
    todo := rest
    let op := (code.getD q default).op
    if pureOp op || (match op with | .ext name rty _ => isPureExt name && !hasPtrTy rty | _ => false) then
      todo := (q + 1) :: todo
    let next : List Nat := match op with | .br e => [e.pc] | .condbr _ a b => [a.pc, b.pc] | _ => []
    for x in next do
      if !out.contains x then out := out.push x; todo := todo ++ [x]
  return out

def maxPaths : Nat := 16
def fuel : Nat := 4096

section
variable {σ : Type} (ops : Ops σ) (p : Prog) (m : σ) (j : Nat) (forbidNote : UInt8)

/-- Run pure paths `todo` to join pc `j`; returns reached threads and written registers. -/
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

/-- Join two scalar values (equal stays exact; poison dominates undef; differing scalars become poison). -/
def joinLeaf : Val → Val → Option Val
  | .int w a, .int w' b => if w = w' then some (if a = b then .int w a else .poison (.int w)) else none
  | .flt k a, .flt k' b => if k = k' then some (if a = b then .flt k a else .poison (.float k)) else none
  | .ptr as a, .ptr as' b =>
    if as = as' then some (if a = b then .ptr as a else .poison (.ptr .void as)) else none
  | .poison t, .int .. | .poison t, .flt .. | .poison t, .ptr .. | .poison t, .poison _ | .poison t, .undef _ =>
    some (.poison t)
  | .int .., .poison t | .flt .., .poison t | .ptr .., .poison t | .undef _, .poison t => some (.poison t)
  | .undef t, _ | _, .undef t => some (.undef t)
  | _, _ => none

def joinLanes : List Val → List Val → Option (List Val)
  | [], [] => some []
  | a :: as, b :: bs => do pure ((← joinLeaf a b) :: (← joinLanes as bs))
  | _, _ => none

def join : Val → Val → Option Val
  | .vec as, .vec bs => (joinLanes as.toList bs.toList).map (.vec ·.toArray)
  | a, b => joinLeaf a b

/-- Advance thread `t` past a `condbr` on poison/undef by joining all pure paths at their first common pc. -/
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
    for u in ts do v ← join v (u.regs.getD r unset)
    regs := regs.setIfInBounds r v
  pure { t0 with regs, notes := ts.foldl (· ||| ·.notes) t.notes, steps := ts.foldl (max · ·.steps) t0.steps }

/-! ## Theorems -/

theorem joinLeaf_self (v : Val) (h : v matches .int .. | .flt .. | .ptr .. | .poison _ | .undef _) :
    joinLeaf v v = some v := by
  cases v <;> simp_all [joinLeaf]

theorem joinLeaf_cases {a b c : Val} (h : joinLeaf a b = some c) :
    (c = a ∧ c = b) ∨ (∃ t, c = .poison t) ∨ (∃ t, c = .undef t) := by
  unfold joinLeaf at h
  split at h <;> (repeat' split at h) <;> simp only [Option.some.injEq, reduceCtorEq] at h <;>
    subst h <;> simp_all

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
      cases ha : joinLeaf a b <;> cases hr : joinLanes as bs <;> simp [ha, hr] at h
      subst h; obtain ⟨h1, h2, h3⟩ := ih hr
      refine ⟨by simp [h1], by simp [h2], fun i hi hb hc => ?_⟩
      cases i with | zero => simpa using ha | succ i => simpa using h3 i (by simpa using hi) (by simpa using hb) (by simpa using hc)

theorem join_cases {a b c : Val} (h : join a b = some c) :
    joinLeaf a b = some c ∨ ∃ (as bs : Array Val) (cs : List Val), a = .vec as ∧ b = .vec bs ∧ c = .vec cs.toArray ∧
      cs.length = as.size ∧ bs.size = as.size ∧
      ∀ i (ha : i < as.size) (hb : i < bs.size) (hc : i < cs.length), joinLeaf as[i] bs[i] = some cs[i] := by
  unfold join at h; split at h
  · rename_i as bs
    cases hl : joinLanes as.toList bs.toList with
    | none => simp [hl] at h
    | some cs =>
      simp [hl] at h; obtain ⟨h1, h2, h3⟩ := joinLanes_get hl
      exact .inr ⟨as, bs, cs, rfl, rfl, h.symm, by simpa using h1, by simpa using h2,
        fun i ha hb hc => by have := h3 i (by simpa using ha) (by simpa using hb) hc; rwa [Array.getElem_toList, Array.getElem_toList] at this⟩
  · exact .inl h

theorem step_pure {σ α : Type} (ops : Ops σ) (p : Prog) (hook : Hook α) (t : Thread) (m : σ) (acc : α)
    (h : pureOp ((p.fns.getD t.fn default).code.getD t.pc default).op = true) :
    (∃ t' acc', step ops p hook t m acc = .next t' m acc' ∧ t'.fn = t.fn ∧ t'.stack = t.stack ∧
      t'.depth = t.depth) ∨
    (∃ f l t' acc', step ops p hook t m acc = .stop (.fault f l) t' m acc') := by
  obtain ⟨ctx, fi, pc, regs, allocs, rdst, stack, depth, steps, notes, pend⟩ := t
  simp only at h; unfold step; simp only
  generalize (p.fns.getD fi default).code.getD pc default = ins at h ⊢
  cases hop : ins.op <;> simp only [hop, pureOp, Bool.false_eq_true] at h <;> simp only <;>
    (repeat' split) <;> simp

theorem pureCall_no_ptr {name : String} {vs : Array Val} {rty : Ty}
    (h : pureCall name vs rty = true) :
    isPureExt name = true ∧ (∀ v ∈ vs, hasPtr v = false) ∧ hasPtrTy rty = false := by
  simp only [pureCall, Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨h.1.1, fun v hv => ?_, h.2⟩
  cases hp : hasPtr v with
  | false => rfl
  | true =>
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hv
    exact absurd (Array.any_eq_true.mpr ⟨i, hi, hp⟩) (by simp [h.1.2])

theorem hasPtr_false_not_shared (p : Prog) {v : Val} (h : hasPtr v = false) :
    p.shared v = false := by
  cases v <;> simp_all [hasPtr, Prog.shared]

theorem step_pure_ext {σ α : Type} (ops : Ops σ) (p : Prog) (hook : Hook α) (t : Thread) (m : σ) (acc : α)
    {name : String} {rty : Ty} {args : Array Opnd}
    (hop : ((p.fns.getD t.fn default).code.getD t.pc default).op = .ext name rty args)
    (hp : pureCall name (args.map (fetch t.regs)) rty = true)
    (hCallPure : ∀ ctx args' v m', ops.call ctx name rty args' m = .ok (v, m') → m' = m) :
    (∃ t' acc', step ops p hook t m acc = .next t' m acc' ∧ t'.fn = t.fn ∧ t'.stack = t.stack ∧
      t'.depth = t.depth) ∨
    (∃ f l t' acc', step ops p hook t m acc = .stop (.fault f l) t' m acc') := by
  obtain ⟨hExt, hNoPtr, _⟩ := pureCall_no_ptr hp
  have hne (s : String) (hs : isPureExt s = false) : (name == s) = false := by
    cases h : (name == s) with
    | false => rfl
    | true => rw [beq_iff_eq.mp h, hs] at hExt; cases hExt
  have hNotFtbl := hne "airlean.function_table_entry_not_set" (by simp [isPureExt])
  have hNotIcall := hne "airlean.indirect_call" (by simp [isPureExt])
  have hNotShared : (args.map (fetch t.regs)).any p.shared = false := by
    cases hs : (args.map (fetch t.regs)).any p.shared with
    | false => rfl
    | true =>
      obtain ⟨i, hi, hsh⟩ := Array.any_eq_true.mp hs
      rw [hasPtr_false_not_shared p (hNoPtr _ (Array.getElem_mem hi))] at hsh; cases hsh
  obtain ⟨ctx, fi, pc, regs, allocs, rdst, stack, depth, steps, notes, pend⟩ := t
  simp only at hop hNotShared; unfold step
  simp only [hop, hNotFtbl, hNotIcall, hNotShared, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  split
  · exact .inr ⟨_, _, _, _, rfl⟩
  · cases hcall : ops.call ctx name rty _ m with
    | error f => exact .inr ⟨_, _, _, _, rfl⟩
    | ok vm =>
      rcases vm with ⟨ov, m'⟩; have hm' := hCallPure _ _ _ _ hcall; subst hm'
      cases ov <;> exact .inl ⟨_, _, rfl, rfl, rfl, rfl⟩

end AIRLean.Check.PoisonBranch
