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

/-- Does `v` hold a pointer (or is it an aggregate, which may)? -/
def hasPtr : Val → Bool
  | .ptr .. | .poison (.ptr ..) | .undef (.ptr ..) | .agg _ => true
  | .vec es => es.any fun | .ptr .. | .poison (.ptr ..) | .undef (.ptr ..) => true | _ => false
  | _ => false

/-- A call of a declared function (math, a conversion, a builtin) with operands `vs` and result
type `rty` that cannot reach memory: no pointer among them, and not a memory intrinsic. -/
def pureCall (name : String) (vs : Array Val) (rty : Ty) : Bool :=
  !name.startsWith "llvm.mem" && !vs.any hasPtr && !(rty matches .ptr ..)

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
    if pureOp op || op matches .ext .. then todo := (q + 1) :: todo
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

end AIRLean.Check.PoisonBranch
