import AIRLean.Sem.GroupTable

/-!
# No race under any schedule

The witness replay (`Check/Replay.lean`) runs a threadgroup under one schedule, the default
order. A race claim it does not see there is refuted only if no schedule shows it. This file
proves that for a run whose access table passes `TableExcl`.

## Executions and their intervals
In the model of `Phases.lean`, an execution of a kernel from `(S0, m0)` is `Star (PStep K)`:
threads interleave freely, collectives fire per SIMD group, barriers fire once every thread
waits at one. `IStart K S0 m0 x`: `x` is where a barrier interval of some execution starts (the
start, or the state right after a barrier fired at the end of an execution of the interval
before). `star_istart`: every execution is an execution of one interval from such a start, so
the executions of the intervals from every `IStart` are all executions of the kernel.

Happens-before in this model is program order and barrier order (`Check/Race.lean`, `HB`):
two accesses of different threads are unordered exactly when they are in one interval. So an
execution has no race when every interval execution passes `RaceFree` (a byte one thread wrote
is read or written by no other thread), whatever the threads' SIMD groups.

## Theorems
* `exec_raceFree` — if the checked run `Phases.Run` exists (every interval of one execution
  passes `RaceFree`), every execution of every interval, from every interval start of every
  execution, passes `RaceFree`: no execution of the kernel has a race. By `Phases.track` every
  execution of an interval follows the checked one (each thread's history is a prefix of its
  history there) and by `epoch_det` every interval start is one of the checked run's.
* `loop_raceFree_all` — for the scheduler (`Sem/Group.lean`): after one clean run (every thread
  returned, no atomic, fence, spin wake-up or note) whose table passes `TableExcl`, no
  execution of the threadgroup under any schedule has a race. `GroupSpec.loop_star` makes every
  clean run under any other schedule one of those executions.
* `tableExclB_iff` — `tableExclB`, the check the replay runs (`AccessGroup.bad` with `exclB`,
  as `accesscheck` groups the table), is `TableExcl`.
-/

namespace AIRLean.Phases
open AIRLean.Epoch

set_option linter.unusedSectionVars false

universe u
variable {σ α V ι T C R G : Type u}

section All
variable [DecidableEq α] [DecidableEq ι] [DecidableEq G] (K : Kernel σ α V ι T C R G)

/-- `x` starts a barrier interval of an execution from `(S0, m0)`: the start itself, or the
state after a barrier fired at the end of an execution of the interval before. -/
inductive IStart (S0 : ι → σ) (m0 : α → V) : Config σ α V ι → Prop
  | start : IStart S0 m0 (S0, m0)
  | next {x y : Config σ α V ι} {t : T} : IStart S0 m0 x → Star (WStep K) x y →
      (∀ j ∈ K.ids, ∃ n, K.step (y.1 j) = .bar t n) → IStart S0 m0 (barFire K y.1, y.2)

/-- **Every execution is in some interval**: it is an execution of one barrier interval from an
interval start. -/
theorem star_istart {S0 : ι → σ} {m0 : α → V} {d : Config σ α V ι}
    (h : Star (PStep K) (S0, m0) d) : ∃ x, IStart K S0 m0 x ∧ Star (WStep K) x d := by
  induction h with
  | refl => exact ⟨_, .start, Star.refl _⟩
  | tail _ hs ih =>
    obtain ⟨x, hx, hxd⟩ := ih
    cases hs with
    | within hw => exact ⟨x, hx, Star.tail hxd hw⟩
    | bar hbar => exact ⟨_, .next hx hxd hbar, Star.refl _⟩

/-- `RaceFree` holds for prefixes of the histories (a history is newest first, so a prefix in
time is a suffix of the list). -/
theorem raceFree_suffix {S0 : ι → σ} {m0 : α → V} {H H' : ι → List (Ev V T C ι)}
    (hrf : RaceFree K S0 m0 H) (hs : ∀ i ∈ K.ids, H' i <:+ H i) : RaceFree K S0 m0 H' := by
  have hw : ∀ i ∈ K.ids, ∀ a, HWrites K S0 m0 i (H' i) a → HWrites K S0 m0 i (H i) a := by
    intro i hi a ⟨q, e, p, s, mi, v, n, hq, hr, hst⟩
    obtain ⟨r, hr'⟩ := hs i hi
    exact ⟨r ++ q, e, p, s, mi, v, n, by rw [← hr', hq, List.append_assoc], hr, hst⟩
  have hrd : ∀ i ∈ K.ids, ∀ a, HReads K S0 m0 i (H' i) a → HReads K S0 m0 i (H i) a := by
    intro i hi a ⟨q, e, p, s, mi, k, hq, hr, hst⟩
    obtain ⟨r, hr'⟩ := hs i hi
    exact ⟨r ++ q, e, p, s, mi, k, by rw [← hr', hq, List.append_assoc], hr, hst⟩
  intro i hi j hj hij a hwa
  have := hrf i hi j hj hij a (hw i hi a hwa)
  exact ⟨fun h => this.1 (hrd j hj a h), fun h => this.2 (hw j hj a h)⟩

/-- The first interval of a checked run: an execution of it that ends stopped and passes
`RaceFree`. -/
theorem run_first {S0 : ι → σ} {m0 : α → V} {fin : Config σ α V ι} (h : Run K S0 m0 fin) :
    ∃ c, XStar K (XCfg.start S0 m0) c ∧ Stopped K c.S ∧ RaceFree K S0 m0 c.H := by
  cases h with
  | last c hc hh hrf => exact ⟨c, hc, fun i hi => Or.inl (hh i hi), hrf⟩
  | next c t hc hb hrf _ =>
    exact ⟨c, hc, fun i hi => Or.inr (let ⟨n, h⟩ := hb i hi; ⟨t, n, h⟩), hrf⟩

/-- **Every interval start is the checked run's.** After a checked run from `(S0, m0)`, the
rest of the checked run starts at every interval start of every execution. -/
theorem run_istart (hne : K.ids ≠ []) {S0 : ι → σ} {m0 : α → V} {fin : Config σ α V ι}
    (h : Run K S0 m0 fin) {x : Config σ α V ι} (hx : IStart K S0 m0 x) :
    ∃ fin', Run K x.1 x.2 fin' := by
  obtain ⟨i0, hi0⟩ := List.exists_mem_of_ne_nil _ hne
  induction hx with
  | start => exact ⟨fin, h⟩
  | @next x y t _ hxy hbar ih =>
    obtain ⟨fin', hr⟩ := ih
    have hys : ∀ i ∈ K.ids, K.step (y.1 i) = .halt ∨ ∃ t n, K.step (y.1 i) = .bar t n :=
      fun i hi => Or.inr ⟨t, hbar i hi⟩
    cases hr with
    | last c hc hh hrf =>
      have := epoch_det K hc (fun i hi => Or.inl (hh i hi)) hrf hxy hys
      obtain ⟨n, hn⟩ := hbar i0 hi0
      rw [this] at hn
      rw [hh i0 hi0] at hn
      cases hn
    | next c t' hc hb hrf hrest =>
      have hcs : Stopped K c.S := fun i hi => Or.inr (let ⟨n, h⟩ := hb i hi; ⟨t', n, h⟩)
      have := epoch_det K hc hcs hrf hxy hys
      subst this
      exact ⟨_, hrest⟩

/-- **No race in any execution.** If the checked run `Run K S0 m0 fin` exists, then every
execution of every barrier interval, from every interval start of every execution of the
kernel, passes `RaceFree`: no two threads touch a byte in one interval with one of them
writing it, under any schedule. -/
theorem exec_raceFree (hne : K.ids ≠ []) {S0 : ι → σ} {m0 : α → V}
    {fin : Config σ α V ι} (h : Run K S0 m0 fin) {x : Config σ α V ι} (hx : IStart K S0 m0 x)
    {y : XCfg σ α V T C ι} (hy : XStar K (XCfg.start x.1 x.2) y) :
    RaceFree K x.1 x.2 y.H := by
  obtain ⟨fin', hr⟩ := run_istart K hne h hx
  obtain ⟨c, hc, hcs, hrf⟩ := run_first K hr
  exact raceFree_suffix K hrf (track K hc hcs hrf hy).1

end All

end AIRLean.Phases

namespace AIRLean.Sem.Group
open AIRLean.Phases
open AIRLean.Epoch (Config)
open AIRLean.AccessSets (exclB exclB_iff bad ivTable mem_bad accsOf)

/-! ## The scheduler -/

section Sim
variable {σ M : Type} [Inhabited σ] [Inhabited M] (next : σ → Yield σ M) (mem : Mem M)
  (get : M → Loc → UInt8)

/-- **No race under any schedule.** After one clean run of threadgroup `tg` (every thread
returned, no atomic, fence or spin wake-up: `syncs` unchanged; no note) whose access table
passes `TableExcl`, no execution of the threadgroup's model under any schedule has a race:
every execution of every barrier interval, from every interval start, passes `RaceFree`. -/
theorem loop_raceFree_all {n : Nat} (hn : 0 < n) (hL : Lawful mem get) {init : Nat → σ}
    {tg : Nat} {m : M} {log : Array Row} {notes : Array Note} {syncs fuel : Nat}
    {sch : List Choice} {st : St σ M}
    (h : loop next mem fuel (start next init n tg m log notes syncs) sch = .ok (st, true))
    (hsy : st.syncs = syncs) (hno : st.notes.size = notes.size) (hT : TableExcl st.log.toList)
    {x : Config (MTh σ M) Loc UInt8 Nat}
    (hx : IStart (kernel next n) (toS (start next init n tg m log notes syncs).ths) (get m) x)
    {y : Cfg σ M} (hy : XStar (kernel next n) (XCfg.start x.1 x.2) y) :
    RaceFree (kernel next n) x.1 x.2 y.H :=
  exec_raceFree (kernel next n) (by simp [kernel]; omega)
    (loop_run next mem get hL h hsy hno hT) hx hy

end Sim

/-! ## The check -/

/-- `TableExcl` as the replay checks it: no byte of any barrier interval fails `exclB`, with the
table grouped as `accesscheck` groups it. -/
def tableExclB (log : Array Row) : Bool := (bad exclB (ivTable (log.toList.map Row.toLine))).isEmpty

theorem tableExclB_iff (log : Array Row) : tableExclB log = true ↔ TableExcl log.toList := by
  have hk : ∀ k, k ∈ bad exclB (ivTable (log.toList.map Row.toLine)) ↔
      exclB (accsOf (log.toList.map Row.toLine) k) = false := by
    intro k
    rw [mem_bad (by decide), ivTable, AccessSets.getD_addAll]
    simp [accsOf, Std.HashMap.getD_empty]
  simp only [tableExclB, List.isEmpty_iff, tableExcl_iff]
  constructor
  · intro h tg e a
    rw [← accsOf_toLine]
    cases hb : exclB (accsOf (log.toList.map Row.toLine) (tg, e, a.space, a.alloc, a.off))
    · have := (hk _).mpr hb
      rw [h] at this
      cases this
    · rfl
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro ⟨tg, e, s, al, off⟩ hm
    have := h tg e ⟨s, al, off⟩
    rw [← accsOf_toLine] at this
    rw [(hk _).mp hm] at this
    cases this

end AIRLean.Sem.Group
