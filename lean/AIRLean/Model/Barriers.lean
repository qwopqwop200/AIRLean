import AIRLean.Model.Epoch

/-!
# Barrier progress and barrier divergence (deadlock)

A finite model of the threadgroup scheduler. Thread `i` of a threadgroup (`ι` is finite: all
of `ι` is the threadgroup) executes the instruction list `prog i`: `op` is any non-blocking
step, `bar t` is a `threadgroup_barrier` at call site `t`. The state is the program counter of
every thread; a thread whose counter is past the end has returned.

Two schedulers:
* `SStep` (**Metal specification**): a thread at an `op` may step at any time; the barrier
  fires -- every thread moves past its barrier -- only when **every** thread of the
  threadgroup waits at a barrier. A returned thread never arrives, so it blocks the barrier.
* `AStep` (**Apple GPUs, and the interpreter's `Machine.run_tg`**): returned threads do not
  block; the barrier fires when every thread that has not returned waits at a barrier.

Neither scheduler compares call sites when firing (the interpreter fires and *reports*
`barrier-divergence` when the waiting threads are at different call sites).

## Main results
* `barrier_progress` -- if every thread executes the same number of barriers, there is no
  infinite execution and every execution that cannot be extended has all threads returned:
  any schedule (fair or not) terminates.
* `barrier_deadlock` -- if two threads execute different numbers of barriers, no execution
  ever has all threads returned, and every execution ends (after finitely many steps) in a
  state where some thread waits at a barrier forever while another has returned.
* `same_sites_no_report` -- if every thread executes the same sequence of barrier call sites,
  then whenever two threads wait at barriers they wait at the same site: the interpreter's
  `barrier-divergence` report never fires.
* `apple_no_deadlock`, `apple_terminates` -- under `AStep` nothing ever deadlocks.
* `astep_of_uniform`, `sstep_of_astep_uniform` -- with uniform barrier counts the two schedulers
  coincide (the interpreter's run is a run of the specification).

The model takes each thread's instruction trace as fixed. That is justified for race-free
programs, whose execution is schedule independent (`phased_det`); data-dependent traces in
racy programs are out of scope.
-/

namespace AIRLean.Barriers

open AIRLean.Epoch (upd upd_same upd_other)

set_option linter.unusedSectionVars false

universe u

/-- An instruction: non-blocking step, or threadgroup barrier at call site `t`. -/
inductive Instr (T : Type u) where
  | op
  | bar (t : T)

variable {ι T : Type u}

/-- Reflexive-transitive closure. -/
inductive ReflTransGen {β : Type u} (r : β → β → Prop) (a : β) : β → Prop
  | refl : ReflTransGen r a a
  | tail {b c : β} : ReflTransGen r a b → r b c → ReflTransGen r a c

theorem ReflTransGen.head {β : Type u} {r : β → β → Prop} {a b c : β} (hab : r a b)
    (hbc : ReflTransGen r b c) : ReflTransGen r a c := by
  induction hbc with
  | refl => exact ReflTransGen.tail ReflTransGen.refl hab
  | tail _ h ih => exact ReflTransGen.tail ih h

theorem ReflTransGen.trans {β : Type u} {r : β → β → Prop} {a b c : β}
    (hab : ReflTransGen r a b) (hbc : ReflTransGen r b c) : ReflTransGen r a c := by
  induction hbc with
  | refl => exact hab
  | tail _ h ih => exact ReflTransGen.tail ih h

/-- A finite type: a list holding every element. -/
class Enum (ι : Type u) where
  elems : List ι
  complete : ∀ i, i ∈ elems

theorem sum_le_sum {β : Type u} (f g : β → Nat) :
    ∀ (l : List β), (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => Nat.le_refl _
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    have := sum_le_sum f g l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have := h a List.mem_cons_self
    omega

theorem sum_lt_sum {β : Type u} (f g : β → Nat) :
    ∀ (l : List β), (∀ x ∈ l, f x ≤ g x) → (∃ x ∈ l, f x < g x) → (l.map f).sum < (l.map g).sum
  | [], _, ⟨_, hx, _⟩ => absurd hx List.not_mem_nil
  | a :: l, h, ⟨x, hx, hlt⟩ => by
    simp only [List.map_cons, List.sum_cons]
    have ha := h a List.mem_cons_self
    have hle := sum_le_sum f g l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · have := sum_lt_sum f g l (fun x hx => h x (List.mem_cons_of_mem _ hx)) ⟨x, hx, hlt⟩
      omega

def Instr.site : Instr T → Option T
  | .op => none
  | .bar t => some t

/-- The barrier call sites of an instruction list, in order. -/
def sites (l : List (Instr T)) : List T := l.filterMap Instr.site

/-- Number of barriers among the first `k` instructions. -/
def nb (l : List (Instr T)) (k : Nat) : Nat := (sites (l.take k)).length

/-! ## Counting lemmas -/

theorem nb_zero (l : List (Instr T)) : nb l 0 = 0 := by simp [nb, sites]

theorem nb_succ_op {l : List (Instr T)} {k : Nat} (h : l[k]? = some .op) :
    nb l (k + 1) = nb l k := by
  simp [nb, sites, List.take_add_one, h, Instr.site]

theorem nb_succ_bar {l : List (Instr T)} {k : Nat} {t : T} (h : l[k]? = some (.bar t)) :
    nb l (k + 1) = nb l k + 1 := by
  simp [nb, sites, List.take_add_one, h, Instr.site]

theorem nb_of_none {l : List (Instr T)} {k : Nat} (h : l[k]? = none) :
    nb l k = (sites l).length := by
  rw [List.getElem?_eq_none_iff] at h
  simp [nb, List.take_of_length_le h]

theorem nb_le (l : List (Instr T)) (k : Nat) : nb l k ≤ (sites l).length :=
  ((List.take_sublist k l).filterMap _).length_le

theorem nb_lt_of_bar {l : List (Instr T)} {k : Nat} {t : T} (h : l[k]? = some (.bar t)) :
    nb l k < (sites l).length := by
  have := nb_le l (k + 1)
  rw [nb_succ_bar h] at this
  omega

/-- The barrier at position `k` is the `nb l k`-th barrier of the list. -/
theorem site_of_bar {l : List (Instr T)} {k : Nat} {t : T} (h : l[k]? = some (.bar t)) :
    (sites l)[nb l k]? = some t := by
  obtain ⟨hk, hkt⟩ := List.getElem?_eq_some_iff.mp h
  have hl : l = l.take k ++ (.bar t) :: l.drop (k + 1) := by
    conv => lhs; rw [← List.take_append_drop k l, List.drop_eq_getElem_cons hk, hkt]
  have : sites l = sites (l.take k) ++ t :: sites (l.drop (k + 1)) := by
    conv => lhs; rw [hl]
    simp [sites, Instr.site]
  rw [this, nb, List.getElem?_append_right (Nat.le_refl _)]
  simp

/-! ## Executions along a decreasing measure are finite -/

theorem no_infinite {β : Type u} {R : β → β → Prop} (μ : β → Nat)
    (h : ∀ x y, R x y → μ y < μ x) : ¬ ∃ f : Nat → β, ∀ n, R (f n) (f (n + 1)) := by
  rintro ⟨f, hf⟩
  have key : ∀ n, μ (f n) + n ≤ μ (f 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => have := h _ _ (hf n); omega
  have := key (μ (f 0) + 1)
  omega

theorem exists_stuck {β : Type u} {R : β → β → Prop} (μ : β → Nat)
    (h : ∀ x y, R x y → μ y < μ x) (x : β) : ∃ y, ReflTransGen R x y ∧ ∀ z, ¬ R y z := by
  induction hx : μ x using Nat.strongRecOn generalizing x with
  | _ n ih =>
    by_cases hs : ∃ z, R x z
    · obtain ⟨z, hz⟩ := hs
      obtain ⟨y, hy, hys⟩ := ih (μ z) (hx ▸ h x z hz) z rfl
      exact ⟨y, ReflTransGen.head hz hy, hys⟩
    · exact ⟨x, ReflTransGen.refl, fun z hz => hs ⟨z, hz⟩⟩

/-! ## The two schedulers -/

section Sched
variable [Enum ι] [DecidableEq ι] (prog : ι → List (Instr T))

/-- The instruction thread `i` is at (`none`: returned). -/
def cur (pc : ι → Nat) (i : ι) : Option (Instr T) := (prog i)[pc i]?

/-- Metal-specification scheduler. -/
inductive SStep : (ι → Nat) → (ι → Nat) → Prop
  | op {pc : ι → Nat} {i : ι} : cur prog pc i = some .op → SStep pc (upd pc i (pc i + 1))
  | bar {pc : ι → Nat} : (∀ i, ∃ t, cur prog pc i = some (.bar t)) → SStep pc (fun i => pc i + 1)

/-- Apple-GPU / interpreter scheduler: returned threads do not block barriers. -/
inductive AStep : (ι → Nat) → (ι → Nat) → Prop
  | op {pc : ι → Nat} {i : ι} : cur prog pc i = some .op → AStep pc (upd pc i (pc i + 1))
  | bar {pc : ι → Nat} : (∃ i t, cur prog pc i = some (.bar t)) →
      (∀ i, cur prog pc i = none ∨ ∃ t, cur prog pc i = some (.bar t)) →
      AStep pc (fun i => if cur prog pc i = none then pc i else pc i + 1)

/-- All threads have returned. -/
def Done (pc : ι → Nat) : Prop := ∀ i, cur prog pc i = none

/-- No step is possible. -/
def Stuck (R : (ι → Nat) → (ι → Nat) → Prop) (pc : ι → Nat) : Prop := ∀ pc', ¬ R pc pc'

/-- Every thread has passed the same number of barriers. -/
def Sync (pc : ι → Nat) : Prop := ∀ i j, nb (prog i) (pc i) = nb (prog j) (pc j)

def start : ι → Nat := fun _ => 0

/-- Remaining work: decreases with every step of either scheduler. -/
def remaining (pc : ι → Nat) : Nat := (Enum.elems.map fun i => (prog i).length - pc i).sum

variable {prog}

theorem lt_of_cur {pc : ι → Nat} {i : ι} {x : Instr T} (h : cur prog pc i = some x) :
    pc i < (prog i).length :=
  (List.getElem?_eq_some_iff.mp h).1

theorem measure_op {pc : ι → Nat} {i : ι} {x : Instr T} (h : cur prog pc i = some x) :
    remaining prog (upd pc i (pc i + 1)) < remaining prog pc := by
  have hl := lt_of_cur h
  apply sum_lt_sum
  · intro j _
    by_cases hji : j = i
    · subst hji; simp; omega
    · simp [upd_other _ _ hji]
  · exact ⟨i, Enum.complete _, by simp; omega⟩

theorem sstep_measure [Nonempty ι] {pc pc' : ι → Nat} (h : SStep prog pc pc') :
    remaining prog pc' < remaining prog pc := by
  cases h with
  | op hi => exact measure_op hi
  | bar hall =>
    have hlt : ∀ j, (prog j).length - (pc j + 1) < (prog j).length - pc j := by
      intro j
      obtain ⟨t, hj⟩ := hall j
      have := lt_of_cur hj
      omega
    exact sum_lt_sum _ _ _ (fun j _ => Nat.le_of_lt (hlt j))
      ⟨Classical.ofNonempty, Enum.complete _, hlt _⟩

theorem astep_measure {pc pc' : ι → Nat} (h : AStep prog pc pc') :
    remaining prog pc' < remaining prog pc := by
  cases h with
  | op hi => exact measure_op hi
  | bar hex hall =>
    obtain ⟨i, t, hi⟩ := hex
    apply sum_lt_sum
    · intro j _
      by_cases hj : cur prog pc j = none
      · simp [hj]
      · simp only [hj, ite_false]; omega
    · refine ⟨i, Enum.complete _, ?_⟩
      have := lt_of_cur hi
      simp only [hi, reduceCtorEq, ite_false]
      omega

/-! ## Specification scheduler: barrier counts stay in lockstep -/

theorem sync_start : Sync prog start := by
  intro i j; simp [start, nb_zero]

theorem sync_step {pc pc' : ι → Nat} (hs : Sync prog pc) (h : SStep prog pc pc') :
    Sync prog pc' := by
  have key : ∃ c, ∀ i, nb (prog i) (pc' i) = nb (prog i) (pc i) + c := by
    cases h with
    | @op i hi =>
      refine ⟨0, fun j => ?_⟩
      by_cases hji : j = i
      · subst hji; simp [nb_succ_op (l := prog j) (k := pc j) hi]
      · simp [upd_other _ _ hji]
    | bar hall =>
      refine ⟨1, fun j => ?_⟩
      obtain ⟨t, hj⟩ := hall j
      exact nb_succ_bar (l := prog j) (k := pc j) hj
  obtain ⟨c, hc⟩ := key
  intro i j
  rw [hc i, hc j, hs i j]

theorem reach_sync {pc : ι → Nat} (h : ReflTransGen (SStep prog) start pc) : Sync prog pc := by
  induction h with
  | refl => exact sync_start
  | tail _ hs ih => exact sync_step ih hs

/-- A stuck state: no thread is at an `op`, and some thread has returned (otherwise the
barrier would fire). -/
theorem stuck_shape {pc : ι → Nat} (hst : Stuck (SStep prog) pc) :
    (∀ i, cur prog pc i = none ∨ ∃ t, cur prog pc i = some (.bar t)) ∧
      ∃ j, cur prog pc j = none := by
  have h1 : ∀ i, cur prog pc i = none ∨ ∃ t, cur prog pc i = some (.bar t) := by
    intro i
    cases hc : cur prog pc i with
    | none => exact Or.inl rfl
    | some x =>
      cases x with
      | op => exact absurd (SStep.op hc) (hst _)
      | bar t => exact Or.inr ⟨t, rfl⟩
  refine ⟨h1, ?_⟩
  refine Classical.byContradiction fun hn => ?_
  exact hst _ (SStep.bar (fun i => (h1 i).resolve_left (fun h => hn ⟨i, h⟩)))

theorem uniform_stuck_done
    (huni : ∀ i j, (sites (prog i)).length = (sites (prog j)).length)
    {pc : ι → Nat} (hs : Sync prog pc) (hst : Stuck (SStep prog) pc) : Done prog pc := by
  obtain ⟨h1, j, hj⟩ := stuck_shape hst
  intro i
  rcases h1 i with h | ⟨t, h⟩
  · exact h
  · exfalso
    have a := nb_lt_of_bar (l := prog i) (k := pc i) h
    have b := nb_of_none (l := prog j) (k := pc j) hj
    have c := hs i j
    have d := huni i j
    omega

/-- **Progress.** If every thread executes the same number of barriers, then under the
specification scheduler (1) there is no infinite execution, (2) every execution that cannot be
extended ends with all threads returned, and (3) from every reachable state all threads can
return. Any schedule, fair or not, therefore terminates with every thread returned. -/
theorem barrier_progress [Nonempty ι]
    (huni : ∀ i j, (sites (prog i)).length = (sites (prog j)).length) :
    (¬ ∃ f : Nat → (ι → Nat), ∀ n, SStep prog (f n) (f (n + 1))) ∧
    (∀ pc, ReflTransGen (SStep prog) start pc → Stuck (SStep prog) pc → Done prog pc) ∧
    (∀ pc, ReflTransGen (SStep prog) start pc →
      ∃ pc', ReflTransGen (SStep prog) pc pc' ∧ Done prog pc') := by
  have hfin := no_infinite (remaining prog) (fun _ _ h => sstep_measure (prog := prog) h)
  have hdone : ∀ pc, ReflTransGen (SStep prog) start pc → Stuck (SStep prog) pc →
      Done prog pc := fun pc hr hst => uniform_stuck_done huni (reach_sync hr) hst
  refine ⟨hfin, hdone, fun pc hr => ?_⟩
  obtain ⟨pc', hr', hst⟩ := exists_stuck (remaining prog)
    (fun _ _ h => sstep_measure (prog := prog) h) pc
  exact ⟨pc', hr', hdone pc' (hr.trans hr') hst⟩

/-- **Barrier divergence deadlocks.** If two threads execute different numbers of barriers,
then under the specification scheduler (1) no reachable state has all threads returned,
(2) every stuck reachable state has a thread waiting at a barrier (forever: no step is
possible) and a thread that has returned, and (3) every execution reaches such a state after
finitely many steps, whatever the schedule. -/
theorem barrier_deadlock {i j : ι}
    (hdiff : (sites (prog i)).length ≠ (sites (prog j)).length) :
    (∀ pc, ReflTransGen (SStep prog) start pc → ¬ Done prog pc) ∧
    (∀ pc, ReflTransGen (SStep prog) start pc → Stuck (SStep prog) pc →
      (∃ k t, cur prog pc k = some (.bar t)) ∧ ∃ k, cur prog pc k = none) ∧
    (∀ pc, ReflTransGen (SStep prog) start pc →
      ∃ pc', ReflTransGen (SStep prog) pc pc' ∧ Stuck (SStep prog) pc' ∧
        ∃ k t, cur prog pc' k = some (.bar t)) := by
  have : Nonempty ι := ⟨i⟩
  have hnd : ∀ pc, ReflTransGen (SStep prog) start pc → ¬ Done prog pc := by
    intro pc hr hd
    have a := nb_of_none (l := prog i) (k := pc i) (hd i)
    have b := nb_of_none (l := prog j) (k := pc j) (hd j)
    have c := reach_sync hr i j
    exact hdiff (by omega)
  have hshape : ∀ pc, ReflTransGen (SStep prog) start pc → Stuck (SStep prog) pc →
      (∃ k t, cur prog pc k = some (.bar t)) ∧ ∃ k, cur prog pc k = none := by
    intro pc hr hst
    obtain ⟨h1, hk⟩ := stuck_shape hst
    refine ⟨?_, hk⟩
    refine Classical.byContradiction fun hn => ?_
    exact hnd pc hr (fun k => (h1 k).resolve_right (fun ⟨t, h⟩ => hn ⟨k, t, h⟩))
  refine ⟨hnd, hshape, fun pc hr => ?_⟩
  obtain ⟨pc', hr', hst⟩ := exists_stuck (remaining prog)
    (fun _ _ h => sstep_measure (prog := prog) h) pc
  exact ⟨pc', hr', hst, (hshape pc' (hr.trans hr') hst).1⟩

/-- **No false barrier-divergence report.** If every thread executes the same sequence of
barrier call sites, two threads waiting at barriers in a reachable state wait at the same
call site. -/
theorem same_sites_no_report (hsame : ∀ i j, sites (prog i) = sites (prog j))
    {pc : ι → Nat} (hr : ReflTransGen (SStep prog) start pc) {i j : ι} {t t' : T}
    (hi : cur prog pc i = some (.bar t)) (hj : cur prog pc j = some (.bar t')) : t = t' := by
  have a := site_of_bar (l := prog i) (k := pc i) hi
  have b := site_of_bar (l := prog j) (k := pc j) hj
  rw [reach_sync hr i j, hsame i j, b] at a
  exact (Option.some.inj a).symm

/-! ## Apple scheduler (the interpreter) -/

/-- Under the Apple scheduler nothing deadlocks: a stuck state has all threads returned. -/
theorem apple_no_deadlock {pc : ι → Nat} (hst : Stuck (AStep prog) pc) : Done prog pc := by
  have h1 : ∀ i, cur prog pc i = none ∨ ∃ t, cur prog pc i = some (.bar t) := by
    intro i
    cases hc : cur prog pc i with
    | none => exact Or.inl rfl
    | some x =>
      cases x with
      | op => exact absurd (AStep.op hc) (hst _)
      | bar t => exact Or.inr ⟨t, rfl⟩
  intro i
  rcases h1 i with h | ⟨t, h⟩
  · exact h
  · exact absurd (AStep.bar ⟨i, t, h⟩ h1) (hst _)

theorem apple_terminates : ¬ ∃ f : Nat → (ι → Nat), ∀ n, AStep prog (f n) (f (n + 1)) :=
  no_infinite (remaining prog) (fun _ _ h => astep_measure (prog := prog) h)

/-- A specification step is an Apple step. -/
theorem astep_of_sstep [Nonempty ι] {pc pc' : ι → Nat} (h : SStep prog pc pc') :
    AStep prog pc pc' := by
  cases h with
  | op hi => exact AStep.op hi
  | bar hall =>
    have e : (fun i => pc i + 1) =
        (fun i => if cur prog pc i = none then pc i else pc i + 1) := by
      funext i
      obtain ⟨t, h⟩ := hall i
      simp [h]
    rw [e]
    exact AStep.bar ⟨Classical.ofNonempty, hall _⟩ (fun i => Or.inr (hall i))

/-- With uniform barrier counts, an Apple step from a reachable state is a specification
step: the barrier never fires while some thread has returned. -/
theorem sstep_of_astep_uniform
    (huni : ∀ i j, (sites (prog i)).length = (sites (prog j)).length)
    {pc pc' : ι → Nat} (hs : Sync prog pc) (h : AStep prog pc pc') : SStep prog pc pc' := by
  cases h with
  | op hi => exact SStep.op hi
  | bar hex hall =>
    obtain ⟨i, t, hi⟩ := hex
    have hb : ∀ k, ∃ t, cur prog pc k = some (.bar t) := by
      intro k
      refine (hall k).resolve_left (fun hk => ?_)
      have a := nb_lt_of_bar (l := prog i) (k := pc i) hi
      have b := nb_of_none (l := prog k) (k := pc k) hk
      have c := hs i k
      have d := huni i k
      omega
    have e : (fun k => if cur prog pc k = none then pc k else pc k + 1) =
        (fun k => pc k + 1) := by
      funext k
      obtain ⟨t, h⟩ := hb k
      simp [h]
    rw [e]
    exact SStep.bar hb

/-- With uniform barrier counts the interpreter's (Apple) executions are exactly the
specification's executions. -/
theorem reach_apple_iff [Nonempty ι]
    (huni : ∀ i j, (sites (prog i)).length = (sites (prog j)).length) {pc : ι → Nat} :
    ReflTransGen (AStep prog) start pc ↔ ReflTransGen (SStep prog) start pc := by
  constructor
  · intro h
    induction h with
    | refl => exact ReflTransGen.refl
    | tail _ hs ih => exact ih.tail (sstep_of_astep_uniform huni (reach_sync ih) hs)
  · intro h
    induction h with
    | refl => exact ReflTransGen.refl
    | tail _ hs ih => exact ih.tail (astep_of_sstep hs)

end Sched

end AIRLean.Barriers
