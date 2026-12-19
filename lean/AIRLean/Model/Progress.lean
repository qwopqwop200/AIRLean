import AIRLean.Model.Barriers

/-!
# Occupancy-bound execution: spin-waits across threadgroups

A dispatch has threadgroups `0 .. n-1`, each with threads `0 .. m-1`. Only the actions that
synchronise threadgroups are modelled: thread `t` of threadgroup `i` executes the list
`prog i t` of `sig f` (set flag `f`; flags are never reset) and `wait f` (spin until flag `f` is
set). A thread whose counter is past the end of its list has returned; a threadgroup whose
threads have all returned is finished.

**Occupancy-bound scheduler** (`Step C`): threadgroups are launched in index order; a
threadgroup can be launched only while fewer than `C` launched threadgroups are unfinished
(`resident`); a launched threadgroup stays resident until it finishes; any resident thread whose
next action is enabled may take it. A spinning thread takes no step until its flag is set.
Every step makes progress, so every execution is finite (`step_measure`), and an execution that
cannot be extended is where a fair hardware execution would spin forever: an enabled step stays
enabled until it is taken (flags are never reset, and finishing only frees capacity), so weak
fairness among resident threadgroups is enough for the hardware to follow some `Step`
execution to its end.

The assumptions behind the model (assumption A-OBE in `docs/lean.md`): threadgroups are launched
in index order, a launched threadgroup is never descheduled for good while it can make progress,
and at most `C` are resident at once. The RS6 litmus tests on the M4 measure them
(`docs/apple-gpu.md` 1.3).

## Main results
* `obe_terminates` -- if every `wait` is released by a `sig` of an earlier threadgroup, or by a
  `sig` of its own threadgroup that comes earlier in a run of that threadgroup (`Released`:
  what the interpreter observes when it runs the threadgroups one after another and never
  parks one), then for every capacity `C ≥ 1` every execution is finite and ends with every
  threadgroup finished. This is the interpreter's "released by an earlier threadgroup: no
  report" rule (`Machine._resume_parked`).
* `obe_hang` -- if each of `C` consecutive threadgroups `i .. i+C-1` has a thread that waits for
  a flag set only by threadgroups `≥ i + C`, no execution ever finishes: the resident
  threadgroups spin forever and the releasing ones are never launched.
* `obe_hang_needs_all` -- one threadgroup waiting for a threadgroup `C` or more positions later
  is not enough for a hang (an earlier draft of `obe_hang` said it was): with `C = 2`,
  threadgroup 0 waiting for threadgroup 2 always finishes, because threadgroup 1 frees its slot.
  So a release by a later threadgroup is a hang only for some capacities, which is why the
  interpreter reports it as SUSPECT `occupancy-hang`.
-/

namespace AIRLean.Progress

open AIRLean.Barriers (ReflTransGen no_infinite exists_stuck)
open Classical

set_option linter.unusedSectionVars false

/-- A cross-threadgroup action of one thread. -/
inductive Act (F : Type) where
  | sig (f : F)
  | wait (f : F)

/-- Threadgroups `0 .. launched-1` have been launched; `pc i t` is the next action of thread
`t` of threadgroup `i`. -/
structure St where
  launched : Nat
  pc : Nat → Nat → Nat

/-- Number of `i < N` with `p i`. -/
noncomputable def cnt (p : Nat → Prop) : Nat → Nat
  | 0 => 0
  | N + 1 => cnt p N + if p N then 1 else 0

theorem cnt_pos {p : Nat → Prop} : ∀ {N}, 0 < cnt p N → ∃ i < N, p i
  | 0, h => by simp [cnt] at h
  | N + 1, h => by
    by_cases hp : p N
    · exact ⟨N, Nat.lt_succ_self N, hp⟩
    · simp only [cnt, hp, ite_false, Nat.add_zero] at h
      obtain ⟨i, hi, hpi⟩ := cnt_pos h
      exact ⟨i, Nat.lt_succ_of_lt hi, hpi⟩

theorem cnt_ge {p : Nat → Prop} (a : Nat) :
    ∀ b, (∀ k, a ≤ k → k < a + b → p k) → b ≤ cnt p (a + b)
  | 0, _ => Nat.zero_le _
  | b + 1, h => by
    have ih := cnt_ge a b (fun k h1 h2 => h k h1 (by omega))
    have hp : p (a + b) := h (a + b) (by omega) (by omega)
    show b + 1 ≤ cnt p (a + b) + if p (a + b) then 1 else 0
    simp only [hp, ite_true]
    omega

/-- Sum of `f k` for `k < N`. -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => sumTo f N + f N

theorem sumTo_le {f g : Nat → Nat} : ∀ {N}, (∀ k < N, g k ≤ f k) → sumTo g N ≤ sumTo f N
  | 0, _ => Nat.le_refl _
  | N + 1, h => by
    have := sumTo_le (N := N) (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have := h N (Nat.lt_succ_self N)
    simp only [sumTo]; omega

theorem sumTo_lt {f g : Nat → Nat} {j : Nat} :
    ∀ {N}, (∀ k < N, g k ≤ f k) → j < N → g j < f j → sumTo g N < sumTo f N
  | 0, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | N + 1, h, hj, hlt => by
    simp only [sumTo]
    by_cases hjN : j = N
    · subst hjN
      have := sumTo_le (N := j) (fun k hk => h k (Nat.lt_succ_of_lt hk))
      omega
    · have := sumTo_lt (N := N) (fun k hk => h k (Nat.lt_succ_of_lt hk)) (by omega) hlt
      have := h N (Nat.lt_succ_self N)
      omega

theorem exists_min (P : Nat → Prop) (h : ∃ i, P i) : ∃ i, P i ∧ ∀ j < i, ¬ P j := by
  obtain ⟨i, hi⟩ := h
  induction i using Nat.strongRecOn with
  | _ i ih =>
    by_cases hm : ∃ j < i, P j
    · obtain ⟨j, hj, hPj⟩ := hm
      exact ih j hj hPj
    · exact ⟨i, hi, fun j hj hPj => hm ⟨j, hj, hPj⟩⟩

theorem lt_of_get {α : Type} {l : List α} {k : Nat} {x : α} (h : l[k]? = some x) :
    k < l.length := (List.getElem?_eq_some_iff.mp h).1

section Model
variable {F : Type} (n m : Nat) (prog : Nat → Nat → List (Act F))

/-- The next action of thread `t` of threadgroup `i` (`none`: returned). -/
def cur (s : St) (i t : Nat) : Option (Act F) := (prog i t)[s.pc i t]?

def Finished (s : St) (i : Nat) : Prop := ∀ t < m, (prog i t).length ≤ s.pc i t

/-- Flag `f` has been set: some thread has executed a `sig f`. -/
def IsSet (s : St) (f : F) : Prop :=
  ∃ i t k : Nat, t < m ∧ k < s.pc i t ∧ (prog i t)[k]? = some (.sig f)

/-- Launched threadgroups that have not finished. -/
noncomputable def resident (s : St) : Nat := cnt (fun i => ¬ Finished m prog s i) s.launched

def adv (s : St) (i t : Nat) : St :=
  { s with pc := fun i' t' => if i' = i ∧ t' = t then s.pc i t + 1 else s.pc i' t' }

/-- The occupancy-bound scheduler with capacity `C`. -/
inductive Step (C : Nat) : St → St → Prop
  | launch {s : St} : s.launched < n → resident m prog s < C →
      Step C s { s with launched := s.launched + 1 }
  | sig {s : St} {i t : Nat} {f : F} : i < s.launched → i < n → t < m →
      cur prog s i t = some (.sig f) → Step C s (adv s i t)
  | wait {s : St} {i t : Nat} {f : F} : i < s.launched → i < n → t < m →
      cur prog s i t = some (.wait f) → IsSet m prog s f → Step C s (adv s i t)

def start : St := ⟨0, fun _ _ => 0⟩

def Done (s : St) : Prop := s.launched = n ∧ ∀ i < n, Finished m prog s i

def Stuck (C : Nat) (s : St) : Prop := ∀ s', ¬ Step n m prog C s s'

abbrev Reach (C : Nat) (s : St) : Prop := ReflTransGen (Step n m prog C) start s

/-! ## Every execution is finite -/

/-- Unlaunched threadgroups plus the actions every thread has left. -/
def remaining (s : St) : Nat :=
  (n - s.launched) + sumTo (fun i => sumTo (fun t => (prog i t).length - s.pc i t) m) n

theorem adv_measure {s : St} {i t : Nat} (hi : i < n) (ht : t < m)
    (hlt : s.pc i t < (prog i t).length) : remaining n m prog (adv s i t) < remaining n m prog s := by
  have hle : ∀ i' t', (prog i' t').length - (adv s i t).pc i' t' ≤
      (prog i' t').length - s.pc i' t' := by
    intro i' t'
    simp only [adv]
    split
    · rename_i h; obtain ⟨rfl, rfl⟩ := h; omega
    · omega
  have : sumTo (fun i' => sumTo (fun t' => (prog i' t').length - (adv s i t).pc i' t') m) n <
      sumTo (fun i' => sumTo (fun t' => (prog i' t').length - s.pc i' t') m) n :=
    sumTo_lt (j := i) (fun _ _ => sumTo_le (fun _ _ => hle _ _)) hi
      (sumTo_lt (j := t) (fun _ _ => hle _ _) ht (by simp only [adv, and_self, ite_true]; omega))
  simp only [remaining]
  have : (adv s i t).launched = s.launched := rfl
  omega

theorem step_measure {C : Nat} {s s' : St} (h : Step n m prog C s s') :
    remaining n m prog s' < remaining n m prog s := by
  cases h with
  | launch hl _ => simp only [remaining]; omega
  | sig _ hi ht hc => exact adv_measure n m prog hi ht (lt_of_get hc)
  | wait _ hi ht hc _ => exact adv_measure n m prog hi ht (lt_of_get hc)

theorem no_infinite_exec (C : Nat) : ¬ ∃ f : Nat → St, ∀ k, Step n m prog C (f k) (f (k + 1)) :=
  no_infinite (remaining n m prog) (fun _ _ h => step_measure n m prog h)

/-! ## Invariant of reachable states -/

/-- At most `n` launched; unlaunched threadgroups have not moved. -/
def Inv (s : St) : Prop := s.launched ≤ n ∧ ∀ i, s.launched ≤ i → ∀ t, s.pc i t = 0

theorem inv_step {C : Nat} {s s' : St} (hs : Inv n s) (h : Step n m prog C s s') : Inv n s' := by
  obtain ⟨hl, hz⟩ := hs
  cases h with
  | launch hlt _ =>
    exact ⟨hlt, fun i hi t => hz i (by simp at hi; omega) t⟩
  | @sig i t _ hi _ _ _ =>
    refine ⟨hl, fun i' hi' t' => ?_⟩
    simp only [adv] at hi' ⊢
    rw [ite_eq_right_iff.mpr (by omega)]
    exact hz i' hi' t'
  | @wait i t _ hi _ _ _ _ =>
    refine ⟨hl, fun i' hi' t' => ?_⟩
    simp only [adv] at hi' ⊢
    rw [ite_eq_right_iff.mpr (by omega)]
    exact hz i' hi' t'

theorem inv_reach {C : Nat} {s : St} (h : Reach n m prog C s) : Inv n s := by
  induction h with
  | refl => exact ⟨Nat.zero_le _, fun _ _ _ => rfl⟩
  | tail _ hst ih => exact inv_step n m prog ih hst

/-! ## Termination when every wait is released by an earlier threadgroup -/

/-- Every `wait` is released by a `sig` of an earlier threadgroup, or by a `sig` of its own
threadgroup that comes earlier in time `τ`, where `τ` orders each thread's actions (program
order). The interpreter's sequential run (threadgroups one after another in index order, none
parked) provides `τ`: its step counter. -/
structure Released (τ : Nat → Nat → Nat → Nat) : Prop where
  mono : ∀ i t k, k + 1 < (prog i t).length → τ i t k < τ i t (k + 1)
  rel : ∀ i t k f, i < n → t < m → (prog i t)[k]? = some (.wait f) →
    ∃ j t' q : Nat, t' < m ∧ (prog j t')[q]? = some (.sig f) ∧
      (j < i ∨ (j = i ∧ τ j t' q < τ i t k))

theorem Released.mono_le {n m : Nat} {prog : Nat → Nat → List (Act F)}
    {τ : Nat → Nat → Nat → Nat} (hR : Released n m prog τ) {i t a b : Nat} (hab : a ≤ b)
    (hb : b < (prog i t).length) : τ i t a ≤ τ i t b := by
  induction b with
  | zero => rw [Nat.le_zero.mp hab]; exact Nat.le_refl _
  | succ b ih =>
    by_cases h : a = b + 1
    · rw [h]; exact Nat.le_refl _
    · have := ih (by omega) (by omega)
      have := hR.mono i t b hb
      omega

theorem released_stuck_done {C : Nat} (hC : 1 ≤ C) {τ : Nat → Nat → Nat → Nat}
    (hR : Released n m prog τ) {s : St} (hinv : Inv n s) (hst : Stuck n m prog C s) :
    Done n m prog s := by
  obtain ⟨hl, _⟩ := hinv
  -- some launched threadgroup is unfinished, or the state is done
  by_cases hd : Done n m prog s
  · exact hd
  exfalso
  have hex : ∃ i, i < s.launched ∧ ¬ Finished m prog s i := by
    by_cases hlt : s.launched < n
    · have hres : C ≤ resident m prog s := by
        apply Nat.le_of_not_lt
        intro h
        exact hst _ (Step.launch hlt h)
      obtain ⟨i, hi, hp⟩ := cnt_pos (show 0 < resident m prog s by omega)
      exact ⟨i, hi, hp⟩
    · have heq : s.launched = n := by omega
      apply Classical.byContradiction
      intro hno
      apply hd
      refine ⟨heq, fun i hi => ?_⟩
      apply Classical.byContradiction
      intro hf
      exact hno ⟨i, by omega, hf⟩
  obtain ⟨i0, ⟨hi0, hnf⟩, hmin⟩ :=
    exists_min (fun i => i < s.launched ∧ ¬ Finished m prog s i) hex
  have hi0n : i0 < n := by omega
  have hfin : ∀ j < i0, Finished m prog s j := by
    intro j hj
    apply Classical.byContradiction
    intro hf
    exact hmin j hj ⟨by omega, hf⟩
  -- among the threads of `i0` that have not returned, none can wait for ever
  have key : ∀ v t, t < m → s.pc i0 t < (prog i0 t).length → τ i0 t (s.pc i0 t) = v → False := by
    intro v
    induction v using Nat.strongRecOn with
    | _ v ih =>
      intro t ht hpc hv
      obtain ⟨a, ha⟩ : ∃ a, (prog i0 t)[s.pc i0 t]? = some a :=
        ⟨_, List.getElem?_eq_getElem hpc⟩
      cases a with
      | sig f => exact hst _ (Step.sig hi0 hi0n ht ha)
      | wait f =>
        have hns : ¬ IsSet m prog s f := fun hs => hst _ (Step.wait hi0 hi0n ht ha hs)
        obtain ⟨j, t', q, ht', hsig, hj⟩ := hR.rel i0 t (s.pc i0 t) f hi0n ht ha
        have hq := lt_of_get hsig
        rcases hj with hj | ⟨rfl, hτ⟩
        · exact hns ⟨j, t', q, ht', by have := hfin j hj t' ht'; omega, hsig⟩
        · by_cases hqp : q < s.pc j t'
          · exact hns ⟨j, t', q, ht', hqp, hsig⟩
          · have := hR.mono_le (i := j) (t := t') (a := s.pc j t') (b := q) (by omega) hq
            exact ih _ (by omega) t' ht' (by omega) rfl
  obtain ⟨t, ht, hpc⟩ : ∃ t, t < m ∧ s.pc i0 t < (prog i0 t).length := by
    apply Classical.byContradiction
    intro hno
    exact hnf (fun t ht => Nat.le_of_not_lt (fun h => hno ⟨t, ht, h⟩))
  exact key _ t ht hpc rfl

/-- **Occupancy-bound termination.** If every `wait` is released by an earlier threadgroup or
earlier in its own threadgroup (`Released`), then for every capacity `C ≥ 1`: (1) there is no
infinite execution, (2) every execution that cannot be extended has every threadgroup
finished, and (3) from every reachable state the dispatch can finish. -/
theorem obe_terminates {C : Nat} (hC : 1 ≤ C) {τ : Nat → Nat → Nat → Nat}
    (hR : Released n m prog τ) :
    (¬ ∃ f : Nat → St, ∀ k, Step n m prog C (f k) (f (k + 1))) ∧
    (∀ s, Reach n m prog C s → Stuck n m prog C s → Done n m prog s) ∧
    (∀ s, Reach n m prog C s →
      ∃ s', ReflTransGen (Step n m prog C) s s' ∧ Done n m prog s') := by
  have hdone : ∀ s, Reach n m prog C s → Stuck n m prog C s → Done n m prog s :=
    fun s hr hst => released_stuck_done n m prog hC hR (inv_reach n m prog hr) hst
  refine ⟨no_infinite_exec n m prog C, hdone, fun s hr => ?_⟩
  obtain ⟨s', hr', hst⟩ := exists_stuck (remaining n m prog)
    (fun _ _ h => step_measure n m prog h) s
  exact ⟨s', hr', hdone s' (hr.trans hr') hst⟩

/-! ## Hang when `C` consecutive threadgroups wait for later ones -/

/-- **Occupancy-bound hang.** Let threadgroups `i .. i+C-1` each have a thread `tw k` whose
action `qw k` waits for a flag `fw k` that only threadgroups `≥ i + C` set. Then no reachable
state has the dispatch finished; with `no_infinite_exec`, every execution ends, after finitely
many steps, with these threadgroups spinning for ever. -/
theorem obe_hang {C i : Nat} (hC : 1 ≤ C) (hn : i + C ≤ n) (tw qw : Nat → Nat) (fw : Nat → F)
    (hw : ∀ k, i ≤ k → k < i + C → tw k < m ∧ (prog k (tw k))[qw k]? = some (.wait (fw k)) ∧
      ∀ j t' q' : Nat, t' < m → (prog j t')[q']? = some (.sig (fw k)) → i + C ≤ j) :
    ∀ s, Reach n m prog C s → ¬ Done n m prog s := by
  let H : St → Prop := fun s => Inv n s ∧ s.launched ≤ i + C ∧
    ∀ k, i ≤ k → k < i + C → s.pc k (tw k) ≤ qw k
  have hH : ∀ s, Reach n m prog C s → H s := by
    intro s hr
    induction hr with
    | refl => exact ⟨⟨Nat.zero_le _, fun _ _ _ => rfl⟩, Nat.zero_le _, fun _ _ _ => Nat.zero_le _⟩
    | @tail s s' _ hst ih =>
      obtain ⟨hinv, hlc, hpc⟩ := ih
      refine ⟨inv_step n m prog hinv hst, ?_, ?_⟩
      · cases hst with
        | launch _ hres =>
          show s.launched + 1 ≤ i + C
          apply Nat.lt_of_le_of_ne hlc
          intro heq
          have : C ≤ resident m prog s := by
            simp only [resident, heq]
            refine cnt_ge i C (fun k h1 h2 hf => ?_)
            obtain ⟨htw, hq, _⟩ := hw k h1 h2
            have := hf (tw k) htw
            have := lt_of_get hq
            have := hpc k h1 h2
            omega
          omega
        | sig => exact hlc
        | wait => exact hlc
      · intro k h1 h2
        obtain ⟨_, hq, honly⟩ := hw k h1 h2
        have hk := hpc k h1 h2
        cases hst with
        | launch => exact hk
        | @sig j t f _ _ _ hc =>
          simp only [adv]
          split
          · rename_i hjt
            obtain ⟨rfl, rfl⟩ := hjt
            by_cases he : s.pc k (tw k) = qw k
            · simp only [cur, he, hq] at hc; cases hc
            · omega
          · exact hk
        | @wait j t f _ _ _ hc hset =>
          simp only [adv]
          split
          · rename_i hjt
            obtain ⟨rfl, rfl⟩ := hjt
            by_cases he : s.pc k (tw k) = qw k
            · simp only [cur, he, hq, Option.some.injEq, Act.wait.injEq] at hc
              subst hc
              obtain ⟨j', t', q', ht', hq', hsig⟩ := hset
              have := honly j' t' q' ht' hsig
              have := hinv.2 j' (by omega) t'
              omega
            · omega
          · exact hk
  intro s hr hd
  obtain ⟨_, _, hpc⟩ := hH s hr
  obtain ⟨htw, hq, _⟩ := hw i (Nat.le_refl _) (by omega)
  have := hd.2 i (by omega) (tw i) htw
  have := lt_of_get hq
  have := hpc i (Nat.le_refl _) (by omega)
  omega

end Model

/-! ## One wait for a later threadgroup is not enough -/

/-- Threadgroup 0 waits for flag 0, threadgroup 1 does nothing, threadgroup 2 sets flag 0. -/
def exProg : Nat → Nat → List (Act Nat)
  | 0, 0 => [.wait 0]
  | 2, 0 => [.sig 0]
  | _, _ => []

/-- With capacity 2, threadgroup 0 waits for threadgroup `2 = 0 + C`, which only threadgroup 2
releases, yet every execution finishes: threadgroup 1 finishes and frees its slot. So
"a threadgroup waits for one `C` or more positions later" does not imply a hang (an earlier
draft of `obe_hang`); `obe_hang` needs `C` consecutive such threadgroups. -/
theorem obe_hang_needs_all :
    (∀ j t q : Nat, (exProg j t)[q]? = some (.sig 0) → 2 ≤ j) ∧
    (exProg 0 0)[0]? = some (.wait 0) ∧
    ∀ s, Reach 3 1 exProg 2 s → Stuck 3 1 exProg 2 s → Done 3 1 exProg s := by
  refine ⟨?_, rfl, ?_⟩
  · intro j t q h
    unfold exProg at h
    split at h
    · cases q <;> simp at h
    · omega
    · simp at h
  intro s hr hst
  obtain ⟨hl, _⟩ := inv_reach 3 1 exProg hr
  have fin1 : Finished 1 exProg s 1 := fun t ht => by
    rw [show t = 0 by omega]; simp [exProg]
  -- all three threadgroups are launched: at most threadgroup 0 is resident before
  have hl3 : s.launched = 3 := by
    apply Classical.byContradiction
    intro hne
    have hres : resident 1 exProg s < 2 := by
      simp only [resident]
      have h2 : ∀ N, N ≤ 2 → cnt (fun i => ¬ Finished 1 exProg s i) N ≤ 1 := by
        intro N hN
        match N, hN with
        | 0, _ => simp [cnt]
        | 1, _ => simp only [cnt]; split <;> omega
        | 2, _ =>
          simp only [cnt, show ¬ ¬ Finished 1 exProg s 1 from fun h => h fin1, ite_false]
          split <;> omega
      have := h2 s.launched (by omega)
      omega
    exact hst _ (Step.launch (by omega) hres)
  -- threadgroup 2 has set the flag, so threadgroup 0 has passed its wait
  have hp2 : 1 ≤ s.pc 2 0 := by
    apply Classical.byContradiction
    intro h
    exact hst _ (Step.sig (i := 2) (t := 0) (f := 0) (by omega) (by omega) (by omega)
      (by simp [cur, show s.pc 2 0 = 0 by omega, exProg]))
  have hp0 : 1 ≤ s.pc 0 0 := by
    apply Classical.byContradiction
    intro h
    exact hst _ (Step.wait (i := 0) (t := 0) (f := 0) (by omega) (by omega) (by omega)
      (by simp [cur, show s.pc 0 0 = 0 by omega, exProg])
      ⟨2, 0, 0, by omega, by omega, rfl⟩)
  refine ⟨hl3, fun i hi t ht => ?_⟩
  rw [show t = 0 by omega]
  match i, hi with
  | 0, _ => simpa [exProg] using hp0
  | 1, _ => simp [exProg]
  | 2, _ => simpa [exProg] using hp2

end AIRLean.Progress
