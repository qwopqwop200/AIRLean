/-!
# Schedule independence of race-free barrier epochs

AIRLean's interpreter executes the threads of a threadgroup one schedule at a time: between
two threadgroup barriers (an *epoch*) it runs the threads one after another. This file proves
the fact that makes that sound:

> If, in an epoch, no address written by one thread is read or written by another thread,
> then **every** interleaving of the threads that runs to completion ends in the same memory
> and the same thread states.

Threads are arbitrary deterministic state machines (`step : σ → Act σ α V`) that read or write
one address per step or halt; the value read may influence everything that follows. Thread ids
are `ι`, addresses `α`, values `V`. Footprints are defined on each thread's *solo* run from the
epoch-start memory `m0` (the thread alone, seeing only its own writes).

Main results
* `final_unique` : two complete interleavings from the same start reach equal memories and
  equal thread states (under `DRF`).
* `final_mem_eq_solo` : in a complete interleaving, an address written by thread `i` holds
  thread `i`'s solo value, and every other address holds its initial value.
-/

namespace AIRLean.Epoch

universe u v
variable {σ α V ι : Type u} [DecidableEq α] [DecidableEq ι]

/-- One step of a thread: read an address (the continuation gets the value), write a value to
an address, or halt. -/
inductive Act (σ α V : Type u) where
  | rd (a : α) (k : V → σ)
  | wr (a : α) (v : V) (next : σ)
  | halt

/-- Point update of a function. -/
def upd {β : Type u} {γ : Type v} [DecidableEq β] (f : β → γ) (b : β) (c : γ) : β → γ :=
  fun x => if x = b then c else f x

@[simp] theorem upd_same {β : Type u} {γ : Type v} [DecidableEq β] (f : β → γ) (b : β) (c : γ) :
    upd f b c b = c := by simp [upd]

@[simp] theorem upd_other {β : Type u} {γ : Type v} [DecidableEq β] (f : β → γ) {b x : β} (c : γ)
    (h : x ≠ b) : upd f b c x = f x := by simp [upd, h]

section Solo
variable (step : σ → Act σ α V)

/-- A thread running alone on its own copy of memory. `none` once it has halted. -/
def soloStep : σ × (α → V) → Option (σ × (α → V))
  | (s, m) =>
    match step s with
    | .rd a k => some (k (m a), m)
    | .wr a v n => some (n, upd m a v)
    | .halt => none

/-- The configuration after `k` solo steps, if the thread has not halted before. -/
def soloN : Nat → σ × (α → V) → Option (σ × (α → V))
  | 0, c => some c
  | k + 1, c => (soloN k c).bind (soloStep step)

/-- `a` is read somewhere in the solo run from `c`. -/
def Reads (c : σ × (α → V)) (a : α) : Prop :=
  ∃ j s m k, soloN step j c = some (s, m) ∧ step s = .rd a k

/-- `a` is written somewhere in the solo run from `c`. -/
def Writes (c : σ × (α → V)) (a : α) : Prop :=
  ∃ j s m v n, soloN step j c = some (s, m) ∧ step s = .wr a v n

theorem soloN_none_succ {k : Nat} {c : σ × (α → V)} (h : soloN step k c = none) :
    soloN step (k + 1) c = none := by
  simp [soloN, h]

theorem soloN_none_le {k k' : Nat} {c : σ × (α → V)} (h : soloN step k c = none) (hk : k ≤ k') :
    soloN step k' c = none := by
  induction hk with
  | refl => exact h
  | step _ ih => exact soloN_none_succ step ih

/-- After a solo step from a halted state, the run is over. -/
theorem soloN_after_halt {k : Nat} {c : σ × (α → V)} {s : σ} {m : α → V}
    (h : soloN step k c = some (s, m)) (hh : step s = .halt) : soloN step (k + 1) c = none := by
  simp [soloN, h, soloStep, hh]

/-- The index at which a solo run halts is unique, and so is the halting configuration. -/
theorem halt_unique {c : σ × (α → V)} {k k' : Nat} {s s' : σ} {m m' : α → V}
    (h : soloN step k c = some (s, m)) (hh : step s = .halt)
    (h' : soloN step k' c = some (s', m')) (hh' : step s' = .halt) : s = s' ∧ m = m' := by
  rcases Nat.lt_trichotomy k k' with hlt | heq | hgt
  · have := soloN_none_le step (soloN_after_halt step h hh) (Nat.succ_le_of_lt hlt)
    rw [h'] at this; cases this
  · subst heq; rw [h] at h'; cases h'; exact ⟨rfl, rfl⟩
  · have := soloN_none_le step (soloN_after_halt step h' hh') (Nat.succ_le_of_lt hgt)
    rw [h] at this; cases this

end Solo

section Interleaving
variable (step : σ → Act σ α V) (ids : List ι)

/-- A configuration of the threadgroup: every thread's local state and the shared memory. -/
abbrev Config (σ α V ι : Type u) := (ι → σ) × (α → V)

/-- One interleaving step: some thread of `ids` performs its next action on shared memory. -/
inductive IStep : Config σ α V ι → Config σ α V ι → Prop
  | rd {S : ι → σ} {m : α → V} {i : ι} {a : α} {k : V → σ} :
      i ∈ ids → step (S i) = .rd a k → IStep (S, m) (upd S i (k (m a)), m)
  | wr {S : ι → σ} {m : α → V} {i : ι} {a : α} {v : V} {n : σ} :
      i ∈ ids → step (S i) = .wr a v n → IStep (S, m) (upd S i n, upd m a v)

/-- Reflexive-transitive closure of `IStep`. -/
inductive Reach : Config σ α V ι → Config σ α V ι → Prop
  | refl (c) : Reach c c
  | tail {c d e} : Reach c d → IStep step ids d e → Reach c e

/-- All threads of `ids` have halted. -/
def Done (c : Config σ α V ι) : Prop := ∀ i ∈ ids, step (c.1 i) = .halt

variable (init : ι → σ) (m0 : α → V)

/-- Data-race freedom of the epoch, on solo footprints from the epoch-start memory. -/
def DRF : Prop :=
  ∀ i ∈ ids, ∀ j ∈ ids, i ≠ j → ∀ a,
    Writes step (init i, m0) a → ¬ Reads step (init j, m0) a ∧ ¬ Writes step (init j, m0) a

/-- The simulation invariant: each thread is somewhere along its solo run, and shared memory
agrees with that thread's solo memory on the thread's whole footprint; addresses that no thread
writes still hold their initial value. -/
def Inv (c : Config σ α V ι) : Prop :=
  (∀ i ∈ ids, ∃ k mi, soloN step k (init i, m0) = some (c.1 i, mi) ∧
      ∀ a, (Reads step (init i, m0) a ∨ Writes step (init i, m0) a) → c.2 a = mi a) ∧
  (∀ a, (∀ i ∈ ids, ¬ Writes step (init i, m0) a) → c.2 a = m0 a)

omit [DecidableEq ι] in
theorem inv_init : Inv step ids init m0 (init, m0) := by
  refine ⟨fun i _ => ⟨0, m0, rfl, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem inv_step (hdrf : DRF step ids init m0) {c d : Config σ α V ι}
    (hc : Inv step ids init m0 c) (hs : IStep step ids c d) : Inv step ids init m0 d := by
  obtain ⟨hloc, hfree⟩ := hc
  cases hs with
  | @rd S m i a k hi hst =>
    obtain ⟨ki, mi, hki, hagree⟩ := hloc i hi
    have hra : Reads step (init i, m0) a := ⟨ki, S i, mi, k, hki, hst⟩
    have hval : m a = mi a := hagree a (Or.inl hra)
    refine ⟨?_, hfree⟩
    intro j hj
    by_cases hji : j = i
    · subst hji
      refine ⟨ki + 1, mi, ?_, hagree⟩
      simp [soloN, hki, soloStep, hst, hval]
    · obtain ⟨kj, mj, hkj, hagj⟩ := hloc j hj
      refine ⟨kj, mj, ?_, hagj⟩
      simpa [upd, hji] using hkj
  | @wr S m i a v n hi hst =>
    obtain ⟨ki, mi, hki, hagree⟩ := hloc i hi
    have hwa : Writes step (init i, m0) a := ⟨ki, S i, mi, v, n, hki, hst⟩
    refine ⟨?_, ?_⟩
    · intro j hj
      by_cases hji : j = i
      · subst hji
        refine ⟨ki + 1, upd mi a v, ?_, ?_⟩
        · simp [soloN, hki, soloStep, hst]
        · intro b hb
          by_cases hba : b = a
          · subst hba; simp
          · show upd m a v b = upd mi a v b
            rw [upd_other _ _ hba, upd_other _ _ hba]; exact hagree b hb
      · obtain ⟨kj, mj, hkj, hagj⟩ := hloc j hj
        refine ⟨kj, mj, ?_, ?_⟩
        · simpa [upd, hji] using hkj
        · intro b hb
          by_cases hba : b = a
          · subst hba
            obtain ⟨hnr, hnw⟩ := hdrf i hi j hj (Ne.symm hji) b hwa
            cases hb with
            | inl h => exact absurd h hnr
            | inr h => exact absurd h hnw
          · show upd m a v b = mj b
            rw [upd_other _ _ hba]; exact hagj b hb
    · intro b hb
      by_cases hba : b = a
      · subst hba; exact absurd hwa (hb i hi)
      · show upd m a v b = m0 b
        rw [upd_other _ _ hba]; exact hfree b hb

theorem inv_reach (hdrf : DRF step ids init m0) {c : Config σ α V ι}
    (h : Reach step ids (init, m0) c) : Inv step ids init m0 c := by
  induction h with
  | refl => exact inv_init step ids init m0
  | tail _ hs ih => exact inv_step step ids init m0 hdrf ih hs

/-- In a complete interleaving, every thread's state is the halting state of its solo run, and
memory at an address written by thread `i` is thread `i`'s final solo value. -/
theorem final_mem_eq_solo (hdrf : DRF step ids init m0) {c : Config σ α V ι}
    (h : Reach step ids (init, m0) c) (hd : Done step ids c) :
    (∀ i ∈ ids, ∃ k mi, soloN step k (init i, m0) = some (c.1 i, mi) ∧
        step (c.1 i) = .halt ∧ ∀ a, Writes step (init i, m0) a → c.2 a = mi a) ∧
    (∀ a, (∀ i ∈ ids, ¬ Writes step (init i, m0) a) → c.2 a = m0 a) := by
  obtain ⟨hloc, hfree⟩ := inv_reach step ids init m0 hdrf h
  refine ⟨fun i hi => ?_, hfree⟩
  obtain ⟨k, mi, hk, hag⟩ := hloc i hi
  exact ⟨k, mi, hk, hd i hi, fun a ha => hag a (Or.inr ha)⟩

/-- **Schedule independence.** Under `DRF`, any two complete interleavings of the epoch end in
the same memory and the same thread states. -/
theorem final_unique (hdrf : DRF step ids init m0) {c d : Config σ α V ι}
    (hc : Reach step ids (init, m0) c) (hcd : Done step ids c)
    (hd : Reach step ids (init, m0) d) (hdd : Done step ids d) :
    (∀ i ∈ ids, c.1 i = d.1 i) ∧ c.2 = d.2 := by
  obtain ⟨hc1, hc2⟩ := final_mem_eq_solo step ids init m0 hdrf hc hcd
  obtain ⟨hd1, hd2⟩ := final_mem_eq_solo step ids init m0 hdrf hd hdd
  refine ⟨fun i hi => ?_, ?_⟩
  · obtain ⟨k, mi, hk, hh, _⟩ := hc1 i hi
    obtain ⟨k', mi', hk', hh', _⟩ := hd1 i hi
    exact (halt_unique step hk hh hk' hh').1
  · funext a
    by_cases hw : ∃ i ∈ ids, Writes step (init i, m0) a
    · obtain ⟨i, hi, hwa⟩ := hw
      obtain ⟨k, mi, hk, hh, hcw⟩ := hc1 i hi
      obtain ⟨k', mi', hk', hh', hdw⟩ := hd1 i hi
      have := (halt_unique step hk hh hk' hh').2
      rw [hcw a hwa, hdw a hwa, this]
    · have hn : ∀ i ∈ ids, ¬ Writes step (init i, m0) a := fun i hi hwa => hw ⟨i, hi, hwa⟩
      rw [hc2 a hn, hd2 a hn]

end Interleaving

end AIRLean.Epoch
