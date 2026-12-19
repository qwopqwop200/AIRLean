import AIRLean.Model.Epoch

/-!
# Atomic read-modify-writes and benign write/write overlaps in one barrier epoch

`Epoch.lean` proves schedule independence of an epoch in which no address written by one
thread is read or written by another (`DRF`). The interpreter (`tests/sem_ref/machine.py`)
accepts two more patterns without reporting a data race:

* **atomic RMWs** (`Machine.atomic_access` records them with `atomic=True`; `Machine.rec`
  skips every pair of accesses that are both atomic);
* **write/write overlaps whose values agree**: `Machine._conflict` classifies two plain writes
  of identical bytes as a benign same-value overlap, and `Machine.flush_ww` classifies a
  write/write conflict at the end of the epoch as benign when every writer's *last* value is
  identical.

This file extends the thread model of `Epoch` with an atomic step `rmw a f k` (atomically
replace `m a` by `f (m a)` and continue with `k (old value)`) and proves that every address of
the epoch falling into one of three classes is enough for schedule independence:

* `Excl a` -- the `DRF` condition: an address modified (written or RMW'd) by one thread is
  not touched by any other thread;
* `AtomicOK a` -- every access to `a` is an atomic RMW, the updates pairwise commute (e.g. all
  are `fun x => x ⊕ c` for one commutative and associative `⊕`: add, min, max, and, or, xor;
  see `atomicOK_of_op`), and **the value an RMW returns is not used** (its continuation is
  constant);
* `LastSame a` -- nobody reads or RMWs `a`, and every thread that writes `a` ends the epoch
  with the same last value (`flush_ww`); `lastSame_of_same_value` derives it from "every write
  to `a` stores the same value" (`_conflict`'s same-value rule).

## Main results
* `atomic_final_unique` -- under `Safe` (every address is in one of the classes), all
  complete interleavings of the epoch end in the same memory and the same thread states.
* `rmw_old_values_differ` -- the *returned* old values of RMWs are schedule dependent: two
  threads doing `atomic_fetch_add(&x, 1)` end with the same `x` but receive `0`/`1` or `1`/`0`
  depending on the schedule. This is why `AtomicOK` requires the continuation to ignore them.

Footprints are taken on each thread's *solo* run from the epoch-start memory, as in `Epoch`.
The solo state carries an *effect map* `g : α → V → V`: `g a` is the composition of the
thread's own updates of `a` so far (a write of `v` is the constant function `v`), so the
thread's view of `a` is `g a (m0 a)`.
-/

namespace AIRLean.Atomics
open AIRLean.Epoch (upd upd_same upd_other)

/-- `l` without repeated elements. -/
def dedup {β : Type _} [DecidableEq β] : List β → List β
  | [] => []
  | a :: l => if a ∈ l then dedup l else a :: dedup l

theorem mem_dedup {β : Type _} [DecidableEq β] {a : β} : ∀ {l : List β}, a ∈ dedup l ↔ a ∈ l
  | [] => by simp [dedup]
  | b :: l => by
    by_cases h : b ∈ l
    · simp only [dedup, h, ite_true, mem_dedup, List.mem_cons]
      exact ⟨Or.inr, fun h' => h'.elim (fun e => e ▸ h) id⟩
    · simp [dedup, h, mem_dedup]

theorem nodup_dedup {β : Type _} [DecidableEq β] : ∀ (l : List β), (dedup l).Nodup
  | [] => List.nodup_nil
  | b :: l => by
    by_cases h : b ∈ l
    · simp only [dedup, h, ite_true]; exact nodup_dedup l
    · simp only [dedup, h, ite_false]
      exact List.nodup_cons.mpr ⟨fun h' => h (mem_dedup.mp h'), nodup_dedup l⟩


set_option linter.unusedSectionVars false

universe u
variable {σ α V ι : Type u} [DecidableEq α] [DecidableEq ι]

/-- One step of a thread: plain read, plain write, atomic read-modify-write (store `f old`,
continue with `k old`), or halt. -/
inductive AAct (σ α V : Type u) where
  | rd (a : α) (k : V → σ)
  | wr (a : α) (v : V) (next : σ)
  | rmw (a : α) (f : V → V) (k : V → σ)
  | halt

/-! ## Solo runs with effect maps -/

section Solo
variable (step : σ → AAct σ α V) (m0 : α → V)

/-- One solo step on (state, effect map). -/
def soloStep : σ × (α → V → V) → Option (σ × (α → V → V))
  | (s, g) =>
    match step s with
    | .rd a k => some (k (g a (m0 a)), g)
    | .wr a v n => some (n, upd g a (fun _ => v))
    | .rmw a f k => some (k (g a (m0 a)), upd g a (f ∘ g a))
    | .halt => none

/-- The solo run of a thread from state `s0`, after `j` steps. -/
def run (s0 : σ) : Nat → Option (σ × (α → V → V))
  | 0 => some (s0, fun _ => id)
  | j + 1 => (run s0 j).bind (soloStep step m0)

def Reads (s0 : σ) (a : α) : Prop :=
  ∃ j s g k, run step m0 s0 j = some (s, g) ∧ step s = .rd a k
def Writes (s0 : σ) (a : α) : Prop :=
  ∃ j s g v n, run step m0 s0 j = some (s, g) ∧ step s = .wr a v n
def Rmws (s0 : σ) (a : α) : Prop :=
  ∃ j s g f k, run step m0 s0 j = some (s, g) ∧ step s = .rmw a f k
/-- Modifies `a` (plain write or RMW). -/
def Mods (s0 : σ) (a : α) : Prop := Writes step m0 s0 a ∨ Rmws step m0 s0 a
/-- Accesses `a` in any way. -/
def Touch (s0 : σ) (a : α) : Prop := Reads step m0 s0 a ∨ Mods step m0 s0 a
/-- The solo run plainly writes `a` within its first `K` steps. -/
def WroteBy (s0 : σ) (K : Nat) (a : α) : Prop :=
  ∃ j < K, ∃ s g v n, run step m0 s0 j = some (s, g) ∧ step s = .wr a v n

variable {step m0}

theorem run_succ_some {s0 : σ} {j : Nat} {s s' : σ} {g g' : α → V → V}
    (h : run step m0 s0 j = some (s, g)) (h' : soloStep step m0 (s, g) = some (s', g')) :
    run step m0 s0 (j + 1) = some (s', g') := by
  simp [run, h, h']

theorem run_succ_inv {s0 : σ} {j : Nat} {s : σ} {g : α → V → V}
    (h : run step m0 s0 (j + 1) = some (s, g)) :
    ∃ s' g', run step m0 s0 j = some (s', g') ∧ soloStep step m0 (s', g') = some (s, g) := by
  simp only [run] at h
  cases hj : run step m0 s0 j with
  | none => rw [hj] at h; cases h
  | some p => rw [hj] at h; exact ⟨p.1, p.2, rfl, h⟩

theorem run_none_le {s0 : σ} {k k' : Nat} (h : run step m0 s0 k = none) (hk : k ≤ k') :
    run step m0 s0 k' = none := by
  induction hk with
  | refl => exact h
  | step _ ih => simp [run, ih]

theorem run_halt {s0 : σ} {k : Nat} {s : σ} {g : α → V → V}
    (h : run step m0 s0 k = some (s, g)) (hh : step s = .halt) :
    run step m0 s0 (k + 1) = none := by
  simp [run, h, soloStep, hh]

theorem halt_unique {s0 : σ} {k k' : Nat} {s s' : σ} {g g' : α → V → V}
    (h : run step m0 s0 k = some (s, g)) (hh : step s = .halt)
    (h' : run step m0 s0 k' = some (s', g')) (hh' : step s' = .halt) :
    k = k' ∧ s = s' ∧ g = g' := by
  rcases Nat.lt_trichotomy k k' with hlt | heq | hgt
  · have := run_none_le (run_halt h hh) (Nat.succ_le_of_lt hlt)
    rw [h'] at this; cases this
  · subst heq; rw [h] at h'; cases h'; exact ⟨rfl, rfl, rfl⟩
  · have := run_none_le (run_halt h' hh') (Nat.succ_le_of_lt hgt)
    rw [h] at this; cases this

/-- The effect map of an address the thread never modifies stays the identity. -/
theorem eff_id {s0 : σ} {a : α} (hw : ¬ Writes step m0 s0 a) (hr : ¬ Rmws step m0 s0 a) :
    ∀ {j : Nat} {s : σ} {g : α → V → V}, run step m0 s0 j = some (s, g) → g a = id := by
  intro j
  induction j with
  | zero => intro s g h; simp [run] at h; rw [← h.2]
  | succ j ih =>
    intro s g h
    obtain ⟨s', g', hj, hst⟩ := run_succ_inv h
    simp only [soloStep] at hst
    cases hs : step s' with
    | rd b k => rw [hs] at hst; cases hst; exact ih hj
    | wr b v n =>
      rw [hs] at hst; cases hst
      have hne : a ≠ b := fun he => hw ⟨j, s', g', v, _, hj, he ▸ hs⟩
      rw [upd_other _ _ hne]; exact ih hj
    | rmw b f k =>
      rw [hs] at hst; cases hst
      have hne : a ≠ b := fun he => hr ⟨j, s', g', f, k, hj, he ▸ hs⟩
      rw [upd_other _ _ hne]; exact ih hj
    | halt => rw [hs] at hst; cases hst

theorem wroteBy_succ {s0 : σ} {j : Nat} {s : σ} {g : α → V → V} {a : α}
    (hj : run step m0 s0 j = some (s, g)) :
    WroteBy step m0 s0 (j + 1) a ↔ WroteBy step m0 s0 j a ∨ ∃ v n, step s = .wr a v n := by
  constructor
  · rintro ⟨j', hj', s', g', v, n, hr, hs⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt | heq
    · exact Or.inl ⟨j', hlt, s', g', v, n, hr, hs⟩
    · subst heq; rw [hj] at hr; cases hr; exact Or.inr ⟨v, n, hs⟩
  · rintro (⟨j', hj', s', g', v, n, hr, hs⟩ | ⟨v, n, hs⟩)
    · exact ⟨j', Nat.lt_succ_of_lt hj', s', g', v, n, hr, hs⟩
    · exact ⟨j, Nat.lt_succ_self j, s, g, v, n, hj, hs⟩

theorem wroteBy_writes {s0 : σ} {K : Nat} {a : α} (h : WroteBy step m0 s0 K a) :
    Writes step m0 s0 a := by
  obtain ⟨j, _, s, g, v, n, hr, hs⟩ := h
  exact ⟨j, s, g, v, n, hr, hs⟩

/-- A thread that has halted after `K` steps has done all its writes within those steps. -/
theorem wroteBy_of_halt {s0 : σ} {K : Nat} {s : σ} {g : α → V → V} {a : α}
    (h : run step m0 s0 K = some (s, g)) (hh : step s = .halt) (hw : Writes step m0 s0 a) :
    WroteBy step m0 s0 K a := by
  obtain ⟨j, s', g', v, n, hr, hs⟩ := hw
  rcases Nat.lt_trichotomy j K with hlt | heq | hgt
  · exact ⟨j, hlt, s', g', v, n, hr, hs⟩
  · subst heq; rw [h] at hr; cases hr; rw [hh] at hs; cases hs
  · have := run_none_le (run_halt h hh) (Nat.succ_le_of_lt hgt)
    rw [hr] at this; cases this

end Solo

/-! ## Composition of the threads' effects on one address -/

/-- `compAll F l = F l₀ ∘ F l₁ ∘ ⋯`. -/
def compAll (F : ι → V → V) : List ι → V → V
  | [] => id
  | j :: l => F j ∘ compAll F l

theorem compAll_congr {F F' : ι → V → V} :
    ∀ {l : List ι}, (∀ j ∈ l, F j = F' j) → compAll F l = compAll F' l
  | [], _ => rfl
  | j :: l, h => by
    simp only [compAll]
    rw [h j (by simp), compAll_congr (fun x hx => h x (by simp [hx]))]

/-- Adding an update `f` to one thread's effect adds it to the composition, provided `f`
commutes with every thread's effect. -/
theorem compAll_upd {F : ι → V → V} {i : ι} {f : V → V} :
    ∀ {l : List ι}, l.Nodup → i ∈ l → (∀ j ∈ l, ∀ x, f (F j x) = F j (f x)) →
      compAll (upd F i (f ∘ F i)) l = f ∘ compAll F l
  | [], _, hi, _ => by simp at hi
  | j :: l, hnd, hi, hc => by
    rw [List.nodup_cons] at hnd
    simp only [compAll]
    by_cases hji : j = i
    · subst hji
      have hl : compAll (upd F j (f ∘ F j)) l = compAll F l := by
        apply compAll_congr
        intro x hx
        have : x ≠ j := fun he => hnd.1 (he ▸ hx)
        rw [upd_other _ _ this]
      rw [hl, upd_same]; rfl
    · have hil : i ∈ l := by
        rcases List.mem_cons.mp hi with h | h
        · exact absurd h.symm hji
        · exact h
      rw [compAll_upd hnd.2 hil (fun x hx => hc x (by simp [hx])), upd_other _ _ hji]
      funext x
      simp only [Function.comp]
      exact (hc j (by simp) _).symm

/-! ## Interleavings and the three classes of addresses -/

section Interleaving
variable (step : σ → AAct σ α V) (ids : List ι) (init : ι → σ) (m0 : α → V)

abbrev Config (σ α V ι : Type u) := (ι → σ) × (α → V)

/-- One interleaving step. An RMW is one indivisible step (sequential consistency inside the
threadgroup). -/
inductive IStep : Config σ α V ι → Config σ α V ι → Prop
  | rd {S : ι → σ} {m : α → V} {i : ι} {a : α} {k : V → σ} :
      i ∈ ids → step (S i) = .rd a k → IStep (S, m) (upd S i (k (m a)), m)
  | wr {S : ι → σ} {m : α → V} {i : ι} {a : α} {v : V} {n : σ} :
      i ∈ ids → step (S i) = .wr a v n → IStep (S, m) (upd S i n, upd m a v)
  | rmw {S : ι → σ} {m : α → V} {i : ι} {a : α} {f : V → V} {k : V → σ} :
      i ∈ ids → step (S i) = .rmw a f k → IStep (S, m) (upd S i (k (m a)), upd m a (f (m a)))

inductive Reach : Config σ α V ι → Config σ α V ι → Prop
  | refl (c) : Reach c c
  | tail {c d e} : Reach c d → IStep step ids d e → Reach c e

def Done (c : Config σ α V ι) : Prop := ∀ i ∈ ids, step (c.1 i) = .halt

/-- An update function used by some RMW of some thread on `a`. -/
def Upd (a : α) (f : V → V) : Prop :=
  ∃ i ∈ ids, ∃ j s g k, run step m0 (init i) j = some (s, g) ∧ step s = .rmw a f k

/-- Class 1 (`DRF`): an address modified by one thread is not touched by another. -/
def Excl (a : α) : Prop :=
  ∀ i ∈ ids, ∀ j ∈ ids, i ≠ j → Mods step m0 (init i) a → ¬ Touch step m0 (init j) a

/-- Class 2: only atomic RMWs, pairwise commuting updates, returned values unused. -/
def AtomicOK (a : α) : Prop :=
  (∀ i ∈ ids, ¬ Reads step m0 (init i) a ∧ ¬ Writes step m0 (init i) a) ∧
  (∀ i ∈ ids, ∀ j s g f k, run step m0 (init i) j = some (s, g) → step s = .rmw a f k →
    ∀ x y, k x = k y) ∧
  (∀ f f', Upd step ids init m0 a f → Upd step ids init m0 a f' → ∀ x, f (f' x) = f' (f x))

/-- Class 3: only plain writes, and every writer's last value is the same `v`. -/
def LastSame (a : α) : Prop :=
  (∀ i ∈ ids, ¬ Reads step m0 (init i) a ∧ ¬ Rmws step m0 (init i) a) ∧
  ∃ v, ∀ i ∈ ids, Writes step m0 (init i) a →
    ∀ j s g, run step m0 (init i) j = some (s, g) → step s = .halt → g a (m0 a) = v

/-- The interpreter's acceptance condition for one epoch, address by address. -/
def Safe : Prop :=
  ∀ a, Excl step ids init m0 a ∨ AtomicOK step ids init m0 a ∨ LastSame step ids init m0 a

/-- Simulation invariant, with explicit progress counters `K` and effect maps `G`. -/
structure InvKG (K : ι → Nat) (G : ι → α → V → V) (c : Config σ α V ι) : Prop where
  run : ∀ i ∈ ids, run step m0 (init i) (K i) = some (c.1 i, G i)
  free : ∀ a, (∀ i ∈ ids, ¬ Mods step m0 (init i) a) → c.2 a = m0 a
  excl : ∀ a, Excl step ids init m0 a → ∀ i ∈ ids, Mods step m0 (init i) a →
    c.2 a = G i a (m0 a)
  atom : ∀ a, AtomicOK step ids init m0 a →
    c.2 a = compAll (fun j => G j a) (dedup ids) (m0 a) ∧
    ∀ j ∈ ids, ∀ f, Upd step ids init m0 a f → ∀ x, f (G j a x) = G j a (f x)
  last : ∀ a, LastSame step ids init m0 a →
    ((∀ j ∈ ids, ¬ WroteBy step m0 (init j) (K j) a) → c.2 a = m0 a) ∧
    ((∃ j ∈ ids, WroteBy step m0 (init j) (K j) a) →
      ∃ j ∈ ids, WroteBy step m0 (init j) (K j) a ∧ c.2 a = G j a (m0 a))

def Inv (c : Config σ α V ι) : Prop := ∃ K G, InvKG step ids init m0 K G c

variable {step ids init m0}

theorem inv_init : Inv step ids init m0 (init, m0) := by
  refine ⟨fun _ => 0, fun _ _ => id, ⟨fun i _ => rfl, fun _ _ => rfl, ?_, ?_, ?_⟩⟩
  · intro a _ i hi hm
    rfl
  · intro a _
    refine ⟨?_, fun _ _ _ _ _ => rfl⟩
    have : compAll (fun (_ : ι) => (id : V → V)) (dedup ids) = id := by
      generalize (dedup ids) = l
      induction l with
      | nil => rfl
      | cons j l ih => simp [compAll, ih]
    simp [this]
  · intro a _
    refine ⟨fun _ => rfl, ?_⟩
    rintro ⟨j, _, j', hj', _⟩
    exact absurd hj' (Nat.not_lt_zero _)

/-- Effect maps after thread `i` changes its own effect at `a` leave other addresses alone. -/
theorem upd_eff_other {G : ι → α → V → V} {i j : ι} {a b : α} {e : V → V} (h : b ≠ a) :
    upd G i (upd (G i) a e) j b = G j b := by
  by_cases hji : j = i
  · subst hji; rw [upd_same, upd_other _ _ h]
  · rw [upd_other _ _ hji]

theorem upd_K_wrote {K : ι → Nat} {i : ι} {s : σ} {g : α → V → V} {b : α}
    (hrun : run step m0 (init i) (K i) = some (s, g)) (hnw : ∀ v n, step s ≠ .wr b v n) (j : ι) :
    WroteBy step m0 (init j) (upd K i (K i + 1) j) b ↔ WroteBy step m0 (init j) (K j) b := by
  by_cases hji : j = i
  · subst hji
    rw [upd_same, wroteBy_succ hrun]
    constructor
    · rintro (h | ⟨v, n, h⟩)
      · exact h
      · exact absurd h (hnw v n)
    · exact Or.inl
  · rw [upd_other _ _ hji]

/-- The `last` clause at an address `b` the step does not change. -/
theorem last_frame {K : ι → Nat} {G G' : ι → α → V → V} {m m' : α → V} {i : ι} {s : σ}
    {g : α → V → V} {b : α} (hrun : run step m0 (init i) (K i) = some (s, g))
    (hnw : ∀ v n, step s ≠ .wr b v n) (hm : m' b = m b) (hG : ∀ j, G' j b = G j b)
    (h : ((∀ j ∈ ids, ¬ WroteBy step m0 (init j) (K j) b) → m b = m0 b) ∧
      ((∃ j ∈ ids, WroteBy step m0 (init j) (K j) b) →
        ∃ j ∈ ids, WroteBy step m0 (init j) (K j) b ∧ m b = G j b (m0 b))) :
    ((∀ j ∈ ids, ¬ WroteBy step m0 (init j) (upd K i (K i + 1) j) b) → m' b = m0 b) ∧
      ((∃ j ∈ ids, WroteBy step m0 (init j) (upd K i (K i + 1) j) b) →
        ∃ j ∈ ids, WroteBy step m0 (init j) (upd K i (K i + 1) j) b ∧
          m' b = G' j b (m0 b)) := by
  simp only [upd_K_wrote hrun hnw]
  refine ⟨fun hn => hm ▸ h.1 hn, fun he => ?_⟩
  obtain ⟨j, hj, hw, hv⟩ := h.2 he
  exact ⟨j, hj, hw, by rw [hm, hv, hG]⟩

theorem inv_step (hsafe : Safe step ids init m0) {c d : Config σ α V ι}
    (hc : Inv step ids init m0 c) (hs : IStep step ids c d) : Inv step ids init m0 d := by
  obtain ⟨K, G, hI⟩ := hc
  cases hs with
  | @rd S m i a k hi hst =>
    have hrun := hI.run i hi
    have hra : Reads step m0 (init i) a := ⟨K i, S i, G i, k, hrun, hst⟩
    -- the value read is the thread's solo value
    have hval : m a = G i a (m0 a) := by
      rcases hsafe a with hx | hx | hx
      · by_cases hm : ∃ j ∈ ids, Mods step m0 (init j) a
        · obtain ⟨j, hj, hmj⟩ := hm
          by_cases hji : j = i
          · subst hji; exact hI.excl a hx j hj hmj
          · exact absurd (Or.inl hra) (hx j hj i hi hji hmj)
        · have hn : ∀ j ∈ ids, ¬ Mods step m0 (init j) a := fun j hj h => hm ⟨j, hj, h⟩
          have hmi := hn i hi
          rw [show m a = m0 a from hI.free a hn, eff_id (fun h => hmi (Or.inl h)) (fun h => hmi (Or.inr h)) hrun]
          rfl
      · exact absurd hra (hx.1 i hi).1
      · exact absurd hra (hx.1 i hi).1
    refine ⟨upd K i (K i + 1), G, ⟨?_, hI.free, hI.excl, hI.atom, ?_⟩⟩
    · intro j hj
      by_cases hji : j = i
      · subst hji
        simp only [upd_same]
        refine run_succ_some hrun ?_
        simp [soloStep, hst, hval]
      · simp only [upd_other _ _ hji]; exact hI.run j hj
    · intro b hb
      exact last_frame hrun (by intro v n h; rw [hst] at h; cases h) rfl (fun _ => rfl)
        (hI.last b hb)
  | @wr S m i a v n hi hst =>
    have hrun := hI.run i hi
    have hwa : Writes step m0 (init i) a := ⟨K i, S i, G i, v, n, hrun, hst⟩
    refine ⟨upd K i (K i + 1), upd G i (upd (G i) a (fun _ => v)), ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · intro j hj
      by_cases hji : j = i
      · subst hji
        simp only [upd_same]
        exact run_succ_some hrun (by simp [soloStep, hst])
      · simp only [upd_other _ _ hji]; exact hI.run j hj
    · intro b hb
      by_cases hba : b = a
      · subst hba; exact absurd (Or.inl hwa) (hb i hi)
      · show upd m a v b = m0 b
        rw [upd_other _ _ hba]; exact hI.free b hb
    · intro b hb j hj hmj
      by_cases hba : b = a
      · subst hba
        have hji : j = i := by
          refine Classical.byContradiction fun hji => ?_
          exact hb i hi j hj (Ne.symm hji) (Or.inl hwa) (Or.inr hmj)
        subst hji
        show upd m b v b = _
        simp
      · show upd m a v b = _
        rw [upd_other _ _ hba, upd_eff_other hba]; exact hI.excl b hb j hj hmj
    · intro b hb
      by_cases hba : b = a
      · subst hba; exact absurd hwa (hb.1 i hi).2
      · obtain ⟨h1, h2⟩ := hI.atom b hb
        dsimp only at h1
        refine ⟨?_, fun j hj f hf x => ?_⟩
        · show upd m a v b = _
          rw [upd_other _ _ hba, h1]
          simp only [upd_eff_other hba]
        · rw [upd_eff_other hba]; exact h2 j hj f hf x
    · intro b hb
      by_cases hba : b = a
      · subst hba
        refine ⟨fun hn => absurd ?_ (hn i hi), fun _ => ⟨i, hi, ?_, ?_⟩⟩
        · rw [upd_same, wroteBy_succ hrun]; exact Or.inr ⟨v, n, hst⟩
        · rw [upd_same, wroteBy_succ hrun]; exact Or.inr ⟨v, n, hst⟩
        · show upd m b v b = _
          simp
      · exact last_frame hrun (by intro v' n' h; rw [hst] at h; cases h; exact hba rfl)
          (upd_other _ _ hba) (fun j => upd_eff_other hba) (hI.last b hb)
  | @rmw S m i a f k hi hst =>
    have hrun := hI.run i hi
    have hua : Rmws step m0 (init i) a := ⟨K i, S i, G i, f, k, hrun, hst⟩
    have hupd : Upd step ids init m0 a f := ⟨i, hi, K i, S i, G i, k, hrun, hst⟩
    -- the continuation sees the solo value, or ignores it
    have hk : k (m a) = k (G i a (m0 a)) := by
      rcases hsafe a with hx | hx | hx
      · rw [show m a = G i a (m0 a) from hI.excl a hx i hi (Or.inr hua)]
      · exact hx.2.1 i hi _ _ _ _ _ hrun hst _ _
      · exact absurd hua (hx.1 i hi).2
    refine ⟨upd K i (K i + 1), upd G i (upd (G i) a (f ∘ G i a)), ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · intro j hj
      by_cases hji : j = i
      · subst hji
        simp only [upd_same]
        exact run_succ_some hrun (by simp [soloStep, hst, hk])
      · simp only [upd_other _ _ hji]; exact hI.run j hj
    · intro b hb
      by_cases hba : b = a
      · subst hba; exact absurd (Or.inr hua) (hb i hi)
      · show upd m a _ b = m0 b
        rw [upd_other _ _ hba]; exact hI.free b hb
    · intro b hb j hj hmj
      by_cases hba : b = a
      · subst hba
        have hji : j = i := by
          refine Classical.byContradiction fun hji => ?_
          exact hb i hi j hj (Ne.symm hji) (Or.inr hua) (Or.inr hmj)
        subst hji
        show upd m b _ b = _
        simp [show m b = G j b (m0 b) from hI.excl b hb j hj hmj]
      · show upd m a _ b = _
        rw [upd_other _ _ hba, upd_eff_other hba]; exact hI.excl b hb j hj hmj
    · intro b hb
      obtain ⟨h1, h2⟩ := hI.atom b hb
      dsimp only at h1
      by_cases hba : b = a
      · subst hba
        refine ⟨?_, fun j hj f' hf' x => ?_⟩
        · show upd m b _ b = _
          rw [upd_same, h1]
          have hfun : (fun j => upd G i (upd (G i) b (f ∘ G i b)) j b) =
              upd (fun j => G j b) i (f ∘ G i b) := by
            funext j
            by_cases hji : j = i
            · subst hji; simp
            · simp [upd_other _ _ hji]
          rw [hfun, compAll_upd (nodup_dedup ids) (mem_dedup.mpr hi)
            (fun j hj x => h2 j (mem_dedup.mp hj) f hupd x)]
          rfl
        · by_cases hji : j = i
          · subst hji
            simp only [upd_same, Function.comp]
            rw [hb.2.2 f' f hf' hupd, h2 j hj f' hf' x]
          · rw [upd_other _ _ hji]; exact h2 j hj f' hf' x
      · refine ⟨?_, fun j hj f' hf' x => ?_⟩
        · show upd m a _ b = _
          rw [upd_other _ _ hba, h1]
          simp only [upd_eff_other hba]
        · rw [upd_eff_other hba]; exact h2 j hj f' hf' x
    · intro b hb
      by_cases hba : b = a
      · subst hba; exact absurd hua (hb.1 i hi).2
      · exact last_frame hrun (by intro v' n' h; rw [hst] at h; cases h)
          (upd_other _ _ hba) (fun j => upd_eff_other hba) (hI.last b hb)

theorem inv_reach (hsafe : Safe step ids init m0) {c : Config σ α V ι}
    (h : Reach step ids (init, m0) c) : Inv step ids init m0 c := by
  induction h with
  | refl => exact inv_init
  | tail _ hs ih => exact inv_step hsafe ih hs

/-- **Schedule independence with atomics and benign write/write overlaps.** If every address
of the epoch is exclusive (`DRF`), atomic-only with commuting updates whose results are unused,
or written only with a common last value, then any two complete interleavings of the epoch end
in the same memory and the same thread states. -/
theorem atomic_final_unique (hsafe : Safe step ids init m0) {c d : Config σ α V ι}
    (hc : Reach step ids (init, m0) c) (hcd : Done step ids c)
    (hd : Reach step ids (init, m0) d) (hdd : Done step ids d) :
    (∀ i ∈ ids, c.1 i = d.1 i) ∧ c.2 = d.2 := by
  obtain ⟨K, G, hI⟩ := inv_reach hsafe hc
  obtain ⟨K', G', hJ⟩ := inv_reach hsafe hd
  have hfin : ∀ i ∈ ids, K i = K' i ∧ c.1 i = d.1 i ∧ G i = G' i := fun i hi =>
    halt_unique (hI.run i hi) (hcd i hi) (hJ.run i hi) (hdd i hi)
  refine ⟨fun i hi => (hfin i hi).2.1, ?_⟩
  funext a
  by_cases hm : ∃ i ∈ ids, Mods step m0 (init i) a
  · obtain ⟨i, hi, hmi⟩ := hm
    rcases hsafe a with hx | hx | hx
    · rw [hI.excl a hx i hi hmi, hJ.excl a hx i hi hmi, (hfin i hi).2.2]
    · rw [(hI.atom a hx).1, (hJ.atom a hx).1,
        compAll_congr (fun j hj => by rw [(hfin j (mem_dedup.mp hj)).2.2])]
    · obtain ⟨_, v, hv⟩ := id hx
      have hwi : Writes step m0 (init i) a :=
        hmi.elim id (fun h => absurd h (hx.1 i hi).2)
      have key : ∀ (K : ι → Nat) (G : ι → α → V → V) (e : Config σ α V ι),
          InvKG step ids init m0 K G e → Done step ids e → e.2 a = v := by
        intro K G e hE hed
        obtain ⟨j, hj, hwj, he⟩ := (hE.last a hx).2
          ⟨i, hi, wroteBy_of_halt (hE.run i hi) (hed i hi) hwi⟩
        rw [he]
        exact hv j hj (wroteBy_writes hwj) _ _ _ (hE.run j hj) (hed j hj)
      rw [key K G c hI hcd, key K' G' d hJ hdd]
  · have hn : ∀ i ∈ ids, ¬ Mods step m0 (init i) a := fun i hi h => hm ⟨i, hi, h⟩
    rw [hI.free a hn, hJ.free a hn]

/-! ## Sufficient conditions for the classes -/

/-- The interpreter's same-value rule: if nobody reads or RMWs `a` and every plain write to
`a` stores the same value `v`, then `a` is in class `LastSame`. -/
theorem lastSame_of_same_value {a : α} {v : V}
    (hnr : ∀ i ∈ ids, ¬ Reads step m0 (init i) a ∧ ¬ Rmws step m0 (init i) a)
    (hv : ∀ i ∈ ids, ∀ j s g v' n, run step m0 (init i) j = some (s, g) →
      step s = .wr a v' n → v' = v) :
    LastSame step ids init m0 a := by
  refine ⟨hnr, v, fun i hi hw j s g hj hh => ?_⟩
  -- along the solo run, `g a` is `const v` as soon as the thread has written `a`
  have inv : ∀ {j : Nat} {s : σ} {g : α → V → V}, run step m0 (init i) j = some (s, g) →
      WroteBy step m0 (init i) j a → g a = fun _ => v := by
    intro j
    induction j with
    | zero => intro s g _ h; obtain ⟨j, hj, _⟩ := h; exact absurd hj (Nat.not_lt_zero _)
    | succ j ih =>
      intro s g h hwb
      obtain ⟨s', g', hj', hst⟩ := run_succ_inv h
      rw [wroteBy_succ hj'] at hwb
      simp only [soloStep] at hst
      cases hs : step s' with
      | rd b k =>
        rw [hs] at hst; cases hst
        rcases hwb with hwb | ⟨_, _, h⟩
        · exact ih hj' hwb
        · rw [hs] at h; cases h
      | wr b v' n =>
        rw [hs] at hst; cases hst
        by_cases hba : a = b
        · subst hba; rw [upd_same, hv i hi _ _ _ _ _ hj' hs]
        · rw [upd_other _ _ hba]
          rcases hwb with hwb | ⟨_, _, h⟩
          · exact ih hj' hwb
          · rw [hs] at h; cases h; exact absurd rfl hba
      | rmw b f k =>
        rw [hs] at hst; cases hst
        have hba : a ≠ b := fun he => (hnr i hi).2 ⟨j, s', g', f, k, hj', he ▸ hs⟩
        rw [upd_other _ _ hba]
        rcases hwb with hwb | ⟨_, _, h⟩
        · exact ih hj' hwb
        · rw [hs] at h; cases h
      | halt => rw [hs] at hst; cases hst
  rw [inv hj (wroteBy_of_halt hj hh hw)]

/-- Updates `x ↦ x ⊕ c` and `x ↦ x ⊕ c'` commute for a commutative, associative `⊕`. -/
theorem op_upd_comm (op : V → V → V) (hcomm : ∀ x y, op x y = op y x)
    (hassoc : ∀ x y z, op (op x y) z = op x (op y z)) (c c' x : V) :
    op (op x c') c = op (op x c) c' := by
  rw [hassoc, hcomm c' c, ← hassoc]

/-- Atomic-only addresses updated with one commutative and associative operation (Metal's
`atomic_fetch_add/min/max/and/or/xor`) whose returned values are unused are in class
`AtomicOK`. -/
theorem atomicOK_of_op {a : α} (op : V → V → V) (hcomm : ∀ x y, op x y = op y x)
    (hassoc : ∀ x y z, op (op x y) z = op x (op y z))
    (hnrw : ∀ i ∈ ids, ¬ Reads step m0 (init i) a ∧ ¬ Writes step m0 (init i) a)
    (hk : ∀ i ∈ ids, ∀ j s g f k, run step m0 (init i) j = some (s, g) → step s = .rmw a f k →
      ∀ x y, k x = k y)
    (hop : ∀ f, Upd step ids init m0 a f → ∃ c, f = fun x => op x c) :
    AtomicOK step ids init m0 a := by
  refine ⟨hnrw, hk, fun f f' hf hf' x => ?_⟩
  obtain ⟨c, rfl⟩ := hop f hf
  obtain ⟨c', rfl⟩ := hop f' hf'
  exact op_upd_comm op hcomm hassoc c c' x

end Interleaving

/-! ## Metal's integer atomic operations are commutative and associative -/

/-- The integer RMW operations of Metal on 32-bit words (`atomic_fetch_*_explicit`). -/
inductive AOp where
  | add | and | or | xor | umin | umax | smin | smax

/-- `x ⊕ y` for each operation (wrapping add; unsigned and signed min/max). -/
def AOp.eval : AOp → BitVec 32 → BitVec 32 → BitVec 32
  | .add, x, y => x + y
  | .and, x, y => x &&& y
  | .or, x, y => x ||| y
  | .xor, x, y => x ^^^ y
  | .umin, x, y => if x.toNat ≤ y.toNat then x else y
  | .umax, x, y => if x.toNat ≤ y.toNat then y else x
  | .smin, x, y => if x.toInt ≤ y.toInt then x else y
  | .smax, x, y => if x.toInt ≤ y.toInt then y else x

theorem AOp.comm (o : AOp) (x y : BitVec 32) : o.eval x y = o.eval y x := by
  cases o <;> simp only [AOp.eval]
  · exact BitVec.add_comm x y
  · exact BitVec.and_comm x y
  · exact BitVec.or_comm x y
  · exact BitVec.xor_comm x y
  all_goals
    by_cases h1 : x.toNat ≤ y.toNat <;> by_cases h2 : y.toNat ≤ x.toNat <;>
    by_cases h3 : x.toInt ≤ y.toInt <;> by_cases h4 : y.toInt ≤ x.toInt <;>
    simp only [h1, h2, h3, h4, ite_true, ite_false] <;> first
      | rfl
      | (apply BitVec.eq_of_toNat_eq; omega)
      | (apply BitVec.eq_of_toInt_eq; omega)

theorem AOp.assoc (o : AOp) (x y z : BitVec 32) :
    o.eval (o.eval x y) z = o.eval x (o.eval y z) := by
  cases o <;> simp only [AOp.eval]
  · exact BitVec.add_assoc x y z
  · exact BitVec.and_assoc x y z
  · exact BitVec.or_assoc x y z
  · exact BitVec.xor_assoc x y z
  all_goals first
    | (by_cases h1 : x.toNat ≤ y.toNat <;> by_cases h2 : y.toNat ≤ z.toNat <;>
        by_cases h3 : x.toNat ≤ z.toNat <;> simp only [h1, h2, h3, ite_true, ite_false] <;>
        first | rfl | (apply BitVec.eq_of_toNat_eq; omega); done)
    | (by_cases h1 : x.toInt ≤ y.toInt <;> by_cases h2 : y.toInt ≤ z.toInt <;>
        by_cases h3 : x.toInt ≤ z.toInt <;> simp only [h1, h2, h3, ite_true, ite_false] <;>
        first | rfl | (apply BitVec.eq_of_toInt_eq; omega); done)

/-! ## The returned old values are schedule dependent -/

namespace Example

/-- A thread does `old := atomic_fetch_add(&x, 1)` and halts; its state records `old`. -/
def prog : Option Nat → AAct (Option Nat) Unit Nat
  | none => .rmw () (· + 1) some
  | some _ => .halt

def ids : List Bool := [false, true]

theorem reach2 (first : Bool) :
    Reach prog ids ((fun _ => none), (fun _ => 0))
      (upd (upd (fun _ => none) first (some 0)) (!first) (some 1), upd (upd (fun _ => 0) () 1) () 2) := by
  have h1 : IStep prog ids ((fun _ => none), (fun _ => 0))
      (upd (fun _ => none) first (some 0), upd (fun _ => 0) () 1) :=
    IStep.rmw (a := ()) (f := (· + 1)) (k := some) (by cases first <;> simp [ids]) rfl
  have h2 : IStep prog ids (upd (fun _ => none) first (some 0), upd (fun _ => 0) () 1)
      (upd (upd (fun _ => none) first (some 0)) (!first) (some 1),
        upd (upd (fun _ => 0) () 1) () 2) :=
    IStep.rmw (a := ()) (f := (· + 1)) (k := some) (by cases first <;> simp [ids])
      (by cases first <;> rfl)
  exact Reach.tail (Reach.tail (Reach.refl _) h1) h2

end Example

/-- **Returned values are not schedule independent.** Two threads each run
`old := atomic_fetch_add(&x, 1)` from `x = 0`. Both schedules end with the same memory
(`x = 2`), but thread `false` receives `old = 0` in one and `old = 1` in the other. -/
theorem rmw_old_values_differ :
    ∃ c d : Config (Option Nat) Unit Nat Bool,
      Reach Example.prog Example.ids ((fun _ => none), (fun _ => 0)) c ∧
      Done Example.prog Example.ids c ∧
      Reach Example.prog Example.ids ((fun _ => none), (fun _ => 0)) d ∧
      Done Example.prog Example.ids d ∧
      c.2 = d.2 ∧ c.1 false = some 0 ∧ d.1 false = some 1 := by
  refine ⟨_, _, Example.reach2 false, ?_, Example.reach2 true, ?_, rfl, ?_, ?_⟩
  · intro i hi; cases i <;> rfl
  · intro i hi; cases i <;> rfl
  · rfl
  · rfl

end AIRLean.Atomics
