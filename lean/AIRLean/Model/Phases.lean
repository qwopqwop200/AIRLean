import AIRLean.Model.Epoch
import AIRLean.Model.EpochSeq

/-!
# Phased kernels: barriers and SIMD-group collectives

`Epoch.lean` / `EpochSeq.lean` cover one barrier interval whose threads only read and write
shared memory. This file adds the two kinds of synchronisation a Metal kernel has *inside* the
program and proves schedule independence for the whole kernel.

## Model
A thread is a deterministic state machine `K.step : σ → PAct σ α V T C R`:
* `rd a k`, `wr a v next`, `halt` as in `Epoch` (`halt` = the thread has returned);
* `coll t c k` — wait at a SIMD-group collective with tag `t` (which operation / call site),
  contributing the register value `c`; it resumes in `k r`;
* `bar t next` — wait at a threadgroup barrier with tag `t`.

`K.gid j` is the simdgroup of thread `j`. When the collective of group `g` fires, lane `j`
receives `K.comb t (contribs P) j`, a function of the tag, the list of `(lane, contribution)`
pairs of the participating lanes (in thread order) and its own lane id. This covers
`simd_sum`/`simd_max`, prefix sums, `simd_shuffle*`, `simd_broadcast`, `simd_ballot`, ...

Semantics (`WStep` inside a barrier interval, `PStep` for the whole kernel), any interleaving:
* a thread of `K.ids` performs its next read or write on shared memory;
* the collective of group `g` with tag `t` fires when some lane of `g` waits at a collective
  with tag `t` and *every* lane of `g` waits at a collective with tag `t` or has returned;
  other groups are not synchronised by it (they may be anywhere in the interval);
* the barrier fires when *every* thread waits at a barrier with the same tag.
Divergence (lanes of a group at different collectives or at a barrier, threads at different
barriers, some threads returned while others wait at a barrier) is a stuck state.

## Theorems
* `epoch_det` — one barrier interval. Take any recorded execution `c` of the interval (any
  schedule, e.g. the interpreter's) that ends with every thread returned or at a barrier and
  passes the race check `RaceFree` on its recorded footprints (no address written by one thread
  is read or written by another thread, over the *whole* interval, collectives included). Then
  every execution of the interval from the same start that ends with every thread returned or at
  a barrier ends with exactly `c`'s thread states and memory.
* `phased_det` — the whole kernel. If the interpreter's run `Run K S0 m0 fin` (interval by
  interval, each passing `RaceFree`, separated by barriers) exists, every complete execution
  (all threads returned) ends in exactly `fin`. Hypothesis: `K.ids ≠ []`.
* `phased_seq_det` — kernels without collectives: composes `seq_sound` across barrier
  intervals by induction. In each interval the interpreter runs the threads one after another
  (`Seq`), `SeqDRF` passes, and the interval ends with all threads returned or all at one
  barrier. Hypotheses: `K.ids ≠ []`, `K.ids.Nodup`.

## What the interpreter must do for the theorems to apply
1. Race-check epoch = barrier to barrier. Collectives do **not** end the epoch: footprints are
   accumulated per thread over the whole interval, across collectives (resetting them at a
   collective would be unsound, since another simdgroup may still be before its collective).
2. Fire a collective only when all non-returned lanes of the simdgroup wait at a collective with
   the same tag, and give every participant `comb` of the contributions of exactly those lanes;
   report lanes at different collectives / at a barrier as divergence (an error).
3. End an interval only when every thread has returned or waits at a barrier; fire a barrier only
   if all threads wait at a barrier with the same tag, otherwise report barrier divergence.
4. Its schedule must be one execution of `XStep` (`Run`), resp. `Seq` per interval (`SeqRun`).

## Not covered
Deadlock freedom (a different schedule could get stuck where the interpreter's did not), infinite
executions, collectives in divergent control flow (inactive lanes that have not returned),
atomics, memory-model questions beyond sequential consistency of race-free programs (A-MEM).
-/

namespace AIRLean.Phases
open AIRLean.Epoch

set_option linter.unusedSectionVars false

universe u
variable {σ α V ι T C R G : Type u}

/-! ## Model -/

/-- One step of a thread of a phased kernel. -/
inductive PAct (σ α V T C R : Type u) where
  | rd (a : α) (k : V → σ)
  | wr (a : α) (v : V) (next : σ)
  | coll (t : T) (c : C) (k : R → σ)
  | bar (t : T) (next : σ)
  | halt

namespace PAct
def collC : PAct σ α V T C R → Option C
  | .coll _ c _ => some c
  | _ => none
def collK : PAct σ α V T C R → Option (R → σ)
  | .coll _ _ k => some k
  | _ => none
def barN : PAct σ α V T C R → Option σ
  | .bar _ n => some n
  | _ => none
end PAct

/-- A kernel: the threads' step function, the simdgroup of each thread, the meaning of each
collective, and the threads of the threadgroup. -/
structure Kernel (σ α V ι T C R G : Type u) where
  step : σ → PAct σ α V T C R
  gid : ι → G
  comb : T → List (ι × C) → ι → R
  ids : List ι

/-- Reflexive-transitive closure (tail form). -/
inductive Star {β : Type u} (r : β → β → Prop) : β → β → Prop
  | refl (b : β) : Star r b b
  | tail {a b c : β} : Star r a b → r b c → Star r a c

theorem Star.trans {β : Type u} {r : β → β → Prop} {a b c : β}
    (h1 : Star r a b) (h2 : Star r b c) : Star r a c := by
  induction h2 with
  | refl => exact h1
  | tail _ hs ih => exact Star.tail ih hs

section Defs
variable [DecidableEq α] [DecidableEq ι] [DecidableEq G] (K : Kernel σ α V ι T C R G)

/-- The contribution of lane `j` to a collective of simdgroup `g`: `some c` iff `j` is a thread
of the group waiting at a collective with contribution `c`. -/
def part (S : ι → σ) (g : G) (j : ι) : Option C :=
  if j ∈ K.ids ∧ K.gid j = g then (K.step (S j)).collC else none

/-- The contributions of the participating lanes, in thread order. -/
def contribs (p : ι → Option C) : List (ι × C) :=
  K.ids.filterMap (fun j => (p j).map (fun c => (j, c)))

/-- The thread states after the collective of group `g` with tag `t` fires: every waiting lane
of the group resumes with `comb t contribs j`. -/
def fire (S : ι → σ) (g : G) (t : T) (j : ι) : σ :=
  match part K S g j, (K.step (S j)).collK with
  | some _, some k => k (K.comb t (contribs K (part K S g)) j)
  | _, _ => S j

/-- The thread states after a threadgroup barrier fires. -/
def barFire (S : ι → σ) (j : ι) : σ :=
  if j ∈ K.ids then ((K.step (S j)).barN).getD (S j) else S j

/-- Steps inside one barrier interval: a memory access of one thread, or a collective of one
simdgroup. A collective fires when at least one lane of the group waits at a collective with
tag `t` and every lane of the group either waits at a collective with tag `t` or has exited. -/
inductive WStep : Config σ α V ι → Config σ α V ι → Prop
  | rd {S : ι → σ} {m : α → V} {i : ι} {a : α} {k : V → σ} :
      i ∈ K.ids → K.step (S i) = .rd a k → WStep (S, m) (upd S i (k (m a)), m)
  | wr {S : ι → σ} {m : α → V} {i : ι} {a : α} {v : V} {n : σ} :
      i ∈ K.ids → K.step (S i) = .wr a v n → WStep (S, m) (upd S i n, upd m a v)
  | coll {S : ι → σ} {m : α → V} {g : G} {t : T} :
      (∃ j ∈ K.ids, K.gid j = g ∧ ∃ c k, K.step (S j) = .coll t c k) →
      (∀ j ∈ K.ids, K.gid j = g → K.step (S j) = .halt ∨ ∃ c k, K.step (S j) = .coll t c k) →
      WStep (S, m) (fire K S g t, m)

/-- Steps of the whole kernel: steps inside a barrier interval, or a threadgroup barrier, which
fires only when every thread waits at a barrier with the same tag. -/
inductive PStep : Config σ α V ι → Config σ α V ι → Prop
  | within {c d : Config σ α V ι} : WStep K c d → PStep c d
  | bar {S : ι → σ} {m : α → V} {t : T} :
      (∀ j ∈ K.ids, ∃ n, K.step (S j) = .bar t n) → PStep (S, m) (barFire K S, m)

/-- End of a barrier interval: every thread has exited or waits at a barrier. -/
def Stopped (S : ι → σ) : Prop :=
  ∀ i ∈ K.ids, K.step (S i) = .halt ∨ ∃ t n, K.step (S i) = .bar t n

/-! ## Instrumented semantics (records each thread's history) -/

/-- An event of one thread: a read with the value read, a write, or a collective (tag and the
contribution of every lane). -/
inductive Ev (V T C ι : Type u) where
  | rd (v : V)
  | wr
  | coll (fr : T × (ι → Option C))

def Ev.fr? : Ev V T C ι → Option (T × (ι → Option C))
  | .coll fr => some fr
  | _ => none

/-- Collectives in a (newest-first) history. -/
def colls (h : List (Ev V T C ι)) : List (T × (ι → Option C)) := h.filterMap Ev.fr?

@[simp] theorem colls_nil : colls ([] : List (Ev V T C ι)) = [] := rfl
@[simp] theorem colls_rd (v : V) (h : List (Ev V T C ι)) : colls (.rd v :: h) = colls h := rfl
@[simp] theorem colls_wr (h : List (Ev V T C ι)) : colls (.wr :: h) = colls h := rfl
@[simp] theorem colls_coll (fr : T × (ι → Option C)) (h : List (Ev V T C ι)) :
    colls (.coll fr :: h) = fr :: colls h := rfl
@[simp] theorem colls_append (q h : List (Ev V T C ι)) : colls (q ++ h) = colls q ++ colls h := by
  simp [colls, List.filterMap_append]

structure XCfg (σ α V T C ι : Type u) where
  S : ι → σ
  m : α → V
  H : ι → List (Ev V T C ι)

def XCfg.start (S0 : ι → σ) (m0 : α → V) : XCfg σ α V T C ι := ⟨S0, m0, fun _ => []⟩

def fireH (S : ι → σ) (H : ι → List (Ev V T C ι)) (g : G) (t : T) (j : ι) :
    List (Ev V T C ι) :=
  match part K S g j with
  | some _ => .coll (t, part K S g) :: H j
  | none => H j

/-- `WStep`, recording each thread's history (newest event first). -/
inductive XStep : XCfg σ α V T C ι → XCfg σ α V T C ι → Prop
  | rd {S : ι → σ} {m : α → V} {H : ι → List (Ev V T C ι)} {i : ι} {a : α} {k : V → σ} :
      i ∈ K.ids → K.step (S i) = .rd a k →
      XStep ⟨S, m, H⟩ ⟨upd S i (k (m a)), m, upd H i (.rd (m a) :: H i)⟩
  | wr {S : ι → σ} {m : α → V} {H : ι → List (Ev V T C ι)} {i : ι} {a : α} {v : V} {n : σ} :
      i ∈ K.ids → K.step (S i) = .wr a v n →
      XStep ⟨S, m, H⟩ ⟨upd S i n, upd m a v, upd H i (.wr :: H i)⟩
  | coll {S : ι → σ} {m : α → V} {H : ι → List (Ev V T C ι)} {g : G} {t : T} :
      (∃ j ∈ K.ids, K.gid j = g ∧ ∃ c k, K.step (S j) = .coll t c k) →
      (∀ j ∈ K.ids, K.gid j = g → K.step (S j) = .halt ∨ ∃ c k, K.step (S j) = .coll t c k) →
      XStep ⟨S, m, H⟩ ⟨fire K S g t, m, fireH K S H g t⟩

/-- Replaying one event of thread `i` on (state, private memory). -/
def rstep (i : ι) : σ × (α → V) → Ev V T C ι → Option (σ × (α → V))
  | (s, m), e =>
    match K.step s, e with
    | .rd _ k, .rd v => some (k v, m)
    | .wr a v n, .wr => some (n, upd m a v)
    | .coll _ _ k, .coll fr => some (k (K.comb fr.1 (contribs K fr.2) i), m)
    | _, _ => none

/-- Replaying a (newest-first) history from a start configuration. The memory component is the
thread's *private view*: the start memory updated with the thread's own writes. -/
def replay (i : ι) (c0 : σ × (α → V)) : List (Ev V T C ι) → Option (σ × (α → V))
  | [] => some c0
  | e :: h => (replay i c0 h).bind (fun c => rstep K i c e)

variable (S0 : ι → σ) (m0 : α → V)

/-- Thread `i` with history `h` read `a` (measured footprint). -/
def HReads (i : ι) (h : List (Ev V T C ι)) (a : α) : Prop :=
  ∃ q e p s mi k, h = q ++ e :: p ∧ replay K i (S0 i, m0) p = some (s, mi) ∧ K.step s = .rd a k

/-- Thread `i` with history `h` wrote `a` (measured footprint). -/
def HWrites (i : ι) (h : List (Ev V T C ι)) (a : α) : Prop :=
  ∃ q e p s mi v n, h = q ++ e :: p ∧ replay K i (S0 i, m0) p = some (s, mi) ∧
    K.step s = .wr a v n

/-- The race check on the recorded histories of one barrier interval: no address written by
one thread is read or written by another. -/
def RaceFree (H : ι → List (Ev V T C ι)) : Prop :=
  ∀ i ∈ K.ids, ∀ j ∈ K.ids, i ≠ j → ∀ a,
    HWrites K S0 m0 i (H i) a → ¬ HReads K S0 m0 j (H j) a ∧ ¬ HWrites K S0 m0 j (H j) a

end Defs

/-! ## Basic lemmas -/

section Basic
variable [DecidableEq α] [DecidableEq ι] [DecidableEq G] (K : Kernel σ α V ι T C R G)

theorem part_of_coll {S : ι → σ} {g : G} {j : ι} {t : T} {c : C} {k : R → σ}
    (hj : j ∈ K.ids) (hg : K.gid j = g) (hs : K.step (S j) = .coll t c k) :
    part K S g j = some c := by
  simp [part, hj, hg, hs, PAct.collC]

theorem part_eq_some {S : ι → σ} {g : G} {j : ι} {c : C} (h : part K S g j = some c) :
    j ∈ K.ids ∧ K.gid j = g ∧ ∃ t k, K.step (S j) = .coll t c k := by
  unfold part at h
  split at h
  · rename_i hc
    refine ⟨hc.1, hc.2, ?_⟩
    cases hs : K.step (S j) <;> rw [hs] at h <;> simp [PAct.collC] at h
    subst h; exact ⟨_, _, rfl⟩
  · cases h

theorem part_none_of_not {S : ι → σ} {g : G} {j : ι} (h : ¬ (j ∈ K.ids ∧ K.gid j = g)) :
    part K S g j = none := by simp [part, h]

theorem part_none_of_halt {S : ι → σ} {g : G} {j : ι} (h : K.step (S j) = .halt) :
    part K S g j = none := by simp [part, h, PAct.collC]

theorem fire_of_coll {S : ι → σ} {g : G} {j : ι} {t t' : T} {c : C} {k : R → σ}
    (hj : j ∈ K.ids) (hg : K.gid j = g) (hs : K.step (S j) = .coll t' c k) :
    fire K S g t j = k (K.comb t (contribs K (part K S g)) j) := by
  simp only [fire, part_of_coll K hj hg hs, hs, PAct.collK]

theorem fire_of_none {S : ι → σ} {g : G} {j : ι} {t : T} (h : part K S g j = none) :
    fire K S g t j = S j := by simp only [fire, h]

theorem fireH_of_some {S : ι → σ} {H : ι → List (Ev V T C ι)} {g : G} {j : ι} {t : T} {c : C}
    (h : part K S g j = some c) :
    fireH K S H g t j = .coll (t, part K S g) :: H j := by simp only [fireH, h]

theorem fireH_of_none {S : ι → σ} {H : ι → List (Ev V T C ι)} {g : G} {j : ι} {t : T}
    (h : part K S g j = none) : fireH K S H g t j = H j := by simp only [fireH, h]

theorem replay_cons (i : ι) (c0 : σ × (α → V)) (e : Ev V T C ι) (h : List (Ev V T C ι)) :
    replay K i c0 (e :: h) = (replay K i c0 h).bind (fun c => rstep K i c e) := rfl

theorem replay_append_some {i : ι} {c0 : σ × (α → V)} :
    ∀ {q h : List (Ev V T C ι)} {x : σ × (α → V)}, replay K i c0 (q ++ h) = some x →
      ∃ y, replay K i c0 h = some y
  | [], _, _, hx => ⟨_, hx⟩
  | _ :: q, h, _, hx => by
    rw [List.cons_append, replay_cons, Option.bind_eq_some_iff] at hx
    exact replay_append_some hx.choose_spec.1

theorem rstep_rd {i : ι} {s : σ} {m : α → V} {a : α} {k : V → σ} {e : Ev V T C ι}
    {y : σ × (α → V)} (hs : K.step s = .rd a k) (h : rstep K i (s, m) e = some y) :
    ∃ v, e = .rd v ∧ y = (k v, m) := by cases e <;> simp [rstep, hs] at h; exact ⟨_, rfl, h.symm⟩

theorem rstep_wr {i : ι} {s : σ} {m : α → V} {a : α} {v : V} {n : σ} {e : Ev V T C ι}
    {y : σ × (α → V)} (hs : K.step s = .wr a v n) (h : rstep K i (s, m) e = some y) :
    e = .wr ∧ y = (n, upd m a v) := by cases e <;> simp [rstep, hs] at h; exact ⟨rfl, h.symm⟩

theorem rstep_coll {i : ι} {s : σ} {m : α → V} {t : T} {c : C} {k : R → σ} {e : Ev V T C ι}
    {y : σ × (α → V)} (hs : K.step s = .coll t c k) (h : rstep K i (s, m) e = some y) :
    ∃ fr, e = .coll fr ∧ y = (k (K.comb fr.1 (contribs K fr.2) i), m) := by
  cases e <;> simp [rstep, hs] at h; exact ⟨_, rfl, h.symm⟩

theorem rstep_stopped {i : ι} {s : σ} {m : α → V} {e : Ev V T C ι}
    (hs : K.step s = .halt ∨ ∃ t n, K.step s = .bar t n) : rstep K i (s, m) e = none := by
  rcases hs with hs | ⟨_, _, hs⟩ <;> cases e <;> simp [rstep, hs]

end Basic

theorem suffix_cases {β : Type u} {h H : List β} (hs : h <:+ H) :
    h = H ∨ ∃ q e, H = q ++ e :: h := by
  obtain ⟨t, rfl⟩ := hs
  rcases List.eq_nil_or_concat t with ht | ⟨q, e, rfl⟩
  · left; simp [ht]
  · right; exact ⟨q, e, by simp⟩

theorem cons_eq_append_cons {β : Type u} {e e' : β} {h q p : List β}
    (hh : e :: h = q ++ e' :: p) :
    (q = [] ∧ e = e' ∧ h = p) ∨ ∃ q', q = e :: q' ∧ h = q' ++ e' :: p := by
  cases q with
  | nil => left; simp at hh; exact ⟨rfl, hh.1, hh.2⟩
  | cons x q' =>
    right; simp at hh; exact ⟨q', by rw [hh.1], hh.2⟩

theorem append_cons_cancel {β : Type u} {A B L : List β} {x y : β}
    (h : A ++ x :: L = B ++ y :: L) : x = y := by
  have h' : (A ++ [x]) ++ L = (B ++ [y]) ++ L := by simpa using h
  have := List.append_cancel_right h'
  have := List.append_inj' this rfl
  simpa using this.2

/-! ## Invariants of the instrumented semantics -/

section Inv
variable [DecidableEq α] [DecidableEq ι] [DecidableEq G] (K : Kernel σ α V ι T C R G)

/-- Executions of the instrumented semantics. -/
abbrev XStar := Star (XStep K)

variable (S0 : ι → σ) (m0 : α → V)

/-- Every collective event records the tag and the thread's own contribution. -/
def CollWf (i : ι) (h : List (Ev V T C ι)) : Prop :=
  ∀ q fr p, h = q ++ .coll fr :: p → ∃ s mi c k, replay K i (S0 i, m0) p = some (s, mi) ∧
    K.step s = .coll fr.1 c k ∧ fr.2 i = some c

/-- Each thread's state is the replay of its history. -/
def Wf (x : XCfg σ α V T C ι) : Prop :=
  ∀ i ∈ K.ids, (∃ mi, replay K i (S0 i, m0) (x.H i) = some (x.S i, mi)) ∧ CollWf K S0 m0 i (x.H i)

/-- Simdgroup bookkeeping: for every group `g` there is a log `L` of its collectives (newest
first); each lane took part in an initial segment of `L`, and in all of `L` unless it has exited;
only lanes of the group take part. -/
def GInv (x : XCfg σ α V T C ι) : Prop :=
  ∀ g, ∃ L : List (T × (ι → Option C)),
    (∀ j ∈ K.ids, K.gid j = g → ∃ pre, L = pre ++ colls (x.H j) ∧
      (pre = [] ∨ K.step (x.S j) = .halt) ∧ ∀ fr ∈ pre, fr.2 j = none) ∧
    (∀ fr ∈ L, ∀ j, (fr.2 j).isSome → j ∈ K.ids ∧ K.gid j = g)

theorem wf_start : Wf K S0 m0 (XCfg.start S0 m0) :=
  fun _ _ => ⟨⟨m0, rfl⟩, fun _ _ _ h => by simp [XCfg.start] at h⟩

private theorem wf_step_nonColl {S : ι → σ} {m m' : α → V} {H : ι → List (Ev V T C ι)}
    {i : ι} {s' : σ} {e : Ev V T C ι} (hx : Wf K S0 m0 ⟨S, m, H⟩) (hnc : ∀ fr, e ≠ .coll fr)
    (hstep : ∀ mi, replay K i (S0 i, m0) (H i) = some (S i, mi) →
      ∃ mi', replay K i (S0 i, m0) (e :: H i) = some (s', mi')) :
    Wf K S0 m0 ⟨upd S i s', m', upd H i (e :: H i)⟩ := fun j hj => by
  by_cases hji : j = i
  · subst hji; obtain ⟨⟨mi, hrep⟩, hcw⟩ := hx j hj
    refine ⟨by simpa [upd] using hstep mi hrep, fun q fr p hq => ?_⟩
    simp only [upd_same] at hq
    rcases cons_eq_append_cons hq with ⟨_, he, _⟩ | ⟨q', _, hq'⟩
    · exact absurd he (hnc fr)
    · exact hcw q' fr p hq'
  · simpa [upd, hji] using hx j hj

theorem wf_step {x y : XCfg σ α V T C ι} (hx : Wf K S0 m0 x) (hs : XStep K x y) :
    Wf K S0 m0 y := by
  cases hs with
  | @rd S m H i a k _ hst =>
    exact wf_step_nonColl K S0 m0 hx (by simp) (fun mi hrep => ⟨mi, by simp [replay_cons, hrep, rstep, hst]⟩)
  | @wr S m H i a v n _ hst =>
    exact wf_step_nonColl K S0 m0 hx (by simp) (fun mi hrep => ⟨upd mi a v, by simp [replay_cons, hrep, rstep, hst]⟩)
  | @coll S m H g t _ hall =>
    intro j hj
    obtain ⟨⟨mi, hrep⟩, hcw⟩ := hx j hj
    cases hp : part K S g j with
    | none => simp only [fire_of_none K hp, fireH_of_none K hp]; exact ⟨⟨mi, hrep⟩, hcw⟩
    | some c =>
      obtain ⟨_, hg, t', k, hst⟩ := part_eq_some K hp
      have htt : t' = t := by rcases hall j hj hg with h | ⟨_, _, h⟩ <;> rw [hst] at h <;> cases h; rfl
      subst htt
      simp only [fire_of_coll K hj hg hst, fireH_of_some K hp]
      refine ⟨⟨mi, by simp [replay_cons, hrep, rstep, hst]⟩, fun q fr p hq => ?_⟩
      rcases cons_eq_append_cons hq with ⟨_, he, hp'⟩ | ⟨q', _, hq'⟩
      · cases he; subst hp'; exact ⟨S j, mi, c, k, hrep, hst, hp⟩
      · exact hcw q' fr p hq'

theorem ginv_start : GInv K (XCfg.start S0 m0 : XCfg σ α V T C ι) :=
  fun _ => ⟨[], fun _ _ _ => ⟨[], by simp [XCfg.start], Or.inl rfl, by simp⟩, by simp⟩

private theorem ginv_step_nonColl {S : ι → σ} {m m' : α → V} {H : ι → List (Ev V T C ι)}
    {i : ι} {s' : σ} {e : Ev V T C ι} (hx : GInv K ⟨S, m, H⟩)
    (hne : K.step (S i) ≠ .halt) (hc : colls (e :: H i) = colls (H i)) :
    GInv K ⟨upd S i s', m', upd H i (e :: H i)⟩ := fun g => by
  obtain ⟨L, hL, hL2⟩ := hx g
  refine ⟨L, fun j hj hg => ?_, hL2⟩
  by_cases hji : j = i
  · subst hji; obtain ⟨pre, hpre, hor, _⟩ := hL j hj hg
    obtain rfl := hor.resolve_right hne
    exact ⟨[], by simpa [upd, hc] using hpre, Or.inl rfl, by simp⟩
  · simpa [upd, hji] using hL j hj hg

theorem ginv_step {x y : XCfg σ α V T C ι} (hx : GInv K x) (hs : XStep K x y) : GInv K y := by
  cases hs with
  | @rd S m H i a k _ hst => exact ginv_step_nonColl K hx (by simp [hst]) rfl
  | @wr S m H i a v n _ hst => exact ginv_step_nonColl K hx (by simp [hst]) rfl
  | @coll S m H g t _ hall =>
    intro g'
    obtain ⟨L, hL, hL2⟩ := hx g'
    by_cases hgg : g' = g
    · subst hgg
      refine ⟨(t, part K S g') :: L, fun j hj hg => ?_, fun fr hfr j hj => ?_⟩
      · obtain ⟨pre, hpre, hor, hnone⟩ := hL j hj hg
        cases hp : part K S g' j with
        | some c =>
          obtain ⟨_, _, _, _, hst⟩ := part_eq_some K hp
          obtain rfl := hor.resolve_right (by simp [hst])
          exact ⟨[], by simp [fireH_of_some K hp, hpre], Or.inl rfl, by simp⟩
        | none =>
          have hhalt : K.step (S j) = .halt :=
            (hall j hj hg).resolve_right (fun ⟨_, _, h⟩ => by rw [part_of_coll K hj hg h] at hp; cases hp)
          simp only [fireH_of_none K hp, fire_of_none K hp]
          exact ⟨(t, part K S g') :: pre, by simp [hpre], Or.inr hhalt,
            fun fr hfr => (List.mem_cons.mp hfr).elim (· ▸ hp) (hnone fr)⟩
      · rcases List.mem_cons.mp hfr with rfl | hfr
        · obtain ⟨_, hc⟩ := Option.isSome_iff_exists.mp hj
          exact ⟨(part_eq_some K hc).1, (part_eq_some K hc).2.1⟩
        · exact hL2 fr hfr j hj
    · refine ⟨L, fun j hj hg => ?_, hL2⟩
      have hp : part K S g j = none := part_none_of_not K (fun h => hgg (hg ▸ h.2))
      simpa only [fireH_of_none K hp, fire_of_none K hp] using hL j hj hg

theorem xstar_inv {x : XCfg σ α V T C ι} (h : XStar K (XCfg.start S0 m0) x) :
    Wf K S0 m0 x ∧ GInv K x := by
  induction h with
  | refl => exact ⟨wf_start K S0 m0, ginv_start K S0 m0⟩
  | tail _ hs ih => exact ⟨wf_step K S0 m0 ih.1 hs, ginv_step K ih.2 hs⟩

/-- Histories only grow. -/
theorem xstep_suffix {x y : XCfg σ α V T C ι} (hs : XStep K x y) (i : ι) : x.H i <:+ y.H i := by
  cases hs with
  | rd | wr =>
    simp only [upd]; split
    · subst_vars; exact List.suffix_cons _ _
    · exact List.suffix_refl _
  | @coll S _ _ g _ =>
    cases hp : part K S g i with
    | none => simp only [fireH_of_none K hp]; exact List.suffix_refl _
    | some _ => simp only [fireH_of_some K hp]; exact List.suffix_cons _ _

/-- Threads outside `ids` never move. -/
theorem xstar_frame {x y : XCfg σ α V T C ι} (h : XStar K x y) :
    ∀ j, j ∉ K.ids → y.S j = x.S j ∧ y.H j = x.H j := by
  induction h with
  | refl => exact fun _ _ => ⟨rfl, rfl⟩
  | tail _ hs ih =>
    intro j hj
    cases hs with
    | rd hi _ | wr hi _ =>
      have : j ≠ _ := fun he => hj (he ▸ hi)
      simpa only [upd, this, ite_false] using ih j hj
    | @coll S _ _ g _ =>
      have hp : part K S g j = none := part_none_of_not K (fun h => hj h.1)
      simpa only [fire_of_none K hp, fireH_of_none K hp] using ih j hj

/-- Every execution of the plain semantics is the projection of an instrumented one. -/
theorem lift (x0 : XCfg σ α V T C ι) {d : Config σ α V ι} (h : Star (WStep K) (x0.S, x0.m) d) :
    ∃ x, XStar K x0 x ∧ (x.S, x.m) = d := by
  induction h with
  | refl => exact ⟨x0, Star.refl _, rfl⟩
  | tail _ hs ih =>
    obtain ⟨⟨S, m, H⟩, hx, he⟩ := ih
    simp only at he; subst he
    cases hs with
    | rd hi hst => exact ⟨_, Star.tail hx (XStep.rd hi hst), rfl⟩
    | wr hi hst => exact ⟨_, Star.tail hx (XStep.wr hi hst), rfl⟩
    | coll hex hall => exact ⟨_, Star.tail hx (XStep.coll hex hall), rfl⟩

end Inv

/-! ## Tracking a recorded execution -/

section Track
variable [DecidableEq α] [DecidableEq ι] [DecidableEq G] (K : Kernel σ α V ι T C R G)
variable (S0 : ι → σ) (m0 : α → V)

/-- Parameterized memory invariant shared by `MemInv` (`P := fun _ => True`) and `MemInvL`
(`P := ExclAt`). -/
def MemInvAt (P : α → Prop) (Hc : ι → List (Ev V T C ι)) (x : XCfg σ α V T C ι) : Prop :=
  (∀ i ∈ K.ids, ∃ mi, replay K i (S0 i, m0) (x.H i) = some (x.S i, mi) ∧
      ∀ a, P a → (HReads K S0 m0 i (Hc i) a ∨ HWrites K S0 m0 i (Hc i) a) → x.m a = mi a) ∧
  (∀ a, (∀ i ∈ K.ids, ¬ HWrites K S0 m0 i (Hc i) a) → x.m a = m0 a)

/-- Memory invariant relative to reference histories `Hc`: each thread's state is the replay of
its history, shared memory agrees with the thread's private view on the thread's footprint in
`Hc`, and addresses nobody writes in `Hc` keep their initial value. -/
def MemInv (Hc : ι → List (Ev V T C ι)) (x : XCfg σ α V T C ι) : Prop :=
  (∀ i ∈ K.ids, ∃ mi, replay K i (S0 i, m0) (x.H i) = some (x.S i, mi) ∧
      ∀ a, (HReads K S0 m0 i (Hc i) a ∨ HWrites K S0 m0 i (Hc i) a) → x.m a = mi a) ∧
  (∀ a, (∀ i ∈ K.ids, ¬ HWrites K S0 m0 i (Hc i) a) → x.m a = m0 a)

/-- Every recorded read returned the reader's private view. -/
def ReadsOk (H : ι → List (Ev V T C ι)) : Prop :=
  ∀ i ∈ K.ids, ∀ q v p, H i = q ++ .rd v :: p → ∃ s mi a k,
    replay K i (S0 i, m0) p = some (s, mi) ∧ K.step s = .rd a k ∧ v = mi a

variable {S0 m0}

theorem memInv_iff_at {Hc : ι → List (Ev V T C ι)} {x : XCfg σ α V T C ι} :
    MemInv K S0 m0 Hc x ↔ MemInvAt K S0 m0 (fun _ => True) Hc x :=
  ⟨fun ⟨h1, h2⟩ => ⟨fun i hi => let ⟨mi, hr, ha⟩ := h1 i hi; ⟨mi, hr, fun a _ => ha a⟩, h2⟩,
   fun ⟨h1, h2⟩ => ⟨fun i hi => let ⟨mi, hr, ha⟩ := h1 i hi; ⟨mi, hr, fun a => ha a trivial⟩, h2⟩⟩

theorem memInvAt_start (P : α → Prop) (Hc : ι → List (Ev V T C ι)) :
    MemInvAt K S0 m0 P Hc (XCfg.start S0 m0) :=
  ⟨fun _ _ => ⟨m0, rfl, fun _ _ _ => rfl⟩, fun _ _ => rfl⟩

theorem memInvAt_keep {P : α → Prop} {Hc : ι → List (Ev V T C ι)} {x y : XCfg σ α V T C ι}
    (hx : MemInvAt K S0 m0 P Hc x) (hm : y.m = x.m)
    (hr : ∀ i ∈ K.ids, ∀ mi, replay K i (S0 i, m0) (x.H i) = some (x.S i, mi) →
      replay K i (S0 i, m0) (y.H i) = some (y.S i, mi)) : MemInvAt K S0 m0 P Hc y :=
  ⟨fun i hi => let ⟨mi, hrep, hag⟩ := hx.1 i hi; ⟨mi, hr i hi mi hrep, fun a hp ha => hm ▸ hag a hp ha⟩,
   fun a ha => hm ▸ hx.2 a ha⟩

theorem memInvAt_write {P : α → Prop} {Hc : ι → List (Ev V T C ι)}
    (hPex : ∀ a, P a → ∀ i ∈ K.ids, ∀ j ∈ K.ids, i ≠ j →
      HWrites K S0 m0 i (Hc i) a → ¬ HReads K S0 m0 j (Hc j) a ∧ ¬ HWrites K S0 m0 j (Hc j) a)
    {x y : XCfg σ α V T C ι} (hx : MemInvAt K S0 m0 P Hc x) {i : ι} {a : α} {v : V} {mi : α → V}
    (hi : i ∈ K.ids) (hw : HWrites K S0 m0 i (Hc i) a)
    (hrep : replay K i (S0 i, m0) (x.H i) = some (x.S i, mi))
    (hyrep : replay K i (S0 i, m0) (y.H i) = some (y.S i, upd mi a v))
    (hyS : ∀ j, j ≠ i → y.S j = x.S j) (hyH : ∀ j, j ≠ i → y.H j = x.H j)
    (hym : y.m = upd x.m a v) : MemInvAt K S0 m0 P Hc y := by
  refine ⟨fun j hj => ?_, fun b hb => ?_⟩
  · by_cases hji : j = i
    · subst hji; obtain ⟨mi', hrep', hag⟩ := hx.1 j hj
      rw [hrep] at hrep'; cases hrep'
      refine ⟨upd mi a v, hyrep, fun b hpb hb => ?_⟩
      rw [hym]; by_cases hba : b = a
      · subst hba; simp
      · rw [upd_other _ _ hba, upd_other _ _ hba]; exact hag b hpb hb
    · obtain ⟨mj, hrepj, hagj⟩ := hx.1 j hj
      refine ⟨mj, by rw [hyS j hji, hyH j hji]; exact hrepj, fun b hpb hb => ?_⟩
      rw [hym]; by_cases hba : b = a
      · subst hba; obtain ⟨hnr, hnw⟩ := hPex b hpb i hi j hj (Ne.symm hji) hw
        exact False.elim (hb.elim hnr hnw)
      · rw [upd_other _ _ hba]; exact hagj b hpb hb
  · rw [hym]; by_cases hba : b = a
    · subst hba; exact absurd hw (hb i hi)
    · rw [upd_other _ _ hba]; exact hx.2 b hb

/-- Parameterized `self_track`, shared by `Phases.self_track` and `PhasesLast.self_trackL`. -/
theorem self_trackAt {P : α → Prop} {Hc : ι → List (Ev V T C ι)}
    (hPrd : ∀ i ∈ K.ids, ∀ a, HReads K S0 m0 i (Hc i) a → P a)
    (hPex : ∀ a, P a → ∀ i ∈ K.ids, ∀ j ∈ K.ids, i ≠ j →
      HWrites K S0 m0 i (Hc i) a → ¬ HReads K S0 m0 j (Hc j) a ∧ ¬ HWrites K S0 m0 j (Hc j) a)
    {x : XCfg σ α V T C ι} (hx : XStar K (XCfg.start S0 m0) x) :
    (∀ i ∈ K.ids, x.H i <:+ Hc i) → MemInvAt K S0 m0 P Hc x ∧ ReadsOk K S0 m0 x.H := by
  induction hx with
  | refl => exact fun _ => ⟨memInvAt_start K P Hc, fun _ _ _ _ _ h => by simp [XCfg.start] at h⟩
  | @tail y z _ hs ih =>
    intro hsuf
    obtain ⟨hmem, hrok⟩ := ih (fun i hi => (xstep_suffix K hs i).trans (hsuf i hi))
    cases hs with
    | @rd S m H i a k hi hst =>
      obtain ⟨mi, hrep, hag⟩ := hmem.1 i hi
      obtain ⟨q, hq⟩ := hsuf i hi; simp only [upd_same] at hq
      have hR : HReads K S0 m0 i (Hc i) a := ⟨q, _, H i, S i, mi, k, hq.symm, hrep, hst⟩
      have hma : m a = mi a := hag a (hPrd i hi a hR) (Or.inl hR)
      refine ⟨memInvAt_keep K hmem rfl fun j _ mj hj' => ?_, fun j hj q' v p h => ?_⟩
      · by_cases hji : j = i
        · subst hji; rw [hrep] at hj'; cases hj'; simp [upd, replay_cons, hrep, rstep, hst]
        · simpa [upd, hji] using hj'
      · by_cases hji : j = i
        · subst hji; simp only [upd_same] at h
          rcases cons_eq_append_cons h with ⟨_, he, hp⟩ | ⟨q'', _, h'⟩
          · cases he; subst hp; exact ⟨S j, mi, a, k, hrep, hst, hma⟩
          · exact hrok j hj q'' v p h'
        · simp only [upd, hji, ite_false] at h; exact hrok j hj q' v p h
    | @wr S m H i a v n hi hst =>
      obtain ⟨mi, hrep, _⟩ := hmem.1 i hi
      obtain ⟨q, hq⟩ := hsuf i hi; simp only [upd_same] at hq
      have hW : HWrites K S0 m0 i (Hc i) a := ⟨q, _, H i, S i, mi, v, n, hq.symm, hrep, hst⟩
      refine ⟨memInvAt_write K hPex hmem hi hW hrep (by simp [upd, replay_cons, hrep, rstep, hst])
        (fun j hj => by simp [upd, hj]) (fun j hj => by simp [upd, hj]) rfl, fun j hj q' v' p h => ?_⟩
      by_cases hji : j = i
      · subst hji; simp only [upd_same] at h
        rcases cons_eq_append_cons h with ⟨_, he, _⟩ | ⟨q'', _, h'⟩
        · cases he
        · exact hrok j hj q'' v' p h'
      · simp only [upd, hji, ite_false] at h; exact hrok j hj q' v' p h
    | @coll S m H g t _ _ =>
      refine ⟨memInvAt_keep K hmem rfl fun j hj mj hrep => ?_, fun j hj q' v p h => ?_⟩
      · cases hp : part K S g j with
        | none => simp only [fire_of_none K hp, fireH_of_none K hp]; exact hrep
        | some _ =>
          obtain ⟨_, hg, _, _, hst⟩ := part_eq_some K hp
          simp only [fire_of_coll K hj hg hst, fireH_of_some K hp, replay_cons, hrep, rstep, hst, Option.bind_some]
      · cases hp : part K S g j with
        | none => simp only [fireH_of_none K hp] at h; exact hrok j hj q' v p h
        | some _ =>
          simp only [fireH_of_some K hp] at h
          rcases cons_eq_append_cons h with ⟨_, he, _⟩ | ⟨q'', _, h'⟩
          · cases he
          · exact hrok j hj q'' v p h'

/-- The recorded execution itself: under the race check on its own final histories, every
prefix satisfies the memory invariant and all its reads returned private views. -/
theorem self_track {Hc : ι → List (Ev V T C ι)} (hrf : RaceFree K S0 m0 Hc)
    {x : XCfg σ α V T C ι} (hx : XStar K (XCfg.start S0 m0) x) :
    (∀ i ∈ K.ids, x.H i <:+ Hc i) → MemInv K S0 m0 Hc x ∧ ReadsOk K S0 m0 x.H := fun hsuf =>
  let ⟨hm, hr⟩ := self_trackAt K (P := fun _ => True) (fun _ _ _ _ => trivial)
    (fun a _ i hi j hj hij => hrf i hi j hj hij a) hx hsuf
  ⟨(memInv_iff_at K).mpr hm, hr⟩

/-- If a thread is not stopped, the reference history continues past its current history. -/
theorem next_ev {c : XCfg σ α V T C ι} (hWc : Wf K S0 m0 c) (hcs : Stopped K c.S) {i : ι}
    (hi : i ∈ K.ids) {h : List (Ev V T C ι)} (hsuf : h <:+ c.H i) {s : σ} {mi : α → V}
    (hrep : replay K i (S0 i, m0) h = some (s, mi))
    (hns : ¬ (K.step s = .halt ∨ ∃ t n, K.step s = .bar t n)) :
    ∃ q e y, c.H i = q ++ e :: h ∧ rstep K i (s, mi) e = some y := by
  obtain ⟨⟨mc, hrc⟩, _⟩ := hWc i hi
  rcases suffix_cases hsuf with he | ⟨q, e, hq⟩
  · subst he; rw [hrc] at hrep; cases hrep; exact absurd (hcs i hi) hns
  · rw [hq] at hrc
    obtain ⟨y, hy⟩ := replay_append_some K hrc
    rw [replay_cons, hrep] at hy
    exact ⟨q, e, y, hq, hy⟩

/-- A stopped thread whose history is a prefix of the reference history has the reference
history. -/
theorem stopped_eq {c : XCfg σ α V T C ι} (hWc : Wf K S0 m0 c) {i : ι}
    (hi : i ∈ K.ids) {h : List (Ev V T C ι)} (hsuf : h <:+ c.H i) {s : σ} {mi : α → V}
    (hrep : replay K i (S0 i, m0) h = some (s, mi))
    (hs : K.step s = .halt ∨ ∃ t n, K.step s = .bar t n) : c.H i = h := by
  obtain ⟨⟨mc, hrc⟩, _⟩ := hWc i hi
  rcases suffix_cases hsuf with he | ⟨q, e, hq⟩
  · exact he.symm
  · exfalso
    rw [hq] at hrc
    obtain ⟨y, hy⟩ := replay_append_some K hrc
    rw [replay_cons, hrep] at hy
    simp [rstep_stopped K hs] at hy

/-- The heart of the collective case: when a collective fires in an execution that follows the
reference, every participant's next reference event is that same collective, with the same
contributions. -/
theorem coll_next {c : XCfg σ α V T C ι} (hWc : Wf K S0 m0 c) (hGc : GInv K c)
    (hcs : Stopped K c.S) {S : ι → σ} {m : α → V} {H : ι → List (Ev V T C ι)}
    (hWy : Wf K S0 m0 ⟨S, m, H⟩) (hGy : GInv K ⟨S, m, H⟩)
    (hsuf : ∀ i ∈ K.ids, H i <:+ c.H i) {g : G} {t : T}
    (hex : ∃ j ∈ K.ids, K.gid j = g ∧ ∃ c k, K.step (S j) = .coll t c k)
    (hall : ∀ j ∈ K.ids, K.gid j = g → K.step (S j) = .halt ∨ ∃ c k, K.step (S j) = .coll t c k) :
    ∀ j ∈ K.ids, ∀ cj, part K S g j = some cj →
      ∃ q, c.H j = q ++ .coll (t, part K S g) :: H j := by
  obtain ⟨Ly, hLy, _⟩ := hGy g
  obtain ⟨Lc, hLc, hLc2⟩ := hGc g
  -- a waiting lane's next reference event is a collective, recorded in the group log
  have hC : ∀ j ∈ K.ids, K.gid j = g → ∀ c' k', K.step (S j) = .coll t c' k' →
      ∃ q fr, c.H j = q ++ .coll fr :: H j ∧ fr.2 j = some c' ∧ fr.1 = t ∧
        ∃ A, Lc = A ++ fr :: Ly := by
    intro j hj hg c' k' hst
    obtain ⟨⟨mi, hrep⟩, _⟩ := hWy j hj
    obtain ⟨q, e, y, hce, hr⟩ := next_ev K hWc hcs hj (hsuf j hj) hrep (by simp [hst])
    obtain ⟨fr, rfl, _⟩ := rstep_coll K hst hr
    obtain ⟨s, mi', c'', k'', hrep', hst', hfr⟩ := (hWc j hj).2 q fr (H j) hce
    rw [hrep] at hrep'; cases hrep'
    rw [hst] at hst'; cases hst'
    refine ⟨q, fr, hce, hfr, rfl, ?_⟩
    obtain ⟨pre, hpre, hor, _⟩ := hLy j hj hg
    have : pre = [] := by
      rcases hor with h | h
      · exact h
      · simp [hst] at h
    subst this
    obtain ⟨prc, hprc, _, _⟩ := hLc j hj hg
    refine ⟨prc ++ colls q, ?_⟩
    rw [hprc, hce]; simp [hpre]
  obtain ⟨j0, hj0, hg0, c0, k0, hst0⟩ := hex
  obtain ⟨q0, fr0, _, _, hfr0t, A0, hA0⟩ := hC j0 hj0 hg0 c0 k0 hst0
  have hfr0 : fr0 = (t, part K S g) := by
    refine Prod.ext hfr0t (funext fun j => ?_)
    show fr0.2 j = part K S g j
    by_cases hj : j ∈ K.ids ∧ K.gid j = g
    · rcases hall j hj.1 hj.2 with hh | ⟨c', k', hst⟩
      · -- an exited lane: the reference log has this collective among the ones it skipped
        rw [part_none_of_halt K hh]
        obtain ⟨⟨mi, hrep⟩, _⟩ := hWy j hj.1
        have hce := stopped_eq K hWc hj.1 (hsuf j hj.1) hrep (Or.inl hh)
        obtain ⟨pre, hpre, _, _⟩ := hLy j hj.1 hj.2
        obtain ⟨prc, hprc, _, hnone⟩ := hLc j hj.1 hj.2
        rw [hce] at hprc
        have : prc = A0 ++ fr0 :: pre := by
          rw [hA0, hpre] at hprc
          exact (List.append_cancel_right (by simpa using hprc)).symm
        exact hnone fr0 (by rw [this]; simp)
      · rw [part_of_coll K hj.1 hj.2 hst]
        obtain ⟨_, fr, _, hfr, _, A, hA⟩ := hC j hj.1 hj.2 c' k' hst
        rw [hA0] at hA
        rw [append_cons_cancel hA]; exact hfr
    · rw [part_none_of_not K hj]
      cases h : fr0.2 j with
      | none => rfl
      | some x =>
        exact absurd (hLc2 fr0 (by rw [hA0]; simp) j (by simp [h])) hj
  intro j hj cj hp
  obtain ⟨_, hg, t', k, hst⟩ := part_eq_some K hp
  have htt : t' = t := by
    rcases hall j hj hg with h | ⟨c2, k2, h⟩
    · rw [hst] at h; cases h
    · rw [hst] at h; cases h; rfl
  subst htt
  obtain ⟨q, fr, hce, _, _, A, hA⟩ := hC j hj hg cj k hst
  rw [hA0] at hA
  have : fr = fr0 := (append_cons_cancel hA).symm
  rw [this, hfr0] at hce
  exact ⟨q, hce⟩

/-- Parameterized `track`, shared by `Phases.track` and `PhasesLast.trackL`. -/
theorem trackAt {P : α → Prop} {c : XCfg σ α V T C ι} (hc : XStar K (XCfg.start S0 m0) c)
    (hcs : Stopped K c.S)
    (hPrd : ∀ i ∈ K.ids, ∀ a, HReads K S0 m0 i (c.H i) a → P a)
    (hPex : ∀ a, P a → ∀ i ∈ K.ids, ∀ j ∈ K.ids, i ≠ j →
      HWrites K S0 m0 i (c.H i) a → ¬ HReads K S0 m0 j (c.H j) a ∧ ¬ HWrites K S0 m0 j (c.H j) a)
    {y : XCfg σ α V T C ι} (hy : XStar K (XCfg.start S0 m0) y) :
    (∀ i ∈ K.ids, y.H i <:+ c.H i) ∧ MemInvAt K S0 m0 P c.H y := by
  obtain ⟨hWc, hGc⟩ := xstar_inv K S0 m0 hc
  have hrok := (self_trackAt K hPrd hPex hc (fun _ _ => List.suffix_refl _)).2
  induction hy with
  | refl => exact ⟨fun _ _ => by simp [XCfg.start], memInvAt_start K P c.H⟩
  | @tail y z hy hs ih =>
    obtain ⟨hsuf, hmem⟩ := ih
    obtain ⟨hWy, hGy⟩ := xstar_inv K S0 m0 hy
    cases hs with
    | @rd S m H i a k hi hst =>
      obtain ⟨mi, hrep, hag⟩ := hmem.1 i hi
      obtain ⟨q, _, _, hce, hr⟩ := next_ev K hWc hcs hi (hsuf i hi) hrep (by simp [hst])
      obtain ⟨v, rfl, _⟩ := rstep_rd K hst hr
      obtain ⟨_, _, _, _, hrep', hst', hv⟩ := hrok i hi q v (H i) hce
      rw [hrep] at hrep'; cases hrep'; rw [hst] at hst'; cases hst'
      have hR : HReads K S0 m0 i (c.H i) a := ⟨q, _, H i, S i, mi, k, hce, hrep, hst⟩
      have hma : m a = v := hv ▸ hag a (hPrd i hi a hR) (Or.inl hR)
      refine ⟨fun j hj => ?_, memInvAt_keep K hmem rfl fun j _ mj hj' => ?_⟩
      · by_cases hji : j = i
        · subst hji; simp only [upd_same, hma]; exact ⟨q, hce.symm⟩
        · simp only [upd, hji, ite_false]; exact hsuf j hj
      · by_cases hji : j = i
        · subst hji; rw [hrep] at hj'; cases hj'; simp [upd, replay_cons, hrep, rstep, hst]
        · simpa [upd, hji] using hj'
    | @wr S m H i a v n hi hst =>
      obtain ⟨mi, hrep, _⟩ := hmem.1 i hi
      obtain ⟨q, _, _, hce, hr⟩ := next_ev K hWc hcs hi (hsuf i hi) hrep (by simp [hst])
      obtain ⟨rfl, _⟩ := rstep_wr K hst hr
      have hW : HWrites K S0 m0 i (c.H i) a := ⟨q, _, H i, S i, mi, v, n, hce, hrep, hst⟩
      refine ⟨fun j hj => ?_, memInvAt_write K hPex hmem hi hW hrep
        (by simp [upd, replay_cons, hrep, rstep, hst])
        (fun j hj => by simp [upd, hj]) (fun j hj => by simp [upd, hj]) rfl⟩
      by_cases hji : j = i
      · subst hji; simp only [upd_same]; exact ⟨q, hce.symm⟩
      · simp only [upd, hji, ite_false]; exact hsuf j hj
    | @coll S m H g t hex hall =>
      have hnext := coll_next K hWc hGc hcs hWy hGy hsuf hex hall
      refine ⟨fun j hj => ?_, memInvAt_keep K hmem rfl fun j hj mj hrep => ?_⟩
      · cases hp : part K S g j with
        | none => simp only [fireH_of_none K hp]; exact hsuf j hj
        | some cj =>
          simp only [fireH_of_some K hp]
          obtain ⟨q, hq⟩ := hnext j hj cj hp; exact ⟨q, hq.symm⟩
      · cases hp : part K S g j with
        | none => simp only [fire_of_none K hp, fireH_of_none K hp]; exact hrep
        | some _ =>
          obtain ⟨_, hg, _, _, hst⟩ := part_eq_some K hp
          simp only [fire_of_coll K hj hg hst, fireH_of_some K hp, replay_cons, hrep, rstep, hst, Option.bind_some]

/-- **Tracking.** Fix a recorded execution `c` of one barrier interval that ends stopped and
passes the race check. Every execution `y` from the same start follows it: each thread's history
is a prefix of its history in `c`, and memory agrees with private views on `c`'s footprints. -/
theorem track {c : XCfg σ α V T C ι} (hc : XStar K (XCfg.start S0 m0) c) (hcs : Stopped K c.S)
    (hrf : RaceFree K S0 m0 c.H) {y : XCfg σ α V T C ι} (hy : XStar K (XCfg.start S0 m0) y) :
    (∀ i ∈ K.ids, y.H i <:+ c.H i) ∧ MemInv K S0 m0 c.H y :=
  let ⟨hs, hm⟩ := trackAt K hc hcs (P := fun _ => True) (fun _ _ _ _ => trivial)
    (fun a _ i hi j hj hij => hrf i hi j hj hij a) hy
  ⟨hs, (memInv_iff_at K).mpr hm⟩

end Track

/-! ## Main theorems -/

section Main
variable [DecidableEq α] [DecidableEq ι] [DecidableEq G] (K : Kernel σ α V ι T C R G)

/-- Shared state & history agreement helper for `epoch_det`, `epoch_detL`, and `epoch_det_sg`. -/
theorem epoch_det_SH {S0 : ι → σ} {m0 : α → V} {c y : XCfg σ α V T C ι}
    (hc : XStar K (XCfg.start S0 m0) c) (hy : XStar K (XCfg.start S0 m0) y)
    (hsuf : ∀ i ∈ K.ids, y.H i <:+ c.H i) (hds : Stopped K y.S) :
    (∀ i ∈ K.ids, c.H i = y.H i) ∧ y.S = c.S := by
  obtain ⟨hWc, _⟩ := xstar_inv K S0 m0 hc
  obtain ⟨hWy, _⟩ := xstar_inv K S0 m0 hy
  have hH : ∀ i ∈ K.ids, c.H i = y.H i := fun i hi => by
    obtain ⟨⟨_, hrep⟩, _⟩ := hWy i hi
    exact stopped_eq K hWc hi (hsuf i hi) hrep (hds i hi)
  refine ⟨hH, funext fun i => ?_⟩
  by_cases hi : i ∈ K.ids
  · obtain ⟨⟨_, hrep⟩, _⟩ := hWy i hi
    obtain ⟨⟨_, hrc⟩, _⟩ := hWc i hi
    rw [hH i hi, hrep] at hrc
    exact (Prod.mk.inj (Option.some.inj hrc)).1
  · rw [(xstar_frame K hy i hi).1, (xstar_frame K hc i hi).1]

/-- **One barrier interval, with collectives.** Let `c` be a recorded execution of the interval
from `(S0, m0)` (any schedule, e.g. the interpreter's) that ends with every thread exited or at a
barrier and passes the race check on its recorded footprints. Then every execution of the
interval from `(S0, m0)` that ends with every thread exited or at a barrier ends in exactly
`c`'s thread states and memory. -/
theorem epoch_det {S0 : ι → σ} {m0 : α → V} {c : XCfg σ α V T C ι}
    (hc : XStar K (XCfg.start S0 m0) c) (hcs : Stopped K c.S) (hrf : RaceFree K S0 m0 c.H)
    {d : Config σ α V ι} (hd : Star (WStep K) (S0, m0) d) (hds : Stopped K d.1) :
    d = (c.S, c.m) := by
  obtain ⟨y, hy, rfl⟩ := lift K (XCfg.start S0 m0) hd
  obtain ⟨hsuf, hmem⟩ := track K hc hcs hrf hy
  have hcmem := (self_track K hrf hc (fun _ _ => List.suffix_refl _)).1
  obtain ⟨hH, hS⟩ := epoch_det_SH K hc hy hsuf hds
  have hm : y.m = c.m := funext fun a => by
    by_cases hw : ∃ i ∈ K.ids, HWrites K S0 m0 i (c.H i) a
    · obtain ⟨i, hi, hwa⟩ := hw
      obtain ⟨mi, hrep, hag⟩ := hmem.1 i hi
      obtain ⟨mc, hrc, hagc⟩ := hcmem.1 i hi
      rw [hH i hi, hrep] at hrc
      rw [hag a (Or.inr hwa), hagc a (Or.inr hwa), (Prod.mk.inj (Option.some.inj hrc)).2]
    · exact (hmem.2 a fun i hi h => hw ⟨i, hi, h⟩).trans (hcmem.2 a fun i hi h => hw ⟨i, hi, h⟩).symm
  rw [hS, hm]

/-- A whole-kernel execution is an interval execution, possibly followed by a barrier and the
rest of the execution. -/
theorem star_split {x d : Config σ α V ι} (h : Star (PStep K) x d) :
    Star (WStep K) x d ∨ ∃ y t, Star (WStep K) x y ∧
      (∀ j ∈ K.ids, ∃ n, K.step (y.1 j) = .bar t n) ∧ Star (PStep K) (barFire K y.1, y.2) d := by
  induction h with
  | refl => exact Or.inl (Star.refl _)
  | tail _ hs ih =>
    rcases ih with h1 | ⟨y, t, hy, hbar, hrest⟩
    · cases hs with
      | within hw => exact Or.inl (Star.tail h1 hw)
      | @bar S m t hbar => exact Or.inr ⟨(S, m), t, h1, hbar, Star.refl _⟩
    · exact Or.inr ⟨y, t, hy, hbar, Star.tail hrest hs⟩

/-- Shared `last` step of `phased_det`, `phased_seq_det`, `phased_detL`, and `phased_det_sg`. -/
theorem phased_last_of {S0 S' : ι → σ} {m0 M : α → V} (hne : K.ids ≠ [])
    (hdet : ∀ d, Star (WStep K) (S0, m0) d → Stopped K d.1 → d = (S', M))
    (hh : ∀ i ∈ K.ids, K.step (S' i) = .halt)
    {d : Config σ α V ι} (hd : Star (PStep K) (S0, m0) d)
    (hdh : ∀ i ∈ K.ids, K.step (d.1 i) = .halt) : d = (S', M) := by
  obtain ⟨i0, hi0⟩ := List.exists_mem_of_ne_nil _ hne
  rcases star_split K hd with h1 | ⟨y, t, hy, hbar, _⟩
  · exact hdet d h1 (fun i hi => Or.inl (hdh i hi))
  · have := hdet y hy (fun i hi => Or.inr ⟨t, hbar i hi⟩)
    obtain ⟨n, hn⟩ := hbar i0 hi0; rw [this, hh i0 hi0] at hn; cases hn

/-- Shared `next` step of `phased_det`, `phased_seq_det`, `phased_detL`, and `phased_det_sg`. -/
theorem phased_next_of {S0 S' : ι → σ} {m0 M : α → V} {t : T} {fin : Config σ α V ι}
    (hne : K.ids ≠ [])
    (hdet : ∀ d, Star (WStep K) (S0, m0) d → Stopped K d.1 → d = (S', M))
    (hb : ∀ i ∈ K.ids, ∃ n, K.step (S' i) = .bar t n)
    (ih : ∀ d, Star (PStep K) (barFire K S', M) d → (∀ i ∈ K.ids, K.step (d.1 i) = .halt) → d = fin)
    {d : Config σ α V ι} (hd : Star (PStep K) (S0, m0) d)
    (hdh : ∀ i ∈ K.ids, K.step (d.1 i) = .halt) : d = fin := by
  obtain ⟨i0, hi0⟩ := List.exists_mem_of_ne_nil _ hne
  rcases star_split K hd with h1 | ⟨y, t', hy, hbar, hrest⟩
  · have := hdet d h1 (fun i hi => Or.inl (hdh i hi))
    obtain ⟨n, hn⟩ := hb i0 hi0; subst this; have h0 := hdh i0 hi0; rw [h0] at hn; cases hn
  · have := hdet y hy (fun i hi => Or.inr ⟨t', hbar i hi⟩)
    rw [this] at hrest; exact ih d hrest hdh

/-- The run the interpreter performs and checks: barrier interval by barrier interval, each
interval a recorded execution (any schedule respecting the firing rules) that passes the race
check on its own recorded footprints and ends either with all threads exited (`last`) or with
all threads at the same barrier (`next`), after which the barrier fires. -/
inductive Run : (ι → σ) → (α → V) → Config σ α V ι → Prop
  | last {S0 : ι → σ} {m0 : α → V} (c : XCfg σ α V T C ι) :
      XStar K (XCfg.start S0 m0) c → (∀ i ∈ K.ids, K.step (c.S i) = .halt) →
      RaceFree K S0 m0 c.H → Run S0 m0 (c.S, c.m)
  | next {S0 : ι → σ} {m0 : α → V} {fin : Config σ α V ι} (c : XCfg σ α V T C ι) (t : T) :
      XStar K (XCfg.start S0 m0) c → (∀ i ∈ K.ids, ∃ n, K.step (c.S i) = .bar t n) →
      RaceFree K S0 m0 c.H → Run (barFire K c.S) c.m fin → Run S0 m0 fin

/-- **Schedule independence of phased kernels.** If the interpreter's run `Run K S0 m0 fin`
passes the race check in every barrier interval, then every complete execution of the kernel
(threads interleave freely, collectives fire per simdgroup once their lanes have arrived,
barriers fire once all threads have arrived) ends in exactly `fin`. -/
theorem phased_det (hne : K.ids ≠ []) {S0 : ι → σ} {m0 : α → V} {fin : Config σ α V ι}
    (hr : Run K S0 m0 fin) :
    ∀ d, Star (PStep K) (S0, m0) d → (∀ i ∈ K.ids, K.step (d.1 i) = .halt) → d = fin := by
  induction hr with
  | last c hc hch hrf =>
    exact fun d hd hdh => phased_last_of K hne
      (fun d' hd' hds' => epoch_det K hc (fun i hi => Or.inl (hch i hi)) hrf hd' hds') hch hd hdh
  | next c t hc hcb hrf _ ih =>
    exact fun d hd hdh => phased_next_of K hne
      (fun d' hd' hds' => epoch_det K hc (fun i hi => Or.inr ⟨t, hcb i hi⟩) hrf hd' hds') hcb ih hd hdh

/-! ## Barrier-only kernels: composing `seq_sound` across barrier intervals -/

/-- The `Epoch` thread of a phased thread: it runs until its next synchronisation point. -/
def proj (step : σ → PAct σ α V T C R) (s : σ) : Act σ α V :=
  match step s with
  | .rd a k => .rd a k
  | .wr a v n => .wr a v n
  | _ => .halt

theorem reach_frame {x d : Config σ α V ι} (h : Reach (proj K.step) K.ids x d) :
    ∀ j, j ∉ K.ids → d.1 j = x.1 j := by
  induction h with
  | refl => exact fun _ _ => rfl
  | tail _ hs ih =>
    intro j hj
    cases hs with
    | rd hi _ | wr hi _ =>
      have : j ≠ _ := fun he => hj (he ▸ hi)
      simpa only [upd, this, ite_false] using ih j hj

/-- The interpreter's sequential run of a kernel without collectives: in each barrier interval
the threads run one after another (`Seq` on the projected threads), the measured check `SeqDRF`
passes, and the interval ends in thread states `S'` (those of the sequential run, which
`seq_reach` shows is an interleaving) that are all exited (`last`) or all at the same barrier
(`next`). -/
inductive SeqRun : (ι → σ) → (α → V) → Config σ α V ι → Prop
  | last {S0 : ι → σ} {m0 M : α → V} {starts : List (ι × (α → V))} {S' : ι → σ} :
      Seq (proj K.step) S0 K.ids m0 starts M → SeqDRF (proj K.step) S0 starts →
      Reach (proj K.step) K.ids (S0, m0) (S', M) → (∀ i ∈ K.ids, K.step (S' i) = .halt) →
      SeqRun S0 m0 (S', M)
  | next {S0 : ι → σ} {m0 M : α → V} {starts : List (ι × (α → V))} {S' : ι → σ} {t : T}
      {fin : Config σ α V ι} :
      Seq (proj K.step) S0 K.ids m0 starts M → SeqDRF (proj K.step) S0 starts →
      Reach (proj K.step) K.ids (S0, m0) (S', M) → (∀ i ∈ K.ids, ∃ n, K.step (S' i) = .bar t n) →
      SeqRun (barFire K S') M fin → SeqRun S0 m0 fin

/-- One barrier interval of the sequential run, via `seq_sound`: an execution that stops (all
threads exited or at a barrier) never fires a collective and ends where the sequential run
ends. -/
theorem seq_epoch (hnd : K.ids.Nodup) {S0 S' : ι → σ} {m0 M : α → V}
    {starts : List (ι × (α → V))}
    (hseq : Seq (proj K.step) S0 K.ids m0 starts M) (hdrf : SeqDRF (proj K.step) S0 starts)
    (hR : Reach (proj K.step) K.ids (S0, m0) (S', M)) (hS' : Stopped K S')
    {d : Config σ α V ι} (hd : Star (WStep K) (S0, m0) d) (hds : Stopped K d.1) :
    d = (S', M) := by
  obtain ⟨hDRF, _⟩ := seq_sound (proj K.step) K.ids S0 m0 hnd hseq hdrf
  have pdone : ∀ {c : Config σ α V ι}, Stopped K c.1 → Done (proj K.step) K.ids c :=
    fun hS i hi => (hS i hi).elim (by simp [proj, ·]) (fun ⟨_, _, h⟩ => by simp [proj, h])
  have hdoneS' := pdone (c := (S', M)) hS'
  obtain ⟨hfin, _⟩ := final_mem_eq_solo (proj K.step) K.ids S0 m0 hDRF hR hdoneS'
  have hreachAll : ∀ {e : Config σ α V ι}, Star (WStep K) (S0, m0) e →
      Reach (proj K.step) K.ids (S0, m0) e := by
    intro e he; induction he with
    | refl => exact Reach.refl _
    | tail _ hs ih =>
      cases hs with
      | rd hi hst => exact Reach.tail ih (IStep.rd hi (by simp [proj, hst]))
      | wr hi hst => exact Reach.tail ih (IStep.wr hi (by simp [proj, hst]))
      | @coll S _ _ _ hex _ =>
        obtain ⟨j, hj, _, _, _, hst⟩ := hex
        obtain ⟨_, _, hkj, _⟩ := (inv_reach (proj K.step) K.ids S0 m0 hDRF ih).1 j hj
        obtain ⟨_, _, hk', hh', _⟩ := hfin j hj
        have hEq : S j = S' j := (halt_unique (proj K.step) hkj (by simp [proj, hst]) hk' hh').1
        rcases hS' j hj with h | ⟨_, _, h⟩ <;> rw [← hEq, hst] at h <;> cases h
  have hreach := hreachAll hd
  obtain ⟨h1, h2⟩ := final_unique (proj K.step) K.ids S0 m0 hDRF hreach (pdone hds) hR hdoneS'
  obtain ⟨d1, d2⟩ := d
  have : d1 = S' := funext fun i =>
    if hi : i ∈ K.ids then h1 i hi else (reach_frame K hreach i hi).trans (reach_frame K hR i hi).symm
  simp only at h2; rw [this, h2]

/-- **Corollary (barrier-only kernels).** Composing `seq_sound` across barrier intervals: if in
every interval the interpreter's sequential run passes `SeqDRF`, every complete execution of the
kernel ends where the sequential run ends. -/
theorem phased_seq_det (hne : K.ids ≠ []) (hnd : K.ids.Nodup) {S0 : ι → σ} {m0 : α → V}
    {fin : Config σ α V ι} (hr : SeqRun K S0 m0 fin) :
    ∀ d, Star (PStep K) (S0, m0) d → (∀ i ∈ K.ids, K.step (d.1 i) = .halt) → d = fin := by
  induction hr with
  | last hseq hdrf hR hh =>
    exact fun d hd hdh => phased_last_of K hne
      (fun d' hd' hds' => seq_epoch K hnd hseq hdrf hR (fun i hi => Or.inl (hh i hi)) hd' hds') hh hd hdh
  | @next _ _ _ _ _ t _ hseq hdrf hR hb _ ih =>
    exact fun d hd hdh => phased_next_of K hne
      (fun d' hd' hds' => seq_epoch K hnd hseq hdrf hR (fun i hi => Or.inr ⟨t, hb i hi⟩) hd' hds') hb ih hd hdh

end Main

end AIRLean.Phases
