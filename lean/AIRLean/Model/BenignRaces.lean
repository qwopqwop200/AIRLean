import AIRLean.Model.Epoch


/-!
# The interpreter's benign-race rules

`tests/sem_ref/machine.py` labels some races benign, and triage dismisses benign races
(`airlean/analyze.py`, `_is_benign`). A wrong label is a missed bug, so each rule must imply
that the kernel's output does not depend on the schedule. This file models the rules' exact
conditions and proves that, or gives a counterexample.

## Write/write rules on one 4-byte word (`Machine.rec`, `Machine._conflict`, `Machine.flush_ww`)

One word (bytes `β`) in one barrier interval; a trace is the list of plain writes to it, latest
first. Each write has a thread, a byte mask and values. The interpreter keeps one record per
thread: the union of its byte masks and a snapshot of the word. Two snapshot rules:

* `recOld`: the word after the thread's latest write (the interpreter until 2026-12-14);
* `recNew`: for bytes the latest write did not cover, the thread's own earlier value.

`_same_value` (pairwise) compares a new write with every other thread's record; `flush_ww`
compares all records at the end of the interval. Another interleaving of the same per-thread
writes (`Interleaving`) must end with the same word.

* `recNew_last`: a `recNew` snapshot holds, per byte of its mask, the thread's last value.
* `final_unique_of_agree`: if all threads' last values of each byte agree (`AgreeLast`), every
  interleaving ends with the same word.
* `flush_sound`, `pairwise_sound`: `flush_ww`'s and `_same_value`'s conditions on `recNew`
  records imply `AgreeLast`, so both rules are sound with merged snapshots.
* `word_snap_unsound`: with `recOld` snapshots `flush_ww`'s condition holds on a two-thread
  trace whose two interleavings end with different words.

The hypotheses that tie this to the interpreter: every writer of the interval has a record
(the record list is not capped), and each thread writes the same values in every schedule.

## Test-and-set (`compile._flag_reads`, `Machine._flag_set`)

`if (flag == C) flag = K;` where the loaded value has no other use: each instance loads the
flag (state `chk (p x)`), then stores `K` if the test held, then is `done` with no memory of
the loaded value. `tas_final`: every complete interleaving of any number of instances ends
with the flag `if p x0 then K else x0` and every instance done. `tas_old_value_differs`: an
instance that keeps the loaded value ends differently in two schedules.
-/

namespace AIRLean.BenignRaces

open AIRLean.Epoch (upd upd_same upd_other)

/-! ## Write/write rules -/

section Word
variable {T β V : Type} [DecidableEq T]

/-- A plain write of thread `t` to the bytes `W` of the word, with values `val`. -/
structure Ev (T β V : Type) where
  t : T
  W : β → Bool
  val : β → V

/-- A thread's record: the bytes it wrote and a snapshot of the word. -/
structure Rec (β V : Type) where
  mask : β → Bool
  snap : β → V

/-- The word after a trace (latest write first). -/
def mem (m0 : β → V) : List (Ev T β V) → β → V
  | [] => m0
  | e :: es => fun i => if e.W i then e.val i else mem m0 es i

/-- The interpreter's old record: snapshot = the word after the thread's latest write. -/
def recOld (m0 : β → V) (t : T) : List (Ev T β V) → Rec β V
  | [] => ⟨fun _ => false, m0⟩
  | e :: es =>
    if e.t = t then ⟨fun i => e.W i || (recOld m0 t es).mask i, mem m0 (e :: es)⟩
    else recOld m0 t es

/-- The fixed record: bytes the latest write did not cover keep the thread's earlier value. -/
def recNew (m0 : β → V) (t : T) : List (Ev T β V) → Rec β V
  | [] => ⟨fun _ => false, m0⟩
  | e :: es =>
    if e.t = t then
      ⟨fun i => e.W i || (recNew m0 t es).mask i,
       fun i => if (recNew m0 t es).mask i && !e.W i then (recNew m0 t es).snap i
                else mem m0 (e :: es) i⟩
    else recNew m0 t es

/-- Thread `t`'s last value of byte `i`, if it wrote it. -/
def lastVal (t : T) (i : β) : List (Ev T β V) → Option V
  | [] => none
  | e :: es => if e.t = t ∧ e.W i = true then some (e.val i) else lastVal t i es

/-- Two traces are interleavings of the same per-thread write sequences. -/
def Interleaving (tr tr' : List (Ev T β V)) : Prop :=
  ∀ t, tr.filter (fun e => decide (e.t = t)) = tr'.filter (fun e => decide (e.t = t))

/-- All threads that wrote byte `i` last wrote the same value. -/
def AgreeLast (tr : List (Ev T β V)) : Prop :=
  ∀ t t' i v v', lastVal t i tr = some v → lastVal t' i tr = some v' → v = v'

/-- `flush_ww`'s condition on records `R`: the snapshots of two threads agree on every byte
both masks hold. -/
def FlushOK (R : T → Rec β V) : Prop :=
  ∀ t t' i, (R t).mask i = true → (R t').mask i = true → (R t).snap i = (R t').snap i

/-- `_same_value`'s condition, checked at every write against the other threads' records. -/
def PairOK (m0 : β → V) : List (Ev T β V) → Prop
  | [] => True
  | e :: es => (∀ t, t ≠ e.t → ∀ i, e.W i = true → (recNew m0 t es).mask i = true →
      (recNew m0 t es).snap i = e.val i) ∧ PairOK m0 es

theorem recNew_last (m0 : β → V) (t : T) (i : β) : ∀ tr : List (Ev T β V),
    ((recNew m0 t tr).mask i = true → lastVal t i tr = some ((recNew m0 t tr).snap i)) ∧
    ((recNew m0 t tr).mask i = false → lastVal t i tr = none)
  | [] => by simp [recNew, lastVal]
  | e :: es => by
    have ih := recNew_last m0 t i es
    by_cases he : e.t = t
    · by_cases hw : e.W i = true
      · simp [recNew, lastVal, he, hw, mem]
      · have hw' : e.W i = false := by simpa using hw
        simp only [recNew, lastVal, he, hw', ite_true, Bool.false_or, Bool.not_false,
          Bool.and_true]
        refine ⟨fun h => ?_, ih.2⟩
        simp only [h, ite_true]; exact ih.1 h
    · simp only [recNew, lastVal, he, false_and, ite_false]; exact ih

theorem lastVal_filter (t : T) (i : β) : ∀ tr : List (Ev T β V),
    lastVal t i tr = lastVal t i (tr.filter (fun e => decide (e.t = t)))
  | [] => rfl
  | e :: es => by
    by_cases he : e.t = t
    · simp only [List.filter, he, decide_true, lastVal, true_and]
      rw [← lastVal_filter t i es]
    · simp only [List.filter, he, decide_false, lastVal, false_and, ite_false]
      exact lastVal_filter t i es

theorem interleaving_lastVal {tr tr' : List (Ev T β V)} (h : Interleaving tr tr') (t : T)
    (i : β) : lastVal t i tr = lastVal t i tr' := by
  rw [lastVal_filter, h t, ← lastVal_filter]

/-- The word's byte `i` is the common last value, or the start value if nobody wrote it. -/
theorem mem_of_agree (m0 : β → V) (i : β) (v : V) : ∀ tr : List (Ev T β V),
    (∀ t, lastVal t i tr = none ∨ lastVal t i tr = some v) →
    mem m0 tr i = v ∨ (mem m0 tr i = m0 i ∧ ∀ t, lastVal t i tr = none)
  | [] => fun _ => Or.inr ⟨rfl, fun _ => rfl⟩
  | e :: es => fun h => by
    by_cases hw : e.W i = true
    · left
      have := h e.t
      simp only [lastVal, hw, and_self, ite_true] at this
      simp only [mem, hw, ite_true]
      rcases this with h1 | h1
      · cases h1
      · exact Option.some.inj h1
    · have hw' : e.W i = false := by simpa using hw
      have hs : ∀ t, lastVal t i (e :: es) = lastVal t i es := by
        intro t; simp [lastVal, hw']
      simp only [mem, hw', Bool.false_eq_true, ite_false]
      simp only [hs] at h ⊢
      exact mem_of_agree m0 i v es h

/-- **Last-value rule.** If every thread's last value of each byte agrees, every interleaving
of the same per-thread writes ends with the same word. -/
theorem final_unique_of_agree (m0 : β → V) {tr tr' : List (Ev T β V)}
    (hag : AgreeLast tr) (hil : Interleaving tr tr') : mem m0 tr = mem m0 tr' := by
  funext i
  by_cases hex : ∃ t v, lastVal t i tr = some v
  · obtain ⟨t0, v, h0⟩ := hex
    have hall : ∀ t, lastVal t i tr = none ∨ lastVal t i tr = some v := by
      intro t
      cases hl : lastVal t i tr with
      | none => exact Or.inl rfl
      | some w => exact Or.inr (by rw [hag t t0 i w v hl h0])
    have hall' : ∀ t, lastVal t i tr' = none ∨ lastVal t i tr' = some v := by
      intro t; rw [← interleaving_lastVal hil]; exact hall t
    have h0' : lastVal t0 i tr' = some v := by rw [← interleaving_lastVal hil]; exact h0
    rcases mem_of_agree m0 i v tr hall with h1 | ⟨_, h1⟩
    · rcases mem_of_agree m0 i v tr' hall' with h2 | ⟨_, h2⟩
      · rw [h1, h2]
      · rw [h2 t0] at h0'; cases h0'
    · rw [h1 t0] at h0; cases h0
  · have hn : ∀ t, lastVal t i tr = none := by
      intro t
      cases hl : lastVal t i tr with
      | none => rfl
      | some w => exact absurd ⟨t, w, hl⟩ hex
    have hn' : ∀ t, lastVal t i tr' = none := by
      intro t; rw [← interleaving_lastVal hil]; exact hn t
    have h1 := mem_of_agree m0 i (m0 i) tr (fun t => Or.inl (hn t))
    have h2 := mem_of_agree m0 i (m0 i) tr' (fun t => Or.inl (hn' t))
    rw [h1.elim id (·.1), h2.elim id (·.1)]

theorem mask_of_lastVal {m0 : β → V} {t : T} {i : β} {tr : List (Ev T β V)} {v : V}
    (h : lastVal t i tr = some v) :
    (recNew m0 t tr).mask i = true ∧ (recNew m0 t tr).snap i = v := by
  have hl := recNew_last m0 t i tr
  cases hm : (recNew m0 t tr).mask i with
  | false => rw [hl.2 hm] at h; cases h
  | true => rw [hl.1 hm] at h; exact ⟨rfl, (Option.some.inj h)⟩

/-- **`flush_ww` is sound with merged snapshots**: its condition on every writer's `recNew`
record gives `AgreeLast`. -/
theorem flush_sound (m0 : β → V) (tr : List (Ev T β V))
    (h : FlushOK (fun t => recNew m0 t tr)) : AgreeLast tr := by
  intro t t' i v v' hv hv'
  obtain ⟨hm, hs⟩ := mask_of_lastVal (m0 := m0) hv
  obtain ⟨hm', hs'⟩ := mask_of_lastVal (m0 := m0) hv'
  rw [← hs, ← hs', h t t' i hm hm']

/-- **`_same_value` is sound with merged snapshots**: if every write agrees, on the bytes it
shares with another thread's record, with that record's snapshot, the last values agree. -/
theorem pairwise_sound (m0 : β → V) : ∀ tr : List (Ev T β V), PairOK m0 tr → AgreeLast tr
  | [] => fun _ t _ i v _ h _ => by simp [lastVal] at h
  | e :: es => fun ⟨hp, hrest⟩ => by
    have ih := pairwise_sound m0 es hrest
    -- a last value in `e :: es` is `e`'s value or a last value in `es`
    have key : ∀ t i v, lastVal t i (e :: es) = some v →
        (t = e.t ∧ e.W i = true ∧ v = e.val i) ∨ (lastVal t i es = some v ∧ ¬(e.t = t ∧ e.W i = true)) := by
      intro t i v h
      simp only [lastVal] at h
      by_cases hc : e.t = t ∧ e.W i = true
      · simp only [hc, and_self, ite_true] at h; exact Or.inl ⟨hc.1.symm, hc.2, (Option.some.inj h).symm⟩
      · simp only [hc, ite_false] at h; exact Or.inr ⟨h, hc⟩
    -- an older last value of another thread equals `e`'s value
    have cross : ∀ t i v, t ≠ e.t → e.W i = true → lastVal t i es = some v → v = e.val i := by
      intro t i v hne hw h
      obtain ⟨hm, hs⟩ := mask_of_lastVal (m0 := m0) h
      rw [← hs]; exact hp t hne i hw hm
    intro t t' i v v' hv hv'
    rcases key t i v hv with ⟨ht, hw, rfl⟩ | ⟨h1, hn1⟩ <;>
      rcases key t' i v' hv' with ⟨ht', hw', rfl⟩ | ⟨h2, hn2⟩
    · rfl
    · exact (cross t' i v' (fun he => hn2 ⟨he.symm, hw⟩) hw h2).symm
    · exact cross t i v (fun he => hn1 ⟨he.symm, hw'⟩) hw' h1
    · exact ih t t' i v v' h1 h2

/-! ### The old whole-word snapshot: a counterexample -/

namespace Example

/-- Thread `t` writes byte `false` (byte 0) with value `v`. -/
def b0 (t : Bool) (v : Nat) : Ev Bool Bool Nat := ⟨t, fun i => !i, fun _ => v⟩
/-- Thread `t` writes byte `true` (byte 1) with value 3. -/
def b1 (t : Bool) : Ev Bool Bool Nat := ⟨t, fun i => i, fun _ => 3⟩

/-- The interpreter's order (latest first): A writes byte 0 = 0, B writes byte 0 = 1, A and B
write byte 1 = 3, with a simdgroup barrier between each thread's two writes. -/
def run : List (Ev Bool Bool Nat) := [b1 true, b1 false, b0 true 1, b0 false 0]
/-- Another interleaving: B writes byte 0 first. -/
def other : List (Ev Bool Bool Nat) := [b1 true, b1 false, b0 false 0, b0 true 1]

end Example

/-- **The whole-word snapshot is unsound for `flush_ww`.** On the trace `Example.run`,
`flush_ww`'s condition holds for `recOld` records (A's snapshot shows B's byte 0), but the
interleaving `Example.other` ends with byte 0 = 0 instead of 1. -/
theorem word_snap_unsound :
    FlushOK (fun t => recOld (fun _ => 0) t Example.run) ∧
    Interleaving Example.run Example.other ∧
    mem (fun _ => 0) Example.run false = 1 ∧ mem (fun _ => 0) Example.other false = 0 := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · intro t t' i _ _
    cases t <;> cases t' <;> cases i <;> decide
  · intro t; cases t <;> rfl

/-- The fixed snapshot rejects that trace. -/
theorem word_snap_fixed : ¬ FlushOK (fun t => recNew (fun _ => 0) t Example.run) := by
  intro h
  exact absurd (h false true false rfl rfl) (by decide)

end Word

/-! ## Test-and-set -/

section TAS
variable {ι V : Type} [DecidableEq ι] (p : V → Bool) (K : V) (ids : List ι)

/-- An instance of `if (p flag) flag = K;`: not started, loaded (the test's outcome), done. -/
inductive Pc where
  | start
  | chk (b : Bool)
  | done
deriving DecidableEq

abbrev TConf (ι V : Type) := (ι → Pc) × V

inductive TStep : TConf ι V → TConf ι V → Prop
  | load {S : ι → Pc} {x : V} {i : ι} :
      i ∈ ids → S i = .start → TStep (S, x) (upd S i (.chk (p x)), x)
  | store {S : ι → Pc} {x : V} {i : ι} :
      i ∈ ids → S i = .chk true → TStep (S, x) (upd S i .done, K)
  | skip {S : ι → Pc} {x : V} {i : ι} :
      i ∈ ids → S i = .chk false → TStep (S, x) (upd S i .done, x)

inductive TReach : TConf ι V → TConf ι V → Prop
  | refl (c) : TReach c c
  | tail {c d e} : TReach c d → TStep p K ids d e → TReach c e

/-- The invariant: off `ids` nothing moves; if the test fails on the start value the flag is
never stored; if it holds, the flag is `K` or still the start value with no instance done. -/
def TInv (x0 : V) (c : TConf ι V) : Prop :=
  (∀ i, i ∉ ids → c.1 i = .start) ∧
  (p x0 = false → c.2 = x0 ∧ ∀ i, c.1 i ≠ .chk true) ∧
  (p x0 = true → c.2 = K ∨ (c.2 = x0 ∧ ∀ i, c.1 i = .start ∨ c.1 i = .chk true))

variable {p K ids}

theorem tinv_step {x0 : V} {c d : TConf ι V} (h : TInv p K ids x0 c) (hs : TStep p K ids c d) :
    TInv p K ids x0 d := by
  obtain ⟨hoff, hf, ht⟩ := h
  cases hs with
  | @load S x i hi hst =>
    dsimp only at hoff hf ht ⊢
    refine ⟨fun j hj => ?_, fun h0 => ?_, fun h0 => ?_⟩
    · have : j ≠ i := fun e => hj (e ▸ hi)
      simp [upd_other _ _ this, hoff j hj]
    · obtain ⟨hx, hn⟩ := hf h0
      refine ⟨hx, fun j => ?_⟩
      by_cases hj : j = i
      · subst hj; simp [hx, h0]
      · simp [upd_other _ _ hj, hn j]
    · rcases ht h0 with hx | ⟨hx, hall⟩
      · exact Or.inl hx
      · refine Or.inr ⟨hx, fun j => ?_⟩
        by_cases hj : j = i
        · subst hj; simp [hx, h0]
        · simp [upd_other _ _ hj, hall j]
  | @store S x i hi hst =>
    dsimp only at hoff hf ht ⊢
    refine ⟨fun j hj => ?_, fun h0 => ?_, fun _ => Or.inl rfl⟩
    · have : j ≠ i := fun e => hj (e ▸ hi)
      simp [upd_other _ _ this, hoff j hj]
    · exact absurd hst ((hf h0).2 i)
  | @skip S x i hi hst =>
    dsimp only at hoff hf ht ⊢
    refine ⟨fun j hj => ?_, fun h0 => ?_, fun h0 => ?_⟩
    · have : j ≠ i := fun e => hj (e ▸ hi)
      simp [upd_other _ _ this, hoff j hj]
    · obtain ⟨hx, hn⟩ := hf h0
      refine ⟨hx, fun j => ?_⟩
      by_cases hj : j = i
      · subst hj; simp
      · simp [upd_other _ _ hj, hn j]
    · rcases ht h0 with hx | ⟨_, hall⟩
      · exact Or.inl hx
      · rcases hall i with h | h <;> rw [hst] at h <;> cases h

theorem tinv_reach {x0 : V} {c : TConf ι V} (h : TReach p K ids ((fun _ => .start), x0) c) :
    TInv p K ids x0 c := by
  induction h with
  | refl => exact ⟨fun _ _ => rfl, fun _ => ⟨rfl, fun _ => by simp⟩, fun _ => Or.inr ⟨rfl, fun _ => Or.inl rfl⟩⟩
  | tail _ hs ih => exact tinv_step ih hs

/-- **Test-and-set is schedule independent.** Every complete interleaving of the instances
(at least one) ends with every instance done and the flag `K` if the test held on the start
value, else the start value. -/
theorem tas_final {x0 : V} {c : TConf ι V} (hne : ids ≠ [])
    (h : TReach p K ids ((fun _ => .start), x0) c) (hdone : ∀ i ∈ ids, c.1 i = .done) :
    c = ((fun i => if i ∈ ids then .done else .start), if p x0 then K else x0) := by
  obtain ⟨hoff, hf, ht⟩ := tinv_reach h
  obtain ⟨S, x⟩ := c
  dsimp only at hoff hf ht hdone
  have hx : x = if p x0 then K else x0 := by
    cases hp : p x0
    · simpa using (hf hp).1
    · rcases ht hp with hx | ⟨_, hall⟩
      · simpa using hx
      · obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil ids hne
        rcases hall i with h' | h' <;> rw [hdone i hi] at h' <;> cases h'
  refine Prod.ext ?_ hx
  funext i
  by_cases hi : i ∈ ids
  · simp [hi, hdone i hi]
  · simp [hi, hoff i hi]

/-- If an instance kept the loaded value (here: as its final state `chk b`, never moving on),
two schedules of two instances `if (x == 0) x = 1` from `x = 0` give instance `false`
different values: `true` (it loaded first) or `false` (the other stored first). -/
theorem tas_old_value_differs :
    TReach (fun x : Nat => x == 0) 1 [false, true] ((fun _ => .start), 0)
      (upd (upd (fun _ => .start) false (.chk true)) true (.chk true), 0) ∧
    TReach (fun x : Nat => x == 0) 1 [false, true] ((fun _ => .start), 0)
      (upd (upd (upd (fun _ => .start) true (.chk true)) true .done) false (.chk false), 1) := by
  constructor
  · exact TReach.tail (TReach.tail (TReach.refl _) (TStep.load (i := false) (by simp) rfl))
      (TStep.load (i := true) (by simp) rfl)
  · exact TReach.tail (TReach.tail (TReach.tail (TReach.refl _)
      (TStep.load (i := true) (by simp) rfl)) (TStep.store (i := true) (by simp) rfl))
      (TStep.load (i := false) (by simp) rfl)

end TAS

end AIRLean.BenignRaces
