import AIRLean.Check.Race

/-!
# Relaxed atomics: the memory model of a replayed run

`Check/Race.lean` decides a race on the items of a replayed run with happens-before `HB`:
program order and barrier order. This file gives the run the memory model of MSL with its
atomics, and proves that with relaxed atomics only, `HB` is that model's happens-before, so a
race the judge confirms in a run with atomics is a data race of the model.

## The model (RC11-style, on the scheduler's run)
A run is an array of items `MItem` in the scheduler's order: accesses with their memory order
(`notatomic` for a plain access), fences of a thread, barriers of a threadgroup firing.
* `Rf w r x`: read `r` of byte `x` reads from `w`, the last write of `x` before it (the
  scheduler's memory is sequentially consistent: every request is one step); an atomic
  read-modify-write is a read and a write. `Mo`: writes of a byte in run order. `Fr`: `r` reads
  from a write `Mo`-before `w'`, `r ≠ w'`.
* `Sw p q`: synchronises-with, MSL §6.16.1 and C++: a release (`p` an atomic write with order
  release, acq_rel or seq_cst, or a release fence of its thread before it) whose write an atomic
  read reads, followed by an acquire (the read with order acquire, acq_rel or seq_cst, or an
  acquire fence of its thread after it).
* `Hb`: program order, barrier order (the items of a threadgroup before a barrier of it fired
  and the items of it after), synchronises-with, transitively closed.
* `DataRace u i k x`: both items access byte `x`, one writes, not both are atomic, and neither
  happens before the other. An atomic-only conflict is never a data race.

## Theorems
* `hb_fwd`, `eco_fwd`: happens-before and `Eco` (`Rf`, `Mo`, `Fr`, transitively closed) only go
  forward in the run. So `coherent` (no `Hb` followed by `Eco` back, the coherence axiom) and
  `atomicity` (no write of the byte between an atomic read-modify-write's read and its write)
  hold: the scheduler's run is an execution of the model, whatever the orders.
* `hb_relaxed`: in a run with no fence and only relaxed atomics (`RelaxedOnly`: Metal's
  `memory_order_relaxed`, `monotonic` in the IR), `Hb` is contained in `Race.HB` of the run
  without its orders: relaxed atomics order nothing (MSL §6.16.1: they give atomicity and a
  modification order per location only).
* `judge_relaxed`: so a pair `Race.judge` confirms on such a run is a `DataRace` of the model,
  in an execution of the model (`coherent`, `atomicity`).

What links the run to this model: `Race.items` makes the items, and the replay counts the
fences and the atomics whose order is not relaxed (`Replay.RTh.orders`); the judge confirms
only when that count is 0. Not proved: that count (code in `Replay.liftY`). Assumption A-RLX
(`docs/lean.md`): Metal's atomics with `memory_order_relaxed` give no happens-before.
-/

namespace AIRLean.Check.Relaxed
open AIRLean.Check.Race
open AIRLean.Sem.Group (Loc)


/-- An item of the run for the memory model: an access with its memory order (`notatomic` for a
plain access), a fence of thread `th` of threadgroup `tg`, or a barrier of threadgroup `tg`. -/
inductive MItem where
  | acc (a : Acc) (ord : IR.Ordering)
  | fence (tg th : Nat) (ord : IR.Ordering)
  | bar (tg : Nat)

def MItem.tg : MItem → Nat
  | .acc a _ => a.tg
  | .fence g _ _ => g
  | .bar g => g

/-- The thread (threadgroup, index) of an access or a fence. -/
def MItem.thread? : MItem → Option (Nat × Nat)
  | .acc a _ => some (a.tg, a.th)
  | .fence g j _ => some (g, j)
  | .bar _ => none

/-- The item the race judge sees: the access without its order, the barrier; no fence. -/
def MItem.erase? : MItem → Option Item
  | .acc a _ => some (.acc a)
  | .bar g => some (.bar g)
  | .fence .. => none

def isRel : IR.Ordering → Bool
  | .release | .acq_rel | .seq_cst => true
  | _ => false

def isAcq : IR.Ordering → Bool
  | .acquire | .acq_rel | .seq_cst => true
  | _ => false

section Model
variable (u : Array MItem)

def Writes (i : Nat) (x : Loc) : Prop :=
  ∃ a o, u[i]? = some (.acc a o) ∧ a.write = true ∧ a.covers x = true

/-- Item `i` reads byte `x`: a plain read, or any atomic (a read-modify-write reads too). -/
def Reads (i : Nat) (x : Loc) : Prop :=
  ∃ a o, u[i]? = some (.acc a o) ∧ (a.write = false ∨ a.atomic = true) ∧ a.covers x = true

/-- Read `r` of `x` reads from `w`: the last write of `x` before it in the run. -/
def Rf (w r : Nat) (x : Loc) : Prop :=
  w < r ∧ Writes u w x ∧ Reads u r x ∧ ∀ j, w < j → j < r → ¬ Writes u j x

/-- The modification order of byte `x`: its writes in run order. -/
def Mo (w w' : Nat) (x : Loc) : Prop := w < w' ∧ Writes u w x ∧ Writes u w' x

/-- From-read: `r` reads from a write that `w'` follows in the modification order. -/
def Fr (r w' : Nat) (x : Loc) : Prop := r ≠ w' ∧ ∃ w, Rf u w r x ∧ Mo u w w' x

/-- Program order: two items of one thread. -/
def Po (i k : Nat) : Prop :=
  i < k ∧ ∃ p, (u[i]?.bind MItem.thread?) = some p ∧ (u[k]?.bind MItem.thread?) = some p

/-- `p` releases the atomic write `w`: `w` itself with a release order, or a release fence of
its thread before it. -/
def Release (p w : Nat) : Prop :=
  ∃ a o, u[w]? = some (.acc a o) ∧ a.atomic = true ∧
    ((p = w ∧ isRel o = true) ∨
      (Po u p w ∧ ∃ g j o', u[p]? = some (.fence g j o') ∧ isRel o' = true))

/-- `q` acquires at the atomic read `r`: `r` itself with an acquire order, or an acquire fence of
its thread after it. -/
def Acquire (r q : Nat) : Prop :=
  ∃ a o, u[r]? = some (.acc a o) ∧ a.atomic = true ∧
    ((q = r ∧ isAcq o = true) ∨
      (Po u r q ∧ ∃ g j o', u[q]? = some (.fence g j o') ∧ isAcq o' = true))

/-- Synchronises-with: a release whose write an acquire reads. -/
def Sw (p q : Nat) : Prop := ∃ w r x, Rf u w r x ∧ Release u p w ∧ Acquire u r q

/-- Happens-before of the model. -/
inductive Hb : Nat → Nat → Prop
  | po {i k : Nat} : Po u i k → Hb i k
  | bar {i b k : Nat} {x y : MItem} : i < b → b < k → u[i]? = some x → u[k]? = some y →
      x.tg = y.tg → u[b]? = some (.bar x.tg) → Hb i k
  | sw {i k : Nat} : Sw u i k → Hb i k
  | trans {i j k : Nat} : Hb i j → Hb j k → Hb i k

/-- Extended coherence order: reads-from, modification order and from-read, transitively
closed. -/
inductive Eco : Nat → Nat → Prop
  | rf {w r : Nat} {x : Loc} : Rf u w r x → Eco w r
  | mo {w w' : Nat} {x : Loc} : Mo u w w' x → Eco w w'
  | fr {r w : Nat} {x : Loc} : Fr u r w x → Eco r w
  | trans {i j k : Nat} : Eco i j → Eco j k → Eco i k

/-- A data race on byte `x`: two accesses of it, one writing, not both atomic, neither
happening before the other. -/
def DataRace (i k : Nat) (x : Loc) : Prop :=
  ∃ a b o o', u[i]? = some (.acc a o) ∧ u[k]? = some (.acc b o') ∧ a.covers x = true ∧
    b.covers x = true ∧ (a.write = true ∨ b.write = true) ∧
    ¬ (a.atomic = true ∧ b.atomic = true) ∧
    ¬ Hb u i k ∧ ¬ Hb u k i

/-- No fence in the run. -/
def NoFence : Prop := ∀ (i g j : Nat) (o : IR.Ordering), u[i]? ≠ some (MItem.fence g j o)

/-- Every atomic of the run is relaxed (`memory_order_relaxed`, the IR's `monotonic`). -/
def RelaxedOnly : Prop :=
  ∀ (i : Nat) (a : Acc) (o : IR.Ordering), u[i]? = some (MItem.acc a o) → a.atomic = true →
    o = .monotonic

end Model

/-! ## The scheduler's run is an execution of the model -/

section Exec
variable {u : Array MItem}

theorem po_fwd {i k : Nat} (h : Po u i k) : i < k := h.1

theorem release_le {p w : Nat} (h : Release u p w) : p ≤ w := by
  obtain ⟨_, _, _, _, ⟨rfl, _⟩ | ⟨hp, _⟩⟩ := h
  · exact Nat.le_refl _
  · exact Nat.le_of_lt hp.1

theorem acquire_le {r q : Nat} (h : Acquire u r q) : r ≤ q := by
  obtain ⟨_, _, _, _, ⟨rfl, _⟩ | ⟨hp, _⟩⟩ := h
  · exact Nat.le_refl _
  · exact Nat.le_of_lt hp.1

/-- **Happens-before goes forward** in the run. -/
theorem hb_fwd {i k : Nat} (h : Hb u i k) : i < k := by
  induction h with
  | po h => exact h.1
  | bar hib hbk => omega
  | sw h =>
    obtain ⟨w, r, x, hrf, hrel, hacq⟩ := h
    have := release_le hrel
    have := acquire_le hacq
    have := hrf.1
    omega
  | trans _ _ ih1 ih2 => omega

theorem fr_fwd {r w' : Nat} {x : Loc} (h : Fr u r w' x) : r < w' := by
  obtain ⟨hne, w, ⟨hwr, _, _, hnone⟩, hww', _, hw'⟩ := h
  refine Nat.lt_of_le_of_ne (Nat.le_of_not_lt fun hlt => hnone w' hww' hlt hw') ?_
  exact hne

/-- **Coherence order goes forward** in the run. -/
theorem eco_fwd {i k : Nat} (h : Eco u i k) : i < k := by
  induction h with
  | rf h => exact h.1
  | mo h => exact h.1
  | fr h => exact fr_fwd h
  | trans _ _ ih1 ih2 => omega

/-- **Coherence**: no item happens before an item that precedes it in the coherence order, and
happens-before is irreflexive. -/
theorem coherent {i k : Nat} (h : Hb u i k) : ¬ Eco u k i ∧ i ≠ k := by
  have := hb_fwd h
  exact ⟨fun he => by have := eco_fwd he; omega, by omega⟩

/-- **Atomicity**: no write of the byte comes between what an atomic read-modify-write reads and
its own write. -/
theorem atomicity {r w : Nat} {x : Loc} (hfr : Fr u r w x) (hmo : Mo u w r x) : False := by
  have := fr_fwd hfr
  have := hmo.1
  omega

end Exec

/-! ## Relaxed atomics order nothing -/

section Relaxed
variable {u : Array MItem} {t : Array Item}

theorem erase_tg {m : MItem} {it : Item} (h : m.erase? = some it) : it.tg = m.tg := by
  cases m <;> simp [MItem.erase?] at h <;> subst h <;> rfl

/-- With no fence, every item of the run is an item of the judge's run at the same position. -/
theorem erase_at (hf : NoFence u) (ht : ∀ i : Nat, t[i]? = (u[i]?).bind MItem.erase?) {i : Nat}
    {m : MItem} (hm : u[i]? = some m) : ∃ it, m.erase? = some it ∧ t[i]? = some it := by
  cases m with
  | acc a o => exact ⟨_, rfl, by rw [ht, hm]; rfl⟩
  | bar g => exact ⟨_, rfl, by rw [ht, hm]; rfl⟩
  | fence g j o => exact absurd hm (hf i g j o)

theorem no_release (hf : NoFence u) (hr : RelaxedOnly u) {p w : Nat} : ¬ Release u p w := by
  rintro ⟨a, o, hw, ha, ⟨-, ho⟩ | ⟨-, g, j, o', hp, -⟩⟩
  · rw [hr w a o hw ha] at ho; cases ho
  · exact hf p g j o' hp

/-- **Relaxed atomics give no happens-before.** In a run with no fence whose atomics are all
relaxed, the model's happens-before is `Race.HB` of the run without its orders. -/
theorem hb_relaxed (hf : NoFence u) (hr : RelaxedOnly u)
    (ht : ∀ i : Nat, t[i]? = (u[i]?).bind MItem.erase?) {i k : Nat} (h : Hb u i k) :
    HB t i k := by
  induction h with
  | @po i k hpo =>
    obtain ⟨hik, ⟨g, j⟩, hi, hk⟩ := hpo
    cases hmi : u[i]? with
    | none => rw [hmi] at hi; cases hi
    | some mi =>
    cases hmk : u[k]? with
    | none => rw [hmk] at hk; cases hk
    | some mk =>
    rw [hmi] at hi
    rw [hmk] at hk
    cases mi with
    | fence g' j' o => exact absurd hmi (hf i g' j' o)
    | bar _ => cases hi
    | acc a o =>
    cases mk with
    | fence g' j' o => exact absurd hmk (hf k g' j' o)
    | bar _ => cases hk
    | acc b o' =>
    simp only [Option.bind_some, MItem.thread?, Option.some.injEq, Prod.mk.injEq] at hi hk
    exact .po hik (by rw [ht, hmi]; rfl) (by rw [ht, hmk]; rfl) (hi.1.trans hk.1.symm)
      (hi.2.trans hk.2.symm)
  | @bar i b k x y hib hbk hx hy hxy hb =>
    obtain ⟨x', hex, htx⟩ := erase_at hf ht hx
    obtain ⟨y', hey, hty⟩ := erase_at hf ht hy
    refine .bar hib hbk htx hty (by rw [erase_tg hex, erase_tg hey, hxy]) ?_
    rw [ht, hb, erase_tg hex]
    simp [MItem.erase?, Item.isBarOf]
  | sw h =>
    obtain ⟨w, r, x, -, hrel, -⟩ := h
    exact absurd hrel (no_release hf hr)
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- **A confirmed race is a data race of the model.** If `Race.judge` confirms a pair on the
judge's run `t`, then in every run `u` of the model that is `t` with memory orders, no fence and
relaxed atomics only, the pair is a `DataRace`: both access the byte, one writes, not both are
atomic, and neither happens before the other, also counting what atomics synchronise. -/
theorem judge_relaxed {syncs : Nat} {whole : Bool} {c : Claim} {p : Pair}
    (h : judge t syncs whole c = .confirmed p) (hf : NoFence u) (hr : RelaxedOnly u)
    (ht : ∀ i : Nat, t[i]? = (u[i]?).bind MItem.erase?) : DataRace u p.i p.k p.x := by
  obtain ⟨-, hracy, -, -, -, hnik, hnki⟩ := judge_confirmed h
  have hrc := hracy
  unfold racyB at hrc
  split at hrc
  · rename_i a b hi hk
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff] at hrc
    obtain ⟨⟨⟨⟨⟨-, hax⟩, hbx⟩, hw⟩, hat⟩, -⟩ := hrc
    have lift : ∀ {j : Nat} {d : Acc}, t[j]? = some (.acc d) →
        ∃ o, u[j]? = some (.acc d o) := by
      intro j d hj
      rw [ht] at hj
      cases hm : u[j]? with
      | none => rw [hm] at hj; cases hj
      | some m =>
        rw [hm] at hj
        cases m with
        | acc d' o =>
          simp only [Option.bind_some, MItem.erase?, Option.some.injEq, Item.acc.injEq] at hj
          subst hj
          exact ⟨o, rfl⟩
        | fence g j' o => exact absurd hm (hf j g j' o)
        | bar _ => cases hj
    obtain ⟨o, ho⟩ := lift hi
    obtain ⟨o', ho'⟩ := lift hk
    refine ⟨a, b, o, o', ho, ho', hax, hbx, hw, ?_, fun h => hnik (hb_relaxed hf hr ht h),
      fun h => hnki (hb_relaxed hf hr ht h)⟩
    rintro ⟨h1, h2⟩
    rcases hat with h | h <;> simp_all
  · simp at hrc

end Relaxed

end AIRLean.Check.Relaxed
