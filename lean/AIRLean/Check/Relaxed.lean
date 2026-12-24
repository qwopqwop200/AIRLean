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
  | bar (tg : Nat) (flags : Nat := 3)

def MItem.tg : MItem → Nat
  | .acc a _ => a.tg
  | .fence g _ _ => g
  | .bar g _ => g

/-- The thread (threadgroup, index) of an access or a fence. -/
def MItem.thread? : MItem → Option (Nat × Nat)
  | .acc a _ => some (a.tg, a.th)
  | .fence g j _ => some (g, j)
  | .bar _ _ => none

/-- The item the race judge sees: the access without its order, the barrier with its `mem_flags`; no fence. -/
def MItem.erase? : MItem → Option Item
  | .acc a _ => some (.acc a)
  | .bar g fl => some (.bar g fl)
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

/-- Happens-before of the model for address space `space`. -/
inductive Hb (space : Nat) : Nat → Nat → Prop
  | po {i k : Nat} : Po u i k → Hb space i k
  | bar {i b k : Nat} {x y : MItem} {fl : Nat} : i < b → b < k → u[i]? = some x → u[k]? = some y →
      x.tg = y.tg → u[b]? = some (.bar x.tg fl) → flagsCover fl space = true → Hb space i k
  | sw {i k : Nat} : Sw u i k → Hb space i k
  | trans {i j k : Nat} : Hb space i j → Hb space j k → Hb space i k

/-- Extended coherence order: reads-from, modification order and from-read, transitively
closed. -/
inductive Eco : Nat → Nat → Prop
  | rf {w r : Nat} {x : Loc} : Rf u w r x → Eco w r
  | mo {w w' : Nat} {x : Loc} : Mo u w w' x → Eco w w'
  | fr {r w : Nat} {x : Loc} : Fr u r w x → Eco r w
  | trans {i j k : Nat} : Eco i j → Eco j k → Eco i k

/-- A data race on byte `x`: two accesses of it, one writing, not an exempt atomic pair
(exact same range and mutual scope inclusion), neither happening before the other. -/
def DataRace (i k : Nat) (x : Loc) : Prop :=
  ∃ a b o o', u[i]? = some (.acc a o) ∧ u[k]? = some (.acc b o') ∧ a.covers x = true ∧
    b.covers x = true ∧ (a.write = true ∨ b.write = true) ∧
    atomicPairExempt a b = false ∧
    ¬ Hb u x.space i k ∧ ¬ Hb u x.space k i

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
theorem hb_fwd {space i k : Nat} (h : Hb u space i k) : i < k := by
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
theorem coherent {space i k : Nat} (h : Hb u space i k) : ¬ Eco u k i ∧ i ≠ k := by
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
  | bar g fl => exact ⟨_, rfl, by rw [ht, hm]; rfl⟩
  | fence g j o => exact absurd hm (hf i g j o)

theorem no_release (hf : NoFence u) (hr : RelaxedOnly u) {p w : Nat} : ¬ Release u p w := by
  rintro ⟨a, o, hw, ha, ⟨-, ho⟩ | ⟨-, g, j, o', hp, -⟩⟩
  · rw [hr w a o hw ha] at ho; cases ho
  · exact hf p g j o' hp

/-- **Relaxed atomics give no happens-before.** In a run with no fence whose atomics are all
relaxed, the model's happens-before is `Race.HB` of the run without its orders. -/
theorem hb_relaxed (hf : NoFence u) (hr : RelaxedOnly u)
    (ht : ∀ i : Nat, t[i]? = (u[i]?).bind MItem.erase?) {space i k : Nat} (h : Hb u space i k) :
    HB t space i k := by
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
    | bar _ _ => cases hi
    | acc a o =>
    cases mk with
    | fence g' j' o => exact absurd hmk (hf k g' j' o)
    | bar _ _ => cases hk
    | acc b o' =>
    simp only [Option.bind_some, MItem.thread?, Option.some.injEq, Prod.mk.injEq] at hi hk
    exact .po hik (by rw [ht, hmi]; rfl) (by rw [ht, hmk]; rfl) (hi.1.trans hk.1.symm)
      (hi.2.trans hk.2.symm)
  | @bar i b k x y fl hib hbk hx hy hxy hb hfl =>
    obtain ⟨x', hex, htx⟩ := erase_at hf ht hx
    obtain ⟨y', hey, hty⟩ := erase_at hf ht hy
    refine .bar hib hbk htx hty (by rw [erase_tg hex, erase_tg hey, hxy]) ?_
    rw [ht, hb, erase_tg hex]
    simp [MItem.erase?, Item.isBarOf, hfl]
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
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hrc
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
        | bar _ _ => cases hj
    obtain ⟨o, ho⟩ := lift hi
    obtain ⟨o', ho'⟩ := lift hk
    exact ⟨a, b, o, o', ho, ho', hax, hbx, hw, hat, fun h => hnik (hb_relaxed hf hr ht h),
      fun h => hnki (hb_relaxed hf hr ht h)⟩
  · simp at hrc

end Relaxed

/-! ## Scoped memory model & all-`rf` conservative over-approximation

MSL §6.16.1 scopes (`thread_scope_threadgroup` vs `thread_scope_device`):
* A synchronization edge (`ScopedSw`) between a release `p` (at scope `sw`) and an acquire `q`
  (at scope `sr`) requires mutual scope inclusion (`sw.includes gw gr ∧ sr.includes gw gr`).
* Crucially, to avoid false positives from checking only a single replay's `Rf` (another
  interleaving could produce a different `rf'` creating a `ScopedSw` edge), we quantify over
  **all** valid reads-from relations `rf` (`ValidRf u rf`) and define a conservative
  `rf`-independent over-approximation `OverSw` / `OverHb`:
  - `scopedHb_le_overHb`: for every `ValidRf u rf`, `ScopedHb u rf i k → OverHb u i k`.
  - `overHb_same_tg` / `scopedHb_same_tg`: when `NoDevSync u` holds (every fence and non-relaxed
    atomic has `.threadgroup` scope), every `OverHb` (hence every `ScopedHb` under every `rf`)
    stays within a single threadgroup (`x.tg = y.tg`).
  - `judgeScoped_relaxed`: every pair confirmed by `Race.judgeScoped` is a `ScopedDataRace` under
    **every** valid reads-from relation `rf`.
-/

/-- Synchronization scope of an atomic or fence: `scope ≤ 1` (`thread`/`threadgroup`) vs
`scope ≥ 2` (`device`/system/LLVM/unknown). -/
inductive Scope where
  | threadgroup
  | device
  deriving DecidableEq, BEq, Repr

/-- Does scope `s` include communication between threadgroups `g1` and `g2`? -/
def Scope.includes : Scope → Nat → Nat → Bool
  | .device, _, _ => true
  | .threadgroup, g1, g2 => g1 == g2

/-- A scoped item of the run. -/
inductive SItem where
  | acc (a : Acc) (ord : IR.Ordering) (sc : Scope)
  | fence (tg th : Nat) (ord : IR.Ordering) (sc : Scope)
  | bar (tg : Nat) (flags : Nat := 3)

def SItem.tg : SItem → Nat
  | .acc a _ _ => a.tg
  | .fence g _ _ _ => g
  | .bar g _ => g

def SItem.thread? : SItem → Option (Nat × Nat)
  | .acc a _ _ => some (a.tg, a.th)
  | .fence g j _ _ => some (g, j)
  | .bar _ _ => none

def SItem.erase? : SItem → Option Item
  | .acc a _ _ => some (.acc a)
  | .bar g fl => some (.bar g fl)
  | .fence .. => none

section Scoped
variable (u : Array SItem)

def SWrites (i : Nat) (x : Loc) : Prop :=
  ∃ a o sc, u[i]? = some (.acc a o sc) ∧ a.write = true ∧ a.covers x = true

def SReads (i : Nat) (x : Loc) : Prop :=
  ∃ a o sc, u[i]? = some (.acc a o sc) ∧ (a.write = false ∨ a.atomic = true) ∧ a.covers x = true

/-- Any valid reads-from relation `rf` relates a write of byte `x` to a read of byte `x`. -/
def ValidRf (rf : Nat → Nat → Loc → Prop) : Prop :=
  ∀ w r x, rf w r x → SWrites u w x ∧ SReads u r x

/-- Program order on scoped items. -/
def SPo (i k : Nat) : Prop :=
  i < k ∧ ∃ p, (u[i]?.bind SItem.thread?) = some p ∧ (u[k]?.bind SItem.thread?) = some p

/-- `p` releases atomic write `w` at scope `sc`. -/
def ScopedRelease (p w : Nat) (sc : Scope) : Prop :=
  ∃ a o s0, u[w]? = some (.acc a o s0) ∧ a.atomic = true ∧
    ((p = w ∧ isRel o = true ∧ sc = s0) ∨
      (SPo u p w ∧ ∃ g j o', u[p]? = some (.fence g j o' sc) ∧ isRel o' = true))

/-- `q` acquires at atomic read `r` at scope `sc`. -/
def ScopedAcquire (r q : Nat) (sc : Scope) : Prop :=
  ∃ a o s0, u[r]? = some (.acc a o s0) ∧ a.atomic = true ∧
    ((q = r ∧ isAcq o = true ∧ sc = s0) ∨
      (SPo u r q ∧ ∃ g j o', u[q]? = some (.fence g j o' sc) ∧ isAcq o' = true))

/-- Scoped synchronises-with under a given reads-from relation `rf` (mutual scope inclusion). -/
def ScopedSw (rf : Nat → Nat → Loc → Prop) (p q : Nat) : Prop :=
  ∃ w r x sw sr gw gr,
    rf w r x ∧ ScopedRelease u p w sw ∧ ScopedAcquire u r q sr ∧
    (u[w]?.map SItem.tg) = some gw ∧ (u[r]?.map SItem.tg) = some gr ∧
    sw.includes gw gr = true ∧ sr.includes gw gr = true

/-- Scoped happens-before parameterized by an arbitrary `rf` and address space `space`. -/
inductive ScopedHb (rf : Nat → Nat → Loc → Prop) (space : Nat) : Nat → Nat → Prop
  | po {i k : Nat} : SPo u i k → ScopedHb rf space i k
  | bar {i b k : Nat} {x y : SItem} {fl : Nat} : i < b → b < k → u[i]? = some x → u[k]? = some y →
      x.tg = y.tg → u[b]? = some (.bar x.tg fl) → flagsCover fl space = true → ScopedHb rf space i k
  | sw {i k : Nat} : ScopedSw u rf i k → ScopedHb rf space i k
  | trans {i j k : Nat} : ScopedHb rf space i j → ScopedHb rf space j k → ScopedHb rf space i k

/-- Conservative `rf`-independent over-approximation of `ScopedSw` across all valid `rf`. -/
def OverSw (p q : Nat) : Prop :=
  ∃ w r x sw sr gw gr,
    SWrites u w x ∧ SReads u r x ∧ ScopedRelease u p w sw ∧ ScopedAcquire u r q sr ∧
    (u[w]?.map SItem.tg) = some gw ∧ (u[r]?.map SItem.tg) = some gr ∧
    sw.includes gw gr = true ∧ sr.includes gw gr = true

/-- Conservative `rf`-independent over-approximation of `ScopedHb` across all valid `rf`. -/
inductive OverHb (space : Nat) : Nat → Nat → Prop
  | po {i k : Nat} : SPo u i k → OverHb space i k
  | bar {i b k : Nat} {x y : SItem} {fl : Nat} : i < b → b < k → u[i]? = some x → u[k]? = some y →
      x.tg = y.tg → u[b]? = some (.bar x.tg fl) → flagsCover fl space = true → OverHb space i k
  | sw {i k : Nat} : OverSw u i k → OverHb space i k
  | trans {i j k : Nat} : OverHb space i j → OverHb space j k → OverHb space i k

/-- No device-scope fence or non-relaxed atomic occurs in `u`. -/
def NoDevSync : Prop :=
  (∀ (i g j : Nat) (o : IR.Ordering) (sc : Scope), u[i]? = some (SItem.fence g j o sc) → sc = Scope.threadgroup) ∧
  (∀ (i : Nat) (a : Acc) (o : IR.Ordering) (sc : Scope), u[i]? = some (SItem.acc a o sc) → a.atomic = true → o ≠ .monotonic → sc = Scope.threadgroup)

/-- No fence occurs in `u` (scoped variant). -/
def SNoFence : Prop :=
  ∀ (i g j : Nat) (o : IR.Ordering) (sc : Scope), u[i]? ≠ some (SItem.fence g j o sc)

/-- Every atomic in `u` is relaxed (`monotonic`). -/
def SRelaxedOnly : Prop :=
  ∀ (i : Nat) (a : Acc) (o : IR.Ordering) (sc : Scope), u[i]? = some (SItem.acc a o sc) → a.atomic = true → o = .monotonic

/-- A scoped data race under reads-from `rf`: two accesses of `x`, one writing, not both atomic,
neither happening before the other under `ScopedHb u rf`. -/
def ScopedDataRace (rf : Nat → Nat → Loc → Prop) (i k : Nat) (x : Loc) : Prop :=
  ∃ a b o o' sc sc', u[i]? = some (.acc a o sc) ∧ u[k]? = some (.acc b o' sc') ∧
    a.covers x = true ∧ b.covers x = true ∧ (a.write = true ∨ b.write = true) ∧
    atomicPairExempt a b = false ∧
    ¬ ScopedHb u rf x.space i k ∧ ¬ ScopedHb u rf x.space k i

end Scoped

/-- Order-preserving erasure of scoped trace `u` to the race judge's trace `t` via a strictly
monotone index lift `f : Nat → Nat` mapping each position in `t` to its corresponding non-fence
position in `u`. Unlike a pointwise relation, this admits fences anywhere in `u` (including
threadgroup-scoped fences before accesses or barriers). -/
structure ErasesTo (u : Array SItem) (t : Array Item) (f : Nat → Nat) : Prop where
  /-- `f` is strictly increasing (order-preserving and injective). -/
  mono : ∀ {i j : Nat}, i < j → f i < f j
  /-- Every item in `t` comes from the lifted position in `u`. -/
  atIdx : ∀ {i : Nat} {it : Item}, t[i]? = some it → ∃ m, u[f i]? = some m ∧ m.erase? = some it
  /-- Every non-fence item in `u` has a preimage in `t`. -/
  surj : ∀ {j : Nat} {m : SItem} {it : Item}, u[j]? = some m → m.erase? = some it →
    ∃ i, f i = j ∧ t[i]? = some it

section ScopedProofs
variable {u : Array SItem} {t : Array Item}

/-- **All-`rf` soundness**: for every valid `rf`, `ScopedHb u rf` is contained in `OverHb u`. -/
theorem scopedHb_le_overHb {rf : Nat → Nat → Loc → Prop} (hrf : ValidRf u rf) {space i k : Nat}
    (h : ScopedHb u rf space i k) : OverHb u space i k := by
  induction h with
  | po h => exact .po h
  | bar h1 h2 hx hy htg hb hfl => exact .bar h1 h2 hx hy htg hb hfl
  | sw h =>
    obtain ⟨w, r, x, sw, sr, gw, gr, hwr, hrel, hacq, hwg, hrg, hisw, hisr⟩ := h
    obtain ⟨hw, hr⟩ := hrf w r x hwr
    exact .sw ⟨w, r, x, sw, sr, gw, gr, hw, hr, hrel, hacq, hwg, hrg, hisw, hisr⟩
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

private theorem spo_same_tg {i k : Nat} (h : SPo u i k) :
    ∃ x y, u[i]? = some x ∧ u[k]? = some y ∧ x.tg = y.tg := by
  obtain ⟨_, ⟨g, j⟩, hi, hk⟩ := h
  cases hxi : u[i]? with
  | none => simp [hxi] at hi
  | some x =>
    cases hyk : u[k]? with
    | none => simp [hyk] at hk
    | some y =>
      rw [hxi] at hi; rw [hyk] at hk
      cases x <;> cases y <;> simp [SItem.thread?, SItem.tg] at hi hk ⊢
      all_goals (obtain ⟨h1, _⟩ := hi; obtain ⟨h2, _⟩ := hk; exact h1.trans h2.symm)

private theorem rel_same_tg {p w : Nat} {sc : Scope} (h : ScopedRelease u p w sc) :
    ∃ x y, u[p]? = some x ∧ u[w]? = some y ∧ x.tg = y.tg := by
  obtain ⟨a, o, s0, hw, _, ⟨rfl, _, _⟩ | ⟨hpo, _⟩⟩ := h
  · exact ⟨_, _, hw, hw, rfl⟩
  · exact spo_same_tg hpo

private theorem acq_same_tg {r q : Nat} {sc : Scope} (h : ScopedAcquire u r q sc) :
    ∃ x y, u[r]? = some x ∧ u[q]? = some y ∧ x.tg = y.tg := by
  obtain ⟨a, o, s0, hr, _, ⟨rfl, _, _⟩ | ⟨hpo, _⟩⟩ := h
  · exact ⟨_, _, hr, hr, rfl⟩
  · exact spo_same_tg hpo

private theorem rel_tg_scope (hnd : NoDevSync u) {p w : Nat} {sc : Scope}
    (h : ScopedRelease u p w sc) : sc = .threadgroup := by
  obtain ⟨a, o, s0, hw, hat, ⟨_, hrel, hsc⟩ | ⟨_, g, j, o', hp, _⟩⟩ := h
  · subst hsc
    apply hnd.2 w a o sc hw hat
    intro hm; subst hm; simp [isRel] at hrel
  · exact hnd.1 p g j o' sc hp

/-- **Threadgroup-scope isolation**: with no device-scope sync (`NoDevSync u`), every `OverHb`
edge stays inside one threadgroup. -/
theorem overHb_same_tg (hnd : NoDevSync u) {space i k : Nat} (h : OverHb u space i k) :
    ∃ x y, u[i]? = some x ∧ u[k]? = some y ∧ x.tg = y.tg := by
  induction h with
  | po h => exact spo_same_tg h
  | bar _ _ hx hy htg _ _ => exact ⟨_, _, hx, hy, htg⟩
  | sw h =>
    obtain ⟨w, r, _, sw, _, gw, gr, _, _, hrel, hacq, hwg, hrg, hisw, _⟩ := h
    have hsw : sw = .threadgroup := rel_tg_scope hnd hrel
    subst hsw
    simp only [Scope.includes, beq_iff_eq] at hisw
    obtain ⟨xp, xw, hxp, hxw, hpw⟩ := rel_same_tg hrel
    obtain ⟨xr, xq, hxr, hxq, hrq⟩ := acq_same_tg hacq
    rw [hxw] at hwg; rw [hxr] at hrg
    simp only [Option.map_some, Option.some.injEq] at hwg hrg
    exact ⟨xp, xq, hxp, hxq, by rw [hpw, hwg, hisw, ← hrg, hrq]⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨x, y, hx, hy, hxy⟩ := ih1
    obtain ⟨y', z, hy', hz, hyz⟩ := ih2
    rw [hy] at hy'; cases hy'
    exact ⟨x, z, hx, hz, hxy.trans hyz⟩

/-- **Cross-threadgroup isolation across ALL valid `rf`**: when `NoDevSync u`, no execution's
`rf` can create a cross-threadgroup `ScopedHb` edge. -/
theorem scopedHb_same_tg {rf : Nat → Nat → Loc → Prop} (hrf : ValidRf u rf) (hnd : NoDevSync u)
    {space i k : Nat} (h : ScopedHb u rf space i k) :
    ∃ x y, u[i]? = some x ∧ u[k]? = some y ∧ x.tg = y.tg :=
  overHb_same_tg hnd (scopedHb_le_overHb hrf h)

private theorem serase_tg {m : SItem} {it : Item} (h : m.erase? = some it) : it.tg = m.tg := by
  cases m <;> simp [SItem.erase?] at h <;> subst h <;> rfl

private theorem ErasesTo.inj {f : Nat → Nat} (he : ErasesTo u t f) {i j : Nat}
    (h : f i = f j) : i = j := by
  by_cases h1 : i < j
  · have := he.mono h1; omega
  · by_cases h2 : j < i
    · have := he.mono h2; omega
    · omega

private theorem ErasesTo.lt_of_lt {f : Nat → Nat} (he : ErasesTo u t f) {i j : Nat}
    (h : f i < f j) : i < j := by
  by_cases h1 : i < j
  · exact h1
  · by_cases h2 : j < i
    · have := he.mono h2; omega
    · have heq : i = j := by omega
      subst heq; omega

private theorem serase_nonfence (hf : SNoFence u) {j : Nat} {m : SItem} (hm : u[j]? = some m) :
    ∃ it, m.erase? = some it := by
  cases m with
  | acc a o sc => exact ⟨.acc a, rfl⟩
  | bar g fl => exact ⟨.bar g fl, rfl⟩
  | fence g th o sc => exact absurd hm (hf j g th o sc)

private theorem no_srelease (hf : SNoFence u) (hr : SRelaxedOnly u) {p w : Nat} {sc : Scope} :
    ¬ ScopedRelease u p w sc := by
  rintro ⟨a, o, s0, hw, ha, ⟨_, ho, _⟩ | ⟨_, g, j, o', hp, _⟩⟩
  · rw [hr w a o s0 hw ha] at ho; cases ho
  · exact hf p g j o' sc hp

private theorem scopedHb_relaxed_ex {rf : Nat → Nat → Loc → Prop} (hf : SNoFence u)
    (hr : SRelaxedOnly u) {f : Nat → Nat} (he : ErasesTo u t f) {space j1 j2 : Nat}
    (h : ScopedHb u rf space j1 j2) : ∃ i1 i2, f i1 = j1 ∧ f i2 = j2 ∧ HB t space i1 i2 := by
  induction h with
  | @po j1 j2 hpo =>
    obtain ⟨hj12, ⟨g, j⟩, h1, h2⟩ := hpo
    cases hm1 : u[j1]? with
    | none => rw [hm1] at h1; cases h1
    | some m1 =>
    cases hm2 : u[j2]? with
    | none => rw [hm2] at h2; cases h2
    | some m2 =>
    rw [hm1] at h1; rw [hm2] at h2
    cases m1 with
    | fence g' j' o sc => exact absurd hm1 (hf j1 g' j' o sc)
    | bar _ _ => cases h1
    | acc a o sc =>
    cases m2 with
    | fence g' j' o' sc' => exact absurd hm2 (hf j2 g' j' o' sc')
    | bar _ _ => cases h2
    | acc b o' sc' =>
    simp only [Option.bind_some, SItem.thread?, Option.some.injEq, Prod.mk.injEq] at h1 h2
    obtain ⟨i1, hfi1, ht1⟩ := he.surj hm1 (show (SItem.acc a o sc).erase? = some (.acc a) from rfl)
    obtain ⟨i2, hfi2, ht2⟩ := he.surj hm2 (show (SItem.acc b o' sc').erase? = some (.acc b) from rfl)
    have hi12 : i1 < i2 := he.lt_of_lt (by omega)
    exact ⟨i1, i2, hfi1, hfi2, .po hi12 ht1 ht2 (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm)⟩
  | @bar j1 b j2 x y fl h1b hb2 hx hy hxy hb hfl =>
    obtain ⟨x', hex⟩ := serase_nonfence hf hx
    obtain ⟨y', hey⟩ := serase_nonfence hf hy
    obtain ⟨i1, hfi1, ht1⟩ := he.surj hx hex
    obtain ⟨i2, hfi2, ht2⟩ := he.surj hy hey
    obtain ⟨ib, hfib, htb⟩ := he.surj hb (show (SItem.bar x.tg fl).erase? = some (.bar x.tg fl) from rfl)
    have h1ib : i1 < ib := he.lt_of_lt (by omega)
    have hib2 : ib < i2 := he.lt_of_lt (by omega)
    refine ⟨i1, i2, hfi1, hfi2, .bar h1ib hib2 ht1 ht2 (by rw [serase_tg hex, serase_tg hey, hxy]) ?_⟩
    rw [htb, serase_tg hex]
    simp [Item.isBarOf, hfl]
  | sw h =>
    obtain ⟨_, _, _, _, _, _, _, _, hrel, _⟩ := h
    exact absurd hrel (no_srelease hf hr)
  | trans _ _ ih1 ih2 =>
    obtain ⟨i1, im, hf1, hfm, hhb1⟩ := ih1
    obtain ⟨im', i2, hfm', hf2, hhb2⟩ := ih2
    have hmeq : im = im' := he.inj (hfm.trans hfm'.symm)
    subst hmeq
    exact ⟨i1, i2, hf1, hf2, .trans hhb1 hhb2⟩

/-- With no fences and relaxed atomics only, `ScopedHb u rf` on lifted positions collapses to
`Race.HB t` for every `rf`. -/
theorem scopedHb_relaxed {rf : Nat → Nat → Loc → Prop} (hf : SNoFence u) (hr : SRelaxedOnly u)
    {f : Nat → Nat} (he : ErasesTo u t f) {space i k : Nat} (h : ScopedHb u rf space (f i) (f k)) :
    HB t space i k := by
  obtain ⟨i1, i2, hfi1, hfi2, hhb⟩ := scopedHb_relaxed_ex hf hr he h
  have h1 : i1 = i := he.inj hfi1
  have h2 : i2 = k := he.inj hfi2
  subst h1; subst h2
  exact hhb

/-- **All-`rf` scoped race soundness**: if `Race.judgeScoped` confirms a pair `p`, then for every
scoped trace `u` erasing to `t` via a strictly monotone index lift `f` (`ErasesTo u t f`) matching
the run's sync counters (`orders = 0 → SNoFence ∧ SRelaxedOnly`, `devOrders = 0 → NoDevSync`) and
for **every** valid reads-from relation `rf`, `(f p.i, f p.k)` is a `ScopedDataRace u rf`. -/
theorem judgeScoped_relaxed {orders devOrders : Nat} {whole : Bool} {c : Claim} {p : Pair}
    {rf : Nat → Nat → Loc → Prop} {f : Nat → Nat}
    (h : judgeScoped t orders devOrders whole c = .confirmed p)
    (hrf : ValidRf u rf)
    (hord : orders = 0 → SNoFence u ∧ SRelaxedOnly u)
    (hdev : devOrders = 0 → NoDevSync u)
    (he : ErasesTo u t f) :
    ScopedDataRace u rf (f p.i) (f p.k) p.x := by
  obtain ⟨hmode, hracy, _, _, _, hnik, hnki⟩ := judgeScoped_confirmed h
  have hrc := hracy
  unfold racyB at hrc
  split at hrc
  · rename_i a b hi hk
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hrc
    obtain ⟨⟨⟨⟨⟨_, hax⟩, hbx⟩, hw⟩, hat⟩, _⟩ := hrc
    have lift : ∀ {j : Nat} {d : Acc}, t[j]? = some (.acc d) →
        ∃ o sc, u[f j]? = some (.acc d o sc) := by
      intro j d hj
      obtain ⟨m, hm, hme⟩ := he.atIdx hj
      cases m with
      | acc d' o sc =>
        simp only [SItem.erase?, Option.some.injEq, Item.acc.injEq] at hme
        subst hme; exact ⟨o, sc, hm⟩
      | fence _ _ _ _ => simp [SItem.erase?] at hme
      | bar _ _ => simp [SItem.erase?] at hme
    obtain ⟨o, sc, ho⟩ := lift hi
    obtain ⟨o', sc', ho'⟩ := lift hk
    rcases hmode with h0 | ⟨hd0, hct⟩
    · obtain ⟨hf, hr⟩ := hord h0
      exact ⟨a, b, o, o', sc, sc', ho, ho', hax, hbx, hw, hat,
        fun h => hnik (scopedHb_relaxed hf hr he h),
        fun h => hnki (scopedHb_relaxed hf hr he h)⟩
    · have hnd := hdev hd0
      unfold isCrossTg at hct
      rw [hi, hk] at hct
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hct
      have htgne : a.tg ≠ b.tg := hct.1
      refine ⟨a, b, o, o', sc, sc', ho, ho', hax, hbx, hw, hat, ?_, ?_⟩
      · intro hhb
        obtain ⟨x, y, hx, hy, hxy⟩ := scopedHb_same_tg hrf hnd hhb
        rw [ho] at hx; cases hx; rw [ho'] at hy; cases hy
        exact htgne hxy
      · intro hhb
        obtain ⟨x, y, hx, hy, hxy⟩ := scopedHb_same_tg hrf hnd hhb
        rw [ho'] at hx; cases hx; rw [ho] at hy; cases hy
        exact htgne hxy.symm
  · simp at hrc

end ScopedProofs

end AIRLean.Check.Relaxed
