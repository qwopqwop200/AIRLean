import AIRLean.Check.Race

/-!
# The race judge reads the scheduler's accesses

`Check/Replay.lean` runs a race witness's threadgroups under the scheduler (`Group.loop`) with
its trace on, zips the trace and the access log into items (`Race.items`) and hands them to the
judge (`Race.judge`). Here: when the trace is not full, those items are exactly the accesses and
barriers of the run, in the scheduler's order.

**What a move does** (`did`), read off the state before the move: the thread the move answers
(the schedule's `run t`, or the default order's first runnable thread) makes the access its
request names (`reqItem`: a load, a store with the bytes it stores, or an atomic, which writes
when its update gives new bytes); a barrier firing is a barrier of the threadgroup; every other
move (a fence, a collective, a spin-wait wake-up) is no access. `performed` lists what the moves
of a run did, the moves that faulted or were refused making none.

**The theorem** (`items_loop`): from `Group.start` with trace capacity `cap`, if the trace of
the state `loop` ends or stops in holds fewer than `cap` events, `Race.items` of its trace and
log is `performed`. So the trace and the log never get out of step, and every field the judge
reads (threadgroup, thread, line, bytes, size, write, atomic, stored bytes) is the request's.
When the trace is full the replay calls the run incomplete (`Replay.lean`: `complete := false`),
so the judge never refutes on it.
-/

namespace AIRLean.Check.AccessList
open AIRLean.Sem.Group AIRLean.Check.Race
open AIRLean.AccessSets (Kind)

/-! ## Zipping the trace and the log -/

/-- `Race.items` on lists, with every row used. -/
def zipAll : List Event → List Row → Option (List Item)
  | [], [] => some []
  | [], _ :: _ => none
  | e :: es, rows =>
    if e.kind == .barrier then (zipAll es rows).map (.bar e.tg e.flags :: ·) else
    match rows with
    | [] => none
    | row :: rows =>
      if e.thread == some row.thread && e.tg == row.tg && e.loc == row.loc then
        (zipAll es rows).map (item e row :: ·)
      else none

theorem zipAll_bar {es : List Event} {rows : List Row} {b : Event} (hb : b.kind = .barrier) :
    zipAll (es ++ [b]) rows = (zipAll es rows).map (· ++ [.bar b.tg b.flags]) := by
  induction es generalizing rows with
  | nil => cases rows <;> simp [zipAll, hb]
  | cons e es ih =>
    simp only [List.cons_append, zipAll]
    split
    · simp [ih, Option.map_map, Function.comp_def]
    · split
      · rfl
      · split <;> simp [ih, Option.map_map, Function.comp_def]

theorem zipAll_noRow {es : List Event} {e : Event} (he : e.kind ≠ .barrier) :
    zipAll (es ++ [e]) [] = none := by
  induction es with
  | nil => simp [zipAll, he]
  | cons x es ih =>
    simp only [List.cons_append, zipAll]
    split
    · simp [ih]
    · rfl

theorem zipAll_acc {es : List Event} {rows : List Row} {e : Event} {row : Row}
    (he : e.kind ≠ .barrier) (hm : e.thread = some row.thread ∧ e.tg = row.tg ∧ e.loc = row.loc) :
    zipAll (es ++ [e]) (rows ++ [row]) = (zipAll es rows).map (· ++ [item e row]) := by
  induction es generalizing rows with
  | nil =>
    cases rows with
    | nil => simp [zipAll, he, hm]
    | cons r rs =>
      simp only [List.nil_append, List.cons_append, zipAll]
      cases rs <;> simp [zipAll, he]
  | cons x es ih =>
    simp only [List.cons_append, zipAll]
    split
    · simp [ih, Option.map_map, Function.comp_def]
    · cases rows with
      | nil =>
        simp only [List.nil_append]
        split
        · simp [zipAll_noRow he]
        · rfl
      | cons r rs =>
        simp only [List.cons_append]
        split <;> simp [ih, Option.map_map, Function.comp_def]

/-- `Race.items` is `zipAll` where `zipAll` answers. -/
theorem items_of_zipAll {t : Array Event} {lg : Array Row} {l : List Item}
    (h : zipAll t.toList lg.toList = some l) : items t lg = some l.toArray := by
  suffices ∀ n i r (out : Array Item) (l : List Item), t.size - i = n →
      zipAll (t.toList.drop i) (lg.toList.drop r) = some l → items.go t lg i r out = some (out ++ l.toArray) by
    simpa [items] using this _ 0 0 #[] l rfl (by simpa using h)
  intro n
  induction n with
  | zero =>
    intro i r out l hn hz
    have hi : t.size ≤ i := by omega
    rw [List.drop_eq_nil_of_le (by simpa using hi)] at hz
    unfold items.go
    rw [dite_eq_right (by omega)]
    cases hr : lg.toList.drop r with
    | nil => rw [hr] at hz; simp [zipAll] at hz; simp [← hz]
    | cons _ _ => rw [hr] at hz; simp [zipAll] at hz
  | succ n ih =>
    intro i r out l hn hz
    have hi : i < t.size := by omega
    rw [List.drop_eq_getElem_cons (by simpa using hi)] at hz
    unfold items.go
    rw [dite_eq_left hi]
    simp only [Array.getElem_toList] at hz
    simp only [zipAll] at hz
    split at hz
    · rename_i hb
      rw [ite_eq_left hb]
      obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.mp hz
      rw [ih (i + 1) r _ l' (by omega) hl']
      simp
    · rename_i hb
      rw [ite_eq_right hb]
      by_cases hr : r < lg.size
      · rw [List.drop_eq_getElem_cons (by simpa using hr)] at hz
        simp only [Array.getElem_toList] at hz
        rw [Array.getElem?_eq_getElem hr]
        simp only
        split at hz
        · rename_i hm
          rw [ite_eq_left hm]
          obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.mp hz
          rw [ih (i + 1) (r + 1) _ l' (by omega) hl']
          simp
        · cases hz
      · rw [List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_lt hr)] at hz
        simp at hz

/-! ## What a move does -/

section Moves
variable {σ M : Type} [Inhabited σ] [Inhabited M] (next : σ → Yield σ M) (mem : Mem M)

/-- The access thread `j`'s request makes when it is answered in state `st`: a load, a store
with the bytes it stores, an atomic (which writes when its update gives new bytes); none for
any other request. -/
def reqItem (st : St σ M) (j : Nat) : List Item :=
  match st.ths[j]! with
  | .load l n line _ _ => [.acc { tg := st.tg, th := j, line, loc := l, size := n, write := false, atomic := false, val := .empty, via := l.alloc }]
  | .store l bs line _ => [.acc { tg := st.tg, th := j, line, loc := l, size := bs.size, write := true, atomic := false, val := bs, via := l.alloc }]
  | .atomic l n upd _ _ line _ _ =>
    let w := match mem.load st.mem l n with
      | .ok old => (upd old).isSome
      | .error _ => false
    [.acc { tg := st.tg, th := j, line, loc := l, size := n, write := w, atomic := true, val := .empty, via := l.alloc }]
  | _ => []

/-- What the move `pick` makes for choice `c` does. -/
def pickD (st : St σ M) : Choice → List Item
  | .run t => if t < st.ths.size ∧ st.ths[t]!.runnable then reqItem mem st t else []
  | .fire _ => []

/-- What `move st sch` does, read off the state before it (as `Group.move` chooses the move):
the access of the thread it answers, or the barrier of the threadgroup firing. -/
def did (st : St σ M) (sch : List Choice) : List Item :=
  match firstFrom st.ths st.cur with
  | some t =>
    match sch with
    | c :: _ => pickD mem st c
    | [] => reqItem mem st t
  | none =>
    match wake next mem st with
    | some _ => []
    | none =>
      if st.ths.any (·.isColl) then
        match sch with
        | c :: _ => pickD mem st c
        | [] => []
      else if st.ths.any (·.isSpin) || st.ths.all (·.isDone) then []
      else [.bar st.tg (barFlags st.ths)]

/-- What the moves of `loop fuel st sch` did, in order (a move that stops the run makes no
access). -/
def performed : Nat → St σ M → List Choice → List Item
  | 0, _, _ => []
  | fuel + 1, st, sch =>
    match move next mem st sch with
    | .ok (.step st' sch') => did next mem st sch ++ performed fuel st' sch'
    | _ => []

/-- The state a run ended or stopped in. -/
def final : Except (Stopped σ M) (St σ M × Bool) → St σ M
  | .ok (st, _) => st
  | .error (_, st) => st

end Moves

/-! ## Each move adds its accesses to the trace and the log -/

section Basic
variable {σ M : Type}

/-- The zipped trace and log of a state. -/
abbrev Z (st : St σ M) : Option (List Item) := zipAll st.trace.toList st.log.toList

/-- `st'` has `st`'s trace, log, threadgroup and trace capacity. -/
def Keeps (st st' : St σ M) : Prop :=
  st'.trace = st.trace ∧ st'.log = st.log ∧ st'.tg = st.tg ∧ st'.traceCap = st.traceCap

theorem Keeps.refl (st : St σ M) : Keeps st st := ⟨rfl, rfl, rfl, rfl⟩

theorem Keeps.trans {a b c : St σ M} (h1 : Keeps a b) (h2 : Keeps b c) : Keeps a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

/-- A move from `st` to `st'` that did `d`: the capacity stays, the trace does not shrink, and
while it has room the zipped trace and log grow by `d`. -/
def Adds (st st' : St σ M) (d : List Item) : Prop :=
  st'.traceCap = st.traceCap ∧ st.trace.size ≤ st'.trace.size ∧
    (st'.trace.size < st'.traceCap → ∀ L, Z st = some L → Z st' = some (L ++ d))

theorem Keeps.adds {st st' : St σ M} (h : Keeps st st') : Adds st st' [] := by
  obtain ⟨ht, hl, -, hc⟩ := h
  refine ⟨hc, by simp [ht], fun _ L hL => ?_⟩
  simp [Z, ht, hl, hL]

theorem Adds.trans {a b c : St σ M} {d e : List Item} (h1 : Adds a b d) (h2 : Adds b c e) :
    Adds a c (d ++ e) := by
  refine ⟨h2.1.trans h1.1, Nat.le_trans h1.2.1 h2.2.1, fun hroom L hL => ?_⟩
  have hb : b.trace.size < b.traceCap := by
    have := h2.2.1; have := h2.1; omega
  rw [h2.2.2 hroom _ (h1.2.2 hb L hL), List.append_assoc]

section Ev
variable (st : St σ M) (j : Option Nat) (k : EvKind) (l : Loc) (rd wr : ByteArray) (line flags : Nat)

theorem ev_trace : (st.ev j k l rd wr line flags).trace =
    if st.trace.size < st.traceCap then st.trace.push ⟨st.tg, j, k, l, rd, wr, line, flags⟩ else st.trace :=
  rfl
theorem ev_log : (st.ev j k l rd wr line flags).log = st.log := rfl
theorem ev_cap : (st.ev j k l rd wr line flags).traceCap = st.traceCap := rfl

end Ev

variable {next : σ → Yield σ M}

theorem answer_trace (st : St σ M) (j : Nat) (a : ByteArray) : (st.answer next j a).trace = st.trace := rfl
theorem answer_log (st : St σ M) (j : Nat) (a : ByteArray) : (st.answer next j a).log = st.log := rfl
theorem answer_cap (st : St σ M) (j : Nat) (a : ByteArray) :
    (st.answer next j a).traceCap = st.traceCap := rfl

/-- An access: `st1` is `st` with the access's row logged; its event goes to the trace and the
request is answered. -/
theorem access_adds {st st1 : St σ M} {row : Row} (j : Nat) (ek : EvKind) (l : Loc)
    (rd wr : ByteArray) (line : Nat) (a : ByteArray) (hek : ek ≠ .barrier)
    (ht : st1.trace = st.trace) (hl : st1.log = st.log.push row) (hc : st1.traceCap = st.traceCap)
    (hm : row.thread = j ∧ row.tg = st1.tg ∧ row.loc = l) :
    Adds st ((st1.ev (some j) ek l rd wr line).answer next j a)
      [item ⟨st1.tg, some j, ek, l, rd, wr, line, 3⟩ row] := by
  refine ⟨hc, ?_, fun hroom L hL => ?_⟩
  · simp only [answer_trace, ev_trace]
    split <;> simp [ht]
  · simp only [answer_trace, answer_cap, ev_trace, ev_cap] at hroom
    simp only [Z, answer_trace, answer_log, ev_trace, ev_log]
    by_cases hlt : st1.trace.size < st1.traceCap
    · simp only [Z] at hL
      rw [ite_eq_left hlt, hl, Array.toList_push, Array.toList_push, ht,
        zipAll_acc hek ⟨by simp [hm.1], hm.2.1.symm, hm.2.2.symm⟩, hL]
      rfl
    · rw [ite_eq_right hlt] at hroom
      exact absurd hroom hlt

variable [Inhabited M] {mem : Mem M}

theorem store_keeps {st st' : St σ M} {l : Loc} {bs : ByteArray} :
    (St.store mem st l bs = .ok st' → Keeps st st') ∧
      (∀ f, St.store mem st l bs = .error (f, st') → Keeps st st') := by
  obtain ⟨ths, m, tg, epoch, log, notes, syncs, cur, tr, cap, str⟩ := st
  constructor
  · intro h
    simp only [St.store] at h
    split at h <;> cases h
    exact ⟨rfl, rfl, rfl, rfl⟩
  · intro f h
    simp only [St.store] at h
    split at h <;> cases h
    exact ⟨rfl, rfl, rfl, rfl⟩

end Basic

section Proofs
variable {σ M : Type} [Inhabited σ] [Inhabited M] {next : σ → Yield σ M} {mem : Mem M}

theorem kind_beq_w : (Kind.w == Kind.a || Kind.w == Kind.l) = false := by decide
theorem kind_beq_r : (Kind.r == Kind.a || Kind.r == Kind.l) = false := by decide

theorem act_ok {st st' : St σ M} {j : Nat} (h : act next mem st j = .ok st') :
    Adds st st' (reqItem mem st j) := by
  unfold act at h
  unfold reqItem
  cases hy : st.ths[j]! with
  | load l n line s k =>
    rw [hy] at h
    by_cases hn : n = 0
    · simp [hn] at h
    simp only [hn, ite_false] at h
    cases hb : mem.load st.mem l n with
    | error f => rw [hb] at h; cases h
    | ok bs =>
      rw [hb] at h
      cases h
      exact access_adds (st1 := (st.row j l n .r .empty).sev (.acc st.tg j line l n false false .empty .notatomic 0)) (row := ⟨st.tg, st.epoch, l, n, .r, .empty, j⟩)
        j .load l bs .empty line bs (by decide) rfl rfl rfl ⟨rfl, rfl, rfl⟩
  | store l bs line s =>
    rw [hy] at h
    by_cases hn : bs.size = 0
    · simp [hn] at h
    simp only [hn, ite_false] at h
    cases hs : St.store mem st l bs with
    | error x => rw [hs] at h; cases h
    | ok st2 =>
      rw [hs] at h
      cases h
      obtain ⟨ht, hl, htg, hc⟩ := store_keeps.1 hs
      have := access_adds (next := next) (st := st) (st1 := (st2.row j l bs.size .w bs).sev (.acc st.tg j line l bs.size true false bs .notatomic 0))
        (row := ⟨st2.tg, st2.epoch, l, bs.size, .w, bs, j⟩) j .store l .empty bs
        line .empty (by decide) ht (by simp [St.row, St.sev, hl]) hc ⟨rfl, rfl, rfl⟩
      simpa [St.row, St.sev, item, Kind.mods, htg, kind_beq_w] using this
  | atomic l n upd ord sc line s k =>
    rw [hy] at h
    by_cases hn : n = 0
    · simp [hn] at h
    simp only [hn, ite_false] at h
    cases hb : mem.load st.mem l n with
    | error f => rw [hb] at h; cases h
    | ok old =>
      rw [hb] at h
      dsimp only at h
      simp only
      cases hu : upd old with
      | none =>
        rw [hu] at h
        cases h
        have := access_adds (next := next) (st := st) (st1 := (st.rowA j l n .l).sev (.acc st.tg j line l n false true .empty ord sc))
          (row := ⟨st.tg, st.epoch, l, n, .l, .empty, j⟩) j .atomic l old .empty
          line old (by decide) rfl rfl rfl ⟨rfl, rfl, rfl⟩
        simpa [St.rowA, St.sev, item, Kind.mods, hb, hu] using this
      | some new =>
        rw [hu] at h
        dsimp only at h
        by_cases hsz : new.size ≠ n
        · rw [ite_eq_left hsz] at h; cases h
        rw [ite_eq_right hsz] at h
        cases hs : St.store mem st l new with
        | error x => rw [hs] at h; cases h
        | ok st2 =>
          rw [hs] at h
          cases h
          obtain ⟨ht, hl, htg, hc⟩ := store_keeps.1 hs
          have := access_adds (next := next) (st := st) (st1 := (st2.rowA j l n .a).sev (.acc st.tg j line l n true true .empty ord sc))
            (row := ⟨st2.tg, st2.epoch, l, n, .a, .empty, j⟩) j .atomic l old new
            line old (by decide) ht (by simp [St.rowA, St.sev, hl]) hc ⟨rfl, rfl, rfl⟩
          simpa [St.rowA, St.sev, item, Kind.mods, htg, hb, hu] using this
  | fence f o sc s =>
    rw [hy] at h
    cases h
    exact Keeps.adds ⟨rfl, rfl, rfl, rfl⟩
  | coll => rw [hy] at h; cases h
  | barrier => rw [hy] at h; cases h
  | spin => rw [hy] at h; cases h
  | done => rw [hy] at h; cases h
  | fault => rw [hy] at h; cases h

theorem act_err {st st' : St σ M} {j : Nat} {e : Stop} (h : act next mem st j = .error (e, st')) :
    Keeps st st' := by
  unfold act at h
  cases hy : st.ths[j]! with
  | load l n line s k =>
    rw [hy] at h
    by_cases hn : n = 0
    · simp only [hn, ite_true, Except.error.injEq, Prod.mk.injEq] at h
      rw [← h.2]; exact Keeps.refl _
    simp only [hn, ite_false] at h
    cases hb : mem.load st.mem l n with
    | error f =>
      rw [hb] at h; simp only [Except.error.injEq, Prod.mk.injEq] at h
      rw [← h.2]; exact Keeps.refl _
    | ok bs => rw [hb] at h; cases h
  | store l bs line s =>
    rw [hy] at h
    by_cases hn : bs.size = 0
    · simp only [hn, ite_true, Except.error.injEq, Prod.mk.injEq] at h
      rw [← h.2]; exact Keeps.refl _
    simp only [hn, ite_false] at h
    cases hs : St.store mem st l bs with
    | error x =>
      obtain ⟨f, s2⟩ := x
      rw [hs] at h; simp only [Except.error.injEq, Prod.mk.injEq] at h
      rw [← h.2]; exact store_keeps.2 _ hs
    | ok st2 => rw [hs] at h; cases h
  | atomic l n upd ord sc line s k =>
    rw [hy] at h
    by_cases hn : n = 0
    · simp only [hn, ite_true, Except.error.injEq, Prod.mk.injEq] at h
      rw [← h.2]; exact Keeps.refl _
    simp only [hn, ite_false] at h
    cases hb : mem.load st.mem l n with
    | error f =>
      rw [hb] at h; simp only [Except.error.injEq, Prod.mk.injEq] at h
      rw [← h.2]; exact Keeps.refl _
    | ok old =>
      rw [hb] at h
      dsimp only at h
      cases hu : upd old with
      | none => rw [hu] at h; cases h
      | some new =>
        rw [hu] at h
        dsimp only at h
        by_cases hsz : new.size ≠ n
        · rw [ite_eq_left hsz] at h; simp only [Except.error.injEq, Prod.mk.injEq] at h
          rw [← h.2]; exact Keeps.refl _
        rw [ite_eq_right hsz] at h
        cases hs : St.store mem st l new with
        | error x =>
          obtain ⟨f, s2⟩ := x
          rw [hs] at h; simp only [Except.error.injEq, Prod.mk.injEq] at h
          rw [← h.2]; exact store_keeps.2 _ hs
        | ok st2 => rw [hs] at h; cases h
  | fence => rw [hy] at h; cases h
  | fault f line s =>
    rw [hy] at h; simp only [Except.error.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact Keeps.refl _
  | coll | barrier | spin | done =>
    rw [hy] at h; simp only [Except.error.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact Keeps.refl _

omit [Inhabited M] in
theorem fireSg_keeps {st : St σ M} {g : Nat} :
    (∀ st', fireSg next st g = .ok st' → Keeps st st') ∧
      (∀ e st', fireSg next st g = .error (e, st') → Keeps st st') := by
  constructor
  · intro st' h
    dsimp only [fireSg] at h
    split at h
    · cases h; exact Keeps.refl _
    · split at h
      · cases h
      · cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  · intro e st' h
    dsimp only [fireSg] at h
    split at h
    · cases h
    · split at h
      · cases h; exact Keeps.refl _
      · cases h

omit [Inhabited M] in
theorem fireRound_keeps {st : St σ M} :
    (∀ st', fireRound next st = .ok st' → Keeps st st') ∧
      (∀ e st', fireRound next st = .error (e, st') → Keeps st st') := by
  unfold fireRound
  generalize List.range _ = gs
  induction gs generalizing st with
  | nil =>
    refine ⟨fun st' h => ?_, fun e st' h => ?_⟩
    · cases h; exact Keeps.refl _
    · cases h
  | cons g gs ih =>
    simp only [List.foldlM]
    cases hf : fireSg next st g with
    | error x =>
      obtain ⟨e, s⟩ := x
      refine ⟨fun st' h => ?_, fun e' st' h => ?_⟩
      · simp [bind, Except.bind] at h
      · simp only [bind, Except.bind, Except.error.injEq, Prod.mk.injEq] at h
        rw [← h.2]
        exact fireSg_keeps.2 _ _ hf
    | ok s =>
      have hk := fireSg_keeps.1 s hf
      exact ⟨fun st' h => hk.trans (ih.1 st' h), fun e' st' h => hk.trans (ih.2 e' st' h)⟩

omit [Inhabited M] in
theorem fireBarrier_ok {st st' : St σ M} (h : fireBarrier next st = .ok st') :
    Adds st st' [.bar st.tg (barFlags st.ths)] := by
  dsimp only [fireBarrier] at h
  split at h
  · cases h
  · cases h
    refine ⟨rfl, ?_, fun hroom L hL => ?_⟩
    · simp only [ev_trace, St.sev]
      split <;> simp
    · simp only [ev_trace, ev_cap, St.sev] at hroom
      simp only [Z, ev_trace, ev_log, St.sev]
      by_cases hlt : st.trace.size < st.traceCap
      · simp only [Z] at hL
        rw [ite_eq_left hlt, Array.toList_push, zipAll_bar rfl, hL]
        rfl
      · rw [ite_eq_right hlt] at hroom
        exact absurd hroom hlt

omit [Inhabited M] in
theorem fireBarrier_err {st st' : St σ M} {e : Stop} (h : fireBarrier next st = .error (e, st')) :
    Keeps st st' := by
  dsimp only [fireBarrier] at h
  split at h
  · simp only [Except.error.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact Keeps.refl _
  · cases h

omit [Inhabited M] in
theorem wake_keeps {st st' : St σ M} (h : wake next mem st = some st') : Keeps st st' := by
  dsimp only [wake] at h
  split at h
  · cases h
  · cases h; exact ⟨rfl, rfl, rfl, rfl⟩

/-- The default order's move: thread `t`'s request, answered in `{ st with cur := t }`. -/
theorem act_cur {st st' : St σ M} {t : Nat} (h : act next mem { st with cur := t } t = .ok st') :
    Adds st st' (reqItem mem st t) :=
  act_ok (next := next) (st := { st with cur := t }) h

theorem pick_step {st st' : St σ M} {c : Choice} {rest sch' : List Choice}
    (h : pick next mem st c rest = .ok (.step st' sch')) : Adds st st' (pickD mem st c) := by
  cases c with
  | run t =>
    simp only [pick] at h
    simp only [pickD]
    by_cases hc : t < st.ths.size ∧ st.ths[t]!.runnable = true
    · rw [ite_eq_left hc] at h
      rw [ite_eq_left hc]
      cases ha : act next mem st t with
      | error _ => rw [ha] at h; cases h
      | ok s => rw [ha] at h; cases h; exact act_ok ha
    · rw [ite_eq_right hc] at h; cases h
  | fire g =>
    simp only [pick] at h
    simp only [pickD]
    by_cases hc : canFire st g = true
    · rw [ite_eq_left hc] at h
      cases hf : fireSg next st g with
      | error _ => rw [hf] at h; cases h
      | ok s => rw [hf] at h; cases h; exact (fireSg_keeps.1 _ hf).adds
    · rw [ite_eq_right hc] at h; cases h

theorem pick_stop {st st' : St σ M} {c : Choice} {rest : List Choice} {b : Bool}
    (h : pick next mem st c rest = .ok (.stop st' b)) : False := by
  cases c with
  | run t =>
    simp only [pick] at h
    split at h
    · cases ha : act next mem st t <;> rw [ha] at h <;> simp [Except.map] at h
    · cases h
  | fire g =>
    simp only [pick] at h
    split at h
    · cases hf : fireSg next st g <;> rw [hf] at h <;> simp [Except.map] at h
    · cases h

theorem pick_err {st st' : St σ M} {c : Choice} {rest : List Choice} {e : Stop}
    (h : pick next mem st c rest = .error (e, st')) : Keeps st st' := by
  cases c with
  | run t =>
    simp only [pick] at h
    split at h
    · cases ha : act next mem st t with
      | error x => rw [ha] at h; cases h; exact act_err ha
      | ok _ => rw [ha] at h; cases h
    · cases h; exact Keeps.refl _
  | fire g =>
    simp only [pick] at h
    split at h
    · cases hf : fireSg next st g with
      | error x => rw [hf] at h; cases h; exact fireSg_keeps.2 _ _ hf
      | ok _ => rw [hf] at h; cases h
    · cases h; exact Keeps.refl _

/-- **A move adds what it did.** -/
theorem move_step {st st' : St σ M} {sch sch' : List Choice}
    (h : move next mem st sch = .ok (.step st' sch')) : Adds st st' (did next mem st sch) := by
  unfold move at h
  unfold did
  cases hf : firstFrom st.ths st.cur with
  | some t =>
    rw [hf] at h
    dsimp only at h
    cases sch with
    | cons c rest => exact pick_step h
    | nil =>
      cases ha : act next mem { st with cur := t } t with
      | error _ => rw [ha] at h; cases h
      | ok s => rw [ha] at h; cases h; exact act_cur ha
  | none =>
    rw [hf] at h
    dsimp only at h
    cases hw : wake next mem st with
    | some s => rw [hw] at h; cases h; exact (wake_keeps hw).adds
    | none =>
      rw [hw] at h
      dsimp only at h ⊢
      by_cases hc : st.ths.any (·.isColl) = true
      · rw [ite_eq_left hc] at h
        rw [ite_eq_left hc]
        cases sch with
        | cons c rest => exact pick_step h
        | nil =>
          cases hr : fireRound next st with
          | error _ => rw [hr] at h; cases h
          | ok s => rw [hr] at h; cases h; exact (fireRound_keeps.1 _ hr).adds
      · rw [ite_eq_right hc] at h
        rw [ite_eq_right hc]
        by_cases hs : st.ths.any (·.isSpin) = true
        · rw [ite_eq_left hs] at h; cases h
        rw [ite_eq_right hs] at h
        by_cases hd : st.ths.all (·.isDone) = true
        · rw [ite_eq_left hd] at h; cases h
        rw [ite_eq_right hd] at h
        rw [ite_eq_right (by simp [hs, hd])]
        cases hb : fireBarrier next st with
        | error _ => rw [hb] at h; cases h
        | ok s => rw [hb] at h; cases h; exact fireBarrier_ok hb

/-- A move that ends the run changes nothing. -/
theorem move_stop {st st' : St σ M} {sch : List Choice} {b : Bool}
    (h : move next mem st sch = .ok (.stop st' b)) : Keeps st st' := by
  unfold move at h
  cases hf : firstFrom st.ths st.cur with
  | some t =>
    rw [hf] at h
    dsimp only at h
    cases sch with
    | cons c rest => exact (pick_stop h).elim
    | nil =>
      cases ha : act next mem { st with cur := t } t <;> rw [ha] at h <;> simp [Except.map] at h
  | none =>
    rw [hf] at h
    dsimp only at h
    cases hw : wake next mem st with
    | some s => rw [hw] at h; cases h
    | none =>
      rw [hw] at h
      dsimp only at h
      by_cases hc : st.ths.any (·.isColl) = true
      · rw [ite_eq_left hc] at h
        cases sch with
        | cons c rest => exact (pick_stop h).elim
        | nil => cases hr : fireRound next st <;> rw [hr] at h <;> simp [Except.map] at h
      · rw [ite_eq_right hc] at h
        by_cases hs : st.ths.any (·.isSpin) = true
        · rw [ite_eq_left hs] at h; cases h; exact Keeps.refl _
        rw [ite_eq_right hs] at h
        by_cases hd : st.ths.all (·.isDone) = true
        · rw [ite_eq_left hd] at h; cases h; exact Keeps.refl _
        rw [ite_eq_right hd] at h
        cases hb : fireBarrier next st <;> rw [hb] at h <;> simp [Except.map] at h

/-- A move that stops at a fault or a refused choice leaves the trace and the log as they were. -/
theorem move_err {st st' : St σ M} {sch : List Choice} {e : Stop}
    (h : move next mem st sch = .error (e, st')) : Keeps st st' := by
  unfold move at h
  cases hf : firstFrom st.ths st.cur with
  | some t =>
    rw [hf] at h
    dsimp only at h
    cases sch with
    | cons c rest => exact pick_err h
    | nil =>
      cases ha : act next mem { st with cur := t } t with
      | error x => rw [ha] at h; cases h; exact act_err (st := { st with cur := t }) ha
      | ok _ => rw [ha] at h; cases h
  | none =>
    rw [hf] at h
    dsimp only at h
    cases hw : wake next mem st with
    | some s => rw [hw] at h; cases h
    | none =>
      rw [hw] at h
      dsimp only at h
      by_cases hc : st.ths.any (·.isColl) = true
      · rw [ite_eq_left hc] at h
        cases sch with
        | cons c rest => exact pick_err h
        | nil =>
          cases hr : fireRound next st with
          | error x => rw [hr] at h; cases h; exact fireRound_keeps.2 _ _ hr
          | ok _ => rw [hr] at h; cases h
      · rw [ite_eq_right hc] at h
        by_cases hs : st.ths.any (·.isSpin) = true
        · rw [ite_eq_left hs] at h; cases h
        rw [ite_eq_right hs] at h
        by_cases hd : st.ths.all (·.isDone) = true
        · rw [ite_eq_left hd] at h; cases h
        rw [ite_eq_right hd] at h
        cases hb : fireBarrier next st with
        | error x => rw [hb] at h; cases h; exact fireBarrier_err hb
        | ok _ => rw [hb] at h; cases h

/-- **The run adds what its moves did.** -/
theorem loop_adds (fuel : Nat) (st : St σ M) (sch : List Choice) :
    Adds st (final (loop next mem fuel st sch)) (performed next mem fuel st sch) := by
  induction fuel generalizing st sch with
  | zero => simpa [loop, final, performed] using (Keeps.refl st).adds
  | succ fuel ih =>
    unfold loop performed
    cases hm : move next mem st sch with
    | error x =>
      obtain ⟨e, s⟩ := x
      simpa [final] using (move_err hm).adds
    | ok mv =>
      cases mv with
      | stop s b => simpa [final] using (move_stop hm).adds
      | step s sch' => exact (move_step hm).trans (ih s sch')

/-- **The race judge reads the scheduler's accesses.** A threadgroup run from `Group.start` with
trace capacity `cap`: if the state it ended or stopped in holds fewer than `cap` events, the
items `Race.items` zips from its trace and log are exactly what the moves of the run did, in
order (`performed`: each answered load, store and atomic as its request names it, and each
barrier firing). -/
theorem items_loop (init : Nat → σ) (n tg : Nat) (m : M) (cap fuel : Nat) (sch : List Choice) :
    let st0 : St σ M := { start next init n tg m with traceCap := cap }
    let st := final (loop next mem fuel st0 sch)
    st.trace.size < cap → items st.trace st.log = some (performed next mem fuel st0 sch).toArray := by
  intro st0 st hroom
  have h := loop_adds (next := next) (mem := mem) fuel st0 sch
  have hc : st.traceCap = cap := h.1
  have := h.2.2 (by rw [hc]; exact hroom) [] (by simp [Z, st0, start, zipAll])
  exact items_of_zipAll (by simpa using this)

end Proofs

end AIRLean.Check.AccessList
