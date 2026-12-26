import AIRLean.Model.EpochSeq
import AIRLean.Sem.GroupSpec
import AIRLean.Sem.Concrete
import AIRLean.Sem.Int
import AIRLean.Sem.Mem

/-!
# Evaluator threads in the scheduler's model (prove mode, W4)

Per-thread facts that link `airlean prove`'s run of a threadgroup to the model of
`Sem.GroupSpec` (`Group.kernel`, thread state `MTh`, thread step `GroupEval.next`) and to the
sequential run and race check of `EpochSeq` (`Epoch.soloN`, `Reads`, `Writes`).

* `Steps`: a solo run of `k` steps from `c` to `c'` whose writes lie in `W` and reads in `R`;
  it composes (`Steps.trans`), weakens (`Steps.mono`), and once it stops at a halting state its
  footprints are the solo run's footprints (`footprint_of_halt`).
* On the projected model step `Phases.proj (Group.kstep nx)`, a load of `n ≥ 1` bytes is `n`
  steps that read exactly its bytes and continue with `nx` on the answered thread (`load_run`);
  a store is `bs.size` steps that write exactly its bytes (`store_run`, `writeN_at`,
  `writeN_off`); a barrier or a return halts the projected step.
* `GroupEval.next` unfolds one evaluator step at a time (`next_step`), and an evaluator stop at
  a shared load, store, barrier or return is the scheduler request of that kind, whose
  continuation runs `next` again on the resumed thread (`next_load`, `next_store`,
  `next_barrier`, `next_done`, `answer_ok`).
* The interpreter's codec `Concrete.codec` on scalars: sizes, and decoding and encoding of
  integers (`i1` to `i64`) and floats as little-endian numbers (`leNat`).
-/

namespace AIRLean.Prove.GroupLink
open AIRLean.Epoch

set_option linter.unusedSectionVars false

/-! ## Footprinted solo runs -/

section Solo
universe u
variable {σ α V : Type u} [DecidableEq α] (step : σ → Act σ α V)

/-- `k` solo steps from `c` reach `c'`, and every step taken writes in `W` and reads in `R`. -/
def Steps (c : σ × (α → V)) (k : Nat) (c' : σ × (α → V)) (W R : α → Prop) : Prop :=
  soloN step k c = some c' ∧ ∀ j < k, ∀ s m, soloN step j c = some (s, m) →
    (∀ a v n, step s = .wr a v n → W a) ∧ (∀ a kk, step s = .rd a kk → R a)

theorem soloN_add (c : σ × (α → V)) (k1 : Nat) :
    ∀ k2, soloN step (k1 + k2) c = (soloN step k1 c).bind (soloN step k2)
  | 0 => by cases soloN step k1 c <;> rfl
  | k2 + 1 => by
    show (soloN step (k1 + k2) c).bind (soloStep step) = _
    rw [soloN_add c k1 k2, Option.bind_assoc]
    rfl

theorem Steps.refl (c : σ × (α → V)) (W R : α → Prop) : Steps step c 0 c W R :=
  ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem Steps.mono {c c' : σ × (α → V)} {k : Nat} {W R W' R' : α → Prop}
    (h : Steps step c k c' W R) (hW : ∀ a, W a → W' a) (hR : ∀ a, R a → R' a) :
    Steps step c k c' W' R' :=
  ⟨h.1, fun j hj s m hs =>
    let ⟨h1, h2⟩ := h.2 j hj s m hs
    ⟨fun a v n e => hW a (h1 a v n e), fun a kk e => hR a (h2 a kk e)⟩⟩

theorem Steps.trans {c1 c2 c3 : σ × (α → V)} {k1 k2 : Nat} {W1 R1 W2 R2 : α → Prop}
    (h1 : Steps step c1 k1 c2 W1 R1) (h2 : Steps step c2 k2 c3 W2 R2) :
    Steps step c1 (k1 + k2) c3 (fun a => W1 a ∨ W2 a) (fun a => R1 a ∨ R2 a) := by
  refine ⟨by rw [soloN_add, h1.1]; exact h2.1, fun j hj s m hs => ?_⟩
  by_cases hj1 : j < k1
  · obtain ⟨a1, a2⟩ := h1.2 j hj1 s m hs
    exact ⟨fun a v n e => Or.inl (a1 a v n e), fun a kk e => Or.inl (a2 a kk e)⟩
  · have hs' : soloN step (j - k1) c2 = some (s, m) := by
      rw [show j = k1 + (j - k1) by omega, soloN_add, h1.1] at hs; exact hs
    obtain ⟨a1, a2⟩ := h2.2 (j - k1) (by omega) s m hs'
    exact ⟨fun a v n e => Or.inr (a1 a v n e), fun a kk e => Or.inr (a2 a kk e)⟩

/-- A step of the solo run from `c` before it halts at `c'` is one of the `k` steps. -/
theorem lt_of_halt {c c' : σ × (α → V)} {k j : Nat} {s : σ} {m : α → V}
    (h : soloN step k c = some c') (hh : step c'.1 = .halt) (hs : soloN step j c = some (s, m))
    (hns : step s ≠ .halt) : j < k := by
  rcases Nat.lt_or_ge j k with hj | hj
  · exact hj
  rcases Nat.eq_or_lt_of_le hj with he | hlt
  · subst he; rw [h] at hs; cases hs; exact absurd hh hns
  · have := soloN_none_le step (soloN_after_halt step (c := c) (s := c'.1) (m := c'.2) h hh)
      (Nat.succ_le_of_lt hlt)
    rw [hs] at this; cases this

/-- A solo run that stops at a halting state has its footprints in `W` and `R`. -/
theorem footprint_of_halt {c c' : σ × (α → V)} {k : Nat} {W R : α → Prop}
    (h : Steps step c k c' W R) (hh : step c'.1 = .halt) :
    (∀ a, Writes step c a → W a) ∧ (∀ a, Reads step c a → R a) := by
  constructor
  · rintro a ⟨j, s, m, v, n, hs, he⟩
    exact (h.2 j (lt_of_halt step h.1 hh hs (by rw [he]; intro h; cases h)) s m
      hs).1 a v n he
  · rintro a ⟨j, s, m, kk, hs, he⟩
    exact (h.2 j (lt_of_halt step h.1 hh hs (by rw [he]; intro h; cases h)) s m
      hs).2 a kk he

end Solo

/-! ## Loads and stores of the model -/

section Model
open AIRLean.Sem.Group AIRLean.Phases
variable {σ M : Type} [Inhabited σ] (nx : σ → Yield σ M)

theorem loc_add_inj {l : Loc} {i j : Nat} (h : l.add i = l.add j) : i = j := by
  have := congrArg Loc.off h; simp [Loc.add] at this; exact this

/-- A load of `n ≥ 1` bytes: `n` solo steps that read its bytes and write nothing, then the
thread continues with `nx` on its answer. -/
theorem load_run {n : Nat} (hn : 0 < n) (l : Loc) (line : Nat) (s : σ) (k : σ → ByteArray → σ)
    (m : Loc → UInt8) :
    Steps (proj (kstep nx)) (⟨.load l n line s k, 0, #[]⟩, m) n
      (⟨nx (k s ⟨((List.range n).map fun i => m (l.add i)).toArray⟩), 0, #[]⟩, m)
      (fun _ => False) (fun a => ∃ i < n, a = l.add i) := by
  let ld (i : Nat) : MTh σ M := if i < n then ⟨.load l n line s k, i, readN m l i⟩
    else ⟨nx (k s ⟨readN m l n⟩), 0, #[]⟩
  have hst : ∀ i < n, proj (kstep nx) (ld i) = .rd (l.add i) fun v =>
      if i + 1 < n then ⟨.load l n line s k, i + 1, (readN m l i).push v⟩
      else ⟨nx (k s ⟨(readN m l i).push v⟩), 0, #[]⟩ := by
    intro i hi; simp [ld, hi, proj, kstep]
  have hrun : ∀ i ≤ n, soloN (proj (kstep nx)) i (⟨.load l n line s k, 0, #[]⟩, m) =
      some (ld i, m) := by
    intro i
    induction i with
    | zero => intro _; simp [soloN, ld, hn, readN]
    | succ i ih =>
      intro hi
      show (soloN _ i _).bind _ = _
      rw [ih (by omega)]
      simp only [Option.bind, soloStep, hst i hi]
      by_cases h2 : i + 1 < n
      · simp [ld, h2, readN_succ]
      · have hc : n = i + 1 := by omega
        subst hc; simp [ld, readN_succ]
  refine ⟨?_, fun j hj s' m' hs => ?_⟩
  · rw [hrun n (Nat.le_refl _)]; simp [ld]; rfl
  · rw [hrun j (by omega)] at hs; cases hs
    rw [hst j hj]
    exact ⟨fun _ _ _ h => (by cases h), fun a _ h => (by cases h; exact ⟨j, hj, rfl⟩)⟩

/-- A store of `bs` (at least one byte): `bs.size` solo steps that write its bytes and read
nothing, then the thread continues with `nx`. -/
theorem store_run {bs : ByteArray} (hn : 0 < bs.size) (l : Loc) (line : Nat) (s : σ)
    (m : Loc → UInt8) :
    Steps (proj (kstep nx)) (⟨.store l bs line s, 0, #[]⟩, m) bs.size
      (⟨nx s, 0, #[]⟩, writeN m l bs bs.size)
      (fun a => ∃ i < bs.size, a = l.add i) (fun _ => False) := by
  let wt (i : Nat) : MTh σ M := if i < bs.size then ⟨.store l bs line s, i, #[]⟩
    else ⟨nx s, 0, #[]⟩
  have hst : ∀ i < bs.size, proj (kstep nx) (wt i) = .wr (l.add i) bs.data[i]!
      (if i + 1 < bs.size then ⟨.store l bs line s, i + 1, #[]⟩ else ⟨nx s, 0, #[]⟩) := by
    intro i hi; simp [wt, hi, proj, kstep]
  have hrun : ∀ i ≤ bs.size, soloN (proj (kstep nx)) i (⟨.store l bs line s, 0, #[]⟩, m) =
      some (wt i, writeN m l bs i) := by
    intro i
    induction i with
    | zero => intro _; simp [soloN, wt, hn, writeN]
    | succ i ih =>
      intro hi
      show (soloN _ i _).bind _ = _
      rw [ih (by omega)]
      simp only [Option.bind, soloStep, hst i hi, writeN_succ]
      congr 2
  refine ⟨?_, fun j hj s' m' hs => ?_⟩
  · rw [hrun _ (Nat.le_refl _)]; simp [wt]
  · rw [hrun j (by omega)] at hs; cases hs
    rw [hst j hj]
    exact ⟨fun a _ _ h => (by cases h; exact ⟨j, hj, rfl⟩), fun _ _ h => (by cases h)⟩

theorem writeN_prefix (m : Loc → UInt8) (l : Loc) (bs : ByteArray) (i : Nat) :
    ∀ j, writeN m l bs j (l.add i) = if i < j then bs.data[i]! else m (l.add i)
  | 0 => by simp [writeN]
  | j + 1 => by
    rw [writeN_succ]
    by_cases h : i = j
    · subst h; simp
    · rw [upd_other _ _ (fun e => h (loc_add_inj e)), writeN_prefix m l bs i j]
      by_cases h' : i < j
      · simp [h', show i < j + 1 by omega]
      · simp [h', show ¬ i < j + 1 by omega]

/-- The memory after a store holds byte `i` of `bs` at `l.add i`. -/
theorem writeN_at (m : Loc → UInt8) (l : Loc) (bs : ByteArray) {i : Nat} (hi : i < bs.size) :
    writeN m l bs bs.size (l.add i) = bs.data[i]! := by
  rw [writeN_prefix, ite_eq_left hi]

/-- A store changes no other byte. -/
theorem writeN_off (m : Loc → UInt8) (l : Loc) (bs : ByteArray) {a : Loc}
    (ha : ∀ i < bs.size, a ≠ l.add i) : writeN m l bs bs.size a = m a := by
  have : ∀ j ≤ bs.size, writeN m l bs j a = m a := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [writeN_succ, upd_other _ _ (ha j (by omega)), ih (by omega)]
  exact this _ (Nat.le_refl _)

theorem halt_barrier (site prio flags : Nat) (s : σ) (i : Nat) (acc : Array UInt8) :
    proj (kstep nx) ⟨.barrier site prio flags s, i, acc⟩ = .halt := rfl

theorem halt_coll (site prio : Nat) (c : Coll) (args : Array AIRLean.Sem.Val) (s : σ)
    (k : σ → Out → σ) (i : Nat) (acc : Array UInt8) :
    proj (kstep nx) ⟨.coll site prio c args s k, i, acc⟩ = .halt := rfl

theorem halt_done (s : σ) (i : Nat) (acc : Array UInt8) :
    proj (kstep nx) ⟨.done s, i, acc⟩ = .halt := rfl

end Model

/-! ## `GroupEval.next`, one evaluator step at a time -/

section Next
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Group AIRLean.Sem.Eval AIRLean.Sem.GroupEval

/-- The thread of a step's outcome. -/
def outThread {σ α : Type} : Out σ α → Thread
  | .next t _ _ => t
  | .stop _ t _ _ => t

/-- Every evaluator step counts one step. -/
theorem step_steps {σ α : Type} (ops : Ops σ) (p : Prog) (hook : Hook α) (t : Thread) (m : σ)
    (acc : α) : (outThread (Eval.step ops p hook t m acc)).steps = t.steps + 1 := by
  cases t
  unfold Eval.step
  dsimp only
  repeat' (first | rfl | split)

theorem steps_of_next {σ α : Type} {ops : Ops σ} {p : Prog} {hook : Hook α} {t t' : Thread}
    {m m' : σ} {acc acc' : α} (h : Eval.step ops p hook t m acc = .next t' m' acc') :
    t'.steps = t.steps + 1 := by
  have := step_steps ops p hook t m acc; rw [h] at this; exact this

theorem steps_of_stop {σ α : Type} {ops : Ops σ} {p : Prog} {hook : Hook α} {e : ThreadEvent}
    {t t' : Thread} {m m' : σ} {acc acc' : α}
    (h : Eval.step ops p hook t m acc = .stop e t' m' acc') :
    t'.steps = t.steps + 1 := by
  have := step_steps ops p hook t m acc; rw [h] at this; exact this

/-- Every evaluator step keeps the thread's context (`ctx`). -/
theorem step_ctx {σ α : Type} (ops : Ops σ) (p : Prog) (hook : Hook α) (t : Thread) (m : σ)
    (acc : α) : (outThread (Eval.step ops p hook t m acc)).ctx = t.ctx := by
  cases t
  unfold Eval.step
  dsimp only
  repeat' (first | rfl | split)

theorem ctx_of_next {σ α : Type} {ops : Ops σ} {p : Prog} {hook : Hook α} {t t' : Thread}
    {m m' : σ} {acc acc' : α} (h : Eval.step ops p hook t m acc = .next t' m' acc') :
    t'.ctx = t.ctx := by
  have := step_ctx ops p hook t m acc; rw [h] at this; exact this

theorem ctx_of_stop {σ α : Type} {ops : Ops σ} {p : Prog} {hook : Hook α} {e : ThreadEvent}
    {t t' : Thread} {m m' : σ} {acc acc' : α}
    (h : Eval.step ops p hook t m acc = .stop e t' m' acc') :
    t'.ctx = t.ctx := by
  have := step_ctx ops p hook t m acc; rw [h] at this; exact this

theorem runEvent_next {σ α : Type} {ops : Ops σ} {p : Prog} {hook : Hook α} {t t' : Thread}
    {m m' : σ} {acc acc' : α} (h : Eval.step ops p hook t m acc = .next t' m' acc') (n : Nat) :
    runEvent ops p hook (n + 1) t m acc = runEvent ops p hook n t' m' acc' := by
  simp only [runEvent, run, h]

theorem runEvent_stop {σ α : Type} {ops : Ops σ} {p : Prog} {hook : Hook α} {t t' : Thread}
    {m m' : σ} {acc acc' : α} {e : ThreadEvent} (h : Eval.step ops p hook t m acc = .stop e t' m' acc')
    (n : Nat) : runEvent ops p hook (n + 1) t m acc = (e, t', m', acc') := by
  simp only [runEvent, run, h]

section
variable {P M : Type} [Inhabited P] (ops : Ops P) (p : Prog) (cd : Codec) (cap : Nat)

/-- An evaluator step that continues: the thread's request is the request after it. -/
theorem next_step {th : Th P} (hst : th.stage = .run) (hsp : th.spinning = false)
    (hsc : th.stepCap = none) (hcap : th.t.steps < cap) {t' : Thread} {pm' : P}
    (h : Eval.step ops { p with yieldShared := true } noHook th.t th.pm () = .next t' pm' ()) :
    GroupEval.next (M := M) ops p cd cap th =
      GroupEval.next (M := M) ops p cd cap { th with t := t', pm := pm' } := by
  have hs := steps_of_next h
  obtain ⟨t, pm, st, ina, apx, un, pl, sp, so, sc, aw⟩ := th
  simp only at hst hsp hsc hcap h hs ⊢
  subst hst hsp hsc
  simp only [GroupEval.next, GroupEval.next.go]
  rw [show cap - t.steps = (cap - t'.steps) + 1 by omega, runEvent_next h]
  rfl

/-- An evaluator stop at a shared load is the scheduler's load of its bytes; its continuation
answers the thread with the decoded value (and runs `next` again). -/
theorem next_load {th : Th P} (hst : th.stage = .run) (hsp : th.spinning = false)
    (hsc : th.stepCap = none) (hcap : th.t.steps < cap) {t' : Thread} {pm' : P} {ty : Ty}
    {as al : Nat} {off : Int} {algn : Option Nat} {line : Nat}
    (h : Eval.step ops { p with yieldShared := true } noHook th.t th.pm () =
      .stop (.load ty (.ptr as ⟨al, off⟩) algn line) t' pm' ())
    (has : 0 < as) (has3 : as ≤ 3) (hoff : 0 ≤ off) :
    GroupEval.next (M := M) ops p cd cap th =
      .load ⟨as, al, off.toNat⟩ (cd.size ty) line { th with t := t', pm := pm' }
        (fun th bs => GroupEval.answer cd th ty line bs) := by
  obtain ⟨t, pm, st, ina, apx, un, pl, sp, so, sc, aw⟩ := th
  simp only at hst hsp hsc hcap h ⊢
  subst hst hsp hsc
  simp only [GroupEval.next, GroupEval.next.go]
  rw [show cap - t.steps = (cap - t.steps - 1) + 1 by omega, runEvent_stop h]
  simp [request, locAt, locOf, hoff, Int.not_lt.mpr hoff, Nat.pos_iff_ne_zero.mp has,
    Nat.not_lt.mpr has3, bind, Except.bind, pure, Except.pure]

/-- An evaluator stop at a shared store of a value whose bytes the codec gives (no byte
states) is the scheduler's store of those bytes; then the thread resumes and runs `next`. -/
theorem next_store {th : Th P} (hst : th.stage = .run) (hsp : th.spinning = false)
    (hsc : th.stepCap = none) (hcap : th.t.steps < cap) {t' : Thread} {pm' : P} {ty : Ty}
    {v : Val} {as al : Nat} {off : Int} {algn : Option Nat} {line : Nat} {bs : ByteArray}
    (h : Eval.step ops { p with yieldShared := true } noHook th.t th.pm () =
      .stop (.store ty v (.ptr as ⟨al, off⟩) algn line) t' pm' ())
    (has : 0 < as) (has3 : as ≤ 3) (hoff : 0 ≤ off) (henc : cd.enc ty v = .ok bs)
    (hsz : bs.size ≤ cd.size ty) :
    GroupEval.next (M := M) ops p cd cap th =
      .store ⟨as, al, off.toNat⟩ bs line (resumed { th with t := t', pm := pm' } none) := by
  obtain ⟨t, pm, st, ina, apx, un, pl, sp, so, sc, aw⟩ := th
  simp only at hst hsp hsc hcap h ⊢
  subst hst hsp hsc
  simp only [GroupEval.next, GroupEval.next.go]
  rw [show cap - t.steps = (cap - t.steps - 1) + 1 by omega, runEvent_stop h]
  simp [request, locAt, locOf, hoff, Int.not_lt.mpr hoff, Nat.pos_iff_ne_zero.mp has,
    Nat.not_lt.mpr has3, bind, Except.bind, pure, Except.pure, henc, storeOf, storesOf,
    Nat.not_lt.mpr hsz, storesY]

/-- An evaluator stop at a threadgroup barrier is the scheduler's barrier; then the thread
resumes and runs `next`. -/
theorem next_barrier {th : Th P} (hst : th.stage = .run) (hsp : th.spinning = false)
    (hsc : th.stepCap = none) (hcap : th.t.steps < cap) {t' : Thread} {pm' : P}
    {args : Array Val} {prio line : Nat}
    (h : Eval.step ops { p with yieldShared := true } noHook th.t th.pm () =
      .stop (.barrier false args prio line) t' pm' ()) :
    GroupEval.next (M := M) ops p cd cap th =
      .barrier line prio ((natArg args[0]?).getD 3) (resumed { th with t := t', pm := pm' } none) := by
  obtain ⟨t, pm, st, ina, apx, un, pl, sp, so, sc, aw⟩ := th
  simp only at hst hsp hsc hcap h ⊢
  subst hst hsp hsc
  simp only [GroupEval.next, GroupEval.next.go]
  rw [show cap - t.steps = (cap - t.steps - 1) + 1 by omega, runEvent_stop h]
  rfl

/-- An evaluator stop at a SIMD-group barrier is the scheduler's `.sync` collective. -/
theorem next_coll_barrier {th : Th P} (hst : th.stage = .run) (hsp : th.spinning = false)
    (hsc : th.stepCap = none) (hcap : th.t.steps < cap) {t' : Thread} {pm' : P}
    {args : Array Val} {prio line : Nat}
    (h : Eval.step ops { p with yieldShared := true } noHook th.t th.pm () =
      .stop (.barrier true args prio line) t' pm' ()) :
    GroupEval.next (M := M) ops p cd cap th =
      .coll line prio { kind := .sync } #[] { th with t := t', pm := pm' }
        (fun th _ => resumed th none) := by
  obtain ⟨t, pm, st, ina, apx, un, pl, sp, so, sc, aw⟩ := th
  simp only at hst hsp hsc hcap h ⊢
  subst hst hsp hsc
  simp only [GroupEval.next, GroupEval.next.go]
  rw [show cap - t.steps = (cap - t.steps - 1) + 1 by omega, runEvent_stop h]
  rfl

/-- An evaluator stop at a SIMD collective is the scheduler's `.coll` request. -/
theorem next_coll_simd {th : Th P} (hst : th.stage = .run) (hsp : th.spinning = false)
    (hsc : th.stepCap = none) (hcap : th.t.steps < cap) {t' : Thread} {pm' : P}
    {op : String} {ty : Ty} {args : Array Val} {consts : Array Bool} {prio line : Nat}
    {c : Coll}
    (h : Eval.step ops { p with yieldShared := true } noHook th.t th.pm () =
      .stop (.simd op ty args consts prio line) t' pm' ())
    (hc : collOf op ty consts cd.ftz = .ok c) :
    GroupEval.next (M := M) ops p cd cap th =
      .coll line prio c args { th with t := t', pm := pm' }
        (fun th o => withOut (resumed th (if ty == .void then none else some o.val)) line o) := by
  obtain ⟨t, pm, st, ina, apx, un, pl, sp, so, sc, aw⟩ := th
  simp only at hst hsp hsc hcap h ⊢
  subst hst hsp hsc
  simp only [GroupEval.next, GroupEval.next.go]
  rw [show cap - t.steps = (cap - t.steps - 1) + 1 by omega, runEvent_stop h]
  simp [request, hc, bind, Except.bind, pure, Except.pure]

/-- An evaluator stop at its return is the scheduler's `done`. -/
theorem next_done {th : Th P} (hst : th.stage = .run) (hsp : th.spinning = false)
    (hsc : th.stepCap = none) (hcap : th.t.steps < cap) {t' : Thread} {pm' : P}
    {rv : Option Val}
    (h : Eval.step ops { p with yieldShared := true } noHook th.t th.pm () =
      .stop (.done rv) t' pm' ()) :
    GroupEval.next (M := M) ops p cd cap th = .done { th with t := t', pm := pm' } := by
  obtain ⟨t, pm, st, ina, apx, un, pl, sp, so, sc, aw⟩ := th
  simp only at hst hsp hsc hcap h ⊢
  subst hst hsp hsc
  simp only [GroupEval.next, GroupEval.next.go]
  rw [show cap - t.steps = (cap - t.steps - 1) + 1 by omega, runEvent_stop h]
  rfl

/-- Fuel-parametric versions of `next_*`, plus `go_lifetime` for `llvm.lifetime.*` on shared
pointers (which `GroupEval.callY` answers inline in one `go` iteration). -/
theorem go_step {th : Th P} (hst : th.stage = .run) (hsp : th.spinning = false)
    (hsc : th.stepCap = none) (hcap : th.t.steps < cap) {t' : Thread} {pm' : P}
    (h : Eval.step ops { p with yieldShared := true } noHook th.t th.pm () = .next t' pm' ())
    (k : Nat) :
    GroupEval.next.go (M := M) ops cd cap { p with yieldShared := true } (k + 1) th =
      GroupEval.next.go (M := M) ops cd cap { p with yieldShared := true } (k + 1)
        { th with t := t', pm := pm' } := by
  have hs := steps_of_next h
  obtain ⟨t, pm, st, ina, apx, un, pl, sp, so, sc, aw⟩ := th
  simp only at hst hsp hsc hcap h hs ⊢
  subst hst hsp hsc
  simp only [GroupEval.next.go]
  rw [show cap - t.steps = (cap - t'.steps) + 1 by omega, runEvent_next h]
  rfl

theorem go_lifetime {th : Th P} (hst : th.stage = .run) (hsp : th.spinning = false)
    (hsc : th.stepCap = none) (hcap : th.t.steps < cap) {t' : Thread} {pm' : P}
    {name : String} {rty : Ty} {vs : Array Val} {line : Nat}
    (h : Eval.step ops { p with yieldShared := true } noHook th.t th.pm () =
      .stop (.call name rty vs line) t' pm' ())
    (hl : name.startsWith "llvm.lifetime" = true) (k : Nat) :
    GroupEval.next.go (M := M) ops cd cap { p with yieldShared := true } (k + 1) th =
      GroupEval.next.go (M := M) ops cd cap { p with yieldShared := true } k
        (resumed { th with t := t', pm := pm' } none) := by
  obtain ⟨t, pm, st, ina, apx, un, pl, sp, so, sc, aw⟩ := th
  simp only at hst hsp hsc hcap h ⊢
  subst hst hsp hsc
  simp only [GroupEval.next.go]
  rw [show cap - t.steps = (cap - t.steps - 1) + 1 by omega, runEvent_stop h]
  simp [request, callY, hl, pure, Except.pure]

/-- Zero-length `llvm.memcpy`/`memmove`/`memset` on shared pointers is answered inline in one `go` step. -/
theorem go_mem_zero {th : Th P} (hst : th.stage = .run) (hsp : th.spinning = false)
    (hsc : th.stepCap = none) (hcap : th.t.steps < cap) {t' : Thread} {pm' : P}
    {name : String} {rty : Ty} {vs : Array Val} {line w : Nat}
    (h : Eval.step ops { p with yieldShared := true } noHook th.t th.pm () =
      .stop (.call name rty vs line) t' pm' ())
    (hmem : name.startsWith "llvm.memcpy" = true ∨ name.startsWith "llvm.memmove" = true ∨
      name.startsWith "llvm.memset" = true)
    (hno : name.startsWith "llvm.lifetime" = false ∧
      name.startsWith "air.simdgroup_matrix_8x8_load" = false ∧
      name.startsWith "air.simdgroup_matrix_8x8_store" = false ∧
      name.startsWith "air.frexp" = false ∧ name.startsWith "___metal_frexp_" = false ∧
      name.startsWith "air.sincos." = false ∧ name.startsWith "air.fast_sincos." = false ∧
      name.startsWith "air.precise_sincos." = false)
    (hn0 : vs[2]? = some (.int w 0)) (k : Nat) :
    GroupEval.next.go (M := M) ops cd cap { p with yieldShared := true } (k + 1) th =
      GroupEval.next.go (M := M) ops cd cap { p with yieldShared := true } k
        (resumed { th with t := t', pm := pm' } none) := by
  obtain ⟨t, pm, st, ina, apx, un, pl, sp, so, sc, aw⟩ := th
  simp only at hst hsp hsc hcap h ⊢
  subst hst hsp hsc
  simp only [GroupEval.next.go]
  rw [show cap - t.steps = (cap - t.steps - 1) + 1 by omega, runEvent_stop h]
  have hdisj : (name.startsWith "llvm.memcpy" || name.startsWith "llvm.memmove" ||
      name.startsWith "llvm.memset") = true := by
    rcases hmem with h1 | h1 | h1 <;> simp [h1]
  simp [request, callY, hno.1, hno.2.1, hno.2.2.1, hno.2.2.2.1, hno.2.2.2.2.1,
    hno.2.2.2.2.2.1, hno.2.2.2.2.2.2.1, hno.2.2.2.2.2.2.2, hdisj, hn0, natArg, pure, Except.pure, bind, Except.bind]

/-- Shared `air.simdgroup_matrix_8x8_load` transitions in one `go` step into `.mload` for its
two element locations. -/
theorem go_matLoad {th : Th P} (hst : th.stage = .run) (hsp : th.spinning = false)
    (hsc : th.stepCap = none) (hcap : th.t.steps < cap) {t' : Thread} {pm' : P}
    {name : String} {ety : Ty} {n line as al : Nat} {vs : Array Val} {po d0 d1 : Int}
    (h : Eval.step ops { p with yieldShared := true } noHook th.t th.pm () =
      .stop (.call name (.vec n ety) vs line) t' pm' ())
    (hnl : name.startsWith "llvm.lifetime" = false)
    (hml : name.startsWith "air.simdgroup_matrix_8x8_load" = true)
    (h0 : vs[0]? = some (.ptr as ⟨al, po⟩))
    (hmat : Group.matOffsets (t'.ctx.tidx % Group.SIMD) (cd.size ety) (vs.extract 1 vs.size) = .ok (d0, d1))
    (has : 0 < as) (has3 : as ≤ 3) (hpo0 : 0 ≤ po + d0) (hpo1 : 0 ≤ po + d1) (k : Nat) :
    GroupEval.next.go (M := M) ops cd cap { p with yieldShared := true } (k + 1) th =
      GroupEval.next.go (M := M) ops cd cap { p with yieldShared := true } k
        { th with t := t', pm := pm', stage := .mload ety n line [⟨as, al, (po + d0).toNat⟩, ⟨as, al, (po + d1).toNat⟩] #[] } := by
  obtain ⟨t, pm, st, ina, apx, un, pl, sp, so, sc, aw⟩ := th
  simp only at hst hsp hsc hcap h ⊢
  subst hst hsp hsc
  simp only [GroupEval.next.go]
  rw [show cap - t.steps = (cap - t.steps - 1) + 1 by omega, runEvent_stop h]
  simp [request, callY, hnl, hml, h0, hmat, offsetPtr, locAt, locOf,
    hpo0, hpo1, Int.not_lt.mpr hpo0, Int.not_lt.mpr hpo1,
    Nat.pos_iff_ne_zero.mp has, Nat.not_lt.mpr has3,
    bind, Except.bind, pure, Except.pure, List.mapM, List.mapM.loop]

theorem go_mload_cons {th : Th P} (hsp : th.spinning = false) {ety : Ty} {n line : Nat}
    {l : Loc} {rest : List Loc} {got : Array Val}
    (hst : th.stage = .mload ety n line (l :: rest) got) (k : Nat) :
    GroupEval.next.go (M := M) ops cd cap { p with yieldShared := true } (k + 1) th =
      .load l (cd.size ety) line th fun th bs =>
        let th := GroupEval.got cd th line (cd.size ety) bs
        match cd.dec ety bs with
        | .ok v => { th with stage := .mload ety n line rest (got.push v) }
        | .error f => failed th f line := by
  obtain ⟨t, pm, st, ina, apx, un, pl, sp, so, sc, aw⟩ := th
  simp only at hsp hst ⊢
  subst hsp hst
  rfl

theorem go_mload_nil {th : Th P} (hsp : th.spinning = false) {ety : Ty} {n line : Nat}
    {got : Array Val} (hst : th.stage = .mload ety n line [] got) (k : Nat) :
    GroupEval.next.go (M := M) ops cd cap { p with yieldShared := true } (k + 1) th =
      GroupEval.next.go (M := M) ops cd cap { p with yieldShared := true } k
        (resumed th (some (.vec (got ++ Array.replicate (n - got.size) (.undef ety))))) := by
  obtain ⟨t, pm, st, ina, apx, un, pl, sp, so, sc, aw⟩ := th
  simp only at hsp hst ⊢
  subst hsp hst
  rfl

/-- Shared `air.simdgroup_matrix_8x8_store` yields a store of element 0, continuing into
`.stores [(l1, bs1)] line`. -/
theorem go_matStore {th : Th P} (hst : th.stage = .run) (hsp : th.spinning = false)
    (hsc : th.stepCap = none) (hcap : th.t.steps < cap) {t' : Thread} {pm' : P}
    {name : String} {rty ety : Ty} {line as al : Nat} {vs es : Array Val} {po d0 d1 : Int}
    {bs0 bs1 : ByteArray}
    (h : Eval.step ops { p with yieldShared := true } noHook th.t th.pm () =
      .stop (.call name rty vs line) t' pm' ())
    (hnl : name.startsWith "llvm.lifetime" = false)
    (hnml : name.startsWith "air.simdgroup_matrix_8x8_load" = false)
    (hms : name.startsWith "air.simdgroup_matrix_8x8_store" = true)
    (h0 : vs[0]? = some (.vec es))
    (hleaf : Option.bind es[0]? Group.leafTy = some ety)
    (h1 : vs[1]? = some (.ptr as ⟨al, po⟩))
    (hmat : Group.matOffsets (t'.ctx.tidx % Group.SIMD) (cd.size ety) (vs.extract 2 vs.size) = .ok (d0, d1))
    (has : 0 < as) (has3 : as ≤ 3) (hpo0 : 0 ≤ po + d0) (hpo1 : 0 ≤ po + d1)
    (henc0 : cd.enc ety (es.getD 0 default) = .ok bs0) (hsz0 : bs0.size ≤ cd.size ety)
    (henc1 : cd.enc ety (es.getD 1 default) = .ok bs1) (hsz1 : bs1.size ≤ cd.size ety) (k : Nat) :
    GroupEval.next.go (M := M) ops cd cap { p with yieldShared := true } (k + 1) th =
      .store ⟨as, al, (po + d0).toNat⟩ bs0 line
        { th with t := t', pm := pm', stage := .stores [(⟨as, al, (po + d1).toNat⟩, bs1)] line } := by
  obtain ⟨t, pm, st, ina, apx, un, pl, sp, so, sc, aw⟩ := th
  simp only at hst hsp hsc hcap h ⊢
  subst hst hsp hsc
  simp only [GroupEval.next.go]
  rw [show cap - t.steps = (cap - t.steps - 1) + 1 by omega, runEvent_stop h]
  have h1' : vs[1]?.getD default = .ptr as ⟨al, po⟩ := by simp [h1]
  have h0' : vs[0]?.getD default = .vec es := by simp [h0]
  have hlo0 : locAt cd (offsetPtr (.ptr as ⟨al, po⟩) d0) (cd.size ety) true = .ok ⟨as, al, (po + d0).toNat⟩ := by
    simp [offsetPtr, locAt, locOf, hpo0, Int.not_lt.mpr hpo0, Nat.pos_iff_ne_zero.mp has, Nat.not_lt.mpr has3, pure, Except.pure]
  have hlo1 : locAt cd (offsetPtr (.ptr as ⟨al, po⟩) d1) (cd.size ety) true = .ok ⟨as, al, (po + d1).toNat⟩ := by
    simp [offsetPtr, locAt, locOf, hpo1, Int.not_lt.mpr hpo1, Nat.pos_iff_ne_zero.mp has, Nat.not_lt.mpr has3, pure, Except.pure]
  simp only [request, callY, hnl, hnml, hms, h0', hleaf, h1', hmat, bind, Except.bind, pure, Except.pure,
    List.forIn_cons, List.forIn_nil, hlo0, hlo1, henc0, henc1, storeOf, storesOf,
    Nat.not_lt.mpr hsz0, Nat.not_lt.mpr hsz1, storesY, List.nil_append, decide_false,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem go_stores_single {th : Th P} (hsp : th.spinning = false) {l : Loc} {bs : ByteArray}
    {line : Nat} (hst : th.stage = .stores [(l, bs)] line) (k : Nat) :
    GroupEval.next.go (M := M) ops cd cap { p with yieldShared := true } (k + 1) th =
      .store l bs line (resumed th none) := by
  obtain ⟨t, pm, st, ina, apx, un, pl, sp, so, sc, aw⟩ := th
  simp only at hsp hst ⊢
  subst hsp hst
  rfl

/-- Shared `llvm.memset` of `n > 0` bytes yields one scheduler store of `n` copies of `c`. -/
theorem next_memset {th : Th P} (hst : th.stage = .run) (hsp : th.spinning = false)
    (hsc : th.stepCap = none) (hcap : th.t.steps < cap) {t' : Thread} {pm' : P}
    {name : String} {rty : Ty} {vs : Array Val} {line as al n w : Nat} {off : Int} {c : UInt64}
    (h : Eval.step ops { p with yieldShared := true } noHook th.t th.pm () =
      .stop (.call name rty vs line) t' pm' ())
    (hms : name.startsWith "llvm.memset" = true)
    (hno : name.startsWith "llvm.lifetime" = false ∧
      name.startsWith "air.simdgroup_matrix_8x8_load" = false ∧
      name.startsWith "air.simdgroup_matrix_8x8_store" = false ∧
      name.startsWith "air.frexp" = false ∧ name.startsWith "___metal_frexp_" = false ∧
      name.startsWith "air.sincos." = false ∧ name.startsWith "air.fast_sincos." = false ∧
      name.startsWith "air.precise_sincos." = false)
    (h0 : vs[0]? = some (.ptr as ⟨al, off⟩)) (h1 : vs[1]? = some (.int 8 c))
    (h2 : vs[2]? = some (.int w (UInt64.ofNat n)))
    (hn0 : 0 < n) (hn64 : n < 2 ^ 64) (has : 0 < as) (has3 : as ≤ 3) (hoff : 0 ≤ off) :
    GroupEval.next (M := M) ops p cd cap th =
      .store ⟨as, al, off.toNat⟩ ⟨Array.replicate n c.toUInt8⟩ line
        (resumed { th with t := t', pm := pm' } none) := by
  obtain ⟨t, pm, st, ina, apx, un, pl, sp, so, sc, aw⟩ := th
  simp only at hst hsp hsc hcap h ⊢
  subst hst hsp hsc
  simp only [GroupEval.next, GroupEval.next.go]
  rw [show cap - t.steps = (cap - t.steps - 1) + 1 by omega, runEvent_stop h]
  have hnt : (UInt64.ofNat n).toNat = n := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn64]
  simp [request, callY, hms, hno.1, hno.2.1, hno.2.2.1, hno.2.2.2.1, hno.2.2.2.2.1,
    hno.2.2.2.2.2.1, hno.2.2.2.2.2.2.1, hno.2.2.2.2.2.2.2, h0, h1, h2, natArg, hnt,
    Nat.ne_of_gt hn0, locOf, hoff, Nat.pos_iff_ne_zero.mp has, Nat.not_lt.mpr has3,
    bind, Except.bind, pure, Except.pure]

theorem go_memset {th : Th P} (hst : th.stage = .run) (hsp : th.spinning = false)
    (hsc : th.stepCap = none) (hcap : th.t.steps < cap) {t' : Thread} {pm' : P}
    {name : String} {rty : Ty} {vs : Array Val} {line as al n w : Nat} {off : Int} {c : UInt64}
    (h : Eval.step ops { p with yieldShared := true } noHook th.t th.pm () =
      .stop (.call name rty vs line) t' pm' ())
    (hms : name.startsWith "llvm.memset" = true)
    (hno : name.startsWith "llvm.lifetime" = false ∧
      name.startsWith "air.simdgroup_matrix_8x8_load" = false ∧
      name.startsWith "air.simdgroup_matrix_8x8_store" = false ∧
      name.startsWith "air.frexp" = false ∧ name.startsWith "___metal_frexp_" = false ∧
      name.startsWith "air.sincos." = false ∧ name.startsWith "air.fast_sincos." = false ∧
      name.startsWith "air.precise_sincos." = false)
    (h0 : vs[0]? = some (.ptr as ⟨al, off⟩)) (h1 : vs[1]? = some (.int 8 c))
    (h2 : vs[2]? = some (.int w (UInt64.ofNat n)))
    (hn0 : 0 < n) (hn64 : n < 2 ^ 64) (has : 0 < as) (has3 : as ≤ 3) (hoff : 0 ≤ off) (k : Nat) :
    GroupEval.next.go (M := M) ops cd cap { p with yieldShared := true } (k + 1) th =
      GroupEval.next (M := M) ops p cd cap th := by
  rw [next_memset ops p cd cap hst hsp hsc hcap h hms hno h0 h1 h2 hn0 hn64 has has3 hoff]
  obtain ⟨t, pm, st, ina, apx, un, pl, sp, so, sc, aw⟩ := th
  simp only at hst hsp hsc hcap h ⊢
  subst hst hsp hsc
  simp only [GroupEval.next.go]
  rw [show cap - t.steps = (cap - t.steps - 1) + 1 by omega, runEvent_stop h]
  have hnt : (UInt64.ofNat n).toNat = n := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn64]
  simp [request, callY, hms, hno.1, hno.2.1, hno.2.2.1, hno.2.2.2.1, hno.2.2.2.2.1,
    hno.2.2.2.2.2.1, hno.2.2.2.2.2.2.1, hno.2.2.2.2.2.2.2, h0, h1, h2, natArg, hnt,
    Nat.ne_of_gt hn0, locOf, hoff, Nat.pos_iff_ne_zero.mp has, Nat.not_lt.mpr has3,
    bind, Except.bind, pure, Except.pure]

/-- A `.stores [(l, bs)] line` continuation yields a single scheduler `.store`. -/
theorem next_stores_one {th : Th P} {l : Loc} {bs : ByteArray} {line : Nat}
    (hst : th.stage = .stores [(l, bs)] line) (hsp : th.spinning = false) :
    GroupEval.next (M := M) ops p cd cap th = .store l bs line (resumed th none) := by
  obtain ⟨t, pm, st, ina, apx, un, pl, sp, so, sc, aw⟩ := th
  simp only at hst hsp ⊢
  subst hst hsp
  simp [GroupEval.next, GroupEval.next.go, storesY]

/-- Shared-to-shared `llvm.memcpy`/`memmove` yields `.load` followed by `.stores`. -/
theorem next_memcpy_ss {th : Th P} (hst : th.stage = .run) (hsp : th.spinning = false)
    (hsc : th.stepCap = none) (hcap : th.t.steps < cap) {t' : Thread} {pm' : P}
    {name : String} {rty : Ty} {vs : Array Val} {line asD alD asS alS n w : Nat} {offD offS : Int}
    (h : Eval.step ops { p with yieldShared := true } noHook th.t th.pm () =
      .stop (.call name rty vs line) t' pm' ())
    (hmc : name.startsWith "llvm.memcpy" = true ∨ name.startsWith "llvm.memmove" = true)
    (hnms : name.startsWith "llvm.memset" = false)
    (hno : name.startsWith "llvm.lifetime" = false ∧
      name.startsWith "air.simdgroup_matrix_8x8_load" = false ∧
      name.startsWith "air.simdgroup_matrix_8x8_store" = false ∧
      name.startsWith "air.frexp" = false ∧ name.startsWith "___metal_frexp_" = false ∧
      name.startsWith "air.sincos." = false ∧ name.startsWith "air.fast_sincos." = false ∧
      name.startsWith "air.precise_sincos." = false)
    (hcd_g : ∀ a, cd.generic a = false) (hcd_s : ∀ a, cd.allocSpace a = none)
    (h0 : vs[0]? = some (.ptr asD ⟨alD, offD⟩)) (h1 : vs[1]? = some (.ptr asS ⟨alS, offS⟩))
    (h2 : vs[2]? = some (.int w (UInt64.ofNat n)))
    (hn0 : 0 < n) (hn64 : n < 2 ^ 64)
    (hasD : 0 < asD) (hasD3 : asD ≤ 3) (hoffD : 0 ≤ offD)
    (hasS : 0 < asS) (hasS3 : asS ≤ 3) (hoffS : 0 ≤ offS) :
    GroupEval.next (M := M) ops p cd cap th =
      .load ⟨asS, alS, offS.toNat⟩ n line { th with t := t', pm := pm' }
        (fun th bs => { th with stage := .stores (storesOf ⟨asD, alD, offD.toNat⟩ n bs) line }) := by
  obtain ⟨t, pm, st, ina, apx, un, pl, sp, so, sc, aw⟩ := th
  simp only at hst hsp hsc hcap h ⊢
  subst hst hsp hsc
  simp only [GroupEval.next, GroupEval.next.go]
  rw [show cap - t.steps = (cap - t.steps - 1) + 1 by omega, runEvent_stop h]
  have hnt : (UInt64.ofNat n).toNat = n := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn64]
  have hshD : sharedPtr cd (.ptr asD ⟨alD, offD⟩) = true := by
    simp [sharedPtr, hcd_g, hcd_s, Nat.pos_iff_ne_zero.mp hasD, show asD ≠ 4 by omega]
  have hshS : sharedPtr cd (.ptr asS ⟨alS, offS⟩) = true := by
    simp [sharedPtr, hcd_g, hcd_s, Nat.pos_iff_ne_zero.mp hasS, show asS ≠ 4 by omega]
  rcases hmc with hm | hm <;>
    simp [request, callY, hm, hnms, hno.1, hno.2.1, hno.2.2.1, hno.2.2.2.1, hno.2.2.2.2.1,
      hno.2.2.2.2.2.1, hno.2.2.2.2.2.2.1, hno.2.2.2.2.2.2.2, h0, h1, h2, natArg, hnt,
      Nat.ne_of_gt hn0, hshD, hshS, locOf, hoffD, hoffS, hcd_g,
      Nat.pos_iff_ne_zero.mp hasD, Nat.not_lt.mpr hasD3,
      Nat.pos_iff_ne_zero.mp hasS, Nat.not_lt.mpr hasS3,
      bind, Except.bind, pure, Except.pure]

theorem go_memcpy_ss {th : Th P} (hst : th.stage = .run) (hsp : th.spinning = false)
    (hsc : th.stepCap = none) (hcap : th.t.steps < cap) {t' : Thread} {pm' : P}
    {name : String} {rty : Ty} {vs : Array Val} {line asD alD asS alS n w : Nat} {offD offS : Int}
    (h : Eval.step ops { p with yieldShared := true } noHook th.t th.pm () =
      .stop (.call name rty vs line) t' pm' ())
    (hmc : name.startsWith "llvm.memcpy" = true ∨ name.startsWith "llvm.memmove" = true)
    (hnms : name.startsWith "llvm.memset" = false)
    (hno : name.startsWith "llvm.lifetime" = false ∧
      name.startsWith "air.simdgroup_matrix_8x8_load" = false ∧
      name.startsWith "air.simdgroup_matrix_8x8_store" = false ∧
      name.startsWith "air.frexp" = false ∧ name.startsWith "___metal_frexp_" = false ∧
      name.startsWith "air.sincos." = false ∧ name.startsWith "air.fast_sincos." = false ∧
      name.startsWith "air.precise_sincos." = false)
    (hcd_g : ∀ a, cd.generic a = false) (hcd_s : ∀ a, cd.allocSpace a = none)
    (h0 : vs[0]? = some (.ptr asD ⟨alD, offD⟩)) (h1 : vs[1]? = some (.ptr asS ⟨alS, offS⟩))
    (h2 : vs[2]? = some (.int w (UInt64.ofNat n)))
    (hn0 : 0 < n) (hn64 : n < 2 ^ 64)
    (hasD : 0 < asD) (hasD3 : asD ≤ 3) (hoffD : 0 ≤ offD)
    (hasS : 0 < asS) (hasS3 : asS ≤ 3) (hoffS : 0 ≤ offS) (k : Nat) :
    GroupEval.next.go (M := M) ops cd cap { p with yieldShared := true } (k + 1) th =
      GroupEval.next (M := M) ops p cd cap th := by
  rw [next_memcpy_ss ops p cd cap hst hsp hsc hcap h hmc hnms hno hcd_g hcd_s h0 h1 h2 hn0 hn64
    hasD hasD3 hoffD hasS hasS3 hoffS]
  obtain ⟨t, pm, st, ina, apx, un, pl, sp, so, sc, aw⟩ := th
  simp only at hst hsp hsc hcap h ⊢
  subst hst hsp hsc
  simp only [GroupEval.next.go]
  rw [show cap - t.steps = (cap - t.steps - 1) + 1 by omega, runEvent_stop h]
  have hnt : (UInt64.ofNat n).toNat = n := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn64]
  have hshD : sharedPtr cd (.ptr asD ⟨alD, offD⟩) = true := by
    simp [sharedPtr, hcd_g, hcd_s, Nat.pos_iff_ne_zero.mp hasD, show asD ≠ 4 by omega]
  have hshS : sharedPtr cd (.ptr asS ⟨alS, offS⟩) = true := by
    simp [sharedPtr, hcd_g, hcd_s, Nat.pos_iff_ne_zero.mp hasS, show asS ≠ 4 by omega]
  rcases hmc with hm | hm <;>
    simp [request, callY, hm, hnms, hno.1, hno.2.1, hno.2.2.1, hno.2.2.2.1, hno.2.2.2.2.1,
      hno.2.2.2.2.2.1, hno.2.2.2.2.2.2.1, hno.2.2.2.2.2.2.2, h0, h1, h2, natArg, hnt,
      Nat.ne_of_gt hn0, hshD, hshS, locOf, hoffD, hoffS, hcd_g,
      Nat.pos_iff_ne_zero.mp hasD, Nat.not_lt.mpr hasD3,
      Nat.pos_iff_ne_zero.mp hasS, Nat.not_lt.mpr hasS3,
      bind, Except.bind, pure, Except.pure]

/-- Private-to-shared `llvm.memcpy`/`memmove` loads `bytesTy n` from private memory and yields `.store`. -/
theorem next_memcpy_ps {th : Th P} (hst : th.stage = .run) (hsp : th.spinning = false)
    (hsc : th.stepCap = none) (hcap : th.t.steps < cap) {t' : Thread} {pm' : P}
    {name : String} {rty : Ty} {vs : Array Val} {line asD alD alS n w : Nat} {offD offS : Int}
    {v : Val} {bs : ByteArray}
    (h : Eval.step ops { p with yieldShared := true } noHook th.t th.pm () =
      .stop (.call name rty vs line) t' pm' ())
    (hmc : name.startsWith "llvm.memcpy" = true ∨ name.startsWith "llvm.memmove" = true)
    (hnms : name.startsWith "llvm.memset" = false)
    (hno : name.startsWith "llvm.lifetime" = false ∧
      name.startsWith "air.simdgroup_matrix_8x8_load" = false ∧
      name.startsWith "air.simdgroup_matrix_8x8_store" = false ∧
      name.startsWith "air.frexp" = false ∧ name.startsWith "___metal_frexp_" = false ∧
      name.startsWith "air.sincos." = false ∧ name.startsWith "air.fast_sincos." = false ∧
      name.startsWith "air.precise_sincos." = false)
    (hcd_g : ∀ a, cd.generic a = false) (hcd_s : ∀ a, cd.allocSpace a = none)
    (h0 : vs[0]? = some (.ptr asD ⟨alD, offD⟩)) (h1 : vs[1]? = some (.ptr 0 ⟨alS, offS⟩))
    (h2 : vs[2]? = some (.int w (UInt64.ofNat n)))
    (hn0 : 0 < n) (hn64 : n < 2 ^ 64)
    (hasD : 0 < asD) (hasD3 : asD ≤ 3) (hoffD : 0 ≤ offD)
    (hld : ops.load pm' (bytesTy n) (.ptr 0 ⟨alS, offS⟩) none = .ok v)
    (henc : cd.enc (bytesTy n) v = .ok bs) (hbs : bs.size = n) :
    GroupEval.next (M := M) ops p cd cap th =
      .store ⟨asD, alD, offD.toNat⟩ bs line (resumed { th with t := t', pm := pm' } none) := by
  obtain ⟨t, pm, st, ina, apx, un, pl, sp, so, sc, aw⟩ := th
  simp only at hst hsp hsc hcap h ⊢
  subst hst hsp hsc
  simp only [GroupEval.next, GroupEval.next.go]
  rw [show cap - t.steps = (cap - t.steps - 1) + 1 by omega, runEvent_stop h]
  have hnt : (UInt64.ofNat n).toNat = n := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn64]
  have hshD : sharedPtr cd (.ptr asD ⟨alD, offD⟩) = true := by
    simp [sharedPtr, hcd_g, hcd_s, Nat.pos_iff_ne_zero.mp hasD, show asD ≠ 4 by omega]
  have hshS : sharedPtr cd (.ptr 0 ⟨alS, offS⟩) = false := by
    simp [sharedPtr, hcd_g, hcd_s]
  rcases hmc with hm | hm <;>
    simp [request, callY, hm, hnms, hno.1, hno.2.1, hno.2.2.1, hno.2.2.2.1, hno.2.2.2.2.1,
      hno.2.2.2.2.2.1, hno.2.2.2.2.2.2.1, hno.2.2.2.2.2.2.2, h0, h1, h2, natArg, hnt,
      Nat.ne_of_gt hn0, hshD, hshS, hld, henc, locOf, hoffD, hcd_g,
      Nat.pos_iff_ne_zero.mp hasD, Nat.not_lt.mpr hasD3, storesOf, hbs, storesY,
      bind, Except.bind, pure, Except.pure]

theorem go_memcpy_ps {th : Th P} (hst : th.stage = .run) (hsp : th.spinning = false)
    (hsc : th.stepCap = none) (hcap : th.t.steps < cap) {t' : Thread} {pm' : P}
    {name : String} {rty : Ty} {vs : Array Val} {line asD alD alS n w : Nat} {offD offS : Int}
    {v : Val} {bs : ByteArray}
    (h : Eval.step ops { p with yieldShared := true } noHook th.t th.pm () =
      .stop (.call name rty vs line) t' pm' ())
    (hmc : name.startsWith "llvm.memcpy" = true ∨ name.startsWith "llvm.memmove" = true)
    (hnms : name.startsWith "llvm.memset" = false)
    (hno : name.startsWith "llvm.lifetime" = false ∧
      name.startsWith "air.simdgroup_matrix_8x8_load" = false ∧
      name.startsWith "air.simdgroup_matrix_8x8_store" = false ∧
      name.startsWith "air.frexp" = false ∧ name.startsWith "___metal_frexp_" = false ∧
      name.startsWith "air.sincos." = false ∧ name.startsWith "air.fast_sincos." = false ∧
      name.startsWith "air.precise_sincos." = false)
    (hcd_g : ∀ a, cd.generic a = false) (hcd_s : ∀ a, cd.allocSpace a = none)
    (h0 : vs[0]? = some (.ptr asD ⟨alD, offD⟩)) (h1 : vs[1]? = some (.ptr 0 ⟨alS, offS⟩))
    (h2 : vs[2]? = some (.int w (UInt64.ofNat n)))
    (hn0 : 0 < n) (hn64 : n < 2 ^ 64)
    (hasD : 0 < asD) (hasD3 : asD ≤ 3) (hoffD : 0 ≤ offD)
    (hld : ops.load pm' (bytesTy n) (.ptr 0 ⟨alS, offS⟩) none = .ok v)
    (henc : cd.enc (bytesTy n) v = .ok bs) (hbs : bs.size = n) (k : Nat) :
    GroupEval.next.go (M := M) ops cd cap { p with yieldShared := true } (k + 1) th =
      GroupEval.next (M := M) ops p cd cap th := by
  rw [next_memcpy_ps ops p cd cap hst hsp hsc hcap h hmc hnms hno hcd_g hcd_s h0 h1 h2 hn0 hn64
    hasD hasD3 hoffD hld henc hbs]
  obtain ⟨t, pm, st, ina, apx, un, pl, sp, so, sc, aw⟩ := th
  simp only at hst hsp hsc hcap h ⊢
  subst hst hsp hsc
  simp only [GroupEval.next.go]
  rw [show cap - t.steps = (cap - t.steps - 1) + 1 by omega, runEvent_stop h]
  have hnt : (UInt64.ofNat n).toNat = n := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn64]
  have hshD : sharedPtr cd (.ptr asD ⟨alD, offD⟩) = true := by
    simp [sharedPtr, hcd_g, hcd_s, Nat.pos_iff_ne_zero.mp hasD, show asD ≠ 4 by omega]
  have hshS : sharedPtr cd (.ptr 0 ⟨alS, offS⟩) = false := by
    simp [sharedPtr, hcd_g, hcd_s]
  rcases hmc with hm | hm <;>
    simp [request, callY, hm, hnms, hno.1, hno.2.1, hno.2.2.1, hno.2.2.2.1, hno.2.2.2.2.1,
      hno.2.2.2.2.2.1, hno.2.2.2.2.2.2.1, hno.2.2.2.2.2.2.2, h0, h1, h2, natArg, hnt,
      Nat.ne_of_gt hn0, hshD, hshS, hld, henc, locOf, hoffD, hcd_g,
      Nat.pos_iff_ne_zero.mp hasD, Nat.not_lt.mpr hasD3, storesOf, hbs, storesY,
      bind, Except.bind, pure, Except.pure]

/-- Shared-to-private `llvm.memcpy`/`memmove` yields `.load` whose continuation stores `bytesTy n` into private memory. -/
theorem next_memcpy_sp {th : Th P} (hst : th.stage = .run) (hsp : th.spinning = false)
    (hsc : th.stepCap = none) (hcap : th.t.steps < cap) {t' : Thread} {pm' : P}
    {name : String} {rty : Ty} {vs : Array Val} {line alD asS alS n w : Nat} {offD offS : Int}
    (h : Eval.step ops { p with yieldShared := true } noHook th.t th.pm () =
      .stop (.call name rty vs line) t' pm' ())
    (hmc : name.startsWith "llvm.memcpy" = true ∨ name.startsWith "llvm.memmove" = true)
    (hnms : name.startsWith "llvm.memset" = false)
    (hno : name.startsWith "llvm.lifetime" = false ∧
      name.startsWith "air.simdgroup_matrix_8x8_load" = false ∧
      name.startsWith "air.simdgroup_matrix_8x8_store" = false ∧
      name.startsWith "air.frexp" = false ∧ name.startsWith "___metal_frexp_" = false ∧
      name.startsWith "air.sincos." = false ∧ name.startsWith "air.fast_sincos." = false ∧
      name.startsWith "air.precise_sincos." = false)
    (hcd_g : ∀ a, cd.generic a = false) (hcd_s : ∀ a, cd.allocSpace a = none)
    (h0 : vs[0]? = some (.ptr 0 ⟨alD, offD⟩)) (h1 : vs[1]? = some (.ptr asS ⟨alS, offS⟩))
    (h2 : vs[2]? = some (.int w (UInt64.ofNat n)))
    (hn0 : 0 < n) (hn64 : n < 2 ^ 64)
    (hasS : 0 < asS) (hasS3 : asS ≤ 3) (hoffS : 0 ≤ offS) :
    GroupEval.next (M := M) ops p cd cap th =
      .load ⟨asS, alS, offS.toNat⟩ n line { th with t := t', pm := pm' }
        (fun th bs =>
          match cd.dec (bytesTy n) bs >>= fun v => ops.store th.pm (bytesTy n) v (.ptr 0 ⟨alD, offD⟩) none with
          | .ok pm => resumed { th with pm } none
          | .error f => failed th f line) := by
  obtain ⟨t, pm, st, ina, apx, un, pl, sp, so, sc, aw⟩ := th
  simp only at hst hsp hsc hcap h ⊢
  subst hst hsp hsc
  simp only [GroupEval.next, GroupEval.next.go]
  rw [show cap - t.steps = (cap - t.steps - 1) + 1 by omega, runEvent_stop h]
  have hnt : (UInt64.ofNat n).toNat = n := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn64]
  have hshD : sharedPtr cd (.ptr 0 ⟨alD, offD⟩) = false := by
    simp [sharedPtr, hcd_g, hcd_s]
  have hshS : sharedPtr cd (.ptr asS ⟨alS, offS⟩) = true := by
    simp [sharedPtr, hcd_g, hcd_s, Nat.pos_iff_ne_zero.mp hasS, show asS ≠ 4 by omega]
  rcases hmc with hm | hm <;>
    (simp [request, callY, hm, hnms, hno.1, hno.2.1, hno.2.2.1, hno.2.2.2.1, hno.2.2.2.2.1,
      hno.2.2.2.2.2.1, hno.2.2.2.2.2.2.1, hno.2.2.2.2.2.2.2, h0, h1, h2, natArg, hnt,
      Nat.ne_of_gt hn0, hshD, hshS, locOf, hoffS,
      Nat.pos_iff_ne_zero.mp hasS, Nat.not_lt.mpr hasS3,
      bind, Except.bind, pure, Except.pure]; rfl)

theorem go_memcpy_sp {th : Th P} (hst : th.stage = .run) (hsp : th.spinning = false)
    (hsc : th.stepCap = none) (hcap : th.t.steps < cap) {t' : Thread} {pm' : P}
    {name : String} {rty : Ty} {vs : Array Val} {line alD asS alS n w : Nat} {offD offS : Int}
    (h : Eval.step ops { p with yieldShared := true } noHook th.t th.pm () =
      .stop (.call name rty vs line) t' pm' ())
    (hmc : name.startsWith "llvm.memcpy" = true ∨ name.startsWith "llvm.memmove" = true)
    (hnms : name.startsWith "llvm.memset" = false)
    (hno : name.startsWith "llvm.lifetime" = false ∧
      name.startsWith "air.simdgroup_matrix_8x8_load" = false ∧
      name.startsWith "air.simdgroup_matrix_8x8_store" = false ∧
      name.startsWith "air.frexp" = false ∧ name.startsWith "___metal_frexp_" = false ∧
      name.startsWith "air.sincos." = false ∧ name.startsWith "air.fast_sincos." = false ∧
      name.startsWith "air.precise_sincos." = false)
    (hcd_g : ∀ a, cd.generic a = false) (hcd_s : ∀ a, cd.allocSpace a = none)
    (h0 : vs[0]? = some (.ptr 0 ⟨alD, offD⟩)) (h1 : vs[1]? = some (.ptr asS ⟨alS, offS⟩))
    (h2 : vs[2]? = some (.int w (UInt64.ofNat n)))
    (hn0 : 0 < n) (hn64 : n < 2 ^ 64)
    (hasS : 0 < asS) (hasS3 : asS ≤ 3) (hoffS : 0 ≤ offS) (k : Nat) :
    GroupEval.next.go (M := M) ops cd cap { p with yieldShared := true } (k + 1) th =
      GroupEval.next (M := M) ops p cd cap th := by
  rw [next_memcpy_sp ops p cd cap hst hsp hsc hcap h hmc hnms hno hcd_g hcd_s h0 h1 h2 hn0 hn64
    hasS hasS3 hoffS]
  obtain ⟨t, pm, st, ina, apx, un, pl, sp, so, sc, aw⟩ := th
  simp only at hst hsp hsc hcap h ⊢
  subst hst hsp hsc
  simp only [GroupEval.next.go]
  rw [show cap - t.steps = (cap - t.steps - 1) + 1 by omega, runEvent_stop h]
  have hnt : (UInt64.ofNat n).toNat = n := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn64]
  have hshD : sharedPtr cd (.ptr 0 ⟨alD, offD⟩) = false := by
    simp [sharedPtr, hcd_g, hcd_s]
  have hshS : sharedPtr cd (.ptr asS ⟨alS, offS⟩) = true := by
    simp [sharedPtr, hcd_g, hcd_s, Nat.pos_iff_ne_zero.mp hasS, show asS ≠ 4 by omega]
  rcases hmc with hm | hm <;>
    (simp [request, callY, hm, hnms, hno.1, hno.2.1, hno.2.2.1, hno.2.2.2.1, hno.2.2.2.2.1,
      hno.2.2.2.2.2.1, hno.2.2.2.2.2.2.1, hno.2.2.2.2.2.2.2, h0, h1, h2, natArg, hnt,
      Nat.ne_of_gt hn0, hshD, hshS, locOf, hoffS,
      Nat.pos_iff_ne_zero.mp hasS, Nat.not_lt.mpr hasS3,
      bind, Except.bind, pure, Except.pure]; rfl)

theorem go_load {th : Th P} (hst : th.stage = .run) (hsp : th.spinning = false)
    (hsc : th.stepCap = none) (hcap : th.t.steps < cap) {t' : Thread} {pm' : P} {ty : Ty}
    {as al : Nat} {off : Int} {algn : Option Nat} {line : Nat}
    (h : Eval.step ops { p with yieldShared := true } noHook th.t th.pm () =
      .stop (.load ty (.ptr as ⟨al, off⟩) algn line) t' pm' ())
    (has : 0 < as) (has3 : as ≤ 3) (hoff : 0 ≤ off) (k : Nat) :
    GroupEval.next.go (M := M) ops cd cap { p with yieldShared := true } (k + 1) th =
      GroupEval.next (M := M) ops p cd cap th := by
  rw [next_load ops p cd cap hst hsp hsc hcap h has has3 hoff]
  obtain ⟨t, pm, st, ina, apx, un, pl, sp, so, sc, aw⟩ := th
  simp only at hst hsp hsc hcap h ⊢
  subst hst hsp hsc
  simp only [GroupEval.next.go]
  rw [show cap - t.steps = (cap - t.steps - 1) + 1 by omega, runEvent_stop h]
  simp [request, locAt, locOf, hoff, Int.not_lt.mpr hoff, Nat.pos_iff_ne_zero.mp has,
    Nat.not_lt.mpr has3, bind, Except.bind, pure, Except.pure]

theorem go_store {th : Th P} (hst : th.stage = .run) (hsp : th.spinning = false)
    (hsc : th.stepCap = none) (hcap : th.t.steps < cap) {t' : Thread} {pm' : P} {ty : Ty}
    {v : Val} {as al : Nat} {off : Int} {algn : Option Nat} {line : Nat} {bs : ByteArray}
    (h : Eval.step ops { p with yieldShared := true } noHook th.t th.pm () =
      .stop (.store ty v (.ptr as ⟨al, off⟩) algn line) t' pm' ())
    (has : 0 < as) (has3 : as ≤ 3) (hoff : 0 ≤ off) (henc : cd.enc ty v = .ok bs)
    (hsz : bs.size ≤ cd.size ty) (k : Nat) :
    GroupEval.next.go (M := M) ops cd cap { p with yieldShared := true } (k + 1) th =
      GroupEval.next (M := M) ops p cd cap th := by
  rw [next_store ops p cd cap hst hsp hsc hcap h has has3 hoff henc hsz]
  obtain ⟨t, pm, st, ina, apx, un, pl, sp, so, sc, aw⟩ := th
  simp only at hst hsp hsc hcap h ⊢
  subst hst hsp hsc
  simp only [GroupEval.next.go]
  rw [show cap - t.steps = (cap - t.steps - 1) + 1 by omega, runEvent_stop h]
  simp [request, locAt, locOf, hoff, Int.not_lt.mpr hoff, Nat.pos_iff_ne_zero.mp has,
    Nat.not_lt.mpr has3, bind, Except.bind, pure, Except.pure, henc, storeOf, storesOf,
    Nat.not_lt.mpr hsz, storesY]

theorem go_barrier {th : Th P} (hst : th.stage = .run) (hsp : th.spinning = false)
    (hsc : th.stepCap = none) (hcap : th.t.steps < cap) {t' : Thread} {pm' : P}
    {args : Array Val} {prio line : Nat}
    (h : Eval.step ops { p with yieldShared := true } noHook th.t th.pm () =
      .stop (.barrier false args prio line) t' pm' ()) (k : Nat) :
    GroupEval.next.go (M := M) ops cd cap { p with yieldShared := true } (k + 1) th =
      GroupEval.next (M := M) ops p cd cap th := by
  rw [next_barrier ops p cd cap hst hsp hsc hcap h]
  obtain ⟨t, pm, st, ina, apx, un, pl, sp, so, sc, aw⟩ := th
  simp only at hst hsp hsc hcap h ⊢
  subst hst hsp hsc
  simp only [GroupEval.next.go]
  rw [show cap - t.steps = (cap - t.steps - 1) + 1 by omega, runEvent_stop h]
  rfl

theorem go_coll_barrier {th : Th P} (hst : th.stage = .run) (hsp : th.spinning = false)
    (hsc : th.stepCap = none) (hcap : th.t.steps < cap) {t' : Thread} {pm' : P}
    {args : Array Val} {prio line : Nat}
    (h : Eval.step ops { p with yieldShared := true } noHook th.t th.pm () =
      .stop (.barrier true args prio line) t' pm' ()) (k : Nat) :
    GroupEval.next.go (M := M) ops cd cap { p with yieldShared := true } (k + 1) th =
      GroupEval.next (M := M) ops p cd cap th := by
  rw [next_coll_barrier ops p cd cap hst hsp hsc hcap h]
  obtain ⟨t, pm, st, ina, apx, un, pl, sp, so, sc, aw⟩ := th
  simp only at hst hsp hsc hcap h ⊢
  subst hst hsp hsc
  simp only [GroupEval.next.go]
  rw [show cap - t.steps = (cap - t.steps - 1) + 1 by omega, runEvent_stop h]
  rfl

theorem go_coll_simd {th : Th P} (hst : th.stage = .run) (hsp : th.spinning = false)
    (hsc : th.stepCap = none) (hcap : th.t.steps < cap) {t' : Thread} {pm' : P}
    {op : String} {ty : Ty} {args : Array Val} {consts : Array Bool} {prio line : Nat}
    {c : Coll}
    (h : Eval.step ops { p with yieldShared := true } noHook th.t th.pm () =
      .stop (.simd op ty args consts prio line) t' pm' ())
    (hc : collOf op ty consts cd.ftz = .ok c) (k : Nat) :
    GroupEval.next.go (M := M) ops cd cap { p with yieldShared := true } (k + 1) th =
      GroupEval.next (M := M) ops p cd cap th := by
  rw [next_coll_simd ops p cd cap hst hsp hsc hcap h hc]
  obtain ⟨t, pm, st, ina, apx, un, pl, sp, so, sc, aw⟩ := th
  simp only at hst hsp hsc hcap h ⊢
  subst hst hsp hsc
  simp only [GroupEval.next.go]
  rw [show cap - t.steps = (cap - t.steps - 1) + 1 by omega, runEvent_stop h]
  simp [request, hc, bind, Except.bind, pure, Except.pure]

theorem go_done {th : Th P} (hst : th.stage = .run) (hsp : th.spinning = false)
    (hsc : th.stepCap = none) (hcap : th.t.steps < cap) {t' : Thread} {pm' : P}
    {rv : Option Val}
    (h : Eval.step ops { p with yieldShared := true } noHook th.t th.pm () =
      .stop (.done rv) t' pm' ()) (k : Nat) :
    GroupEval.next.go (M := M) ops cd cap { p with yieldShared := true } (k + 1) th =
      GroupEval.next (M := M) ops p cd cap th := by
  rw [next_done ops p cd cap hst hsp hsc hcap h]
  obtain ⟨t, pm, st, ina, apx, un, pl, sp, so, sc, aw⟩ := th
  simp only at hst hsp hsc hcap h ⊢
  subst hst hsp hsc
  simp only [GroupEval.next.go]
  rw [show cap - t.steps = (cap - t.steps - 1) + 1 by omega, runEvent_stop h]
  rfl

/-- A load's answer without uninitialised bytes that decodes resumes the thread with the
value. -/
theorem answer_ok {th : Th P} {ty : Ty} {line : Nat} {bs : ByteArray} {v : Val}
    (hu : cd.uninit (cd.size ty) bs = false) (hd : cd.dec ty bs = .ok v) :
    GroupEval.answer cd th ty line bs = resumed th (some v) := by
  simp [answer, got, hu, hd]

end

end Next

/-! ## The interpreter's codec on scalars -/

section Codec
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Concrete

/-- The little-endian number of the `n` bytes of `d` from `o` on:
`Σ_{i<n} d[o+i] * 256^i`. -/
def leAt (d : ByteArray) (o : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (d.get! o).toNat + leAt d (o + 1) n * 256

/-- The little-endian number of a byte array: `Σ_i bs[i] * 256^i`. -/
def leNat (bs : ByteArray) : Nat := leAt bs 0 bs.size

theorem leAt_lt (d : ByteArray) (o : Nat) : ∀ n, leAt d o n < 256 ^ n
  | 0 => by simp [leAt]
  | n + 1 => by
    have := leAt_lt d (o + 1) n
    have hb := (d.get! o).toNat_lt
    simp only [leAt, Nat.pow_succ]
    have : (d.get! o).toNat < 256 := hb
    omega

theorem toNat_getLE (d : ByteArray) (o : Nat) : ∀ n, n ≤ 8 → (getLE d o n).toNat = leAt d o n
  | 0, _ => rfl
  | n + 1, hn => by
    simp only [getLE, leAt]
    have ih := toNat_getLE d (o + 1) n (by omega)
    have hl := leAt_lt d (o + 1) n
    have hp : 256 ^ n ≤ 256 ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
    have hb : (d.get! o).toNat < 256 := (d.get! o).toNat_lt
    have h7 : (256 : Nat) ^ 7 * 256 = 2 ^ 64 := by decide
    rw [UInt64.toNat_add, UInt64.toNat_mul, ih, UInt8.toNat_toUInt64]
    have h256 : (256 : UInt64).toNat = 256 := rfl
    rw [h256, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem size_int (L : Layout) (w : Nat) : size L (.int w) = (w + 7) / 8 := rfl

theorem size_float (L : Layout) (k : FKind) : size L (.float k) = k.bits / 8 := rfl

theorem anyEq_false (d : ByteArray) (c : UInt8) :
    ∀ o n, (∀ j < n, d.get! (o + j) ≠ c) → anyEq d o c n = false
  | _, 0, _ => rfl
  | o, n + 1, h => by
    simp only [anyEq, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨by simpa using h 0 (by omega), anyEq_false d c (o + 1) n fun j hj => ?_⟩
    rw [show o + 1 + j = o + (j + 1) by omega]; exact h (j + 1) (by omega)

theorem get!_replicate (n j : Nat) (c : UInt8) (hj : j < n) :
    (⟨Array.replicate n c⟩ : ByteArray).get! j = c := by
  simp [ByteArray.get!, hj]

/-- A scalar read from initialised bytes is the leaf at offset 0. -/
theorem dec_leaf (L : Layout) (ftz : Bool) (t : Ty) (bs : ByteArray) (hs : bs.size = size L t)
    (hl : leafSize t = bs.size)
    (hr : L.resolve t = t) (hv : ∀ n e, t ≠ .vec n e) (ha : ∀ n e, t ≠ .arr n e)
    (hst : ∀ fs pk, t ≠ .struct fs pk) :
    (codec L ftz).dec t bs = readLeaf t bs 0 := by
  have hnc : ∀ c, c ≠ stInit → anyEq ⟨Array.replicate bs.size stInit⟩ 0 c bs.size = false :=
    fun c hc => anyEq_false _ _ _ _ fun j hj => by
      rw [get!_replicate _ _ _ (by omega)]; exact fun h => hc h.symm
  have hp := hnc stPoison (by decide)
  have hu := hnc stUndef (by decide)
  show (if size L t < bs.size then _ else _) = _
  rw [ite_eq_right (by omega)]
  show L.readF (255 + 1) t bs _ 0 = _
  rw [Layout.readF, hr]
  cases t with
  | vec n e => exact absurd rfl (hv n e)
  | arr n e => exact absurd rfl (ha n e)
  | struct fs pk => exact absurd rfl (hst fs pk)
  | ptr pt sp =>
    have hpf : ptrFragOk bs ⟨Array.replicate bs.size stInit⟩ 0 = true := by
      have hgo : ∀ (o k : Nat), o + k ≤ bs.size → anyPtrFrag ⟨Array.replicate bs.size stInit⟩ o k = false := by
        intro o k hok
        induction k generalizing o with
        | zero => rfl
        | succ m ih =>
          have hlt : o < bs.size := by omega
          rw [anyPtrFrag, get!_replicate bs.size o stInit hlt]
          simpa [isPtrFrag, stInit, stPtrBase] using ih (o + 1) (by omega)
      have hno : anyPtrFrag ⟨Array.replicate bs.size stInit⟩ 0 8 = false :=
        hgo 0 8 (by simp only [leafSize] at hl; omega)
      simp [ptrFragOk, hno]
    simp [hl, hp, hu, hpf]
  | _ => simp [hl, hp, hu]

/-- Decoding `w`-bit integer bytes. -/
theorem dec_int (L : Layout) (ftz : Bool) {w : Nat} (hw : w ≤ 64) {bs : ByteArray}
    (hs : bs.size = size L (.int w)) :
    (codec L ftz).dec (.int w) bs = .ok (.int w (UInt64.ofNat (leNat bs % 2 ^ w))) := by
  rw [size_int] at hs
  rw [dec_leaf L ftz _ bs (by rw [hs]; rfl) (by rw [hs]; rfl) rfl (by intro _ _ h; cases h)
    (by intro _ _ h; cases h) (by intro _ _ h; cases h)]
  have hb : bs.size ≤ 8 := by omega
  have hg := toNat_getLE bs 0 bs.size hb
  have hlt : leNat bs < 2 ^ 64 := Nat.lt_of_lt_of_le (leAt_lt bs 0 bs.size)
    (by rw [show (2:Nat) ^ 64 = 256 ^ 8 by decide]; exact Nat.pow_le_pow_right (by omega) hb)
  simp only [readLeaf, hw, ite_true, ← hs]
  congr 2
  apply UInt64.toNat_inj.mp
  rw [toNat_and_mask _ _ hw, hg, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le (leNat bs) (2 ^ w)) hlt)]
  rfl

/-- Decoding float bytes: the bit pattern is their little-endian number. -/
theorem dec_flt (L : Layout) (ftz : Bool) {k : FKind} {bs : ByteArray}
    (hs : bs.size = size L (.float k)) :
    (codec L ftz).dec (.float k) bs = .ok (.flt k (UInt64.ofNat (leNat bs))) := by
  rw [size_float] at hs
  rw [dec_leaf L ftz _ bs (by rw [hs]; rfl) (by rw [hs]; rfl) rfl (by intro _ _ h; cases h)
    (by intro _ _ h; cases h) (by intro _ _ h; cases h)]
  have hb : bs.size ≤ 8 := by rw [hs]; cases k <;> decide
  have hlt : leNat bs < 2 ^ 64 := Nat.lt_of_lt_of_le (leAt_lt bs 0 bs.size)
    (by rw [show (2:Nat) ^ 64 = 256 ^ 8 by decide]; exact Nat.pow_le_pow_right (by omega) hb)
  simp only [readLeaf, ← hs]
  congr 2
  apply UInt64.toNat_inj.mp
  rw [toNat_getLE bs 0 bs.size hb, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]
  rfl

/-- The encoding of a scalar whose bits `x` the leaf stores: the `n` little-endian bytes of
`x`, all initialised. -/
theorem enc_leaf (L : Layout) (ftz : Bool) (t : Ty) (v : Val) (x : UInt64) (n : Nat)
    (hn : size L t = n)
    (he : L.encode t v n = .ok (putLE (zeros n) 0 x n,
      fill ⟨Array.replicate n stUndef⟩ 0 stInit n)) :
    (codec L ftz).enc t v = .ok (putLE (zeros n) 0 x n) := by
  have hp : anyEq (fill ⟨Array.replicate n stUndef⟩ 0 stInit n) 0 stPoison n = false := by
    rw [anyEq_fill _ _ _ _ _ (by simp [ByteArray.size])]; simp [stInit, stPoison]
  show (do let (d, s) ← L.encode t v (size L t)
           if anyEq s 0 stPoison (size L t) then
             pure (d ++ ⟨s.data.map fun x => if x == stUndef then stInit else x⟩)
           else pure d : R ByteArray) = _
  rw [hn, he]
  simp [hp, bind, Except.bind, pure, Except.pure]

theorem leNat_putLE (x : UInt64) (n : Nat) (hn : n ≤ 8) :
    leNat (putLE (zeros n) 0 x n) = x.toNat % 2 ^ (8 * n) := by
  have hs : (putLE (zeros n) 0 x n).size = n := by
    rw [size_putLE]; simp [zeros, ByteArray.size]
  unfold leNat
  rw [hs, ← toNat_getLE _ _ _ hn, getLE_putLE _ _ _ _ hn (by rw [Nat.zero_add]; simp [zeros, ByteArray.size])]

/-- Encoding a `w`-bit integer: `size` bytes whose little-endian number is the integer. -/
theorem enc_int (L : Layout) (ftz : Bool) {w : Nat} (hw : w ≤ 64) {x : UInt64}
    (hx : x.toNat < 2 ^ w) :
    ∃ bs, (codec L ftz).enc (.int w) (.int w x) = .ok bs ∧ bs.size = size L (.int w) ∧
      leNat bs = x.toNat := by
  have hm : x &&& mask w = x := UInt64.toNat_inj.mp (by rw [toNat_and_mask _ _ hw, Nat.mod_eq_of_lt hx])
  have hn8 : (w + 7) / 8 ≤ 8 := by omega
  refine ⟨_, enc_leaf L ftz _ _ x ((w + 7) / 8) (size_int L w) ?_, ?_, ?_⟩
  · show L.writeF (255 + 1) _ _ _ _ 0 = _
    simp [Layout.writeF, Layout.resolve, leafBits, hw, hm]; rfl
  · rw [size_putLE, size_int]; simp [zeros, ByteArray.size]
  · rw [leNat_putLE _ _ hn8, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hx
      (Nat.pow_le_pow_right (by omega) (by omega)))]

/-- Encoding a float: `size` bytes whose little-endian number is its bit pattern (a pattern
of the format's width). -/
theorem enc_flt (L : Layout) (ftz : Bool) {k : FKind} {x : UInt64} (hx : x.toNat < 2 ^ k.bits) :
    ∃ bs, (codec L ftz).enc (.float k) (.flt k x) = .ok bs ∧ bs.size = size L (.float k) ∧
      leNat bs = x.toNat := by
  have hn8 : k.bits / 8 ≤ 8 := by cases k <;> decide
  have h8 : 8 * (k.bits / 8) = k.bits := by cases k <;> rfl
  refine ⟨_, enc_leaf L ftz _ _ x (k.bits / 8) (size_float L k) ?_, ?_, ?_⟩
  · show L.writeF (255 + 1) _ _ _ _ 0 = _
    simp [Layout.writeF, Layout.resolve, leafBits]; rfl
  · rw [size_putLE, size_float]; simp [zeros, ByteArray.size]
  · rw [leNat_putLE _ _ hn8, h8, Nat.mod_eq_of_lt hx]

/-- A load answer of exactly `n` bytes holds no byte states: nothing uninitialised. -/
theorem uninit_eq (L : Layout) (ftz : Bool) {n : Nat} {bs : ByteArray} (hs : bs.size = n) :
    (codec L ftz).uninit n bs = false := by
  show (decide (n < bs.size) && _) = false
  simp [hs]

end Codec

end AIRLean.Prove.GroupLink

