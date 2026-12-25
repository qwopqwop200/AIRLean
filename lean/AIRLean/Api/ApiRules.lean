/-!
# Metal API misuse rules (`Cmd.ApiCheck` / `Cmd.HazardExtCmd`)

The recorder sees Metal API calls; `Cmd.ApiCheck` turns some of them into findings. This file states
what each finding means, as a property of a model of the recorded events, and proves that the
rule's DEFINITE conditions imply it. `ApiRulesCheck.lean` runs the rules on a table of the
events (`lake exe airlean-bin apicheck`, `lean/Cmd/ApiCheck.lean`) built natively by `AIRLean.Rec.apiTable`.

* **use-after-free** (`uafTier`, source `api-lifetime`). A buffer was freed while a command buffer
  that uses it (a binding, a blit, `useResource`) had not completed. `UseAfterFree` is the bug:
  the command buffer has unretained references (the program, not Metal, keeps the buffer alive),
  its work reads or writes the buffer (A-ACCESS), it runs (was committed), and *whatever the
  program learnt by the free* (`Obs`: an event value it saw, a completion it was told of), some
  execution consistent with that and with the recording runs the command buffer's work after the
  free. `definite_sound`: a DEFINITE `uafTier` implies `UseAfterFree`. The excluded cases are
  those where no such execution may exist: a status read at or before the free that says done
  (`excluded_status`), a command buffer queued behind it seen done (`excluded_seen`), and a
  signal in it or behind it the program may have waited for (`excluded_signal`), each proved for
  an instance; and a command buffer that only keeps the buffer bound (`excluded_access`).
* **api-concurrent-use** (`concurrentTier`). `concurrent_sound`: in the recorder's lock protocol
  (`enc_busy_in`), the event is written only while another thread holds the encoder: two
  different threads are inside its methods at once.
* **non-resident** promotion (`resWhy`, source `api-residency`). `residency_complete`: when the
  census is complete, names no unhooked residency call and the encoder made nothing resident
  after the launch, every resource Metal made resident for the launch is one the recorder saw.
* **api-validation** (`kindOf`, `ApiRulesCheck.validationRows`): curated messages only.

## Model of an execution (use-after-free)
Host events have the recorder's positions `n`. An execution `g` gives each command buffer the
time of its GPU work, as one instant on the same scale: `g x ≤ m` means done before host event
`m`. (A real execution runs the work over an interval; one at a single instant is a real
execution, so the existence claim `UseAfterFree` is about real executions.) `Consistent` lists
what every execution satisfies:
* the work runs after the commit, and before every completion the recorder or the program saw;
* a status read at a release that says Completed or Error, or -1 (the command buffer object was
  gone: Metal keeps a committed one until it completes), means done by then;
* *queue order*: a command buffer queued behind another on the same queue (`QBefore`, on the real
  queues `Q`, which agree with the recorded ones where known) runs after it. Metal may run them
  overlapping; taking the order as given only adds constraints, so the existence claim is
  stronger and the exclusions follow the program's view ("a later one finished, so this one did");
* an event wait (or an observed event value) is released by a signal of at least that value, or
  by a host `setSignaledValue:`.

## Assumptions
* **A-OBS** The program learns that GPU work finished only through completions (handlers,
  `waitUntilCompleted`, `status`), event values (any wait, listener or read) and memory that
  kernels write for it. The table marks as signalling (`CB.sig`) every command buffer with an
  event signal, an MLX fence update kernel or a kernel that may hand data to the CPU through
  memory (atomics, fences, coherent or volatile accesses), so all three channels count
  (`Wf`: every signal of the model is in a flagged command buffer).
* **A-REPORT** (`Admissible`) Metal reports a completion only once the command buffer's status
  is Completed, and statuses become Completed in queue order: a completion the program learnt at
  `m` means that the command buffer and every one queued before it read Completed from `m` on.
* **A-RETAIN** A command buffer with retained references keeps its buffers alive; a purgeable
  state may be applied only once the GPU is done with the buffer (not measured). So only a free
  under unretained references can be DEFINITE.
* **A-RES** Every call that can make a resource resident has a selector containing one of
  `resWords` (the recorder's census lists every unhooked call it saw).
* **A-ACCESS** The table's `Pending.access` is set only when a command of the command buffer
  reads or writes the buffer: a blit that copies from or to it (a non-empty range), or a dispatch
  that binds it at an argument its kernel's AIR declares and uses (not `air.arg_unused`, not
  disabled by a function constant). Metal keeps encoder state, so a buffer also stays bound at
  indices the kernel does not declare (a stale binding); that, `useResource`, a texture over the
  buffer, a pointer stored in memory and a kernel without AIR leave `access` false.
-/

namespace AIRLean.ApiRules

/-! ## Trace model (`hazard.Trace`, `apicheck.table`) -/

/-- A command buffer (`Trace.cbs` entry). `q = 0`: queue unknown. `sig`: it has a command that
can tell the program (or other GPU work) that its work before that command is done (A-OBS). -/
structure CB where
  q : Nat
  unretained : Bool
  commit : Option Nat
  enqueue : Option Nat
  host : Option Nat        -- the program saw it complete (`host_wait`)
  complete : Option Nat    -- the recorder's completion handler ran
  sig : Bool
  deriving DecidableEq, Repr

/-- Default values for a command buffer the trace has no line for. -/
def CB.unknown : CB := ⟨0, false, none, none, none, none, false⟩

/-- `Trace.queued`: the position in its queue, its explicit enqueue, else its commit. -/
def CB.queued (c : CB) : Option Nat :=
  match c.enqueue with
  | some k => some k
  | none => c.commit

/-- How a buffer or command allocator went away: freed (its dealloc), a Metal 4 command allocator
reset (`allocator_reset`), marked aliasable on a heap (`makeAliasable`), or made purgeable. -/
inductive How where
  | free | allocatorReset | aliasable | volatile | empty | other
  deriving DecidableEq, Repr

/-- Parse the recorded `how` string into `How`. -/
def How.ofString? : String → Option How
  | "free" => some .free
  | "allocator_reset" => some .allocatorReset
  | "aliasable" => some .aliasable
  | "volatile" => some .volatile
  | "empty" => some .empty
  | _ => none

/-- Whether `how` immediately destroys or reclaims the underlying memory on its own
(not deferred purging or standalone `makeAliasable` without overlapping heap reuse). -/
def How.isDestroy : How → Bool
  | .free | .allocatorReset => true
  | _ => false

/-- A command buffer that used the buffer, as the release event names it: its status read at
the release (-1: the object was gone), whether the recorder had seen it committed, whether a
command of it reads or writes the buffer (A-ACCESS; `apicheck.table` adds it), and (for
`how = .aliasable`) whether a distinct heap allocation with exact physical overlap
(grounded in `AIRLean.HeapAlias.aliasOverlap_exact_sound`) occurred before completion. -/
structure Pending where
  cb : Nat
  status : Int
  committed : Bool
  access : Bool
  aliasOverlapExact : Bool := false
  deriving DecidableEq, Repr

/-- A "release" event at position `n`. -/
structure Release where
  n : Nat
  uid : Nat
  how : How
  pending : List Pending
  deriving Repr

/-- An event signal (or another signalling command) in command buffer `cb`. -/
structure Signal where
  cb : Nat
  ev : Nat
  v : Nat

/-- A GPU event wait in command buffer `cb`. -/
structure Wait where
  cb : Nat
  ev : Nat
  v : Nat

/-- A host `setSignaledValue:` at position `n`. -/
structure HostSet where
  n : Nat
  ev : Nat
  v : Nat

/-- The events of one process image. The rules read `cbs` and `releases`; `signals`, `waits`
and `hostSets` are used only by the semantics (`Consistent`). -/
structure Trace where
  cbs : List (Nat × CB)
  releases : List Release
  signals : List Signal := []
  waits : List Wait := []
  hostSets : List HostSet := []

def Trace.cb (t : Trace) (c : Nat) : Option CB := t.cbs.lookup c

/-- The table's `sig` flags cover every signal (computed by `AIRLean.Rec.apiTable`). -/
def Wf (t : Trace) : Prop := ∀ s ∈ t.signals, ∀ xi, t.cb s.cb = some xi → xi.sig = true

/-! ## The use-after-free rule -/

def atOrBefore : Option Nat → Nat → Bool
  | some m, n => decide (m ≤ n)
  | none, _ => false

/-- A status read that does not say "not yet completed": Completed (4), Error (5), or -1. -/
def badStatus (s : Int) : Bool := decide (s < 0) || decide (4 ≤ s)

/-- `(cb, n)` of every such status read. -/
def badReads (t : Trace) : List (Nat × Nat) :=
  t.releases.flatMap fun r => (r.pending.filter fun p => badStatus p.status).map fun p => (p.cb, r.n)

/-- Command buffer `e` was seen done at or before `n`: by the program, by the recorder's
completion handler, or by a status read at a release. -/
def seenE (bads : List (Nat × Nat)) (n : Nat) (e : Nat × CB) : Bool :=
  atOrBefore e.2.host n || atOrBefore e.2.complete n || bads.any fun b => b.1 == e.1 && decide (b.2 ≤ n)

/-- Committed after position `n`. -/
def commitAfter (ci : CB) (n : Nat) : Bool :=
  match ci.commit with
  | some k => decide (n < k)
  | none => false

/-- The two may be on one queue. -/
def sameQ (a b : CB) : Bool := a.q == 0 || b.q == 0 || a.q == b.q

/-- `oi` may be queued behind `ci` (any queued one when `ci`'s position is not known). -/
def behind (ci oi : CB) : Bool :=
  sameQ ci oi && match oi.queued, ci.queued with
    | some k, some j => decide (j < k)
    | some _, none => true
    | none, _ => false

/-- Entry `e` is command buffer `c` or may be queued behind it. -/
def downE (c : Nat) (ci : CB) (e : Nat × CB) : Bool := e.1 == c || behind ci e.2

/-- What the program may have learnt before the free about `c`: a command buffer that is `c`
or behind it was seen done (`seen`), or signals and was committed before the free (`sig`). -/
structure Flags where
  seen : Bool
  sig : Bool
  deriving DecidableEq, Repr

def flags (t : Trace) (bads : List (Nat × Nat)) (c : Nat) (ci : CB) (n : Nat) : Flags :=
  ⟨t.cbs.any fun e => downE c ci e && seenE bads n e,
   t.cbs.any fun e => downE c ci e && e.2.sig && !commitAfter e.2 n⟩

inductive Tier where
  | none | suspect | definite
  deriving DecidableEq, Repr

/-- Whether release `r` on pending command buffer `p` immediately destroys/reclaims or
provably aliases the buffer's backing memory before completion:
* `r.how.isDestroy = true` (`free`, `allocator_reset`), or
* `r.how = .aliasable` with a proven exact overlapping heap allocation (`p.aliasOverlapExact = true`,
  grounded in `AIRLean.HeapAlias.aliasOverlap_exact_sound`).
Standalone `makeAliasable` (`p.aliasOverlapExact = false`) returns `false` and stays capped at
`SUSPECT` (zero false positives). -/
def reclaims (r : Release) (p : Pending) : Bool :=
  r.how.isDestroy || (r.how == .aliasable && p.aliasOverlapExact)

/-- The rule for one command buffer of a release (`bads := badReads t`, computed once). -/
def uafTier (t : Trace) (bads : List (Nat × Nat)) (r : Release) (p : Pending) : Tier × Flags :=
  let ci := (t.cb p.cb).getD CB.unknown
  let f := flags t bads p.cb ci r.n
  if !(p.committed || ci.commit.isSome) || badStatus p.status then (.none, f)
  else if !reclaims r p then (.suspect, f)
  else if r.how.isDestroy && !ci.unretained then (.none, f)
  else if (t.cb p.cb).isSome && p.access && (commitAfter ci r.n || !(f.seen || f.sig)) then (.definite, f)
  else (.suspect, f)

/-! ## Executions -/

/-- `y` is queued behind `x` on the real queues `Q`. -/
def QBefore (t : Trace) (Q : Nat → Nat) (x y : Nat) : Prop :=
  Q x = Q y ∧ ∃ xi yi j k, t.cb x = some xi ∧ t.cb y = some yi ∧ xi.queued = some j ∧
    yi.queued = some k ∧ j < k

/-- The real queues agree with the recorded ones where those are known. -/
def Agrees (t : Trace) (Q : Nat → Nat) : Prop := ∀ x xi, t.cb x = some xi → xi.q ≠ 0 → Q x = xi.q

/-- Something the program learnt that the recorder may not have seen: at host position `m`,
event `ev` had a value of at least `v`; or command buffer `x` had completed. -/
inductive Obs where
  | event (ev v m : Nat)
  | done (x m : Nat)

/-- An observation holds in execution `g`. -/
def Explained (t : Trace) (g : Nat → Nat) : Obs → Prop
  | .event ev v m => (∃ s ∈ t.signals, s.ev = ev ∧ v ≤ s.v ∧ g s.cb ≤ m) ∨
      (∃ h ∈ t.hostSets, h.ev = ev ∧ v ≤ h.v ∧ h.n ≤ m)
  | .done x m => g x ≤ m

/-- A-REPORT: a completion learnt at `m` agrees with every later status read of that command
buffer and of those queued before it. -/
def Admissible (t : Trace) (Q : Nat → Nat) : Obs → Prop
  | .event .. => True
  | .done x m => ∀ r ∈ t.releases, ∀ p ∈ r.pending, m ≤ r.n → (p.cb = x ∨ QBefore t Q p.cb x) →
      badStatus p.status = true

/-- What every execution satisfies, given the recording, the real queues and what the program
learnt (`K`). -/
structure Consistent (t : Trace) (Q : Nat → Nat) (K : List Obs) (g : Nat → Nat) : Prop where
  commit : ∀ x xi k, t.cb x = some xi → xi.commit = some k → k < g x
  host : ∀ x xi m, t.cb x = some xi → xi.host = some m → g x ≤ m
  complete : ∀ x xi m, t.cb x = some xi → xi.complete = some m → g x ≤ m
  status : ∀ r ∈ t.releases, ∀ p ∈ r.pending, badStatus p.status = true → g p.cb ≤ r.n
  queue : ∀ x y, QBefore t Q x y → g x ≤ g y
  waits : ∀ w ∈ t.waits, (∃ s ∈ t.signals, s.ev = w.ev ∧ w.v ≤ s.v ∧ g s.cb ≤ g w.cb) ∨
      (∃ h ∈ t.hostSets, h.ev = w.ev ∧ w.v ≤ h.v ∧ h.n ≤ g w.cb)
  obs : ∀ o ∈ K, Explained t g o

/-- **The bug.** Release `r` freed, reset, or provably aliased (with exact physical heap overlap
before completion) the buffer while command buffer `p.cb`, which runs and whose work reads or
writes the buffer (A-ACCESS) — and which has unretained references whenever `r.how.isDestroy`
(A-RETAIN) — used it; and whatever the program learnt (admissible `K`), on any real queues, if
the run it saw is possible (`g0`), so is one that runs `p.cb`'s work after the release. -/
def UseAfterFree (t : Trace) (r : Release) (p : Pending) : Prop :=
  reclaims r p = true ∧ p.access = true ∧
  (∃ ci, t.cb p.cb = some ci ∧ (r.how.isDestroy = true → ci.unretained = true) ∧
    (p.committed = true ∨ ci.commit.isSome = true)) ∧
  ∀ Q, Agrees t Q → ∀ K : List Obs, (∀ o ∈ K, Admissible t Q o) →
    ∀ g0, Consistent t Q K g0 → ∃ g, Consistent t Q K g ∧ r.n < g p.cb

/-! ## Lemmas -/

theorem lookup_mem {β : Type} : ∀ (l : List (Nat × β)) (k : Nat) (v : β),
    l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | (k', v') :: l, k, v, h => by
    simp only [List.lookup] at h
    by_cases hk : k = k'
    · subst hk; simp at h; subst h; exact List.mem_cons_self
    · have : (k == k') = false := by simp [hk]
      rw [this] at h
      exact List.mem_cons_of_mem _ (lookup_mem l k v h)

theorem qbefore_trans {t : Trace} {Q : Nat → Nat} {x y z : Nat}
    (h1 : QBefore t Q x y) (h2 : QBefore t Q y z) : QBefore t Q x z := by
  obtain ⟨hq1, xi, yi, j, k, hx, hy, hj, hk, hjk⟩ := h1
  obtain ⟨hq2, yi', zi, k', l, hy', hz, hk', hl, hkl⟩ := h2
  rw [hy] at hy'; cases hy'
  rw [hk] at hk'; cases hk'
  exact ⟨hq1.trans hq2, xi, zi, j, l, hx, hz, hj, hl, Nat.lt_trans hjk hkl⟩

/-- The command buffers that may have to run after `c` in an execution that delays `c`. -/
def Down (t : Trace) (Q : Nat → Nat) (c x : Nat) : Prop := x = c ∨ QBefore t Q c x

theorem down_closed {t : Trace} {Q : Nat → Nat} {c x y : Nat} (hx : Down t Q c x)
    (h : QBefore t Q x y) : Down t Q c y := by
  rcases hx with rfl | hx
  · exact Or.inr h
  · exact Or.inr (qbefore_trans hx h)

/-- Every command buffer of `Down` is in the rule's `downE` set. -/
theorem downE_of_down {t : Trace} {Q : Nat → Nat} (hQ : Agrees t Q) {c x : Nat} {ci xi : CB}
    (hc : t.cb c = some ci) (hx : t.cb x = some xi) (hd : Down t Q c x) : downE c ci (x, xi) = true := by
  rcases hd with rfl | ⟨hq, ci', xi', j, k, hc', hx', hj, hk, hjk⟩
  · simp [downE]
  · rw [hc] at hc'; cases hc'
    rw [hx] at hx'; cases hx'
    have hs : sameQ ci xi = true := by
      unfold sameQ
      by_cases h1 : ci.q = 0
      · simp [h1]
      by_cases h2 : xi.q = 0
      · simp [h2]
      have : ci.q = xi.q := by rw [← hQ c ci hc h1, ← hQ x xi hx h2, hq]
      simp [this]
    simp [downE, behind, hs, hj, hk, hjk]

theorem down_entry {t : Trace} {Q : Nat → Nat} {c x : Nat} {ci : CB} (hc : t.cb c = some ci)
    (hd : Down t Q c x) : ∃ xi, t.cb x = some xi := by
  rcases hd with rfl | ⟨_, _, xi, _, _, _, hx, _⟩
  · exact ⟨ci, hc⟩
  · exact ⟨xi, hx⟩

theorem mem_badReads {t : Trace} {x m : Nat} :
    (x, m) ∈ badReads t ↔ ∃ r ∈ t.releases, ∃ p ∈ r.pending, p.cb = x ∧ badStatus p.status = true ∧ r.n = m := by
  simp only [badReads, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨r, hr, p, ⟨hp, hb⟩, rfl, rfl⟩; exact ⟨r, hr, p, hp, rfl, hb, rfl⟩
  · rintro ⟨r, hr, p, hp, rfl, hb, rfl⟩; exact ⟨r, hr, p, ⟨hp, hb⟩, rfl, rfl⟩

/-- The facts a DEFINITE verdict gives. -/
theorem definite_facts {t : Trace} {r : Release} {p : Pending}
    (hd : (uafTier t (badReads t) r p).1 = .definite) :
    ∃ ci, t.cb p.cb = some ci ∧ (r.how.isDestroy = true → ci.unretained = true) ∧
      (p.committed = true ∨ ci.commit.isSome = true) ∧
      badStatus p.status = false ∧ reclaims r p = true ∧ p.access = true ∧
      (commitAfter ci r.n = true ∨ flags t (badReads t) p.cb ci r.n = ⟨false, false⟩) := by
  unfold uafTier at hd
  simp only at hd
  generalize hci : (t.cb p.cb).getD CB.unknown = ci at hd
  generalize hf : flags t (badReads t) p.cb ci r.n = f at hd
  split at hd
  · cases hd
  rename_i h1
  split at hd
  · cases hd
  rename_i h2
  split at hd
  · cases hd
  rename_i h3
  split at hd
  · rename_i h4
    have hsome : (t.cb p.cb).isSome = true := by
      cases hs : (t.cb p.cb).isSome <;> simp_all
    have hcb : t.cb p.cb = some ci := by
      cases h : t.cb p.cb with
      | none => rw [h] at hsome; simp at hsome
      | some c' => rw [h] at hci; simp [Option.getD] at hci; rw [hci]
    have hu : r.how.isDestroy = true → ci.unretained = true := by
      intro hd'
      cases hcu : ci.unretained <;> simp_all
    have ha : p.access = true := by cases hacc : p.access <;> simp_all
    refine ⟨ci, hcb, hu, ?_, ?_, by simpa using h2, ha, ?_⟩
    · cases hp : p.committed <;> cases hc : ci.commit.isSome <;> simp_all
    · cases hb : badStatus p.status <;> simp_all
    · cases h5 : commitAfter ci r.n
      · right; rw [hf]; cases f with | mk a b => cases a <;> cases b <;> simp_all
      · exact Or.inl rfl
  · cases hd

theorem how_ofString_aliasable : How.ofString? "aliasable" = some .aliasable := rfl

theorem how_isDestroy_aliasable : How.isDestroy .aliasable = false := rfl

/-- **Zero-FP for standalone `makeAliasable`**: without a proven exact overlapping heap
allocation (`aliasOverlapExact = false`), an `.aliasable` release never produces `DEFINITE`. -/
theorem aliasable_standalone_not_definite {t : Trace} {bads : List (Nat × Nat)}
    {r : Release} {p : Pending}
    (hhow : r.how = .aliasable) (hno : p.aliasOverlapExact = false) :
    (uafTier t bads r p).1 ≠ .definite := by
  unfold uafTier
  have hrec : reclaims r p = false := by simp [reclaims, hhow, How.isDestroy, hno]
  simp only [hrec, Bool.not_false]
  split <;> simp

/-- **An `.aliasable` DEFINITE verdict requires exact heap overlap and buffer access**:
whenever `r.how = .aliasable` yields `DEFINITE`, both `p.aliasOverlapExact = true`
(grounded in `AIRLean.HeapAlias.aliasOverlap_exact_sound`) and `p.access = true` hold. -/
theorem aliasable_definite_requires_exact_overlap {t : Trace} {r : Release} {p : Pending}
    (hhow : r.how = .aliasable) (hd : (uafTier t (badReads t) r p).1 = .definite) :
    p.aliasOverlapExact = true ∧ p.access = true := by
  obtain ⟨_, _, _, _, _, hrec, hacc, _⟩ := definite_facts hd
  simp [reclaims, hhow, How.isDestroy] at hrec
  exact ⟨hrec, hacc⟩

/-- **Clean after completion**: a release on an already-completed command buffer
(`badStatus p.status = true`) produces `.none`. -/
theorem aliasable_completed_none {t : Trace} {bads : List (Nat × Nat)}
    {r : Release} {p : Pending} (hb : badStatus p.status = true) :
    (uafTier t bads r p).1 = .none := by
  unfold uafTier
  simp [hb]

/-! ## Soundness of DEFINITE -/

open Classical in
/-- **A DEFINITE use-after-free is one**: the rule's conditions imply `UseAfterFree`. -/
theorem definite_sound {t : Trace} (hw : Wf t) {r : Release} {p : Pending} (hr : r ∈ t.releases)
    (hp : p ∈ r.pending) (hd : (uafTier t (badReads t) r p).1 = .definite) : UseAfterFree t r p := by
  obtain ⟨ci, hc, hu, hcom, hst, hfree, hacc, hcase⟩ := definite_facts hd
  refine ⟨hfree, hacc, ⟨ci, hc, hu, hcom⟩, ?_⟩
  intro Q hQ K hK g0 h0
  rcases hcase with hca | hfl
  · -- committed after the free: its work runs after it in every execution
    refine ⟨g0, h0, ?_⟩
    unfold commitAfter at hca
    split at hca
    · rename_i k hk; exact Nat.lt_trans (by simpa using hca) (h0.commit _ _ _ hc hk)
    · cases hca
  -- nothing the program saw finished `p.cb`: delay `p.cb` and the ones behind it past the free
  have hseen : (t.cbs.any fun e => downE p.cb ci e && seenE (badReads t) r.n e) = false := by
    have := congrArg Flags.seen hfl; simpa [flags] using this
  have hsig : (t.cbs.any fun e => downE p.cb ci e && e.2.sig && !commitAfter e.2 r.n) = false := by
    have := congrArg Flags.sig hfl; simpa [flags] using this
  have nseen : ∀ x xi, t.cb x = some xi → Down t Q p.cb x → seenE (badReads t) r.n (x, xi) = false := by
    intro x xi hx hdx
    have hm := lookup_mem _ _ _ hx
    have hde := downE_of_down hQ hc hx hdx
    cases h : seenE (badReads t) r.n (x, xi)
    · rfl
    · have : (t.cbs.any fun e => downE p.cb ci e && seenE (badReads t) r.n e) = true :=
        List.any_eq_true.mpr ⟨(x, xi), hm, by simp [hde, h]⟩
      rw [hseen] at this; cases this
  let g : Nat → Nat := fun x => if Down t Q p.cb x then max (g0 x) (r.n + 1) else g0 x
  have hge : ∀ x, g0 x ≤ g x := by
    intro x; simp only [g]; split <;> omega
  have hdown : ∀ x, Down t Q p.cb x → g x = max (g0 x) (r.n + 1) := by
    intro x h; simp [g, h]
  have hnot : ∀ x, ¬ Down t Q p.cb x → g x = g0 x := by
    intro x h; simp [g, h]
  -- a done-before bound past the free survives the delay
  have hbound : ∀ x m, g0 x ≤ m → (Down t Q p.cb x → r.n < m) → g x ≤ m := by
    intro x m h1 h2
    by_cases hx : Down t Q p.cb x
    · rw [hdown x hx]; have := h2 hx; omega
    · rw [hnot x hx]; exact h1
  -- signalling command buffers keep their time
  have hsame : ∀ s ∈ t.signals, g s.cb = g0 s.cb := by
    intro s hs
    by_cases hx : Down t Q p.cb s.cb
    · obtain ⟨xi, hx'⟩ := down_entry hc hx
      have hsg := hw s hs xi hx'
      have hde := downE_of_down hQ hc hx' hx
      have hca : commitAfter xi r.n = true := by
        cases h : commitAfter xi r.n
        · have : (t.cbs.any fun e => downE p.cb ci e && e.2.sig && !commitAfter e.2 r.n) = true :=
            List.any_eq_true.mpr ⟨(s.cb, xi), lookup_mem _ _ _ hx', by simp [hde, hsg, h]⟩
          rw [hsig] at this; cases this
        · rfl
      unfold commitAfter at hca
      split at hca
      · rename_i k hk
        have := h0.commit _ _ _ hx' hk
        have : r.n < k := by simpa using hca
        rw [hdown _ hx]; omega
      · cases hca
    · exact hnot _ hx
  refine ⟨g, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x xi k hx hk; exact Nat.lt_of_lt_of_le (h0.commit x xi k hx hk) (hge x)
  · intro x xi m hx hm
    refine hbound x m (h0.host x xi m hx hm) fun hdx => ?_
    have := nseen x xi hx hdx
    simp [seenE, atOrBefore, hm] at this; omega
  · intro x xi m hx hm
    refine hbound x m (h0.complete x xi m hx hm) fun hdx => ?_
    have := nseen x xi hx hdx
    simp [seenE, atOrBefore, hm] at this; omega
  · intro r' hr' p' hp' hb
    refine hbound p'.cb r'.n (h0.status r' hr' p' hp' hb) fun hdx => ?_
    obtain ⟨xi, hx⟩ := down_entry hc hdx
    have := nseen _ xi hx hdx
    have hmem : (p'.cb, r'.n) ∈ badReads t := mem_badReads.mpr ⟨r', hr', p', hp', rfl, hb, rfl⟩
    simp only [seenE, Bool.or_eq_false_iff, List.any_eq_false] at this
    have := this.2 _ hmem
    simp at this; omega
  · intro x y hxy
    by_cases hx : Down t Q p.cb x
    · rw [hdown x hx, hdown y (down_closed hx hxy)]
      have := h0.queue x y hxy; omega
    · rw [hnot x hx]; exact Nat.le_trans (h0.queue x y hxy) (hge y)
  · intro w hw'
    rcases h0.waits w hw' with ⟨s, hs, he, hv, hle⟩ | ⟨h, hh, he, hv, hle⟩
    · exact Or.inl ⟨s, hs, he, hv, by rw [hsame s hs]; exact Nat.le_trans hle (hge _)⟩
    · exact Or.inr ⟨h, hh, he, hv, Nat.le_trans hle (hge _)⟩
  · intro o ho
    have hex := h0.obs o ho
    cases o with
    | event ev v m =>
      rcases hex with ⟨s, hs, he, hv, hle⟩ | hh
      · exact Or.inl ⟨s, hs, he, hv, by rw [hsame s hs]; exact hle⟩
      · exact Or.inr hh
    | done x m =>
      refine hbound x m hex fun hdx => ?_
      apply Classical.byContradiction
      intro hm
      have := hK _ ho r hr p hp (by omega) (by rcases hdx with rfl | h; exact Or.inl rfl; exact Or.inr h)
      rw [hst] at this; cases this
  · rw [hdown _ (Or.inl rfl)]; omega

/-! ## The excluded cases -/

/-- A status read that says done: no execution runs the work after the release. -/
theorem excluded_status {t : Trace} {r : Release} {p : Pending} (hr : r ∈ t.releases)
    (hp : p ∈ r.pending) (hb : badStatus p.status = true) :
    ∀ Q K g, Consistent t Q K g → g p.cb ≤ r.n :=
  fun _ _ _ h => h.status r hr p hp hb

/-- A command buffer that keeps the buffer bound (a stale binding, `useResource`) but whose work
does not read or write it: no use after the free. -/
theorem excluded_access {t : Trace} {r : Release} {p : Pending} (h : p.access = false) :
    ¬ UseAfterFree t r p := fun hu => by rw [hu.2.1] at h; cases h

/-- Real queues that put `x` on `c`'s queue, when the recorded ones allow it. -/
def joinQ (t : Trace) (ci xi : CB) (y : Nat) : Nat :=
  match t.cb y with
  | some yi => if yi.q = 0 then (if ci.q = 0 then xi.q else ci.q) else yi.q
  | none => if ci.q = 0 then xi.q else ci.q

theorem joinQ_agrees (t : Trace) (ci xi : CB) : Agrees t (joinQ t ci xi) := by
  intro y yi hy hq; simp [joinQ, hy, hq]

theorem joinQ_same {t : Trace} {c x : Nat} {ci xi : CB} (hc : t.cb c = some ci)
    (hx : t.cb x = some xi) (hs : sameQ ci xi = true) : joinQ t ci xi c = joinQ t ci xi x := by
  simp only [joinQ, hc, hx]
  by_cases h1 : ci.q = 0 <;> by_cases h2 : xi.q = 0 <;> simp_all [sameQ]

/-- `x` behind `c` on the joined queues, when `c`'s queue position is known. -/
theorem qbefore_join {t : Trace} {c x : Nat} {ci xi : CB} (hc : t.cb c = some ci)
    (hx : t.cb x = some xi) {j : Nat} (hj : ci.queued = some j) (hne : x ≠ c)
    (hd : downE c ci (x, xi) = true) : QBefore t (joinQ t ci xi) c x := by
  have hb : (x == c) = false := by simp [hne]
  rw [downE] at hd; simp only [hb, Bool.false_or, behind, Bool.and_eq_true] at hd
  obtain ⟨hs, hq⟩ := hd
  refine ⟨joinQ_same hc hx hs, ?_⟩
  cases hk : xi.queued with
  | none => simp [hk] at hq
  | some k => simp [hk, hj] at hq; exact ⟨ci, xi, j, k, hc, hx, hj, hk, hq⟩

/-- **A command buffer `c` or behind it seen done** at or before the free: on real queues that
allow it, no execution runs `c`'s work after the free (when `c`'s queue position is known). -/
theorem excluded_seen {t : Trace} {c n x : Nat} {ci xi : CB} (hc : t.cb c = some ci)
    (hx : t.cb x = some xi) {j : Nat} (hj : ci.queued = some j) (hd : downE c ci (x, xi) = true)
    (hs : seenE (badReads t) n (x, xi) = true) :
    ∃ Q, Agrees t Q ∧ ∀ K g, Consistent t Q K g → g c ≤ n := by
  refine ⟨joinQ t ci xi, joinQ_agrees t ci xi, fun K g h => ?_⟩
  have hgx : g x ≤ n := by
    simp only [seenE, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hs
    rcases hs with (hh | hh) | ⟨⟨x', m⟩, hm, rfl, hle⟩
    · unfold atOrBefore at hh; split at hh
      · rename_i m hm; exact Nat.le_trans (h.host x xi m hx hm) (by simpa using hh)
      · cases hh
    · unfold atOrBefore at hh; split at hh
      · rename_i m hm; exact Nat.le_trans (h.complete x xi m hx hm) (by simpa using hh)
      · cases hh
    · obtain ⟨r, hr, p, hp, rfl, hb, rfl⟩ := mem_badReads.mp hm
      exact Nat.le_trans (h.status r hr p hp hb) hle
  by_cases hxc : x = c
  · subst hxc; exact hgx
  · exact Nat.le_trans (h.queue c x (qbefore_join hc hx hj hxc hd)) hgx

/-- **A signal in `c` or behind it** that alone explains an event value: if the program waited
for that value before the free (an admissible observation), no execution runs `c`'s work after
the free (on real queues that allow it, `c`'s queue position known). -/
theorem excluded_signal {t : Trace} {c n : Nat} {ci xi : CB} {s : Signal} (_hs : s ∈ t.signals)
    (hc : t.cb c = some ci) (hx : t.cb s.cb = some xi) {j : Nat} (hj : ci.queued = some j)
    (hd : downE c ci (s.cb, xi) = true)
    (hsole : ∀ s' ∈ t.signals, s'.ev = s.ev → s.v ≤ s'.v → s'.cb = s.cb)
    (hhost : ∀ h ∈ t.hostSets, h.ev = s.ev → s.v ≤ h.v → n < h.n) :
    ∃ Q, Agrees t Q ∧ (∀ o ∈ [Obs.event s.ev s.v n], Admissible t Q o) ∧
      ∀ g, Consistent t Q [Obs.event s.ev s.v n] g → g c ≤ n := by
  refine ⟨joinQ t ci xi, joinQ_agrees t ci xi, fun o ho => by simp at ho; subst ho; trivial,
    fun g h => ?_⟩
  have hgx : g s.cb ≤ n := by
    rcases h.obs _ List.mem_cons_self with ⟨s', hs', he, hv, hle⟩ | ⟨h', hh, he, hv, hle⟩
    · rw [← hsole s' hs' he hv]; exact hle
    · have := hhost h' hh he hv; omega
  by_cases hxc : s.cb = c
  · rw [← hxc]; exact hgx
  · exact Nat.le_trans (h.queue c s.cb (qbefore_join hc hx hj hxc hd)) hgx

/-! ## api-concurrent-use (the recorder's `enc_busy_in`) -/

/-- One encoder's lock: the thread holding it, and the threads inside one of its hooked methods
(holding the lock or waiting for it). -/
structure LState where
  holder : Option Nat
  inside : Nat → Bool

def upd (f : Nat → Bool) (t : Nat) (b : Bool) : Nat → Bool := fun u => if u = t then b else f u

/-- A step; the label is `some t` when the recorder writes a "concurrent" event for thread `t`.
A thread enters only from outside the encoder's methods (the recorder's `outer`). -/
inductive LStep : LState → Option Nat → LState → Prop
  | enterFree (s : LState) (t : Nat) : s.inside t = false → s.holder = none →
      LStep s none ⟨some t, upd s.inside t true⟩
  | enterBusy (s : LState) (t h : Nat) : s.inside t = false → s.holder = some h →
      LStep s (some t) ⟨some h, upd s.inside t true⟩
  | acquire (s : LState) (t : Nat) : s.inside t = true → s.holder = none →
      LStep s none ⟨some t, s.inside⟩
  | leave (s : LState) (t : Nat) : s.holder = some t → LStep s none ⟨none, upd s.inside t false⟩

inductive LReach : LState → Prop
  | init : LReach ⟨none, fun _ => false⟩
  | step {s s' : LState} {l : Option Nat} : LReach s → LStep s l s' → LReach s'

theorem holder_inside : ∀ {s : LState}, LReach s → ∀ h, s.holder = some h → s.inside h = true := by
  intro s hs
  induction hs with
  | init => intro h hh; cases hh
  | step _ st ih =>
    intro h hh
    cases st with
    | enterFree t _ _ => cases hh; simp [upd]
    | enterBusy t h' _ hho =>
      cases hh; simp only [upd]; split
      · rfl
      · exact ih h hho
    | acquire t hin _ => cases hh; exact hin
    | leave => cases hh

/-- **A "concurrent" event means two threads inside the encoder at once**: the thread it names
and the one holding the lock, which differ. -/
theorem concurrent_sound {s s' : LState} {t : Nat} (hr : LReach s) (h : LStep s (some t) s') :
    ∃ h', h' ≠ t ∧ s.holder = some h' ∧ s'.inside h' = true ∧ s'.inside t = true := by
  cases h with
  | enterBusy _ h' hout hho =>
    have hin := holder_inside hr h' hho
    have hne : h' ≠ t := by intro he; subst he; rw [hin] at hout; cases hout
    exact ⟨h', hne, hho, by simp [upd, hne, hin], by simp [upd]⟩

/-- The rule: DEFINITE for two known, different thread ids (the event alone already implies
two threads, by `concurrent_sound`); SUSPECT otherwise. -/
def concurrentTier (tid other : Nat) : Tier :=
  if tid ≠ 0 ∧ other ≠ 0 ∧ tid ≠ other then .definite else .suspect

/-! ## Residency (`apicheck.promote_residency`) -/

/-- The selector words of the calls that can make a resource resident. -/
def resWords : List String := ["esidency", "useResource", "useHeap", "Allocation"]

def isInfix (p : List Char) : List Char → Bool
  | [] => p.isEmpty
  | c :: cs => p.isPrefixOf (c :: cs) || isInfix p cs

def hasResWord (sel : String) : Bool := resWords.any fun w => isInfix w.toList sel.toList

/-- Why the residency information of a launch may be incomplete. `census`: `none` when the
image was recorded without it, else (complete, selectors of the unhooked calls). -/
inductive ResWhy where
  | complete | noCensus | incomplete | unhooked (idx : List Nat) | late
  deriving DecidableEq, Repr

def resWhy (census : Option (Bool × List String)) (late : Bool) : ResWhy :=
  match census with
  | none => .noCensus
  | some (false, _) => .incomplete
  | some (true, sels) =>
    if sels.any hasResWord then
      .unhooked ((List.range sels.length).filter fun i => hasResWord (sels.getD i ""))
    else if late then .late else .complete

/-- Scope at which a residency call makes resources resident:
* `enc e`: encoder-local (`useResource` / `useHeap` / binding on encoder `e`);
* `cb c`: command-buffer-scoped residency set (`MTLCommandBuffer.useResidencySet:`);
* `queue q`: queue-scoped residency set (`MTLCommandQueue.addResidencySet:`);
* `global`: device-wide `MTLResidencySet.requestResidency`. -/
inductive ResScope where
  | enc (e : Nat)
  | cb (c : Nat)
  | queue (q : Nat)
  | global
  deriving DecidableEq, Repr

/-- Whether a residency call of scope `s` applies to a launch on encoder `e` of command buffer `cbId`
on queue `qId` (`qId = 0`: queue unknown / Metal 4, where any queue residency set may apply). -/
def ResScope.applies (e cbId qId : Nat) : ResScope → Prop
  | .enc e' => e' = e
  | .cb c' => c' = cbId
  | .queue q' => qId = 0 ∨ q' = qId
  | .global => True

/-- A call that may make resources resident at scope `scope`, at position `n`. -/
structure ResCall where
  n : Nat
  scope : ResScope
  sel : String
  hooked : Bool
  res : List Nat

/-- Metal makes `r` resident for a launch on `(e, cbId, qId)`: any call whose scope applies to the
launch (before or after the launch: pass/CB/queue residency holds for the launch). -/
def TrulyResident (calls : List ResCall) (e cbId qId r : Nat) : Prop :=
  ∃ c ∈ calls, r ∈ c.res ∧ c.scope.applies e cbId qId

/-- What the recorder counts as resident for a launch at `launch` on `(e, cbId, qId)` (the
interpreter's "resident" set, matching `interpose.m:residency()`): hooked calls applying to
`(e, cbId, qId)` that took effect before the launch. -/
def RecordedResident (calls : List ResCall) (e cbId qId launch r : Nat) : Prop :=
  ∃ c ∈ calls, c.hooked = true ∧ r ∈ c.res ∧ c.scope.applies e cbId qId ∧ c.n < launch

/-- The recorder's census and late-residency note describe `calls` (and A-RES). -/
structure Faithful (calls : List ResCall) (census : Option (Bool × List String)) (late : Bool)
    (e cbId qId launch : Nat) : Prop where
  words : ∀ c ∈ calls, c.res ≠ [] → hasResWord c.sel = true
  census : ∀ sels, census = some (true, sels) → ∀ c ∈ calls, c.hooked = false → c.sel ∈ sels
  late : late = false → ∀ c ∈ calls, c.hooked = true → c.scope.applies e cbId qId → c.n < launch

/-- **Complete residency information is exact**: every resource Metal made resident for the
launch (whether via encoder, command buffer, queue, or global residency set) is one the recorder
counted, so one it did not count was not resident. -/
theorem residency_complete {calls : List ResCall} {census : Option (Bool × List String)}
    {late : Bool} {e cbId qId launch r : Nat} (hw : resWhy census late = .complete)
    (hf : Faithful calls census late e cbId qId launch) (ht : TrulyResident calls e cbId qId r) :
    RecordedResident calls e cbId qId launch r := by
  obtain ⟨c, hc, hr, happ⟩ := ht
  unfold resWhy at hw
  split at hw
  · cases hw
  · cases hw
  rename_i sels
  split at hw
  · cases hw
  rename_i hany
  split at hw
  · cases hw
  rename_i hlate
  have hl : late = false := by simpa using hlate
  have hres : c.res ≠ [] := fun h => by rw [h] at hr; cases hr
  have hhook : c.hooked = true := by
    cases hh : c.hooked
    · have := hf.census sels rfl c hc hh
      exact absurd (List.any_eq_true.mpr ⟨c.sel, this, hf.words c hc hres⟩) hany
    · rfl
  exact ⟨c, hc, hhook, hr, happ, hf.late hl c hc hhook happ⟩

/-! ## API validation (`apicheck.check_validation`) -/

/-- `apicheck.VALIDATION`: curated message substring, finding kind. -/
def validation : List (String × String) :=
  [("The following Metal object is being destroyed while still required to be alive by the " ++
    "command buffer", "use-after-free"),
   ("): missing Buffer binding at index ", "gpu-validation")]

/-- The kind of a curated message. -/
def kindOf (m : String) : Option String :=
  (validation.find? fun e => isInfix e.1.toList m.toList).map Prod.snd

theorem kindOf_sound {m k : String} (h : kindOf m = some k) :
    ∃ p, (p, k) ∈ validation ∧ isInfix p.toList m.toList = true := by
  unfold kindOf at h
  cases hf : validation.find? (fun e => isInfix e.1.toList m.toList) with
  | none => rw [hf] at h; cases h
  | some e =>
    rw [hf] at h; simp at h; subst h
    exact ⟨e.1, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩

end AIRLean.ApiRules
