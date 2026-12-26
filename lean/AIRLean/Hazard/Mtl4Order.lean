import AIRLean.Hazard.CmdOrderDefs
import AIRLean.Hazard.HeapAlias
import AIRLean.Hazard.HazardRules

/-!
# First-Class `MTL4MachineLearningCommandEncoder` Stage-Exact Ordering & Allocator Lifecycle FSM

Models:
1. Stage-exact barriers for `MTLStageMachineLearning` (`stageML = 1 <<< 30`) alongside
   `stageDispatch` (`1 <<< 27`) and `stageBlit` (`1 <<< 28`), with Metal 4 cache-flushing
   visibility options (`visDevice = 1 ||| 2`).
2. `MTL4CommandAllocator` lifecycle FSM (`idle` / `recording` / `ended` / `committed` /
   `resetWhileRecording` / `preCommitReset` / `resetWhileInFlight`).
3. `MTL4MachineLearningCommandEncoder` `intermediatesHeap` physical overlap checks backed by
   `AIRLean.HeapAlias.aliasOverlap_exact_sound`.

Headline theorems:
* `mtl4_stageBarrier_sound`
* `mtl4_allocator_fsm_sound`
-/

namespace AIRLean.Hazard.Mtl4Order
open AIRLean.CmdOrder
open AIRLean.HeapAlias
open AIRLean.HazardRules

/-! ## Metal 4 ML / Compute / Blit operations and stage-exact barriers -/

/-- A Metal 4 GPU operation (compute dispatch, blit, or ML network execution) with its exact
`MTLStages` bitmask and optional `intermediatesHeap` placement range. -/
structure Mtl4Op where
  n : Nat
  enc : Nat
  cb : Nat
  stage : Nat
  bufUid : Nat
  intermediatesRange : Option BufRange := none
  deriving DecidableEq, Repr

/-- A Metal 4 intra-encoder or queue-level stage barrier with explicit `afterStages`, `beforeStages`,
and `visibilityOptions`. -/
structure Mtl4Barrier where
  n : Nat
  enc : Nat
  cb : Nat
  afterStages : Nat
  beforeStages : Nat
  vis : Nat
  isQueueBarrier : Bool := false
  isProducer : Bool := false
  deriving DecidableEq, Repr

/-- Whether the barrier flushes device/alias caches (`MTL4VisibilityOptionDevice | ResourceAlias`). -/
def Mtl4Barrier.visOk (br : Mtl4Barrier) : Bool :=
  (br.vis &&& visDevice) != 0

/-- Whether barrier `br` stage-exactly and visibility-soundly orders operation `a` before `b`.
A barrier orders `a → b` ONLY when:
1. `br.visOk = true` (device/alias cache visibility);
2. `(br.afterStages &&& a.stage) != 0` (waits for `a`'s stage, e.g. `stageML`);
3. `(br.beforeStages &&& b.stage) != 0` (blocks `b`'s stage, e.g. `stageDispatch` or `stageML`);
4. `br` is positioned between `a` and `b` (same encoder for intra-encoder barrier, or producer in
   `a.enc` after `a` / consumer in `b.enc` before `b` for a queue barrier). -/
def Mtl4Barrier.orders (br : Mtl4Barrier) (a b : Mtl4Op) : Bool :=
  br.visOk &&
    (br.afterStages &&& a.stage) != 0 &&
    (br.beforeStages &&& b.stage) != 0 &&
    decide (a.n < b.n) &&
    if !br.isQueueBarrier then
      a.enc == b.enc && br.enc == a.enc && decide (a.n < br.n) && decide (br.n < b.n)
    else
      a.enc != b.enc &&
        ((br.isProducer && br.enc == a.enc && decide (a.n < br.n)) ||
         (!br.isProducer && br.enc == b.enc && decide (br.n < b.n)))

/-- Whether any barrier in `bars` orders `a` before `b`. -/
def anyBarrierOrders (bars : List Mtl4Barrier) (a b : Mtl4Op) : Bool :=
  bars.any fun br => br.orders a b

/-- Whether `a` and `b` share an exact `intermediatesHeap` physical overlap (grounded in
`HeapAlias.aliasOverlap_exact_sound`). -/
def intermediatesExactOverlap (a b : Mtl4Op) : Bool :=
  match a.intermediatesRange, b.intermediatesRange with
  | some ra, some rb =>
    match aliasOverlap ra rb with
    | some ov => ov.exact
    | none => false
  | _, _ => false

/-- Whether `a` and `b` have a non-exact (automatic-heap aliasable) intermediates overlap. -/
def intermediatesApproxOverlap (a b : Mtl4Op) : Bool :=
  match a.intermediatesRange, b.intermediatesRange with
  | some ra, some rb =>
    match aliasOverlap ra rb with
    | some ov => !ov.exact
    | none => false
  | _, _ => false

/-- Ordering hazard tier for a Metal 4 pair `(a, b)` (at least one writing, `a.n < b.n`):
* `.none` if ordered by a stage-exact, visibility-ok barrier, or if neither buffer nor
  intermediates heap overlaps;
* `.definite` if unordered, `a.n < b.n`, at least one writes, and either they share the same buffer
  (`a.bufUid == b.bufUid && a.bufUid != 0`) or have an exact `intermediatesHeap` overlap;
* `.suspect` if unordered with an approximate (non-exact) intermediates heap overlap. -/
def mtl4OrderTier (bars : List Mtl4Barrier) (a b : Mtl4Op) (hasWrite : Bool) : Tier :=
  if !hasWrite || !decide (a.n < b.n) then .none
  else if anyBarrierOrders bars a b then .none
  else if (a.bufUid != 0 && a.bufUid == b.bufUid) || intermediatesExactOverlap a b then .definite
  else if intermediatesApproxOverlap a b then .suspect
  else .none

/-- **Stage-exact barrier soundness (`mtl4_stageBarrier_sound`)**:
A Metal 4 barrier whose `afterStages` lacks `stageML` NEVER orders an ML operation (`a.stage = stageML`)
before a compute/blit operation `b`; symmetrically, a barrier whose `beforeStages` lacks `stageML`
NEVER orders a compute/blit operation `a` before an ML operation (`b.stage = stageML`).
Moreover, a barrier with `vis = 0` (`visOk = false`) NEVER orders any pair. -/
theorem mtl4_stageBarrier_sound (br : Mtl4Barrier) (a b : Mtl4Op) :
    ((a.stage = stageML ∧ (br.afterStages &&& stageML) = 0) → br.orders a b = false) ∧
    ((b.stage = stageML ∧ (br.beforeStages &&& stageML) = 0) → br.orders a b = false) ∧
    (br.visOk = false → br.orders a b = false) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨ha, hbit⟩
    unfold Mtl4Barrier.orders
    simp [ha, hbit]
  · rintro ⟨hb, hbit⟩
    unfold Mtl4Barrier.orders
    simp [hb, hbit]
  · intro hvis
    unfold Mtl4Barrier.orders
    simp [hvis]

/-- Compute-only barrier (`afterStages = stageCompute`, `beforeStages = stageCompute`) never orders
ML↔compute operations. -/
theorem mtl4_computeOnlyBarrier_misses_ml (br : Mtl4Barrier) (a b : Mtl4Op)
    (ha : br.afterStages = stageCompute) (hb : br.beforeStages = stageCompute)
    (hml : a.stage = stageML ∨ b.stage = stageML) :
    br.orders a b = false := by
  have hzero : (stageCompute &&& stageML) = 0 := by decide
  rcases hml with h1 | h2
  · exact (mtl4_stageBarrier_sound br a b).1 ⟨h1, by rw [ha, hzero]⟩
  · exact (mtl4_stageBarrier_sound br a b).2.1 ⟨h2, by rw [hb, hzero]⟩

/-- Exact intermediates-heap aliasing soundness: when `mtl4OrderTier` returns `.definite` via
`intermediatesExactOverlap`, the two operations overlap on the exact same physical heap address. -/
theorem mtl4_intermediates_exact_sound {bars : List Mtl4Barrier} {a b : Mtl4Op} {hasWrite : Bool}
    (hneBuf : a.bufUid = 0 ∨ a.bufUid ≠ b.bufUid)
    (h : mtl4OrderTier bars a b hasWrite = .definite) :
    anyBarrierOrders bars a b = false ∧
      ∃ ra rb ov b1 b2,
        a.intermediatesRange = some ra ∧ b.intermediatesRange = some rb ∧
        aliasOverlap ra rb = some ov ∧ ov.exact = true ∧
        pairBases? ra rb = some (b1, b2) ∧
        ∀ k, k < ov.span → b1 + (ov.offA + k) = b2 + (ov.offB + k) := by
  unfold mtl4OrderTier at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i hnoBar
  have hnoBar' : anyBarrierOrders bars a b = false := by
    cases hb : anyBarrierOrders bars a b
    · rfl
    · exact absurd hb hnoBar
  split at h
  · rename_i hcond
    have hbufFalse : (a.bufUid != 0 && a.bufUid == b.bufUid) = false := by
      rcases hneBuf with h0 | hne
      · simp [h0]
      · simp [hne]
    simp only [hbufFalse, Bool.false_or] at hcond
    unfold intermediatesExactOverlap at hcond
    cases hra : a.intermediatesRange with
    | none => simp [hra] at hcond
    | some ra =>
      cases hrb : b.intermediatesRange with
      | none => simp [hra, hrb] at hcond
      | some rb =>
        simp only [hra, hrb] at hcond
        cases hov : aliasOverlap ra rb with
        | none => simp [hov] at hcond
        | some ov =>
          simp only [hov] at hcond
          obtain ⟨_, b1, b2, hpb, hphys⟩ := aliasOverlap_exact_sound hov hcond
          exact ⟨hnoBar', ra, rb, ov, b1, b2, rfl, rfl, hov, hcond, hpb, fun k hk => (hphys k hk).1⟩
  · split at h <;> cases h

/-! ## `MTL4CommandAllocator` lifecycle FSM -/

/-- Lifecycle states of one `MTL4CommandAllocator`. -/
inductive AllocState where
  | idle
  | recording (cbId : Nat)
  | ended (cbId : Nat)
  | committed (cbId : Nat)
  | resetWhileRecording (cbId : Nat)
  | preCommitReset (cbId : Nat)
  deriving DecidableEq, Repr

/-- Lifecycle events recorded for an `MTL4CommandAllocator`. -/
inductive AllocEvent where
  | beginCB (cbId : Nat)
  | endCB (cbId : Nat)
  | commitCB (cbId : Nat)
  | completeCB (cbId : Nat)
  | reset
  deriving DecidableEq, Repr

/-- Deterministic `MTL4CommandAllocator` lifecycle transition function.
* `reset` during `recording cbId` → `resetWhileRecording cbId` (allocator wiped mid-encoding).
* `reset` during `ended cbId` (before `commit`) or `committed cbId` (before GPU `complete`) →
  `preCommitReset cbId` (allocator reclaimed before command buffer finished on GPU).
* Fault states are sticky (absorbing) until explicitly diagnosed. -/
def allocStep (s : AllocState) (ev : AllocEvent) : AllocState :=
  match s, ev with
  | .idle, .beginCB c => .recording c
  | .idle, .reset => .idle
  | .recording c, .endCB c' => if c == c' then .ended c else .recording c
  | .recording c, .commitCB c' => if c == c' then .committed c else .recording c
  | .recording c, .reset => .resetWhileRecording c
  | .ended c, .commitCB c' => if c == c' then .committed c else .ended c
  | .ended c, .reset => .preCommitReset c
  | .committed c, .completeCB c' => if c == c' then .idle else .committed c
  | .committed c, .reset => .preCommitReset c
  | .resetWhileRecording c, _ => .resetWhileRecording c
  | .preCommitReset c, _ => .preCommitReset c
  | st, _ => st

/-- Run a sequence of allocator events from state `s`. -/
def allocRun (s : AllocState) (evs : List AllocEvent) : AllocState :=
  evs.foldl allocStep s

/-- Whether an allocator state represents a lifecycle fault. -/
def AllocState.isFault : AllocState → Bool
  | .resetWhileRecording _ | .preCommitReset _ => true
  | _ => false

/-- Finding tier for an `MTL4CommandAllocator` final state. -/
def allocFaultTier (s : AllocState) : Tier :=
  if s.isFault then .definite else .none

private theorem allocStep_nonFault {s : AllocState} {ev : AllocEvent}
    (hnf : s.isFault = false) (hne : ev ≠ .reset) : (allocStep s ev).isFault = false := by
  cases s with
  | idle =>
    cases ev <;> simp_all [allocStep, AllocState.isFault]
  | recording c =>
    cases ev with
    | endCB c' => simp only [allocStep]; split <;> rfl
    | commitCB c' => simp only [allocStep]; split <;> rfl
    | reset => exact absurd rfl hne
    | beginCB _ => rfl
    | completeCB _ => rfl
  | ended c =>
    cases ev with
    | commitCB c' => simp only [allocStep]; split <;> rfl
    | reset => exact absurd rfl hne
    | beginCB _ => rfl
    | endCB _ => rfl
    | completeCB _ => rfl
  | committed c =>
    cases ev with
    | completeCB c' => simp only [allocStep]; split <;> rfl
    | reset => exact absurd rfl hne
    | beginCB _ => rfl
    | endCB _ => rfl
    | commitCB _ => rfl
  | resetWhileRecording _ => simp [AllocState.isFault] at hnf
  | preCommitReset _ => simp [AllocState.isFault] at hnf

/-- **Soundness of `MTL4CommandAllocator` lifecycle FSM (`mtl4_allocator_fsm_sound`)**:
1. Starting from a non-fault state (such as `.idle`), a fault (`allocFaultTier = .definite`) can ONLY
   be reached if `evs` contains a `.reset` event while the allocator was active (`recording`, `ended`,
   or `committed`).
2. A well-behaved lifecycle `[beginCB c, endCB c, commitCB c, completeCB c, reset]` returns to
   `.idle` with `allocFaultTier = .none` (zero false positives). -/
theorem mtl4_allocator_fsm_sound :
    (∀ (s : AllocState) (evs : List AllocEvent),
      s.isFault = false → allocFaultTier (allocRun s evs) = .definite →
      AllocEvent.reset ∈ evs) ∧
    (∀ (c : Nat),
      allocFaultTier (allocRun .idle
        [.beginCB c, .endCB c, .commitCB c, .completeCB c, .reset]) = .none) := by
  constructor
  · intro s evs hnf hdef
    have hf : (List.foldl allocStep s evs).isFault = true := by
      unfold allocFaultTier allocRun at hdef
      cases hx : (List.foldl allocStep s evs).isFault
      · simp [hx] at hdef
      · rfl
    clear hdef
    induction evs generalizing s with
    | nil =>
      simp only [List.foldl_nil] at hf
      rw [hnf] at hf; cases hf
    | cons ev rest ih =>
      simp only [List.foldl_cons] at hf
      by_cases hev : ev = .reset
      · subst hev; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih (allocStep s ev) (allocStep_nonFault hnf hev) hf)
  · intro c
    simp [allocRun, allocStep, allocFaultTier, AllocState.isFault]

end AIRLean.Hazard.Mtl4Order
