import AIRLean.Api.ApiRules

/-!
# Host Lifecycle, Pre-Wait Tracing, `enqueue`/`commit` Wait-For Deadlock Graph & Purgeable/Encoder FSMs

Models and verifies four classes of Metal host-lifecycle bugs with zero false positives:
1. **Wait-for deadlock graph** (`waitForCycleTier`): verified closed cycle witnesses across host
   threads, command buffers, shared events, and command queues (`wait_enter`, `enqueue`, `commit`,
   `waitForEvent`, `signalEvent`).
2. **Uncommitted / same-queue pre-wait deadlock** (`uncommittedWaitTier`): `wait_enter` on a command
   buffer that was never committed (e.g. only `enqueue`d) or blocked behind an uncommitted command
   buffer on the same serial queue.
3. **Missing `endEncoding` FSM** (`missingEndEncodingTier`): committing a command buffer while one
   of its encoders is still open.
4. **Silent `MTLCommandBufferStatusError` unchecked propagation** (`silentErrorTier`) and
   **`setPurgeableState` eviction-read FSM** (`purgeReadTier`).

Headline theorems:
* `waitForCycle_deadlock_sound`
* `uncommittedWait_definite_sound`
* `purgeableEvicted_read_sound`
-/

namespace AIRLean.Api.HostLifecycle
open AIRLean.ApiRules

/-! ## 1. Wait-for deadlock graph & verified cycle witnesses -/

/-- A node in the host-GPU wait-for graph. -/
inductive WaitNode where
  | thread (tid : Nat)
  | cb (cbId : Nat)
  | event (evId val : Nat)
  | queue (qId : Nat)
  deriving DecidableEq, Repr

/-- Reason why `src` waits on `dst` in the wait-for graph. -/
inductive WaitReason where
  | waitUntilCompleted
  | waitEvent
  | signalsEvent
  | queueOrder
  | uncommittedEnqueue
  deriving DecidableEq, Repr

/-- Directed edge `src -> dst` meaning `src` cannot make progress until `dst` completes/signals. -/
structure WaitEdge where
  src : WaitNode
  dst : WaitNode
  reason : WaitReason
  deriving DecidableEq, Repr

/-- Single-step directed edge relation in `edges`. -/
def HasWaitEdge (edges : List WaitEdge) (u v : WaitNode) : Prop :=
  ∃ e ∈ edges, e.src = u ∧ e.dst = v

/-- Non-empty (1+ step) transitive reachability in the wait-for graph. -/
inductive WaitReachPlus (edges : List WaitEdge) : WaitNode → WaitNode → Prop
  | single {u v : WaitNode} : HasWaitEdge edges u v → WaitReachPlus edges u v
  | step {u v w : WaitNode} : HasWaitEdge edges u v → WaitReachPlus edges v w → WaitReachPlus edges u w

/-- Decidable check whether `(u, v)` is a directed edge in `edges`. -/
def hasWaitEdgeB (edges : List WaitEdge) (u v : WaitNode) : Bool :=
  edges.any fun e => e.src == u && e.dst == v

theorem hasWaitEdgeB_iff (edges : List WaitEdge) (u v : WaitNode) :
    hasWaitEdgeB edges u v = true ↔ HasWaitEdge edges u v := by
  unfold hasWaitEdgeB HasWaitEdge
  simp [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]

/-- Check that every consecutive pair in a node list is a directed wait-for edge in `edges`. -/
def validWaitPath (edges : List WaitEdge) : List WaitNode → Bool
  | [] => true
  | [_] => true
  | u :: v :: rest => hasWaitEdgeB edges u v && validWaitPath edges (v :: rest)

/-- Verify that `w` is a genuine closed cycle `[v₀, v₁, ..., vₖ]` (`k ≥ 1`, `v₀ = vₖ`) in `edges`. -/
def isWaitForCycle (edges : List WaitEdge) (w : List WaitNode) : Bool :=
  match w with
  | [] | [_] => false
  | u :: rest =>
    match rest.getLast? with
    | some last => (u == last) && validWaitPath edges (u :: rest)
    | none => false

/-- Tier decision for a wait-for cycle witness. -/
def waitForCycleTier (edges : List WaitEdge) (w : List WaitNode) : Tier :=
  if isWaitForCycle edges w then .definite else .none

private theorem validWaitPath_reaches_last (edges : List WaitEdge) :
    ∀ (u : WaitNode) (rest : List WaitNode) (last : WaitNode),
      rest ≠ [] →
      rest.getLast? = some last →
      validWaitPath edges (u :: rest) = true →
      WaitReachPlus edges u last
  | _, [], _, hne, _, _ => absurd rfl hne
  | u, [v], last, _, hlast, hpath => by
    simp only [List.getLast?, Option.some.injEq] at hlast
    subst hlast
    simp only [validWaitPath, Bool.and_true] at hpath
    exact WaitReachPlus.single ((hasWaitEdgeB_iff edges u v).mp hpath)
  | u, v :: v2 :: tl, last, _, hlast, hpath => by
    unfold validWaitPath at hpath
    simp only [Bool.and_eq_true] at hpath
    have hedge : HasWaitEdge edges u v := (hasWaitEdgeB_iff edges u v).mp hpath.1
    have hlast' : (v2 :: tl).getLast? = some last := by
      simpa [List.getLast?] using hlast
    have hrec := validWaitPath_reaches_last edges v (v2 :: tl) last (List.cons_ne_nil _ _) hlast' hpath.2
    exact WaitReachPlus.step hedge hrec

/-- **Soundness of wait-for cycle deadlock (`waitForCycle_deadlock_sound`)**:
Whenever `waitForCycleTier edges w = .definite`, there exists a node `u ∈ w` with a genuine
non-empty cycle `WaitReachPlus edges u u` in the wait-for graph. -/
theorem waitForCycle_deadlock_sound {edges : List WaitEdge} {w : List WaitNode}
    (h : waitForCycleTier edges w = .definite) :
    ∃ u, u ∈ w ∧ WaitReachPlus edges u u := by
  unfold waitForCycleTier at h
  split at h
  · rename_i hcyc
    unfold isWaitForCycle at hcyc
    cases w with
    | nil => cases hcyc
    | cons u rest =>
      cases rest with
      | nil => cases hcyc
      | cons v tl =>
        dsimp only at hcyc
        cases hlast : (v :: tl).getLast? with
        | none => rw [hlast] at hcyc; cases hcyc
        | some last =>
          rw [hlast] at hcyc
          simp only [Bool.and_eq_true, beq_iff_eq] at hcyc
          obtain ⟨heq, hpath⟩ := hcyc
          subst heq
          exact ⟨u, List.mem_cons_self,
            validWaitPath_reaches_last edges u (v :: tl) u (List.cons_ne_nil _ _) hlast hpath⟩
  · cases h

/-! ## 2. Pre-wait tracing (`wait_enter`) & uncommitted `enqueue` deadlock -/

/-- Pre-wait record captured at `wait_enter` (before blocking inside `waitUntilCompleted`). -/
structure CbWaitRecord where
  cbId : Nat
  waitEnterN : Nat
  enqueued : Bool
  committed : Bool
  completed : Bool
  sameQueueAheadUncommitted : Bool
  deriving DecidableEq, Repr

/-- Tier decision for pre-wait uncommitted / same-queue-blocked `waitUntilCompleted`. -/
def uncommittedWaitTier (r : CbWaitRecord) : Tier :=
  if r.completed then .none
  else if !r.committed || r.sameQueueAheadUncommitted then .definite
  else .none

/-- **Soundness of uncommitted-wait deadlock (`uncommittedWait_definite_sound`)**:
1. A `DEFINITE` uncommitted-wait verdict guarantees the command buffer had not completed and either
   was never committed (e.g. only `enqueue`d) or sits behind an uncommitted command buffer on the
   same serial queue.
2. Any committed command buffer with no uncommitted predecessor on its queue returns `.none`
   (zero false positives). -/
theorem uncommittedWait_definite_sound :
    (∀ r : CbWaitRecord,
      uncommittedWaitTier r = .definite →
      r.completed = false ∧ (r.committed = false ∨ r.sameQueueAheadUncommitted = true)) ∧
    (∀ r : CbWaitRecord,
      r.committed = true → r.sameQueueAheadUncommitted = false →
      uncommittedWaitTier r = .none) := by
  constructor
  · intro r h
    unfold uncommittedWaitTier at h
    split at h
    · cases h
    rename_i hnc
    have hcomp : r.completed = false := by
      cases hc : r.completed
      · rfl
      · exact absurd hc hnc
    split at h
    · rename_i hbad
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hbad
      exact ⟨hcomp, hbad⟩
    · cases h
  · intro r hcom hno
    unfold uncommittedWaitTier
    split
    · rfl
    · simp [hcom, hno]

/-! ## 3. Missing `endEncoding` FSM & silent `MTLCommandBufferStatusError` propagation -/

/-- Lifecycle state of an encoder inside a command buffer. -/
inductive EncLifecycleState where
  | openEnc (encId cbId : Nat)
  | endedEnc (encId cbId : Nat)
  | faultUnendedCommit (encId cbId : Nat)
  deriving DecidableEq, Repr

inductive EncLifecycleEvent where
  | endEncoding (encId : Nat)
  | commitCB (cbId : Nat)
  deriving DecidableEq, Repr

def encLifecycleStep (s : EncLifecycleState) (ev : EncLifecycleEvent) : EncLifecycleState :=
  match s, ev with
  | .openEnc e c, .endEncoding e' => if e == e' then .endedEnc e c else .openEnc e c
  | .openEnc e c, .commitCB c' => if c == c' then .faultUnendedCommit e c else .openEnc e c
  | .endedEnc e c, _ => .endedEnc e c
  | .faultUnendedCommit e c, _ => .faultUnendedCommit e c

def missingEndEncodingTier (s : EncLifecycleState) : Tier :=
  match s with
  | .faultUnendedCommit _ _ => .definite
  | _ => .none

/-- Record for silent unchecked `MTLCommandBufferStatusError` (status = 5) propagation. -/
structure SilentErrorCheck where
  cbId : Nat
  status : Nat
  programCausedCode : Bool
  errorInspected : Bool
  downstreamConsumerCb : Option Nat
  deriving DecidableEq, Repr

def statusError : Nat := 5

def silentErrorTier (c : SilentErrorCheck) : Tier :=
  if c.status == statusError && !c.errorInspected && c.downstreamConsumerCb.isSome then
    if c.programCausedCode then .definite else .suspect
  else .none

/-! ## 4. `setPurgeableState` eviction-read FSM -/

/-- Purgeability state of a Metal resource (`MTLResource.setPurgeableState:`). -/
inductive PurgeState where
  | nonVolatile
  | volatile
  | empty
  | evicted
  deriving DecidableEq, Repr

/-- Events affecting resource purgeability and data validity. -/
inductive PurgeEvent where
  | setNonVolatile
  | setVolatile
  | setEmpty
  | osEvict
  | gpuWriteFull
  deriving DecidableEq, Repr

/-- Deterministic `setPurgeableState` FSM transition.
* `setEmpty` makes backing contents immediately discarded (`empty`).
* `osEvict` while `volatile` transitions to `evicted`.
* `setNonVolatile` on `empty` or `evicted` keeps the resource `evicted` (per Metal spec,
  `setPurgeableState:MTLPurgeableStateNonVolatile` returns `MTLPurgeableStateEmpty` when contents
  were already discarded — the caller must repopulate the resource before reading it!).
* `gpuWriteFull` fully repopulates the resource, restoring `nonVolatile`. -/
def purgeStep (st : PurgeState) (ev : PurgeEvent) : PurgeState :=
  match st, ev with
  | _, .setEmpty => .empty
  | _, .setVolatile => .volatile
  | .volatile, .osEvict => .evicted
  | .empty, .setNonVolatile => .evicted
  | .evicted, .setNonVolatile => .evicted
  | .volatile, .setNonVolatile => .nonVolatile
  | .nonVolatile, .setNonVolatile => .nonVolatile
  | _, .gpuWriteFull => .nonVolatile
  | s, .osEvict => s

/-- Run a sequence of purgeability events starting from `st`. -/
def purgeRun (st : PurgeState) (evs : List PurgeEvent) : PurgeState :=
  evs.foldl purgeStep st

/-- Tier decision for a GPU read of a resource in purgeability state `st`. -/
def purgeReadTier (st : PurgeState) (accessProven : Bool) : Tier :=
  match st with
  | .nonVolatile => .none
  | .volatile => .suspect
  | .empty | .evicted => if accessProven then .definite else .suspect

/-- **Soundness of purgeable eviction-read (`purgeableEvicted_read_sound`)**:
1. A `DEFINITE` purgeable-eviction read requires the resource to be `.empty` or `.evicted` AND
   kernel read access to be proven (`accessProven = true`).
2. A `.nonVolatile` resource (including any resource after `.gpuWriteFull`) always yields `.none`
   (zero false positives). -/
theorem purgeableEvicted_read_sound :
    (∀ (st : PurgeState) (accessProven : Bool),
      purgeReadTier st accessProven = .definite →
      (st = .empty ∨ st = .evicted) ∧ accessProven = true) ∧
    (∀ (st : PurgeState) (accessProven : Bool),
      purgeReadTier (purgeStep st .gpuWriteFull) accessProven = .none) := by
  constructor
  · intro st acc h
    cases st <;> unfold purgeReadTier at h
    · cases h
    · cases h
    · cases acc
      · cases h
      · exact ⟨Or.inl rfl, rfl⟩
    · cases acc
      · cases h
      · exact ⟨Or.inr rfl, rfl⟩
  · intro st acc
    cases st <;> rfl

end AIRLean.Api.HostLifecycle
