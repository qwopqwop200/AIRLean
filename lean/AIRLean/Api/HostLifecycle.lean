import AIRLean.Api.ApiRules

/-!
# Host Lifecycle, Pre-Wait Tracing, `enqueue`/`commit` Wait-For Deadlock Graph & Purgeable/Encoder FSMs (`AIRLean.Api.HostLifecycle`)
-/

namespace AIRLean.Api.HostLifecycle
open AIRLean.ApiRules

/-! ## 1. Wait-for deadlock graph & verified cycle witnesses -/

inductive WaitNode where
  | thread (tid : Nat) | cb (cbId : Nat) | event (evId val : Nat) | queue (qId : Nat)
  deriving DecidableEq, Repr

inductive WaitReason where
  | waitUntilCompleted | waitEvent | signalsEvent | queueOrder | uncommittedEnqueue
  deriving DecidableEq, Repr

structure WaitEdge where
  src : WaitNode
  dst : WaitNode
  reason : WaitReason
  deriving DecidableEq, Repr

def HasWaitEdge (edges : List WaitEdge) (u v : WaitNode) : Prop :=
  ∃ e ∈ edges, e.src = u ∧ e.dst = v

inductive WaitReachPlus (edges : List WaitEdge) : WaitNode → WaitNode → Prop
  | single {u v : WaitNode} : HasWaitEdge edges u v → WaitReachPlus edges u v
  | step {u v w : WaitNode} : HasWaitEdge edges u v → WaitReachPlus edges v w → WaitReachPlus edges u w

def hasWaitEdgeB (edges : List WaitEdge) (u v : WaitNode) : Bool :=
  edges.any fun e => e.src == u && e.dst == v

theorem hasWaitEdgeB_iff (edges : List WaitEdge) (u v : WaitNode) :
    hasWaitEdgeB edges u v = true ↔ HasWaitEdge edges u v := by
  simp [hasWaitEdgeB, HasWaitEdge]

def validWaitPath (edges : List WaitEdge) : List WaitNode → Bool
  | [] | [_] => true
  | u :: v :: rest => hasWaitEdgeB edges u v && validWaitPath edges (v :: rest)

def isWaitForCycle (edges : List WaitEdge) : List WaitNode → Bool
  | [] | [_] => false
  | u :: rest => match rest.getLast? with | some last => (u == last) && validWaitPath edges (u :: rest) | none => false

def waitForCycleTier (edges : List WaitEdge) (w : List WaitNode) : Tier :=
  if isWaitForCycle edges w then .definite else .none

private theorem validWaitPath_reaches_last (edges : List WaitEdge) :
    ∀ (u : WaitNode) (rest : List WaitNode) (last : WaitNode),
      rest ≠ [] → rest.getLast? = some last → validWaitPath edges (u :: rest) = true →
      WaitReachPlus edges u last
  | _, [], _, hne, _, _ => absurd rfl hne
  | u, [v], last, _, hlast, hpath => by
    simp_all [validWaitPath, hasWaitEdgeB_iff]; exact .single hpath
  | u, v :: v2 :: tl, last, _, hlast, hpath => by
    unfold validWaitPath at hpath; simp only [Bool.and_eq_true] at hpath
    exact .step ((hasWaitEdgeB_iff edges u v).mp hpath.1)
      (validWaitPath_reaches_last edges v (v2 :: tl) last (List.cons_ne_nil _ _)
        (by simpa [List.getLast?] using hlast) hpath.2)

theorem waitForCycle_deadlock_sound {edges : List WaitEdge} {w : List WaitNode}
    (h : waitForCycleTier edges w = .definite) : ∃ u, u ∈ w ∧ WaitReachPlus edges u u := by
  unfold waitForCycleTier at h; split at h
  · rename_i hcyc
    match w with
    | [] | [_] => cases hcyc
    | u :: v :: tl =>
      unfold isWaitForCycle at hcyc; dsimp only at hcyc
      cases hlast : (v :: tl).getLast? with
      | none => simp [hlast] at hcyc
      | some last =>
        simp only [hlast, Bool.and_eq_true, beq_iff_eq] at hcyc
        obtain ⟨rfl, hpath⟩ := hcyc
        exact ⟨u, .head _, validWaitPath_reaches_last edges u (v :: tl) u (List.cons_ne_nil _ _) hlast hpath⟩
  · cases h

/-! ## 2. Pre-wait tracing (`wait_enter`) & uncommitted `enqueue` deadlock -/

structure CbWaitRecord where
  cbId : Nat
  waitEnterN : Nat
  enqueued : Bool
  committed : Bool
  completed : Bool
  sameQueueAheadUncommitted : Bool
  deriving DecidableEq, Repr

def uncommittedWaitTier (r : CbWaitRecord) : Tier :=
  if r.completed then .none else if !r.committed || r.sameQueueAheadUncommitted then .definite else .none

theorem uncommittedWait_definite_sound :
    (∀ r : CbWaitRecord, uncommittedWaitTier r = .definite →
      r.completed = false ∧ (r.committed = false ∨ r.sameQueueAheadUncommitted = true)) ∧
    (∀ r : CbWaitRecord, r.committed = true → r.sameQueueAheadUncommitted = false →
      uncommittedWaitTier r = .none) := by
  constructor <;> intro r <;> unfold uncommittedWaitTier <;>
    cases r.completed <;> cases r.committed <;> cases r.sameQueueAheadUncommitted <;> simp

/-! ## 3. Missing `endEncoding` FSM & silent `MTLCommandBufferStatusError` propagation -/

inductive EncLifecycleState where
  | openEnc (encId cbId : Nat) | endedEnc (encId cbId : Nat) | faultUnendedCommit (encId cbId : Nat)
  deriving DecidableEq, Repr

inductive EncLifecycleEvent where
  | endEncoding (encId : Nat) | commitCB (cbId : Nat)
  deriving DecidableEq, Repr

def encLifecycleStep : EncLifecycleState → EncLifecycleEvent → EncLifecycleState
  | .openEnc e c, .endEncoding e' => if e == e' then .endedEnc e c else .openEnc e c
  | .openEnc e c, .commitCB c' => if c == c' then .faultUnendedCommit e c else .openEnc e c
  | s, _ => s

def missingEndEncodingTier : EncLifecycleState → Tier
  | .faultUnendedCommit _ _ => .definite
  | _ => .none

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

inductive PurgeState where
  | nonVolatile | volatile | empty | evicted
  deriving DecidableEq, Repr

inductive PurgeEvent where
  | setNonVolatile | setVolatile | setEmpty | osEvict | gpuWriteFull
  deriving DecidableEq, Repr

def purgeStep : PurgeState → PurgeEvent → PurgeState
  | _, .setEmpty => .empty
  | _, .setVolatile => .volatile
  | .volatile, .osEvict => .evicted
  | .empty, .setNonVolatile | .evicted, .setNonVolatile => .evicted
  | .volatile, .setNonVolatile | .nonVolatile, .setNonVolatile | _, .gpuWriteFull => .nonVolatile
  | s, .osEvict => s

def purgeRun (st : PurgeState) (evs : List PurgeEvent) : PurgeState := evs.foldl purgeStep st

def purgeReadTier (st : PurgeState) (accessProven : Bool) : Tier :=
  match st with
  | .nonVolatile => .none
  | .volatile => .suspect
  | .empty | .evicted => if accessProven then .definite else .suspect

theorem purgeableEvicted_read_sound :
    (∀ (st : PurgeState) (accessProven : Bool),
      purgeReadTier st accessProven = .definite → (st = .empty ∨ st = .evicted) ∧ accessProven = true) ∧
    (∀ (st : PurgeState) (accessProven : Bool),
      purgeReadTier (purgeStep st .gpuWriteFull) accessProven = .none) := by
  constructor <;> intro st acc <;> cases st <;> cases acc <;> simp [purgeReadTier, purgeStep]

end AIRLean.Api.HostLifecycle
