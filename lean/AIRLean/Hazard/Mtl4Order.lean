import AIRLean.Hazard.CmdOrderDefs
import AIRLean.Hazard.HeapAlias
import AIRLean.Hazard.HazardRules

/-!
# `MTL4MachineLearningCommandEncoder` Stage-Exact Ordering & Allocator Lifecycle FSM

Models stage-exact barriers (`stageML`, `stageDispatch`, `stageBlit`, `visDevice`),
`intermediatesHeap` aliasing (`HeapAlias.aliasOverlap_exact_sound`), and the
`MTL4CommandAllocator` lifecycle FSM.
-/

namespace AIRLean.Hazard.Mtl4Order
open AIRLean.CmdOrder AIRLean.HeapAlias AIRLean.HazardRules

structure Mtl4Op where
  n : Nat
  enc : Nat
  cb : Nat
  stage : Nat
  bufUid : Nat
  intermediatesRange : Option BufRange := none
  deriving DecidableEq, Repr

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

def Mtl4Barrier.visOk (br : Mtl4Barrier) : Bool := (br.vis &&& visDevice) != 0

def Mtl4Barrier.orders (br : Mtl4Barrier) (a b : Mtl4Op) : Bool :=
  br.visOk && (br.afterStages &&& a.stage) != 0 && (br.beforeStages &&& b.stage) != 0 &&
    decide (a.n < b.n) &&
    if !br.isQueueBarrier then
      a.enc == b.enc && br.enc == a.enc && decide (a.n < br.n) && decide (br.n < b.n)
    else
      a.enc != b.enc &&
        ((br.isProducer && br.enc == a.enc && decide (a.n < br.n)) ||
         (!br.isProducer && br.enc == b.enc && decide (br.n < b.n)))

def anyBarrierOrders (bars : List Mtl4Barrier) (a b : Mtl4Op) : Bool :=
  bars.any fun br => br.orders a b

/-- `some true` for exact `intermediatesHeap` overlap, `some false` for approximate, `none` for disjoint. -/
def intermediatesOverlap (a b : Mtl4Op) : Option Bool :=
  match a.intermediatesRange, b.intermediatesRange with
  | some ra, some rb => (aliasOverlap ra rb).map (·.exact)
  | _, _ => none

def mtl4OrderTier (bars : List Mtl4Barrier) (a b : Mtl4Op) (hasWrite : Bool) : Tier :=
  if !hasWrite || !decide (a.n < b.n) || anyBarrierOrders bars a b then .none
  else if a.bufUid != 0 && a.bufUid == b.bufUid then .definite
  else match intermediatesOverlap a b with
    | some true => .definite
    | some false => .suspect
    | none => .none

/-- **Stage-exact barrier soundness**. -/
theorem mtl4_stageBarrier_sound (br : Mtl4Barrier) (a b : Mtl4Op) :
    ((a.stage = stageML ∧ (br.afterStages &&& stageML) = 0) → br.orders a b = false) ∧
    ((b.stage = stageML ∧ (br.beforeStages &&& stageML) = 0) → br.orders a b = false) ∧
    (br.visOk = false → br.orders a b = false) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp_all [Mtl4Barrier.orders]

theorem mtl4_computeOnlyBarrier_misses_ml (br : Mtl4Barrier) (a b : Mtl4Op)
    (ha : br.afterStages = stageCompute) (hb : br.beforeStages = stageCompute)
    (hml : a.stage = stageML ∨ b.stage = stageML) : br.orders a b = false := by
  have hzero : (stageCompute &&& stageML) = 0 := by decide
  rcases hml with h1 | h2
  · exact (mtl4_stageBarrier_sound br a b).1 ⟨h1, by rw [ha, hzero]⟩
  · exact (mtl4_stageBarrier_sound br a b).2.1 ⟨h2, by rw [hb, hzero]⟩

/-- Exact `intermediatesHeap` aliasing soundness. -/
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
  split at h; · cases h
  rename_i hpre
  have hnoBar : anyBarrierOrders bars a b = false := by grind
  have hbufFalse : (a.bufUid != 0 && a.bufUid == b.bufUid) = false := by
    rcases hneBuf with h0 | hne
    · simp [h0]
    · simp [hne]
  simp only [hbufFalse, Bool.false_eq_true, ↓reduceIte, intermediatesOverlap] at h
  cases hra : a.intermediatesRange <;> cases hrb : b.intermediatesRange <;> simp only [hra, hrb] at h
  all_goals try cases h
  rename_i ra rb
  cases hov : aliasOverlap ra rb with
  | none => simp [hov] at h
  | some ov =>
    cases hex : ov.exact <;> simp [hov, hex] at h
    obtain ⟨_, b1, b2, hpb, hphys⟩ := aliasOverlap_exact_sound hov hex
    exact ⟨hnoBar, ra, rb, ov, b1, b2, rfl, rfl, hov, hex, hpb, fun k hk => (hphys k hk).1⟩

/-! ## `MTL4CommandAllocator` lifecycle FSM -/

inductive AllocState where
  | idle | recording (cbId : Nat) | ended (cbId : Nat) | committed (cbId : Nat)
  | resetWhileRecording (cbId : Nat) | preCommitReset (cbId : Nat)
  deriving DecidableEq, Repr

inductive AllocEvent where
  | beginCB (cbId : Nat) | endCB (cbId : Nat) | commitCB (cbId : Nat) | completeCB (cbId : Nat) | reset
  deriving DecidableEq, Repr

def allocStep (s : AllocState) (ev : AllocEvent) : AllocState :=
  match s, ev with
  | .idle, .beginCB c => .recording c
  | .recording c, .endCB c' => if c == c' then .ended c else .recording c
  | .recording c, .commitCB c' => if c == c' then .committed c else .recording c
  | .recording c, .reset => .resetWhileRecording c
  | .ended c, .commitCB c' => if c == c' then .committed c else .ended c
  | .ended c, .reset | .committed c, .reset => .preCommitReset c
  | .committed c, .completeCB c' => if c == c' then .idle else .committed c
  | st, _ => st

def allocRun (s : AllocState) (evs : List AllocEvent) : AllocState := evs.foldl allocStep s

def AllocState.isFault : AllocState → Bool
  | .resetWhileRecording _ | .preCommitReset _ => true
  | _ => false

def allocFaultTier (s : AllocState) : Tier := if s.isFault then .definite else .none

private theorem allocStep_nonFault {s : AllocState} {ev : AllocEvent}
    (hnf : s.isFault = false) (hne : ev ≠ .reset) : (allocStep s ev).isFault = false := by
  cases s <;> cases ev <;> simp only [allocStep] <;> (try split) <;> first | rfl | exact absurd rfl hne | simp_all [AllocState.isFault]

/-- **Soundness of `MTL4CommandAllocator` lifecycle FSM**. -/
theorem mtl4_allocator_fsm_sound :
    (∀ (s : AllocState) (evs : List AllocEvent),
      s.isFault = false → allocFaultTier (allocRun s evs) = .definite → AllocEvent.reset ∈ evs) ∧
    (∀ (c : Nat),
      allocFaultTier (allocRun .idle
        [.beginCB c, .endCB c, .commitCB c, .completeCB c, .reset]) = .none) := by
  refine ⟨fun s evs hnf hdef => ?_, fun c => by simp [allocRun, allocStep, allocFaultTier, AllocState.isFault]⟩
  have hf : (List.foldl allocStep s evs).isFault = true := by unfold allocFaultTier allocRun at hdef; grind
  clear hdef
  induction evs generalizing s with
  | nil => simp [hnf] at hf
  | cons ev rest ih =>
    by_cases hev : ev = .reset
    · subst hev; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (allocStep s ev) (allocStep_nonFault hnf hev) (by simpa using hf))

end AIRLean.Hazard.Mtl4Order
