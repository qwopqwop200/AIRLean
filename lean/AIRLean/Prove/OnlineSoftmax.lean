import AIRLean.Prove.RealBridge
import AIRLean.Prove.LoopSummary

namespace AIRLean.Prove.OnlineSoftmax
open AIRLean.Prove.RealBridge AIRLean.Prove.LoopSummary

def osMax (a b : Rat) : Rat := if a ≤ b then b else a
theorem osMax_assoc (a b c : Rat) : osMax (osMax a b) c = osMax a (osMax b c) := by unfold osMax; grind

inductive OSState where
  | empty | active (m : Rat) (l : Rat) (o : Rat)
  deriving Repr, BEq, DecidableEq, Inhabited

def osEmpty : OSState := .empty
def osSingle (score val : Rat) : OSState := .active score 1 val

def osMerge (env : ExpEnv) : OSState → OSState → OSState
  | .empty, s2 => s2
  | s1, .empty => s1
  | .active m1 l1 o1, .active m2 l2 o2 =>
    let m' := osMax m1 m2; let sc1 := env.expFn (m1 - m'); let sc2 := env.expFn (m2 - m')
    .active m' (sc1 * l1 + sc2 * l2) (sc1 * o1 + sc2 * o2)

def osOutput : OSState → Rat | .empty => 0 | .active _ l o => o / l

theorem osMerge_empty_left (env : ExpEnv) (s : OSState) : osMerge env osEmpty s = s := by cases s <;> rfl
theorem osMerge_empty_right (env : ExpEnv) (s : OSState) : osMerge env s osEmpty = s := by cases s <;> rfl

private theorem exp_rescale_collapse (env : ExpEnv) (a b c : Rat) : env.expFn (b - c) * env.expFn (a - b) = env.expFn (a - c) := by
  rw [← env.exp_add]; congr 1; grind

theorem osMerge_assoc (env : ExpEnv) (s1 s2 s3 : OSState) :
    osMerge env (osMerge env s1 s2) s3 = osMerge env s1 (osMerge env s2 s3) := by
  cases s1 with
  | empty => simp [osMerge]
  | active m1 l1 o1 => cases s2 with
    | empty => simp [osMerge]
    | active m2 l2 o2 => cases s3 with
      | empty => simp [osMerge]
      | active m3 l3 o3 =>
        simp only [osMerge]
        have hm := osMax_assoc m1 m2 m3
        generalize osMax m1 m2 = m12 at hm ⊢; generalize osMax m2 m3 = m23 at hm ⊢; generalize osMax m12 m3 = M at hm ⊢
        rw [← hm]
        have h1 := exp_rescale_collapse env m1 m12 M; have h2a := exp_rescale_collapse env m2 m12 M
        have h2b := exp_rescale_collapse env m2 m23 M; have h3 := exp_rescale_collapse env m3 m23 M
        congr 1 <;> (
          have hl : ∀ x y z : Rat, env.expFn (m12 - M) * (env.expFn (m1 - m12) * x + env.expFn (m2 - m12) * y) + env.expFn (m3 - M) * z =
            env.expFn (m1 - M) * x + env.expFn (m23 - M) * (env.expFn (m2 - m23) * y + env.expFn (m3 - m23) * z) := fun x y z => by
            calc _ = (env.expFn (m12 - M) * env.expFn (m1 - m12)) * x + (env.expFn (m12 - M) * env.expFn (m2 - m12)) * y + env.expFn (m3 - M) * z := by grind
              _ = env.expFn (m1 - M) * x + (env.expFn (m23 - M) * env.expFn (m2 - m23)) * y + (env.expFn (m23 - M) * env.expFn (m3 - m23)) * z := by rw [h1, h2a, h2b, h3]
              _ = _ := by grind
          exact hl _ _ _)

def runSinglePass (env : ExpEnv) (kvs : List (Rat × Rat)) : OSState :=
  kvs.foldl (fun acc kv => osMerge env acc (osSingle kv.1 kv.2)) osEmpty
def runSplitKv (env : ExpEnv) (tiles : List (List (Rat × Rat))) : OSState :=
  tiles.foldl (fun acc tile => osMerge env acc (runSinglePass env tile)) osEmpty

private theorem foldl_osMerge_shift (env : ExpEnv) (kvs : List (Rat × Rat)) :
    ∀ init : OSState, kvs.foldl (fun acc kv => osMerge env acc (osSingle kv.1 kv.2)) init = osMerge env init (runSinglePass env kvs) := by
  induction kvs with
  | nil => intro _; simp [runSinglePass, osMerge_empty_right]
  | cons kv _ ih => intro init; simp only [runSinglePass, List.foldl_cons]; rw [ih, ih (osMerge env osEmpty _), osMerge_empty_left, osMerge_assoc]

theorem runSinglePass_append (env : ExpEnv) (a b : List (Rat × Rat)) :
    runSinglePass env (a ++ b) = osMerge env (runSinglePass env a) (runSinglePass env b) := by
  unfold runSinglePass; rw [List.foldl_append]; exact foldl_osMerge_shift env b _

theorem splitKv_state_equiv_singlePass (env : ExpEnv) (tiles : List (List (Rat × Rat))) :
    runSplitKv env tiles = runSinglePass env tiles.flatten := by
  suffices h : ∀ (ts : List (List (Rat × Rat))) (init : OSState),
      ts.foldl (fun acc tile => osMerge env acc (runSinglePass env tile)) init = osMerge env init (runSinglePass env ts.flatten) by
    simpa [runSplitKv, osMerge_empty_left] using h tiles osEmpty
  intro ts; induction ts with
  | nil => intro _; simp [runSinglePass, osMerge_empty_right]
  | cons _ _ ih => intro _; simp only [List.foldl_cons, List.flatten_cons]; rw [ih, runSinglePass_append, osMerge_assoc]

theorem splitKv_equiv_singlePass (env : ExpEnv) (tiles : List (List (Rat × Rat))) :
    osOutput (runSplitKv env tiles) = osOutput (runSinglePass env tiles.flatten) := by rw [splitKv_state_equiv_singlePass]

def globalMax : List (Rat × Rat) → Option Rat
  | [] => none
  | (s, _) :: rest => match globalMax rest with | none => some s | some m => some (osMax s m)

def twoPassDenom (env : ExpEnv) (M : Rat) : List (Rat × Rat) → Rat
  | [] => 0 | (s, _) :: rest => env.expFn (s - M) + twoPassDenom env M rest
def twoPassNum (env : ExpEnv) (M : Rat) : List (Rat × Rat) → Rat
  | [] => 0 | (s, v) :: rest => env.expFn (s - M) * v + twoPassNum env M rest
def twoPassState (env : ExpEnv) (kvs : List (Rat × Rat)) : OSState :=
  match globalMax kvs with | none => .empty | some M => .active M (twoPassDenom env M kvs) (twoPassNum env M kvs)

private theorem twoPassDenom_rescale (env : ExpEnv) (M M' : Rat) : ∀ kvs : List (Rat × Rat),
    env.expFn (M - M') * twoPassDenom env M kvs = twoPassDenom env M' kvs
  | [] => by simp [twoPassDenom]
  | (s, _) :: rest => by
    simp only [twoPassDenom]
    rw [show env.expFn (M - M') * (env.expFn (s - M) + twoPassDenom env M rest) = env.expFn (M - M') * env.expFn (s - M) + env.expFn (M - M') * twoPassDenom env M rest by grind,
      exp_rescale_collapse, twoPassDenom_rescale env M M' rest]

private theorem twoPassNum_rescale (env : ExpEnv) (M M' : Rat) : ∀ kvs : List (Rat × Rat),
    env.expFn (M - M') * twoPassNum env M kvs = twoPassNum env M' kvs
  | [] => by simp [twoPassNum]
  | (s, v) :: rest => by
    simp only [twoPassNum]
    rw [show env.expFn (M - M') * (env.expFn (s - M) * v + twoPassNum env M rest) = (env.expFn (M - M') * env.expFn (s - M)) * v + env.expFn (M - M') * twoPassNum env M rest by grind,
      exp_rescale_collapse, twoPassNum_rescale env M M' rest]

theorem runSinglePass_eq_twoPass (env : ExpEnv) (kvs : List (Rat × Rat)) : runSinglePass env kvs = twoPassState env kvs := by
  induction kvs with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨s, v⟩
    rw [show runSinglePass env ((s, v) :: rest) = osMerge env (osSingle s v) (runSinglePass env rest) by
        rw [show (s, v) :: rest = [(s, v)] ++ rest from rfl, runSinglePass_append]; simp [runSinglePass, osMerge_empty_left],
      ih]; unfold twoPassState
    cases hgm : globalMax rest with
    | none =>
      have hnil : rest = [] := by
        cases rest with | nil => rfl | cons _ xs => simp only [globalMax] at hgm; cases hgx : globalMax xs <;> (rw [hgx] at hgm; cases hgm)
      subst hnil; simp only [globalMax, osMerge, osSingle, twoPassDenom, twoPassNum]
      rw [show s - s = 0 by grind, env.exp_zero]; congr 1 <;> grind
    | some m =>
      simp only [globalMax, hgm, osMerge, osSingle, twoPassDenom, twoPassNum]; generalize osMax s m = M
      rw [twoPassDenom_rescale env m M rest, twoPassNum_rescale env m M rest]; congr 1 <;> grind

structure KStagePipeline (stages depth : Nat) (T Acc : Type) where
  slots : Nat → Option T
  acc : Acc
  epoch : Nat
  nextConsume : Nat
  nextPrefetch : Nat

def KStagePipeline.getSlot {stages depth : Nat} {T Acc : Type} (st : KStagePipeline stages depth T Acc) (s : Nat) : Option T := st.slots (s % stages)
def KStagePipeline.setSlot {stages depth : Nat} {T Acc : Type} (st : KStagePipeline stages depth T Acc) (s : Nat) (v : T) : KStagePipeline stages depth T Acc :=
  { st with slots := fun idx => if idx = s % stages then some v else st.slots idx }

def kStageInit (stages depth : Nat) {T Acc : Type} (init : Acc) : KStagePipeline stages depth T Acc :=
  { slots := fun _ => none, acc := init, epoch := 0, nextConsume := 0, nextPrefetch := 0 }

def kStagePrologue (stages depth : Nat) {T Acc : Type} (loadTile : Nat → T) (init : Acc) : Nat → KStagePipeline stages depth T Acc
  | 0 => kStageInit stages depth init
  | k + 1 => let prev := kStagePrologue stages depth loadTile init k; { prev.setSlot k (loadTile k) with epoch := prev.epoch + 1, nextPrefetch := k + 1 }

def kStageSteadyStep (stages depth : Nat) {T Acc : Type} (loadTile : Nat → T) (consume : Acc → T → Acc)
    (st : KStagePipeline stages depth T Acc) (i : Nat) : KStagePipeline stages depth T Acc :=
  let acc' := match st.getSlot i with | some t => consume st.acc t | none => st.acc
  { st.setSlot (i + depth) (loadTile (i + depth)) with acc := acc', epoch := st.epoch + 1, nextConsume := i + 1, nextPrefetch := i + depth + 1 }

def kStageSteadyStepRev (stages depth : Nat) {T Acc : Type} (loadTile : Nat → T) (consume : Acc → T → Acc)
    (st : KStagePipeline stages depth T Acc) (i : Nat) : KStagePipeline stages depth T Acc :=
  let st' := st.setSlot (i + depth) (loadTile (i + depth))
  let acc' := match st'.getSlot i with | some t => consume st'.acc t | none => st'.acc
  { st' with acc := acc', epoch := st.epoch + 1, nextConsume := i + 1, nextPrefetch := i + depth + 1 }

def kStageSteadyLoop (stages depth : Nat) {T Acc : Type} (loadTile : Nat → T) (consume : Acc → T → Acc)
    (st : KStagePipeline stages depth T Acc) : Nat → KStagePipeline stages depth T Acc
  | 0 => st | m + 1 => kStageSteadyStep stages depth loadTile consume (kStageSteadyLoop stages depth loadTile consume st m) m

def kStageEpilogue (stages depth : Nat) {T Acc : Type} (consume : Acc → T → Acc) (st : KStagePipeline stages depth T Acc) (start : Nat) :
    Nat → KStagePipeline stages depth T Acc
  | 0 => st
  | c + 1 =>
    let prev := kStageEpilogue stages depth consume st start c; let idx := start + c
    let acc' := match prev.getSlot idx with | some t => consume prev.acc t | none => prev.acc
    { prev with acc := acc', epoch := prev.epoch + 1, nextConsume := idx + 1 }

def runKStage (stages depth : Nat) {T Acc : Type} (loadTile : Nat → T) (consume : Acc → T → Acc) (init : Acc) (n : Nat) :
    KStagePipeline stages depth T Acc :=
  let pCount := min n depth; let steadySteps := n - pCount
  kStageEpilogue stages depth consume (kStageSteadyLoop stages depth loadTile consume (kStagePrologue stages depth loadTile init pCount) steadySteps) steadySteps pCount

theorem kStage_inflight_disjoint {stages a b : Nat} (hlt : a < b) (hdist : b - a < stages) : a % stages ≠ b % stages := by
  intro heq; have := Nat.div_add_mod a stages; have hb := Nat.div_add_mod b stages
  by_cases hgt : b / stages > a / stages
  · have hmul := Nat.mul_le_mul_left stages (by omega : a / stages + 1 ≤ b / stages); rw [Nat.mul_add, Nat.mul_one] at hmul; omega
  · by_cases heqDiv : b / stages = a / stages
    · rw [heqDiv, ← heq] at hb; omega
    · have hmul := Nat.mul_le_mul_left stages (by omega : b / stages + 1 ≤ a / stages); rw [Nat.mul_add, Nat.mul_one] at hmul; omega

theorem kStage_slot_disjoint {stages depth : Nat} (hDepthPos : 0 < depth) (hDepthLt : depth < stages) (i : Nat) :
    i % stages ≠ (i + depth) % stages := kStage_inflight_disjoint (by omega) (by omega)

theorem kStage_getSlot_setSlot_same {stages depth : Nat} {T Acc : Type} (st : KStagePipeline stages depth T Acc) (s : Nat) (v : T) :
    (st.setSlot s v).getSlot s = some v := by simp [KStagePipeline.getSlot, KStagePipeline.setSlot]

theorem kStage_getSlot_setSlot_ne {stages depth : Nat} {T Acc : Type} (st : KStagePipeline stages depth T Acc)
    {s1 s2 : Nat} (hne : s1 % stages ≠ s2 % stages) (v : T) : (st.setSlot s2 v).getSlot s1 = st.getSlot s1 := by
  simp [KStagePipeline.getSlot, KStagePipeline.setSlot, hne]

theorem kStage_steadyStep_comm {stages depth : Nat} {T Acc : Type} (hDepthPos : 0 < depth) (hDepthLt : depth < stages)
    (loadTile : Nat → T) (consume : Acc → T → Acc) (st : KStagePipeline stages depth T Acc) (i : Nat) :
    kStageSteadyStep stages depth loadTile consume st i = kStageSteadyStepRev stages depth loadTile consume st i := by
  unfold kStageSteadyStep kStageSteadyStepRev; dsimp only
  rw [kStage_getSlot_setSlot_ne st (kStage_slot_disjoint hDepthPos hDepthLt i)]; rfl

private theorem kStagePrologue_invariant {stages depth : Nat} {T Acc : Type} (loadTile : Nat → T) (init : Acc) (count : Nat) (hLe : count ≤ stages) :
    let st := kStagePrologue stages depth loadTile init count; st.acc = init ∧ (∀ j, j < count → st.getSlot j = some (loadTile j)) := by
  induction count with
  | zero => exact ⟨rfl, fun _ hj => by omega⟩
  | succ k ih =>
    obtain ⟨hacc, hslots⟩ := ih (by omega); dsimp only [kStagePrologue]; refine ⟨hacc, fun j hj => ?_⟩
    by_cases heq : j = k
    · subst heq; exact kStage_getSlot_setSlot_same _ j (loadTile j)
    · change ((kStagePrologue stages depth loadTile init k).setSlot k (loadTile k)).getSlot j = some (loadTile j)
      rw [kStage_getSlot_setSlot_ne _ (kStage_inflight_disjoint (by omega) (by omega))]; exact hslots j (by omega)

private theorem kStageSteadyLoop_invariant {stages depth : Nat} {T Acc : Type} (hDepthPos : 0 < depth) (hDepthLt : depth < stages)
    (loadTile : Nat → T) (consume : Acc → T → Acc) (init : Acc) (k : Nat) :
    let st := kStageSteadyLoop stages depth loadTile consume (kStagePrologue stages depth loadTile init depth) k
    st.acc = runSequential loadTile consume init k ∧ (∀ j, k ≤ j → j < k + depth → st.getSlot j = some (loadTile j)) := by
  induction k with
  | zero => obtain ⟨hacc, hslots⟩ := kStagePrologue_invariant (stages := stages) (depth := depth) loadTile init depth (by omega); exact ⟨hacc, fun j _ hj => hslots j (by omega)⟩
  | succ k ih =>
    obtain ⟨hacc, hslots⟩ := ih; dsimp only [kStageSteadyLoop, kStageSteadyStep]
    refine ⟨by rw [hslots k (Nat.le_refl k) (by omega), hacc]; rfl, fun j hjLo hjHi => ?_⟩
    by_cases heq : j = k + depth
    · subst heq; exact kStage_getSlot_setSlot_same _ (k + depth) (loadTile (k + depth))
    · change ((kStageSteadyLoop stages depth loadTile consume (kStagePrologue stages depth loadTile init depth) k).setSlot (k + depth) (loadTile (k + depth))).getSlot j = some (loadTile j)
      rw [kStage_getSlot_setSlot_ne _ (kStage_inflight_disjoint (by omega) (by omega))]; exact hslots j (by omega) (by omega)

private theorem kStageEpilogue_slots {stages depth : Nat} {T Acc : Type} (consume : Acc → T → Acc) (st : KStagePipeline stages depth T Acc) (start c : Nat) :
    (kStageEpilogue stages depth consume st start c).slots = st.slots := by
  induction c with | zero => rfl | succ _ ih => exact ih

private theorem kStageEpilogue_acc {stages depth : Nat} {T Acc : Type} (loadTile : Nat → T) (consume : Acc → T → Acc) (init : Acc)
    (st : KStagePipeline stages depth T Acc) (start count : Nat) (hacc : st.acc = runSequential loadTile consume init start)
    (hslots : ∀ j, start ≤ j → j < start + count → st.getSlot j = some (loadTile j)) :
    (kStageEpilogue stages depth consume st start count).acc = runSequential loadTile consume init (start + count) := by
  induction count with
  | zero => exact hacc
  | succ c ih =>
    have hprev := ih (fun j hj1 hj2 => hslots j hj1 (by omega)); dsimp only [kStageEpilogue]
    have hget : (kStageEpilogue stages depth consume st start c).getSlot (start + c) = some (loadTile (start + c)) := by
      unfold KStagePipeline.getSlot; rw [kStageEpilogue_slots]; exact hslots (start + c) (by omega) (by omega)
    rw [hget, hprev, show start + (c + 1) = (start + c) + 1 by omega]; rfl

theorem kStage_equiv_unpipelined {stages depth : Nat} {T Acc : Type} (hDepthPos : 0 < depth) (hDepthLt : depth < stages)
    (loadTile : Nat → T) (consume : Acc → T → Acc) (init : Acc) (n : Nat) :
    (runKStage stages depth loadTile consume init n).acc = runSequential loadTile consume init n := by
  unfold runKStage; dsimp only; by_cases hge : depth ≤ n
  · rw [Nat.min_eq_right hge]
    obtain ⟨hacc, hslots⟩ := kStageSteadyLoop_invariant (stages := stages) (depth := depth) hDepthPos hDepthLt loadTile consume init (n - depth)
    simpa [show (n - depth) + depth = n by omega] using kStageEpilogue_acc loadTile consume init _ (n - depth) depth hacc hslots
  · rw [Nat.min_eq_left (by omega), Nat.sub_self]; simp only [kStageSteadyLoop]
    obtain ⟨hacc, hslots⟩ := kStagePrologue_invariant (stages := stages) (depth := depth) loadTile init n (by omega)
    simpa using kStageEpilogue_acc loadTile consume init _ 0 n hacc (fun j _ hj => hslots j (by omega))

end AIRLean.Prove.OnlineSoftmax
