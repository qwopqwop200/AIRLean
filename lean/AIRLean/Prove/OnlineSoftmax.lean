import AIRLean.Prove.RealBridge
import AIRLean.Prove.LoopSummary

/-!
# Verified Online-Softmax / Split-KV Monoid & Generalized `k`-Stage Software Pipeline (`AIRLean.Prove.OnlineSoftmax`)

Two core formalizations for FlashAttention / Split-KV attention and multi-stage Apple Silicon
software-pipelined tile loops:

1. **Online-Softmax / Split-KV Monoid (`OSState`, `osEmpty`, `osMerge`)**:
   * Parameterized over `RealBridge.ExpEnv` (any additive-to-multiplicative exponential
     homomorphism `expFn : (Rat, +, 0) → (Rat, *, 1)` — **zero new axioms!**).
   * Proves the exact monoid laws `osMerge_empty_left`, `osMerge_empty_right`, `osMerge_assoc`,
     and `splitKv_equiv_singlePass` (splitting the KV sequence at arbitrary tile boundaries
     produces the exact same normalized attention output as a single pass, and equals exact
     two-pass softmax `runSinglePass_eq_twoPass`).

2. **Generalized `k`-Stage Software Pipeline (`KStagePipeline stages depth`)**:
   * Generalizes `LoopSummary`'s 2-slot ping-pong (`slots = 2`, `depth = 1`) to arbitrary
     ring-buffer sizes `stages ≥ 2` and prefetch depths `0 < depth < stages`.
   * Models prologue (`min n depth` prefetches — `depth` prefetches when `n ≥ depth`),
     steady state (`n - depth` overlapped consumer/producer epochs), and epilogue (`depth` drains).
   * Proves `kStage_slot_disjoint`, `kStage_inflight_disjoint`, `kStage_steadyStep_comm`,
     and `kStage_equiv_unpipelined` for ALL trip counts `n : Nat`.
-/

namespace AIRLean.Prove.OnlineSoftmax

open AIRLean.Prove.RealBridge
open AIRLean.Prove.LoopSummary

/-! ## Part 1: Online-Softmax / Split-KV Monoid over `RealBridge.ExpEnv` -/

/-- Exact total maximum on `Rat`. -/
def osMax (a b : Rat) : Rat :=
  if a ≤ b then b else a

theorem osMax_assoc (a b c : Rat) : osMax (osMax a b) c = osMax a (osMax b c) := by
  unfold osMax
  grind

/-- Online-softmax accumulator state: either empty (`-∞`, representing 0 processed KV tokens)
or active `(m, l, o)` where `m` is the running maximum logit, `l = ∑ exp(s_i - m)` is the
unnormalized denominator, and `o = ∑ exp(s_i - m) * v_i` is the unnormalized numerator. -/
inductive OSState where
  | empty
  | active (m : Rat) (l : Rat) (o : Rat)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Identity element of the online-softmax monoid (empty KV tile). -/
def osEmpty : OSState := .empty

/-- Singleton KV token state `(score, value)`: since `exp(score - score) = exp(0) = 1`,
`m = score`, `l = 1`, `o = value`. -/
def osSingle (score val : Rat) : OSState := .active score 1 val

/-- Associative online-softmax / Split-KV merge operator parameterized over an abstract
exponential homomorphism `env : RealBridge.ExpEnv` (zero real-analysis axioms!). -/
def osMerge (env : ExpEnv) : OSState → OSState → OSState
  | .empty, s2 => s2
  | s1, .empty => s1
  | .active m1 l1 o1, .active m2 l2 o2 =>
    let m' := osMax m1 m2
    let sc1 := env.expFn (m1 - m')
    let sc2 := env.expFn (m2 - m')
    .active m' (sc1 * l1 + sc2 * l2) (sc1 * o1 + sc2 * o2)

/-- Final normalized attention output `o / l` (0 for empty KV sequence). -/
def osOutput : OSState → Rat
  | .empty => 0
  | .active _ l o => o / l

/-- Left identity of `osMerge`. -/
theorem osMerge_empty_left (env : ExpEnv) (s : OSState) :
    osMerge env osEmpty s = s := by
  cases s <;> rfl

/-- Right identity of `osMerge`. -/
theorem osMerge_empty_right (env : ExpEnv) (s : OSState) :
    osMerge env s osEmpty = s := by
  cases s <;> rfl

/-- Helper: collapsing two consecutive exponential rescalings `exp(m12 - m123) * exp(m1 - m12) = exp(m1 - m123)`. -/
private theorem exp_rescale_collapse (env : ExpEnv) (a b c : Rat) :
    env.expFn (b - c) * env.expFn (a - b) = env.expFn (a - c) := by
  rw [← env.exp_add]
  congr 1
  grind

/-- **Associativity of `osMerge`**: merging online-softmax states in any parenthesization
(serial FlashAttention tiles, Split-KV tree reduction, or warp/threadgroup merge) produces the
exact same `(m, l, o)` state under every abstract `ExpEnv`. -/
theorem osMerge_assoc (env : ExpEnv) (s1 s2 s3 : OSState) :
    osMerge env (osMerge env s1 s2) s3 = osMerge env s1 (osMerge env s2 s3) := by
  cases s1 with
  | empty => simp [osMerge]
  | active m1 l1 o1 =>
    cases s2 with
    | empty => simp [osMerge]
    | active m2 l2 o2 =>
      cases s3 with
      | empty => simp [osMerge]
      | active m3 l3 o3 =>
        simp only [osMerge]
        have hm : osMax (osMax m1 m2) m3 = osMax m1 (osMax m2 m3) := osMax_assoc m1 m2 m3
        generalize h12 : osMax m1 m2 = m12 at hm ⊢
        generalize h23 : osMax m2 m3 = m23 at hm ⊢
        generalize hM : osMax m12 m3 = M at hm ⊢
        rw [← hm]
        have h1 : env.expFn (m12 - M) * env.expFn (m1 - m12) = env.expFn (m1 - M) :=
          exp_rescale_collapse env m1 m12 M
        have h2a : env.expFn (m12 - M) * env.expFn (m2 - m12) = env.expFn (m2 - M) :=
          exp_rescale_collapse env m2 m12 M
        have h2b : env.expFn (m23 - M) * env.expFn (m2 - m23) = env.expFn (m2 - M) :=
          exp_rescale_collapse env m2 m23 M
        have h3 : env.expFn (m23 - M) * env.expFn (m3 - m23) = env.expFn (m3 - M) :=
          exp_rescale_collapse env m3 m23 M
        congr 1
        · calc
            env.expFn (m12 - M) * (env.expFn (m1 - m12) * l1 + env.expFn (m2 - m12) * l2) +
                env.expFn (m3 - M) * l3
              = (env.expFn (m12 - M) * env.expFn (m1 - m12)) * l1 +
                (env.expFn (m12 - M) * env.expFn (m2 - m12)) * l2 +
                env.expFn (m3 - M) * l3 := by grind
            _ = env.expFn (m1 - M) * l1 + env.expFn (m2 - M) * l2 + env.expFn (m3 - M) * l3 := by
                rw [h1, h2a]
            _ = env.expFn (m1 - M) * l1 +
                (env.expFn (m23 - M) * env.expFn (m2 - m23)) * l2 +
                (env.expFn (m23 - M) * env.expFn (m3 - m23)) * l3 := by
                rw [h2b, h3]
            _ = env.expFn (m1 - M) * l1 +
                env.expFn (m23 - M) * (env.expFn (m2 - m23) * l2 + env.expFn (m3 - m23) * l3) := by
                grind
        · calc
            env.expFn (m12 - M) * (env.expFn (m1 - m12) * o1 + env.expFn (m2 - m12) * o2) +
                env.expFn (m3 - M) * o3
              = (env.expFn (m12 - M) * env.expFn (m1 - m12)) * o1 +
                (env.expFn (m12 - M) * env.expFn (m2 - m12)) * o2 +
                env.expFn (m3 - M) * o3 := by grind
            _ = env.expFn (m1 - M) * o1 + env.expFn (m2 - M) * o2 + env.expFn (m3 - M) * o3 := by
                rw [h1, h2a]
            _ = env.expFn (m1 - M) * o1 +
                (env.expFn (m23 - M) * env.expFn (m2 - m23)) * o2 +
                (env.expFn (m23 - M) * env.expFn (m3 - m23)) * o3 := by
                rw [h2b, h3]
            _ = env.expFn (m1 - M) * o1 +
                env.expFn (m23 - M) * (env.expFn (m2 - m23) * o2 + env.expFn (m3 - m23) * o3) := by
                grind

/-- Single-pass streaming online softmax over a flat KV sequence `[(score_0, val_0), ...]`. -/
def runSinglePass (env : ExpEnv) (kvs : List (Rat × Rat)) : OSState :=
  kvs.foldl (fun acc kv => osMerge env acc (osSingle kv.1 kv.2)) osEmpty

/-- Split-KV tiled execution: independently computes each tile's `OSState` and merges tile
summaries across arbitrary tile boundaries. -/
def runSplitKv (env : ExpEnv) (tiles : List (List (Rat × Rat))) : OSState :=
  tiles.foldl (fun acc tile => osMerge env acc (runSinglePass env tile)) osEmpty

private theorem foldl_osMerge_shift (env : ExpEnv) (kvs : List (Rat × Rat)) :
    ∀ (init : OSState),
      kvs.foldl (fun acc kv => osMerge env acc (osSingle kv.1 kv.2)) init =
        osMerge env init (runSinglePass env kvs) := by
  induction kvs with
  | nil =>
    intro init
    simp [runSinglePass, osMerge_empty_right]
  | cons kv rest ih =>
    intro init
    simp only [runSinglePass, List.foldl_cons]
    rw [ih (osMerge env init (osSingle kv.1 kv.2)), ih (osMerge env osEmpty (osSingle kv.1 kv.2))]
    rw [osMerge_empty_left, osMerge_assoc]

/-- Splitting a KV sequence at any boundary `a ++ b` equals merging the two halves. -/
theorem runSinglePass_append (env : ExpEnv) (a b : List (Rat × Rat)) :
    runSinglePass env (a ++ b) = osMerge env (runSinglePass env a) (runSinglePass env b) := by
  unfold runSinglePass
  rw [List.foldl_append]
  exact foldl_osMerge_shift env b _

/-- Split-KV state equality across arbitrary multi-tile partitions `tiles`. -/
theorem splitKv_state_equiv_singlePass (env : ExpEnv) (tiles : List (List (Rat × Rat))) :
    runSplitKv env tiles = runSinglePass env tiles.flatten := by
  suffices h : ∀ (ts : List (List (Rat × Rat))) (init : OSState),
      ts.foldl (fun acc tile => osMerge env acc (runSinglePass env tile)) init =
        osMerge env init (runSinglePass env ts.flatten) by
    simpa [runSplitKv, osMerge_empty_left] using h tiles osEmpty
  intro ts
  induction ts with
  | nil =>
    intro init
    simp [runSinglePass, osMerge_empty_right]
  | cons t rest ih =>
    intro init
    simp only [List.foldl_cons, List.flatten_cons]
    rw [ih, runSinglePass_append, osMerge_assoc]

/-- **Split-KV equivalence (`splitKv_equiv_singlePass`)**: splitting the KV sequence at ANY
arbitrary tile boundaries (uniform, uneven, or with empty tiles) produces the exact same
normalized attention output as single-pass online softmax under every `ExpEnv`. -/
theorem splitKv_equiv_singlePass (env : ExpEnv) (tiles : List (List (Rat × Rat))) :
    osOutput (runSplitKv env tiles) = osOutput (runSinglePass env tiles.flatten) := by
  rw [splitKv_state_equiv_singlePass]

/-- Exact 2-pass reference softmax over a KV list: pass 1 finds the global max `M`, pass 2
accumulates `L = ∑ exp(s_i - M)` and `O = ∑ exp(s_i - M) * v_i`. -/
def globalMax : List (Rat × Rat) → Option Rat
  | [] => none
  | (s, _) :: rest =>
    match globalMax rest with
    | none => some s
    | some m => some (osMax s m)

def twoPassDenom (env : ExpEnv) (M : Rat) : List (Rat × Rat) → Rat
  | [] => 0
  | (s, _) :: rest => env.expFn (s - M) + twoPassDenom env M rest

def twoPassNum (env : ExpEnv) (M : Rat) : List (Rat × Rat) → Rat
  | [] => 0
  | (s, v) :: rest => env.expFn (s - M) * v + twoPassNum env M rest

def twoPassState (env : ExpEnv) (kvs : List (Rat × Rat)) : OSState :=
  match globalMax kvs with
  | none => .empty
  | some M => .active M (twoPassDenom env M kvs) (twoPassNum env M kvs)

private theorem twoPassDenom_rescale (env : ExpEnv) (M M' : Rat) (kvs : List (Rat × Rat)) :
    env.expFn (M - M') * twoPassDenom env M kvs = twoPassDenom env M' kvs := by
  induction kvs with
  | nil => simp [twoPassDenom]
  | cons kv rest ih =>
    rcases kv with ⟨s, v⟩
    simp only [twoPassDenom]
    have hmul : env.expFn (M - M') * (env.expFn (s - M) + twoPassDenom env M rest) =
        env.expFn (M - M') * env.expFn (s - M) + env.expFn (M - M') * twoPassDenom env M rest := by
      grind
    rw [hmul, exp_rescale_collapse, ih]

private theorem twoPassNum_rescale (env : ExpEnv) (M M' : Rat) (kvs : List (Rat × Rat)) :
    env.expFn (M - M') * twoPassNum env M kvs = twoPassNum env M' kvs := by
  induction kvs with
  | nil => simp [twoPassNum]
  | cons kv rest ih =>
    rcases kv with ⟨s, v⟩
    simp only [twoPassNum]
    have hmul : env.expFn (M - M') * (env.expFn (s - M) * v + twoPassNum env M rest) =
        (env.expFn (M - M') * env.expFn (s - M)) * v + env.expFn (M - M') * twoPassNum env M rest := by
      grind
    rw [hmul, exp_rescale_collapse, ih]

/-- **Online-softmax equals 2-pass exact softmax**: single-pass streaming `runSinglePass` produces
the exact same `(M, L, O)` state as 2-pass global-max softmax for every KV list. -/
theorem runSinglePass_eq_twoPass (env : ExpEnv) (kvs : List (Rat × Rat)) :
    runSinglePass env kvs = twoPassState env kvs := by
  induction kvs with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨s, v⟩
    have hsplit : runSinglePass env ((s, v) :: rest) =
        osMerge env (osSingle s v) (runSinglePass env rest) := by
      have hcons : (s, v) :: rest = [(s, v)] ++ rest := rfl
      rw [hcons, runSinglePass_append]
      simp [runSinglePass, osMerge_empty_left]
    rw [hsplit, ih]
    unfold twoPassState
    cases hgm : globalMax rest with
    | none =>
      have hnil : rest = [] := by
        cases rest with
        | nil => rfl
        | cons x xs =>
          simp only [globalMax] at hgm
          cases hgx : globalMax xs with
          | none => rw [hgx] at hgm; cases hgm
          | some _ => rw [hgx] at hgm; cases hgm
      subst hnil
      simp only [globalMax, osMerge, osSingle, twoPassDenom, twoPassNum]
      have hsub : s - s = 0 := by grind
      rw [hsub, env.exp_zero]
      congr 1 <;> grind
    | some m =>
      simp only [globalMax, hgm, osMerge, osSingle, twoPassDenom, twoPassNum]
      generalize hM : osMax s m = M
      have hd := twoPassDenom_rescale env m M rest
      have hn := twoPassNum_rescale env m M rest
      rw [hd, hn]
      congr 1 <;> grind

/-! ## Part 2: Generalized `k`-Stage Software Pipeline (`KStagePipeline stages depth`) -/

/-- Ring-buffered `k`-stage software pipeline with `stages` threadgroup staging slots and
prefetch depth `depth` (`0 < depth < stages`). Generalizes `LoopSummary.PingPongState`
(`stages = 2`, `depth = 1`) to arbitrary `k ≥ 2` staging slots (e.g., 3-stage / 4-stage
pipelined GEMM & FlashAttention loops). -/
structure KStagePipeline (stages depth : Nat) (T Acc : Type) where
  slots : Nat → Option T
  acc : Acc
  epoch : Nat
  nextConsume : Nat
  nextPrefetch : Nat

/-- Read staging slot `s % stages`. -/
def KStagePipeline.getSlot {stages depth : Nat} {T Acc : Type}
    (st : KStagePipeline stages depth T Acc) (s : Nat) : Option T :=
  st.slots (s % stages)

/-- Write staging slot `s % stages`. -/
def KStagePipeline.setSlot {stages depth : Nat} {T Acc : Type}
    (st : KStagePipeline stages depth T Acc) (s : Nat) (v : T) :
    KStagePipeline stages depth T Acc :=
  { st with slots := fun idx => if idx = s % stages then some v else st.slots idx }

/-- Empty initial `k`-stage pipeline state. -/
def kStageInit (stages depth : Nat) {T Acc : Type} (init : Acc) :
    KStagePipeline stages depth T Acc :=
  { slots := fun _ => none
    acc := init
    epoch := 0
    nextConsume := 0
    nextPrefetch := 0 }

/-- Prologue: prefetch `count` initial tiles `0, 1, ..., count - 1` (for `n ≥ depth`, `count = depth`)
into ring-buffer slots `0 % stages, ..., (count - 1) % stages`. -/
def kStagePrologue (stages depth : Nat) {T Acc : Type} (loadTile : Nat → T)
    (init : Acc) : Nat → KStagePipeline stages depth T Acc
  | 0 => kStageInit stages depth init
  | k + 1 =>
    let prev := kStagePrologue stages depth loadTile init k
    let st' := prev.setSlot k (loadTile k)
    { st' with epoch := prev.epoch + 1, nextPrefetch := k + 1 }

/-- One steady-state overlapped epoch `i`:
* consumer reads tile `i` from slot `i % stages` and folds it into `acc`,
* producer prefetches tile `i + depth` into slot `(i + depth) % stages`,
* barrier advances `epoch`. -/
def kStageSteadyStep (stages depth : Nat) {T Acc : Type}
    (loadTile : Nat → T) (consume : Acc → T → Acc)
    (st : KStagePipeline stages depth T Acc) (i : Nat) :
    KStagePipeline stages depth T Acc :=
  let acc' := match st.getSlot i with
    | some t => consume st.acc t
    | none => st.acc
  let st' := st.setSlot (i + depth) (loadTile (i + depth))
  { st' with
    acc := acc'
    epoch := st.epoch + 1
    nextConsume := i + 1
    nextPrefetch := i + depth + 1 }

/-- Same steady-state epoch `i` with producer prefetch executed BEFORE consumer compute,
to certify intra-epoch race freedom for arbitrary `0 < depth < stages`. -/
def kStageSteadyStepRev (stages depth : Nat) {T Acc : Type}
    (loadTile : Nat → T) (consume : Acc → T → Acc)
    (st : KStagePipeline stages depth T Acc) (i : Nat) :
    KStagePipeline stages depth T Acc :=
  let st' := st.setSlot (i + depth) (loadTile (i + depth))
  let acc' := match st'.getSlot i with
    | some t => consume st'.acc t
    | none => st'.acc
  { st' with
    acc := acc'
    epoch := st.epoch + 1
    nextConsume := i + 1
    nextPrefetch := i + depth + 1 }

/-- Execute `m` steady-state overlapped epochs `0, 1, ..., m - 1` (`m = n - depth` when `n ≥ depth`). -/
def kStageSteadyLoop (stages depth : Nat) {T Acc : Type}
    (loadTile : Nat → T) (consume : Acc → T → Acc)
    (st : KStagePipeline stages depth T Acc) : Nat → KStagePipeline stages depth T Acc
  | 0 => st
  | m + 1 =>
    kStageSteadyStep stages depth loadTile consume
      (kStageSteadyLoop stages depth loadTile consume st m) m

/-- Epilogue: drain `count` remaining prefetched tiles `start, start + 1, ..., start + count - 1`
(`count = depth` when `n ≥ depth`) from slots `j % stages` without further prefetching. -/
def kStageEpilogue (stages depth : Nat) {T Acc : Type}
    (consume : Acc → T → Acc) (st : KStagePipeline stages depth T Acc)
    (start : Nat) : Nat → KStagePipeline stages depth T Acc
  | 0 => st
  | c + 1 =>
    let prev := kStageEpilogue stages depth consume st start c
    let idx := start + c
    let acc' := match prev.getSlot idx with
      | some t => consume prev.acc t
      | none => prev.acc
    { prev with acc := acc', epoch := prev.epoch + 1, nextConsume := idx + 1 }

/-- Complete `k`-stage software pipeline (`prologue + steadyState(n - depth) + epilogue(depth)`)
handling ALL trip counts `n : Nat` (both `n < depth` and `n ≥ depth`). -/
def runKStage (stages depth : Nat) {T Acc : Type}
    (loadTile : Nat → T) (consume : Acc → T → Acc) (init : Acc) (n : Nat) :
    KStagePipeline stages depth T Acc :=
  let pCount := min n depth
  let steadySteps := n - pCount
  let st0 := kStagePrologue stages depth loadTile init pCount
  let st1 := kStageSteadyLoop stages depth loadTile consume st0 steadySteps
  kStageEpilogue stages depth consume st1 steadySteps pCount

/-! ### `k`-stage pipeline disjointness, race-freedom & equivalence theorems -/

/-- Any two tile indices whose positive distance is strictly less than `stages` map to distinct
ring-buffer slots modulo `stages`. -/
theorem kStage_inflight_disjoint {stages a b : Nat} (hlt : a < b) (hdist : b - a < stages) :
    a % stages ≠ b % stages := by
  intro heq
  have hpos : 0 < stages := by omega
  have ha := Nat.div_add_mod a stages
  have hb := Nat.div_add_mod b stages
  have hq : b / stages > a / stages → stages * (b / stages) ≥ stages * (a / stages) + stages := by
    intro hgt
    have hle : a / stages + 1 ≤ b / stages := hgt
    have hmul := Nat.mul_le_mul_left stages hle
    rw [Nat.mul_add, Nat.mul_one] at hmul
    exact hmul
  by_cases hgt : b / stages > a / stages
  · have := hq hgt
    omega
  · by_cases heqDiv : b / stages = a / stages
    · rw [heqDiv, ← heq] at hb
      omega
    · have hle : b / stages + 1 ≤ a / stages := by omega
      have hmul := Nat.mul_le_mul_left stages hle
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega

/-- **Slot disjointness (`kStage_slot_disjoint`)**: for any `0 < depth < stages` and every epoch
`i : Nat`, consumer read slot `i % stages` and producer prefetch write slot `(i + depth) % stages`
are strictly distinct. -/
theorem kStage_slot_disjoint {stages depth : Nat} (hDepthPos : 0 < depth) (hDepthLt : depth < stages)
    (i : Nat) :
    i % stages ≠ (i + depth) % stages :=
  kStage_inflight_disjoint (by omega) (by omega)

theorem kStage_getSlot_setSlot_same {stages depth : Nat} {T Acc : Type}
    (st : KStagePipeline stages depth T Acc) (s : Nat) (v : T) :
    (st.setSlot s v).getSlot s = some v := by
  simp [KStagePipeline.getSlot, KStagePipeline.setSlot]

theorem kStage_getSlot_setSlot_ne {stages depth : Nat} {T Acc : Type}
    (st : KStagePipeline stages depth T Acc) {s1 s2 : Nat} (hne : s1 % stages ≠ s2 % stages)
    (v : T) :
    (st.setSlot s2 v).getSlot s1 = st.getSlot s1 := by
  simp [KStagePipeline.getSlot, KStagePipeline.setSlot, hne]

/-- **Intra-epoch race freedom**: for any `0 < depth < stages`, consumer-before-producer
(`kStageSteadyStep`) and producer-before-consumer (`kStageSteadyStepRev`) produce the exact same
pipeline state. -/
theorem kStage_steadyStep_comm {stages depth : Nat} {T Acc : Type}
    (hDepthPos : 0 < depth) (hDepthLt : depth < stages)
    (loadTile : Nat → T) (consume : Acc → T → Acc)
    (st : KStagePipeline stages depth T Acc) (i : Nat) :
    kStageSteadyStep stages depth loadTile consume st i =
      kStageSteadyStepRev stages depth loadTile consume st i := by
  unfold kStageSteadyStep kStageSteadyStepRev
  dsimp only
  have hne : i % stages ≠ (i + depth) % stages := kStage_slot_disjoint hDepthPos hDepthLt i
  rw [kStage_getSlot_setSlot_ne st hne]
  rfl

private theorem kStagePrologue_invariant {stages depth : Nat} {T Acc : Type}
    (loadTile : Nat → T) (init : Acc) (count : Nat) (hLe : count ≤ stages) :
    let st := kStagePrologue stages depth loadTile init count
    st.acc = init ∧
    (∀ j, j < count → st.getSlot j = some (loadTile j)) := by
  induction count with
  | zero =>
    refine ⟨rfl, fun j hj => by omega⟩
  | succ k ih =>
    obtain ⟨hacc, hslots⟩ := ih (by omega)
    dsimp only [kStagePrologue]
    refine ⟨hacc, ?_⟩
    intro j hj
    by_cases heq : j = k
    · subst heq
      exact kStage_getSlot_setSlot_same _ j (loadTile j)
    · have hjlt : j < k := by omega
      have hne : j % stages ≠ k % stages := kStage_inflight_disjoint hjlt (by omega)
      change ((kStagePrologue stages depth loadTile init k).setSlot k (loadTile k)).getSlot j =
        some (loadTile j)
      rw [kStage_getSlot_setSlot_ne _ hne]
      exact hslots j hjlt

private theorem kStageSteadyLoop_invariant {stages depth : Nat} {T Acc : Type}
    (hDepthPos : 0 < depth) (hDepthLt : depth < stages)
    (loadTile : Nat → T) (consume : Acc → T → Acc) (init : Acc) (k : Nat) :
    let st := kStageSteadyLoop stages depth loadTile consume
      (kStagePrologue stages depth loadTile init depth) k
    st.acc = runSequential loadTile consume init k ∧
    (∀ j, k ≤ j → j < k + depth → st.getSlot j = some (loadTile j)) := by
  induction k with
  | zero =>
    obtain ⟨hacc, hslots⟩ := kStagePrologue_invariant (stages := stages) (depth := depth)
      loadTile init depth (by omega)
    refine ⟨hacc, fun j _ hj => hslots j (by omega)⟩
  | succ k ih =>
    obtain ⟨hacc, hslots⟩ := ih
    dsimp only [kStageSteadyLoop, kStageSteadyStep]
    have hkSlot : (kStageSteadyLoop stages depth loadTile consume
        (kStagePrologue stages depth loadTile init depth) k).getSlot k = some (loadTile k) :=
      hslots k (Nat.le_refl k) (by omega)
    refine ⟨?_, ?_⟩
    · rw [hkSlot, hacc]
      rfl
    · intro j hjLo hjHi
      by_cases heq : j = k + depth
      · subst heq
        exact kStage_getSlot_setSlot_same _ (k + depth) (loadTile (k + depth))
      · have hjlt : j < k + depth := by omega
        have hne : j % stages ≠ (k + depth) % stages :=
          kStage_inflight_disjoint hjlt (by omega)
        change ((kStageSteadyLoop stages depth loadTile consume
            (kStagePrologue stages depth loadTile init depth) k).setSlot (k + depth)
              (loadTile (k + depth))).getSlot j = some (loadTile j)
        rw [kStage_getSlot_setSlot_ne _ hne]
        exact hslots j (by omega) hjlt

private theorem kStageEpilogue_slots {stages depth : Nat} {T Acc : Type}
    (consume : Acc → T → Acc) (st : KStagePipeline stages depth T Acc) (start c : Nat) :
    (kStageEpilogue stages depth consume st start c).slots = st.slots := by
  induction c with
  | zero => rfl
  | succ c ih =>
    simp only [kStageEpilogue]
    exact ih

private theorem kStageEpilogue_acc {stages depth : Nat} {T Acc : Type}
    (loadTile : Nat → T) (consume : Acc → T → Acc) (init : Acc)
    (st : KStagePipeline stages depth T Acc) (start count : Nat)
    (hacc : st.acc = runSequential loadTile consume init start)
    (hslots : ∀ j, start ≤ j → j < start + count → st.getSlot j = some (loadTile j)) :
    (kStageEpilogue stages depth consume st start count).acc =
      runSequential loadTile consume init (start + count) := by
  induction count with
  | zero => exact hacc
  | succ c ih =>
    have hprev := ih (fun j hj1 hj2 => hslots j hj1 (by omega))
    dsimp only [kStageEpilogue]
    have hget : (kStageEpilogue stages depth consume st start c).getSlot (start + c) =
        some (loadTile (start + c)) := by
      unfold KStagePipeline.getSlot
      rw [kStageEpilogue_slots]
      exact hslots (start + c) (by omega) (by omega)
    rw [hget, hprev]
    have hadd : start + (c + 1) = (start + c) + 1 := by omega
    rw [hadd]
    rfl

/-- **Generalized `k`-stage pipeline equivalence (`kStage_equiv_unpipelined`)**: for ANY ring-buffer
size `stages` and prefetch depth `depth` with `0 < depth < stages`, ANY tile loader `loadTile`,
ANY accumulator consumer `consume`, ANY initial accumulator `init`, and ANY trip count `n : Nat`,
the `k`-stage software pipeline (`prologue + steadyState + epilogue`) produces the EXACT same
accumulated result as single-buffer unpipelined sequential execution `runSequential`. -/
theorem kStage_equiv_unpipelined {stages depth : Nat} {T Acc : Type}
    (hDepthPos : 0 < depth) (hDepthLt : depth < stages)
    (loadTile : Nat → T) (consume : Acc → T → Acc) (init : Acc) (n : Nat) :
    (runKStage stages depth loadTile consume init n).acc =
      runSequential loadTile consume init n := by
  unfold runKStage
  dsimp only
  by_cases hge : depth ≤ n
  · have hmin : min n depth = depth := Nat.min_eq_right hge
    rw [hmin]
    obtain ⟨hacc, hslots⟩ := kStageSteadyLoop_invariant (stages := stages) (depth := depth)
      hDepthPos hDepthLt loadTile consume init (n - depth)
    have hsum : (n - depth) + depth = n := by omega
    have hepi := kStageEpilogue_acc loadTile consume init _ (n - depth) depth hacc hslots
    rw [hsum] at hepi
    exact hepi
  · have hlt : n < depth := by omega
    have hmin : min n depth = n := Nat.min_eq_left (by omega)
    have hsub : n - n = 0 := Nat.sub_self n
    rw [hmin, hsub]
    simp only [kStageSteadyLoop]
    obtain ⟨hacc, hslots⟩ := kStagePrologue_invariant (stages := stages) (depth := depth)
      loadTile init n (by omega)
    have hepi := kStageEpilogue_acc loadTile consume init _ 0 n hacc
      (fun j _ hj => hslots j (by omega))
    simpa using hepi

end AIRLean.Prove.OnlineSoftmax
