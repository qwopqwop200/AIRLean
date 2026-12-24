import Lean.Data.Json
import AIRLean.Sem.Combine
import AIRLean.Sem.Group

/-!
# WarpDRF-Parameterized Collective Participation Contract Checker

Declarative `CollContract` (`fullActive`, `splitAllowed`, `uniformLaneId`, `singleArmFirst`)
for Apple Silicon SIMD-group and quad-group collectives (`simd_is_first`, `simd_ballot`,
`simd_prefix_*`, `simd_broadcast`, `quad_broadcast`, `simd_sum`, `simd_shuffle*`,
`simdgroup_matrix_*`).

Catches three concrete classes of WarpDRF collective bugs:
1. **Partial full-group collective (`partialFullGroup`)**: a `fullActive` collective
   (`simd_ballot`, `simd_prefix_*`, `simd_sum`, `simd_shuffle*`, `simdgroup_matrix_*`) executed
   with inactive lanes (`activeMask ≠ fullMask`).
2. **Multi-arm `simd_is_first()` double election (`multiArmIsFirst`)**: two disjoint divergent
   arms of the same SIMD group both execute `simd_is_first()`, causing >1 lane in the same SIMD
   group to observe `true` (`electedFirst maskA ≠ electedFirst maskB`).
3. **Non-uniform or inactive broadcast source (`nonUniformBroadcastLane`,
   `inactiveBroadcastSource`)**: `simd_broadcast` / `quad_broadcast` called with divergent lane IDs
   across participating lanes or targeting an inactive/out-of-range lane.

## Headline Theorems
* `collContract_violation_sound` -- every reported `CollViolation` witnesses a genuine semantic
  contract violation (inactive lane bit, >1 distinct elected `simd_is_first` lanes, divergent
  broadcast lane IDs, or inactive broadcast source lane).
* `fullMask_satisfies_all_contracts` -- a full active mask (`0xFFFFFFFF` for SIMD / `0xF` for quad)
  with uniform in-range broadcast lane IDs satisfies EVERY single-event contract and NEVER triggers
  `multiArmIsFirst`.

All definitions are total (0 `partial def`, 0 `sorry`, standard 3 axioms only).
-/

namespace AIRLean.Sem.CollContract

open Lean (Json)
open AIRLean.Sem.Group (Coll CollKind SIMD)

/-- Declarative WarpDRF participation contract for a collective operation. -/
inductive CollContract where
  /-- Requires every lane in the SIMD group (32) or quad (4) to participate. -/
  | fullActive
  /-- Well-defined under arbitrary non-empty execution masks (e.g., `simd_active_threads_mask`,
  `simd_broadcast_first`). -/
  | splitAllowed
  /-- Requires uniform source lane ID across all participating lanes AND the source lane must be
  active in `activeMask` (`simd_broadcast`, `quad_broadcast`). -/
  | uniformLaneId
  /-- `simd_is_first()`: must not elect leaders in >1 disjoint divergent arm of the same group. -/
  | singleArmFirst
  deriving Repr, DecidableEq, Inhabited

/-- Default WarpDRF participation contract for every `AIRLean.Sem.Group.Coll`. -/
def contractOf (c : Coll) : CollContract :=
  match c.kind with
  | .isFirst => .singleArmFirst
  | .broadcast => .uniformLaneId
  | .activeMask _ | .broadcastFirst | .sync => .splitAllowed
  | .reduce .. | .scan .. | .any | .all | .ballot _ | .mma _ => .fullActive
  | .shuffle | .shuffleDown | .shuffleUp | .shuffleXor
  | .rotateDown | .rotateUp | .fillUp _ | .fillDown _ => .fullActive

/-- Width (number of lanes) of a collective: 4 for quad, 32 (`SIMD`) for SIMD group. -/
def groupWidth (quad : Bool) : Nat :=
  if quad then 4 else SIMD

/-- Full participation bitmask: `0xF` for quad (4 lanes), `0xFFFFFFFF` for SIMD group (32 lanes). -/
def fullMask (quad : Bool) : UInt32 :=
  if quad then 0xF else 0xFFFFFFFF

/-- Test whether lane `l` is active in 32-bit mask `m`. -/
def laneBit (m : UInt32) (l : Nat) : Bool :=
  decide (l < 32) && (((m >>> l.toUInt32) &&& 1) == 1)

/-- Lowest active lane in `0 .. 31` (exact hardware semantics of `simd_is_first()`). -/
def electedFirst (m : UInt32) : Option Nat :=
  (List.range 32).find? (laneBit m)

/-- A recorded collective execution event within a SIMD group.
* `broadcastLaneIds`: pairs `(participatingLane, requestedSrcLane)` for `broadcast` collectives. -/
structure CollCallEvent where
  sg               : Nat
  site             : Nat
  coll             : Coll
  activeMask       : UInt32
  armId            : Nat := 0
  broadcastLaneIds : List (Nat × Nat) := []
  deriving Repr, DecidableEq, Inhabited

/-- Structured WarpDRF collective contract violation. -/
inductive CollViolation where
  | partialFullGroup (site : Nat) (mask expected : UInt32)
  | multiArmIsFirst (sg siteA siteB : Nat) (maskA maskB : UInt32)
  | nonUniformBroadcastLane (site laneA srcA laneB srcB : Nat)
  | inactiveBroadcastSource (site lane src : Nat) (mask : UInt32)
  deriving Repr, DecidableEq, Inhabited

/-- Check broadcast lane-ID uniformity and active-source preconditions. -/
def checkBroadcastIds (site : Nat) (quad : Bool) (mask : UInt32)
    (pairs : List (Nat × Nat)) : Option CollViolation :=
  match pairs with
  | [] => none
  | (l0, s0) :: rest =>
    let w := groupWidth quad
    if !(decide (s0 < w) && laneBit mask s0) then
      some (.inactiveBroadcastSource site l0 s0 mask)
    else
      match rest.find? (fun p => p.2 != s0) with
      | some (l1, s1) => some (.nonUniformBroadcastLane site l0 s0 l1 s1)
      | none =>
        match rest.find? (fun p => !(decide (p.2 < w) && laneBit mask p.2)) with
        | some (l1, s1) => some (.inactiveBroadcastSource site l1 s1 mask)
        | none => none

/-- Check a single collective call event against `contractOf ev.coll`. -/
def checkCollEventB (ev : CollCallEvent) : Option CollViolation :=
  match contractOf ev.coll with
  | .fullActive =>
    let exp := fullMask ev.coll.quad
    if ev.activeMask != exp then some (.partialFullGroup ev.site ev.activeMask exp)
    else none
  | .uniformLaneId =>
    checkBroadcastIds ev.site ev.coll.quad ev.activeMask ev.broadcastLaneIds
  | .splitAllowed => none
  | .singleArmFirst => none

/-- Check whether two `simd_is_first` events in the same SIMD group execute under disjoint
non-empty active masks (guaranteeing >1 lane receives `true` in that SIMD group). -/
def isMultiArmFirstPair (a b : CollCallEvent) : Bool :=
  (a.coll.kind == .isFirst) &&
  (b.coll.kind == .isFirst) &&
  (a.sg == b.sg) &&
  (a.activeMask != 0) &&
  (b.activeMask != 0) &&
  ((a.activeMask &&& b.activeMask) == 0)

/-- Scan a trace of collective events for multi-arm `simd_is_first()` double-election. -/
def checkMultiArmIsFirstB : List CollCallEvent → Option CollViolation
  | [] => none
  | a :: rest =>
    match rest.find? (isMultiArmFirstPair a) with
    | some b => some (.multiArmIsFirst a.sg a.site b.site a.activeMask b.activeMask)
    | none => checkMultiArmIsFirstB rest

/-- Run all single-event and multi-arm collective contract checks over a trace. -/
def checkCollTraceB (events : List CollCallEvent) : List CollViolation :=
  let singles := events.filterMap checkCollEventB
  match checkMultiArmIsFirstB events with
  | some v => v :: singles
  | none => singles

/-! ## Soundness Proofs -/

private theorem laneBit_eq_true_iff (m : UInt32) (l : Nat) :
    laneBit m l = true ↔ l < 32 ∧ ((m >>> l.toUInt32) &&& 1) = 1 := by
  unfold laneBit
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]

private theorem exists_active_lane_of_ne_zero (m : UInt32) (hne : m ≠ 0) :
    ∃ l < 32, laneBit m l = true := by
  apply Classical.byContradiction
  intro hall
  have hbits : ∀ l < 32, m.toBitVec.getLsbD l = false := by
    intro l hl
    by_cases hb : m.toBitVec.getLsbD l = true
    · exfalso
      apply hall
      refine ⟨l, hl, ?_⟩
      rw [laneBit_eq_true_iff]
      refine ⟨hl, ?_⟩
      apply UInt32.eq_of_toBitVec_eq
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hmod : l % 32 = l := Nat.mod_eq_of_lt hl
      cases i with
      | zero =>
        simp [UInt32.toBitVec_and, UInt32.toBitVec_shiftRight, UInt32.toBitVec_ofNat,
          BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, hmod, hb]
      | succ i' =>
        simp [UInt32.toBitVec_and, UInt32.toBitVec_ofNat, BitVec.getLsbD_and]
    · cases hget : m.toBitVec.getLsbD l with
      | false => rfl
      | true => exact absurd hget hb
  apply hne
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hbits i hi]

private theorem electedFirst_some_of_ne_zero (m : UInt32) (hne : m ≠ 0) :
    ∃ l, electedFirst m = some l ∧ l < 32 ∧ laneBit m l = true := by
  obtain ⟨l0, hl0, hbit0⟩ := exists_active_lane_of_ne_zero m hne
  cases hf : electedFirst m with
  | none =>
    exfalso
    have hnone := List.find?_eq_none.mp hf l0 (List.mem_range.mpr hl0)
    rw [hbit0] at hnone
    exact hnone rfl
  | some l =>
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    exact ⟨l, rfl, List.mem_range.mp hmem, hpred⟩

private theorem laneBit_disjoint_ne {mA mB : UInt32} {l : Nat}
    (hdisj : (mA &&& mB) = 0) (hA : laneBit mA l = true) (hB : laneBit mB l = true) :
    False := by
  rw [laneBit_eq_true_iff] at hA hB
  have hbit : ((mA &&& mB) >>> l.toUInt32) &&& 1 = 1 := by
    have h1 : (mA >>> l.toUInt32) &&& 1 = 1 := hA.2
    have h2 : (mB >>> l.toUInt32) &&& 1 = 1 := hB.2
    have hbv1 := congrArg UInt32.toBitVec h1
    have hbv2 := congrArg UInt32.toBitVec h2
    have hl : l < 32 := hA.1
    have hmod : l % 32 = l := Nat.mod_eq_of_lt hl
    have hbA : mA.toBitVec.getLsbD l = true := by
      have hg := congrArg (fun v => v.getLsbD 0) hbv1
      simpa [UInt32.toBitVec_and, UInt32.toBitVec_shiftRight, UInt32.toBitVec_ofNat,
        BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, hmod] using hg
    have hbB : mB.toBitVec.getLsbD l = true := by
      have hg := congrArg (fun v => v.getLsbD 0) hbv2
      simpa [UInt32.toBitVec_and, UInt32.toBitVec_shiftRight, UInt32.toBitVec_ofNat,
        BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, hmod] using hg
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    cases i with
    | zero =>
      simp [UInt32.toBitVec_and, UInt32.toBitVec_shiftRight, UInt32.toBitVec_ofNat,
        BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, hmod, hbA, hbB]
    | succ i' =>
      simp [UInt32.toBitVec_and, UInt32.toBitVec_ofNat, BitVec.getLsbD_and]
  rw [hdisj] at hbit
  have hzero : ((0 : UInt32) >>> l.toUInt32) &&& 1 = 0 := by
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [UInt32.toBitVec_and, UInt32.toBitVec_shiftRight, UInt32.toBitVec_ofNat,
      BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
  rw [hzero] at hbit
  exact absurd hbit (by decide)

private theorem checkMultiArmIsFirstB_pair :
    ∀ (events : List CollCallEvent) {sg sA sB : Nat} {mA mB : UInt32},
      checkMultiArmIsFirstB events = some (.multiArmIsFirst sg sA sB mA mB) →
      ∃ a ∈ events, ∃ b ∈ events,
        isMultiArmFirstPair a b = true ∧
        a.sg = sg ∧ a.site = sA ∧ b.site = sB ∧ a.activeMask = mA ∧ b.activeMask = mB
  | [], _, _, _, _, _, h => by simp [checkMultiArmIsFirstB] at h
  | a :: rest, sg, sA, sB, mA, mB, h => by
    unfold checkMultiArmIsFirstB at h
    cases hf : rest.find? (isMultiArmFirstPair a) with
    | some b =>
      rw [hf] at h
      simp only [Option.some.injEq, CollViolation.multiArmIsFirst.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨a, List.mem_cons_self, b, List.mem_cons_of_mem _ (List.mem_of_find?_eq_some hf),
        List.find?_some hf, rfl, rfl, rfl, rfl, rfl⟩
    | none =>
      rw [hf] at h
      obtain ⟨x, hx, y, hy, hp, h1, h2, h3, h4, h5⟩ := checkMultiArmIsFirstB_pair rest h
      exact ⟨x, List.mem_cons_of_mem _ hx, y, List.mem_cons_of_mem _ hy, hp, h1, h2, h3, h4, h5⟩

/-- **Headline Theorem 1 (`collContract_violation_sound`)**:
1. Any single-event violation from `checkCollEventB` witnesses an exact semantic contract break
   (incomplete full-group mask, non-uniform broadcast source lane IDs, or inactive broadcast source).
2. Any `multiArmIsFirst` violation from `checkMultiArmIsFirstB` witnesses two `simd_is_first` calls
   in the same SIMD group that elect **two strictly distinct lanes** `lA ≠ lB` (`electedFirst mA = some lA`,
   `electedFirst mB = some lB`, `lA ≠ lB`). -/
theorem collContract_violation_sound :
    (∀ (ev : CollCallEvent) (v : CollViolation),
      checkCollEventB ev = some v →
      match v with
      | .partialFullGroup _ mask exp =>
          contractOf ev.coll = .fullActive ∧ mask = ev.activeMask ∧ exp = fullMask ev.coll.quad ∧
          ev.activeMask ≠ fullMask ev.coll.quad
      | .nonUniformBroadcastLane _ lA sA lB sB =>
          (lA, sA) ∈ ev.broadcastLaneIds ∧ (lB, sB) ∈ ev.broadcastLaneIds ∧ sA ≠ sB
      | .inactiveBroadcastSource _ l s m =>
          (l, s) ∈ ev.broadcastLaneIds ∧ m = ev.activeMask ∧
          (¬ (s < groupWidth ev.coll.quad) ∨ laneBit ev.activeMask s = false)
      | .multiArmIsFirst .. => False) ∧
    (∀ (events : List CollCallEvent) (sg sA sB : Nat) (mA mB : UInt32),
      checkMultiArmIsFirstB events = some (.multiArmIsFirst sg sA sB mA mB) →
      ∃ lA lB : Nat,
        electedFirst mA = some lA ∧ electedFirst mB = some lB ∧ lA ≠ lB) := by
  constructor
  · intro ev v hv
    unfold checkCollEventB at hv
    cases hc : contractOf ev.coll with
    | fullActive =>
      rw [hc] at hv
      dsimp only at hv
      split at hv
      · rename_i hne
        simp only [Option.some.injEq] at hv
        subst hv
        exact ⟨rfl, rfl, rfl, by simpa [bne_iff_ne] using hne⟩
      · cases hv
    | splitAllowed => rw [hc] at hv; cases hv
    | singleArmFirst => rw [hc] at hv; cases hv
    | uniformLaneId =>
      rw [hc] at hv
      unfold checkBroadcastIds at hv
      cases hp : ev.broadcastLaneIds with
      | nil => rw [hp] at hv; cases hv
      | cons p0 rest =>
        rcases p0 with ⟨l0, s0⟩
        rw [hp] at hv
        dsimp only at hv
        split at hv
        · rename_i hbad
          simp only [Option.some.injEq] at hv
          subst hv
          refine ⟨List.mem_cons_self, rfl, ?_⟩
          simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hbad
          exact hbad
        · cases hf1 : rest.find? (fun p => p.2 != s0) with
          | some p1 =>
            rcases p1 with ⟨l1, s1⟩
            rw [hf1] at hv
            simp only [Option.some.injEq] at hv
            subst hv
            have hmem := List.mem_of_find?_eq_some hf1
            have hne := List.find?_some hf1
            exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ hmem,
              (by simpa [bne_iff_ne] using hne : s1 ≠ s0).symm⟩
          | none =>
            rw [hf1] at hv
            cases hf2 : rest.find? (fun p => !(decide (p.2 < groupWidth ev.coll.quad) && laneBit ev.activeMask p.2)) with
            | some p1 =>
              rcases p1 with ⟨l1, s1⟩
              rw [hf2] at hv
              simp only [Option.some.injEq] at hv
              subst hv
              have hmem := List.mem_of_find?_eq_some hf2
              have hbad := List.find?_some hf2
              refine ⟨List.mem_cons_of_mem _ hmem, rfl, ?_⟩
              simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hbad
              exact hbad
            | none => rw [hf2] at hv; cases hv
  · intro events sg sA sB mA mB h
    obtain ⟨a, _, b, _, hpair, _, _, _, rfl, rfl⟩ := checkMultiArmIsFirstB_pair events h
    unfold isMultiArmFirstPair at hpair
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hpair
    obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, hmA⟩, hmB⟩, hdisj⟩ := hpair
    obtain ⟨lA, heA, _, hbA⟩ := electedFirst_some_of_ne_zero a.activeMask hmA
    obtain ⟨lB, heB, _, hbB⟩ := electedFirst_some_of_ne_zero b.activeMask hmB
    refine ⟨lA, lB, heA, heB, ?_⟩
    intro heq
    subst heq
    exact laneBit_disjoint_ne hdisj hbA hbB

private theorem fullMask_laneBit_true (quad : Bool) (l : Nat) (hl : l < groupWidth quad) :
    laneBit (fullMask quad) l = true := by
  cases quad with
  | false =>
    simp only [groupWidth, SIMD, Bool.false_eq_true, ↓reduceIte] at hl
    unfold fullMask
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [laneBit_eq_true_iff]
    refine ⟨hl, ?_⟩
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hmod : l % 32 = l := Nat.mod_eq_of_lt hl
    cases i with
    | zero =>
      have hall1 : (4294967295#32 : BitVec 32).getLsbD l = true := by
        rw [show (4294967295#32 : BitVec 32) = BitVec.allOnes 32 from by decide,
          BitVec.getLsbD_allOnes]
        simp [hl]
      simp [UInt32.toBitVec_and, UInt32.toBitVec_shiftRight, UInt32.toBitVec_ofNat,
        BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, hmod, hall1]
    | succ i' =>
      simp [UInt32.toBitVec_and, UInt32.toBitVec_ofNat, BitVec.getLsbD_and]
  | true =>
    simp only [groupWidth, ↓reduceIte] at hl
    unfold fullMask
    simp only [↓reduceIte]
    rw [laneBit_eq_true_iff]
    refine ⟨by omega, ?_⟩
    have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> decide

private theorem fullMask_and_ne_zero (q1 q2 : Bool) :
    (fullMask q1 &&& fullMask q2) ≠ 0 := by
  cases q1 <;> cases q2 <;> decide

/-- **Headline Theorem 2 (`fullMask_satisfies_all_contracts`)**:
if every event in `events` executes with a full active mask (`ev.activeMask = fullMask ev.coll.quad`)
and every broadcast event uses a uniform in-range source lane ID `s < groupWidth ev.coll.quad`,
then `checkCollTraceB events = []` (zero violations of any contract, single-event or multi-arm). -/
theorem fullMask_satisfies_all_contracts (events : List CollCallEvent)
    (hfull : ∀ ev ∈ events, ev.activeMask = fullMask ev.coll.quad)
    (hbcast : ∀ ev ∈ events,
      ∃ s0 < groupWidth ev.coll.quad, ∀ p ∈ ev.broadcastLaneIds, p.2 = s0) :
    checkCollTraceB events = [] := by
  have hsingles : ∀ ev ∈ events, checkCollEventB ev = none := by
    intro ev hev
    have hfm := hfull ev hev
    obtain ⟨s0, hs0Lt, hs0All⟩ := hbcast ev hev
    unfold checkCollEventB
    cases hc : contractOf ev.coll with
    | fullActive => simp [hfm]
    | splitAllowed => rfl
    | singleArmFirst => rfl
    | uniformLaneId =>
      unfold checkBroadcastIds
      cases hp : ev.broadcastLaneIds with
      | nil => rfl
      | cons p0 rest =>
        rcases p0 with ⟨l0, src0⟩
        have hsrc0 : src0 = s0 := hs0All (l0, src0) (by rw [hp]; exact List.mem_cons_self)
        subst hsrc0
        have hbit0 : laneBit ev.activeMask src0 = true := by
          rw [hfm]; exact fullMask_laneBit_true ev.coll.quad src0 hs0Lt
        simp only [hs0Lt, decide_true, hbit0, Bool.and_self, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte]
        have hf1 : rest.find? (fun p => p.2 != src0) = none := by
          apply List.find?_eq_none.mpr
          intro p hpm
          have heq := hs0All p (by rw [hp]; exact List.mem_cons_of_mem _ hpm)
          simp [heq]
        have hf2 : rest.find? (fun p => !(decide (p.2 < groupWidth ev.coll.quad) &&
            laneBit ev.activeMask p.2)) = none := by
          apply List.find?_eq_none.mpr
          intro p hpm
          have heq := hs0All p (by rw [hp]; exact List.mem_cons_of_mem _ hpm)
          simp [heq, hs0Lt, hbit0]
        rw [hf1, hf2]
  have hnoMulti : checkMultiArmIsFirstB events = none := by
    cases hm : checkMultiArmIsFirstB events with
    | none => rfl
    | some v =>
      exfalso
      have himp : ∀ (es : List CollCallEvent),
          match checkMultiArmIsFirstB es with
          | none => True
          | some (.multiArmIsFirst ..) => True
          | some _ => False := by
        intro es
        induction es with
        | nil => trivial
        | cons a rest ih =>
          unfold checkMultiArmIsFirstB
          cases rest.find? (isMultiArmFirstPair a) with
          | some _ => trivial
          | none => exact ih
      cases v with
      | partialFullGroup _ _ _ =>
        have hbad := himp events; rw [hm] at hbad; exact hbad
      | nonUniformBroadcastLane _ _ _ _ _ =>
        have hbad := himp events; rw [hm] at hbad; exact hbad
      | inactiveBroadcastSource _ _ _ _ =>
        have hbad := himp events; rw [hm] at hbad; exact hbad
      | multiArmIsFirst sg sA sB mA mB =>
        obtain ⟨a, ha, b, hb, hpair, _, _, _, _, _⟩ := checkMultiArmIsFirstB_pair events hm
        unfold isMultiArmFirstPair at hpair
        simp only [Bool.and_eq_true, beq_iff_eq] at hpair
        have hdisj := hpair.2
        rw [hfull a ha, hfull b hb] at hdisj
        exact fullMask_and_ne_zero a.coll.quad b.coll.quad hdisj
  unfold checkCollTraceB
  rw [hnoMulti]
  have hfmNil : events.filterMap checkCollEventB = [] := by
    induction events with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.filterMap_cons, hsingles a List.mem_cons_self]
      exact ih (fun e he => hfull e (List.mem_cons_of_mem _ he))
        (fun e he => hbcast e (List.mem_cons_of_mem _ he))
        (fun e he => hsingles e (List.mem_cons_of_mem _ he))
        (by
          cases hmr : checkMultiArmIsFirstB rest with
          | none => rfl
          | some v =>
            exfalso
            unfold checkMultiArmIsFirstB at hnoMulti
            cases hf : rest.find? (isMultiArmFirstPair a) with
            | some _ => rw [hf] at hnoMulti; cases hnoMulti
            | none => rw [hf, hmr] at hnoMulti; cases hnoMulti)
  exact hfmNil

/-! ## JSON Serialization -/

def CollViolation.toJson : CollViolation → Json
  | .partialFullGroup site mask exp =>
    Json.mkObj [("kind", Json.str "partial_full_group"), ("site", Json.num site),
      ("active_mask", Json.num mask.toNat), ("expected_mask", Json.num exp.toNat)]
  | .multiArmIsFirst sg sA sB mA mB =>
    Json.mkObj [("kind", Json.str "multi_arm_is_first"), ("sg", Json.num sg),
      ("site_a", Json.num sA), ("site_b", Json.num sB),
      ("mask_a", Json.num mA.toNat), ("mask_b", Json.num mB.toNat)]
  | .nonUniformBroadcastLane site lA sA lB sB =>
    Json.mkObj [("kind", Json.str "non_uniform_broadcast_lane"), ("site", Json.num site),
      ("lane_a", Json.num lA), ("src_a", Json.num sA),
      ("lane_b", Json.num lB), ("src_b", Json.num sB)]
  | .inactiveBroadcastSource site l s mask =>
    Json.mkObj [("kind", Json.str "inactive_broadcast_source"), ("site", Json.num site),
      ("lane", Json.num l), ("src", Json.num s), ("active_mask", Json.num mask.toNat)]

end AIRLean.Sem.CollContract
