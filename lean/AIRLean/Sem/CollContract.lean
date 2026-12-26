import Lean.Data.Json
import AIRLean.Sem.Combine
import AIRLean.Sem.Group

/-!
# WarpDRF-Parameterized Collective Participation Contract Checker

Checks `fullActive`, `splitAllowed`, `uniformLaneId`, and `singleArmFirst` contracts for
SIMD/quad-group collectives (`collContract_violation_sound`, `fullMask_satisfies_all_contracts`).
-/

namespace AIRLean.Sem.CollContract
open Lean (Json)
open AIRLean.Sem.Group (Coll CollKind SIMD)

inductive CollContract where
  | fullActive | splitAllowed | uniformLaneId | singleArmFirst
  deriving Repr, DecidableEq, Inhabited

def contractOf (c : Coll) : CollContract :=
  match c.kind with
  | .isFirst => .singleArmFirst
  | .broadcast => .uniformLaneId
  | .activeMask _ | .broadcastFirst | .sync => .splitAllowed
  | _ => .fullActive

def groupWidth (quad : Bool) : Nat := if quad then 4 else SIMD
def fullMask (quad : Bool) : UInt32 := if quad then 0xF else 0xFFFFFFFF
def laneBit (m : UInt32) (l : Nat) : Bool := decide (l < 32) && (((m >>> l.toUInt32) &&& 1) == 1)
def electedFirst (m : UInt32) : Option Nat := (List.range 32).find? (laneBit m)

structure CollCallEvent where
  sg               : Nat
  site             : Nat
  coll             : Coll
  activeMask       : UInt32
  armId            : Nat := 0
  broadcastLaneIds : List (Nat × Nat) := []
  deriving Repr, DecidableEq, Inhabited

inductive CollViolation where
  | partialFullGroup (site : Nat) (mask expected : UInt32)
  | multiArmIsFirst (sg siteA siteB : Nat) (maskA maskB : UInt32)
  | nonUniformBroadcastLane (site laneA srcA laneB srcB : Nat)
  | inactiveBroadcastSource (site lane src : Nat) (mask : UInt32)
  deriving Repr, DecidableEq, Inhabited

def checkBroadcastIds (site : Nat) (quad : Bool) (mask : UInt32) :
    List (Nat × Nat) → Option CollViolation
  | [] => none
  | (l0, s0) :: rest =>
    let w := groupWidth quad
    if !(decide (s0 < w) && laneBit mask s0) then some (.inactiveBroadcastSource site l0 s0 mask)
    else match rest.find? (fun p => p.2 != s0) with
      | some (l1, s1) => some (.nonUniformBroadcastLane site l0 s0 l1 s1)
      | none => match rest.find? (fun p => !(decide (p.2 < w) && laneBit mask p.2)) with
        | some (l1, s1) => some (.inactiveBroadcastSource site l1 s1 mask)
        | none => none

def checkCollEventB (ev : CollCallEvent) : Option CollViolation :=
  match contractOf ev.coll with
  | .fullActive =>
    let exp := fullMask ev.coll.quad
    if ev.activeMask != exp then some (.partialFullGroup ev.site ev.activeMask exp) else none
  | .uniformLaneId => checkBroadcastIds ev.site ev.coll.quad ev.activeMask ev.broadcastLaneIds
  | .splitAllowed | .singleArmFirst => none

def isMultiArmFirstPair (a b : CollCallEvent) : Bool :=
  (a.coll.kind == .isFirst) && (b.coll.kind == .isFirst) && (a.sg == b.sg) &&
  (a.activeMask != 0) && (b.activeMask != 0) && ((a.activeMask &&& b.activeMask) == 0)

def checkMultiArmIsFirstB : List CollCallEvent → Option CollViolation
  | [] => none
  | a :: rest => match rest.find? (isMultiArmFirstPair a) with
    | some b => some (.multiArmIsFirst a.sg a.site b.site a.activeMask b.activeMask)
    | none => checkMultiArmIsFirstB rest

def checkCollTraceB (events : List CollCallEvent) : List CollViolation :=
  let singles := events.filterMap checkCollEventB
  match checkMultiArmIsFirstB events with
  | some v => v :: singles
  | none => singles

/-! ## Soundness Proofs -/

private theorem laneBit_eq_true_iff (m : UInt32) (l : Nat) :
    laneBit m l = true ↔ l < 32 ∧ m.toBitVec.getLsbD l = true := by
  unfold laneBit; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨hl, h1⟩
    refine ⟨hl, ?_⟩
    have hg := congrArg (fun v => v.toBitVec.getLsbD 0) h1
    simpa [UInt32.toBitVec_and, UInt32.toBitVec_shiftRight, UInt32.toBitVec_ofNat,
      BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, Nat.mod_eq_of_lt hl] using hg
  · rintro ⟨hl, hb⟩; refine ⟨hl, UInt32.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq fun i _ => ?_)⟩
    cases i <;> simp [UInt32.toBitVec_and, UInt32.toBitVec_shiftRight, UInt32.toBitVec_ofNat,
      BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, Nat.mod_eq_of_lt hl, hb]

private theorem exists_active_lane_of_ne_zero (m : UInt32) (hne : m ≠ 0) :
    ∃ l < 32, laneBit m l = true :=
  Classical.byContradiction fun hall => hne <| UInt32.eq_of_toBitVec_eq <|
    BitVec.eq_of_getLsbD_eq fun i hi => by
      cases hget : m.toBitVec.getLsbD i
      · simp
      · exact absurd ⟨i, hi, (laneBit_eq_true_iff m i).2 ⟨hi, hget⟩⟩ hall

private theorem electedFirst_some_of_ne_zero (m : UInt32) (hne : m ≠ 0) :
    ∃ l, electedFirst m = some l ∧ l < 32 ∧ laneBit m l = true := by
  obtain ⟨l0, hl0, hbit0⟩ := exists_active_lane_of_ne_zero m hne
  cases hf : electedFirst m with
  | none =>
    have := List.find?_eq_none.mp hf l0 (List.mem_range.mpr hl0)
    rw [hbit0] at this; exact absurd rfl this
  | some l => exact ⟨l, rfl, List.mem_range.mp (List.mem_of_find?_eq_some hf), List.find?_some hf⟩

private theorem laneBit_disjoint_ne {mA mB : UInt32} {l : Nat}
    (hdisj : (mA &&& mB) = 0) (hA : laneBit mA l = true) (hB : laneBit mB l = true) : False := by
  rw [laneBit_eq_true_iff] at hA hB
  have h0 := congrArg (fun v => v.toBitVec.getLsbD l) hdisj
  simp [UInt32.toBitVec_and, BitVec.getLsbD_and, hA.2, hB.2] at h0

private theorem checkMultiArmIsFirstB_pair :
    ∀ (events : List CollCallEvent) {sg sA sB : Nat} {mA mB : UInt32},
      checkMultiArmIsFirstB events = some (.multiArmIsFirst sg sA sB mA mB) →
      ∃ a ∈ events, ∃ b ∈ events, isMultiArmFirstPair a b = true ∧
        a.sg = sg ∧ a.site = sA ∧ b.site = sB ∧ a.activeMask = mA ∧ b.activeMask = mB
  | [], _, _, _, _, _, h => by simp [checkMultiArmIsFirstB] at h
  | a :: rest, _, _, _, _, _, h => by
    unfold checkMultiArmIsFirstB at h
    cases hf : rest.find? (isMultiArmFirstPair a) with
    | some b =>
      rw [hf] at h; simp only [Option.some.injEq, CollViolation.multiArmIsFirst.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨a, List.mem_cons_self, b, List.mem_cons_of_mem _ (List.mem_of_find?_eq_some hf),
        List.find?_some hf, rfl, rfl, rfl, rfl, rfl⟩
    | none =>
      rw [hf] at h
      obtain ⟨x, hx, y, hy, hp, h1, h2, h3, h4, h5⟩ := checkMultiArmIsFirstB_pair rest h
      exact ⟨x, List.mem_cons_of_mem _ hx, y, List.mem_cons_of_mem _ hy, hp, h1, h2, h3, h4, h5⟩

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
      ∃ lA lB : Nat, electedFirst mA = some lA ∧ electedFirst mB = some lB ∧ lA ≠ lB) := by
  constructor
  · intro ev v hv; unfold checkCollEventB at hv
    cases hc : contractOf ev.coll with
    | fullActive =>
      rw [hc] at hv; dsimp only at hv; split at hv
      · rename_i hne; simp only [Option.some.injEq] at hv; subst hv
        exact ⟨rfl, rfl, rfl, by simpa [bne_iff_ne] using hne⟩
      · cases hv
    | splitAllowed | singleArmFirst => rw [hc] at hv; cases hv
    | uniformLaneId =>
      rw [hc] at hv; unfold checkBroadcastIds at hv
      cases hp : ev.broadcastLaneIds with
      | nil => rw [hp] at hv; cases hv
      | cons p0 rest =>
        rcases p0 with ⟨l0, s0⟩; rw [hp] at hv; dsimp only at hv; split at hv
        · rename_i hbad; simp only [Option.some.injEq] at hv; subst hv
          exact ⟨List.mem_cons_self, rfl, by simpa [Bool.not_eq_true', Bool.and_eq_false_iff] using hbad⟩
        · cases hf1 : rest.find? (fun p => p.2 != s0) with
          | some p1 =>
            rcases p1 with ⟨l1, s1⟩; rw [hf1] at hv; simp only [Option.some.injEq] at hv; subst hv
            exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ (List.mem_of_find?_eq_some hf1),
              (by simpa [bne_iff_ne] using List.find?_some hf1 : s1 ≠ s0).symm⟩
          | none =>
            rw [hf1] at hv
            cases hf2 : rest.find? (fun p => !(decide (p.2 < groupWidth ev.coll.quad) && laneBit ev.activeMask p.2)) with
            | some p1 =>
              rcases p1 with ⟨l1, s1⟩; rw [hf2] at hv; simp only [Option.some.injEq] at hv; subst hv
              exact ⟨List.mem_cons_of_mem _ (List.mem_of_find?_eq_some hf2), rfl,
                by simpa [Bool.not_eq_true', Bool.and_eq_false_iff] using List.find?_some hf2⟩
            | none => rw [hf2] at hv; cases hv
  · intro events sg sA sB mA mB h
    obtain ⟨a, _, b, _, hpair, _, _, _, rfl, rfl⟩ := checkMultiArmIsFirstB_pair events h
    simp only [isMultiArmFirstPair, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hpair
    obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, hmA⟩, hmB⟩, hdisj⟩ := hpair
    obtain ⟨lA, heA, _, hbA⟩ := electedFirst_some_of_ne_zero a.activeMask hmA
    obtain ⟨lB, heB, _, hbB⟩ := electedFirst_some_of_ne_zero b.activeMask hmB
    exact ⟨lA, lB, heA, heB, fun heq => laneBit_disjoint_ne hdisj (heq ▸ hbA) hbB⟩

private theorem fullMask_laneBit_true (quad : Bool) (l : Nat) (hl : l < groupWidth quad) :
    laneBit (fullMask quad) l = true := by
  cases quad with
  | false =>
    simp only [groupWidth, SIMD, Bool.false_eq_true, ↓reduceIte] at hl
    rw [laneBit_eq_true_iff]; refine ⟨hl, ?_⟩
    change (4294967295#32 : BitVec 32).getLsbD l = true
    rw [show (4294967295#32 : BitVec 32) = BitVec.allOnes 32 by decide, BitVec.getLsbD_allOnes]
    simp [hl]
  | true =>
    simp only [groupWidth, ↓reduceIte] at hl
    rw [laneBit_eq_true_iff]; refine ⟨by omega, ?_⟩
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;> decide

private theorem fullMask_and_ne_zero (q1 q2 : Bool) : (fullMask q1 &&& fullMask q2) ≠ 0 := by
  cases q1 <;> cases q2 <;> decide

private theorem checkMultiArmIsFirstB_shape : ∀ es : List CollCallEvent,
    ∀ v, checkMultiArmIsFirstB es = some v → ∃ sg sA sB mA mB, v = .multiArmIsFirst sg sA sB mA mB
  | [], _, h => by simp [checkMultiArmIsFirstB] at h
  | a :: rest, v, h => by
    unfold checkMultiArmIsFirstB at h
    cases hf : rest.find? (isMultiArmFirstPair a) with
    | some b => rw [hf] at h; cases h; exact ⟨_, _, _, _, _, rfl⟩
    | none => rw [hf] at h; exact checkMultiArmIsFirstB_shape rest v h

theorem fullMask_satisfies_all_contracts (events : List CollCallEvent)
    (hfull : ∀ ev ∈ events, ev.activeMask = fullMask ev.coll.quad)
    (hbcast : ∀ ev ∈ events, ∃ s0 < groupWidth ev.coll.quad, ∀ p ∈ ev.broadcastLaneIds, p.2 = s0) :
    checkCollTraceB events = [] := by
  have hsingles : ∀ ev ∈ events, checkCollEventB ev = none := by
    intro ev hev; have hfm := hfull ev hev; obtain ⟨s0, hs0Lt, hs0All⟩ := hbcast ev hev
    unfold checkCollEventB
    cases hc : contractOf ev.coll with
    | fullActive => simp [hfm]
    | splitAllowed | singleArmFirst => rfl
    | uniformLaneId =>
      unfold checkBroadcastIds
      cases hp : ev.broadcastLaneIds with
      | nil => rfl
      | cons p0 rest =>
        rcases p0 with ⟨l0, src0⟩
        have hsrc0 : src0 = s0 := hs0All (l0, src0) (by rw [hp]; exact List.mem_cons_self)
        subst hsrc0
        have hbit0 : laneBit ev.activeMask src0 = true := hfm ▸ fullMask_laneBit_true ev.coll.quad src0 hs0Lt
        simp only [hs0Lt, decide_true, hbit0, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [List.find?_eq_none.mpr fun p hm => by simp [hs0All p (by rw [hp]; exact List.mem_cons_of_mem _ hm)],
            List.find?_eq_none.mpr fun p hm => by simp [hs0All p (by rw [hp]; exact List.mem_cons_of_mem _ hm), hs0Lt, hbit0]]
  have hnoMulti : checkMultiArmIsFirstB events = none := by
    cases hm : checkMultiArmIsFirstB events with
    | none => rfl
    | some v =>
      obtain ⟨_, _, _, _, _, rfl⟩ := checkMultiArmIsFirstB_shape events v hm
      obtain ⟨a, ha, b, hb, hpair, _, _, _, _, _⟩ := checkMultiArmIsFirstB_pair events hm
      simp only [isMultiArmFirstPair, Bool.and_eq_true, beq_iff_eq] at hpair
      exact absurd (by rw [hfull a ha, hfull b hb] at hpair; exact hpair.2) (fullMask_and_ne_zero a.coll.quad b.coll.quad)
  unfold checkCollTraceB; rw [hnoMulti]
  exact List.filterMap_eq_nil_iff.mpr hsingles

/-! ## JSON Serialization -/

def CollViolation.toJson : CollViolation → Json
  | .partialFullGroup site mask exp =>
    Json.mkObj [("kind", .str "partial_full_group"), ("site", .num site),
      ("active_mask", .num mask.toNat), ("expected_mask", .num exp.toNat)]
  | .multiArmIsFirst sg sA sB mA mB =>
    Json.mkObj [("kind", .str "multi_arm_is_first"), ("sg", .num sg),
      ("site_a", .num sA), ("site_b", .num sB),
      ("mask_a", .num mA.toNat), ("mask_b", .num mB.toNat)]
  | .nonUniformBroadcastLane site lA sA lB sB =>
    Json.mkObj [("kind", .str "non_uniform_broadcast_lane"), ("site", .num site),
      ("lane_a", .num lA), ("src_a", .num sA), ("lane_b", .num lB), ("src_b", .num sB)]
  | .inactiveBroadcastSource site l s mask =>
    Json.mkObj [("kind", .str "inactive_broadcast_source"), ("site", .num site),
      ("lane", .num l), ("src", .num s), ("active_mask", .num mask.toNat)]

end AIRLean.Sem.CollContract
