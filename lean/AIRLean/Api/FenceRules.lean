import AIRLean.Api.ApiRules

/-!
# `MTLFence` Intra-Encoder Self-Wait & Cross-CB Cycle Deadlock Checker

Verifies two Metal 3 `MTLFence` deadlock classes with zero false positives:
1. **Illegal Metal 3 intra-encoder self-wait** (`selfWaitTier`): calling `updateFence f` followed
   by `waitForFence f` on the same fence inside the same Metal 3 encoder (`mtl4Stages = none`).
   Metal 3 evaluates fences at encoder boundaries, so waiting on a fence updated by the same encoder
   is illegal / self-deadlocking.
2. **Cross-CB cyclic fence wait deadlock** (`fenceCycleTier`): a verified closed cycle witness
   `[cb₀, cb₁, ..., cbₖ]` (`k ≥ 1`, `cb₀ = cbₖ`) in the cross-CB fence wait-for graph.

Headline theorems:
* `selfWait_always_illegal`
* `fenceCycle_witness_sound`
* `acyclic_never_flagged`
-/

namespace AIRLean.Api.FenceRules
open AIRLean.ApiRules

/-! ## 1. Metal 3 intra-encoder self-wait -/

/-- A recorded `MTLFence` operation (`updateFence:` or `waitForFence:`).
`mtl4Stages = none` identifies a Metal 3 encoder-boundary fence. -/
structure FenceOp where
  n : Nat
  enc : Nat
  cb : Nat
  q : Nat
  fence : Nat
  isUpdate : Bool
  mtl4Stages : Option Nat := none
  deriving DecidableEq, Repr

/-- Whether `(u, w)` is an illegal Metal 3 intra-encoder self-wait (`updateFence f` followed by
`waitForFence f` in the same encoder). -/
def isSelfWait (u w : FenceOp) : Bool :=
  u.isUpdate && !w.isUpdate &&
    u.mtl4Stages.isNone && w.mtl4Stages.isNone &&
    u.enc == w.enc && u.fence == w.fence &&
    decide (u.n < w.n)

/-- Tier decision for Metal 3 intra-encoder fence self-wait across `ops`. -/
def selfWaitTier (ops : List FenceOp) : Tier :=
  if ops.any (fun u => ops.any (fun w => isSelfWait u w)) then .definite else .none

/-- **Metal 3 intra-encoder self-wait is always illegal (`selfWait_always_illegal`)**:
1. Any pair `u, w ∈ ops` satisfying `isSelfWait u w = true` yields `selfWaitTier ops = .definite`.
2. Conversely, `selfWaitTier ops = .definite` implies concrete `u, w ∈ ops` in the same Metal 3
   encoder updating then waiting on the same fence (`u.n < w.n`). -/
theorem selfWait_always_illegal (ops : List FenceOp) :
    selfWaitTier ops = .definite ↔
      ∃ u ∈ ops, ∃ w ∈ ops,
        u.isUpdate = true ∧ w.isUpdate = false ∧
        u.mtl4Stages = none ∧ w.mtl4Stages = none ∧
        u.enc = w.enc ∧ u.fence = w.fence ∧ u.n < w.n := by
  unfold selfWaitTier
  constructor
  · intro h
    split at h
    · rename_i hany
      rw [List.any_eq_true] at hany
      obtain ⟨u, hu, hw⟩ := hany
      rw [List.any_eq_true] at hw
      obtain ⟨w, hwMem, hsw⟩ := hw
      unfold isSelfWait at hsw
      simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none,
        beq_iff_eq, decide_eq_true_eq] at hsw
      obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hsw
      exact ⟨u, hu, w, hwMem, h1, h2, h3, h4, h5, h6, h7⟩
    · cases h
  · rintro ⟨u, hu, w, hw, h1, h2, h3, h4, h5, h6, h7⟩
    have hsw : isSelfWait u w = true := by
      unfold isSelfWait
      simp [h1, h2, h3, h4, h5, h6, h7]
    have hany : ops.any (fun u' => ops.any (fun w' => isSelfWait u' w')) = true :=
      List.any_eq_true.mpr ⟨u, hu, List.any_eq_true.mpr ⟨w, hw, hsw⟩⟩
    simp [hany]

/-! ## 2. Cross-CB fence wait-for graph & cyclic deadlock witnesses -/

/-- Kind of cross-CB wait-for dependency edge `waiterCb -> providerCb`. -/
inductive FenceDepKind where
  | fenceWait (fence : Nat)
  | queueOrder (q : Nat)
  deriving DecidableEq, Repr

/-- Directed dependency `waiterCb` waits for `providerCb` (via a fence wait or serial queue order). -/
structure FenceDep where
  waiterCb : Nat
  providerCb : Nat
  kind : FenceDepKind
  deriving DecidableEq, Repr

/-- Whether `cb` is the sole updater of `fence` in `ops` (zero-FP guard when deriving cross-CB
fence wait-for edges from a raw trace). -/
def soleFenceUpdater (ops : List FenceOp) (fence cb : Nat) : Bool :=
  let upds := ops.filter fun o => o.isUpdate && o.fence == fence
  !upds.isEmpty && upds.all fun o => o.cb == cb

/-- Derive sound cross-CB fence wait-for edges from raw `FenceOp`s: only emits an edge
`w.cb -> u.cb` when `w.cb ≠ u.cb` and `u.cb` is the sole updater of `w.fence`. -/
def deriveFenceDeps (ops : List FenceOp) : List FenceDep :=
  ops.flatMap fun w =>
    if w.isUpdate then []
    else
      ops.filterMap fun u =>
        if u.isUpdate && u.fence == w.fence && u.cb != w.cb && soleFenceUpdater ops w.fence u.cb
        then some ⟨w.cb, u.cb, .fenceWait w.fence⟩
        else none

/-- Single-step cross-CB dependency relation. -/
def HasFenceEdge (edges : List FenceDep) (a b : Nat) : Prop :=
  ∃ e ∈ edges, e.waiterCb = a ∧ e.providerCb = b

/-- Non-empty (1+ step) transitive reachability in the cross-CB fence dependency graph. -/
inductive FenceReachPlus (edges : List FenceDep) : Nat → Nat → Prop
  | single {a b : Nat} : HasFenceEdge edges a b → FenceReachPlus edges a b
  | step {a b c : Nat} : HasFenceEdge edges a b → FenceReachPlus edges b c → FenceReachPlus edges a c

/-- Acyclicity of a cross-CB fence dependency graph: no command buffer transitively waits on itself. -/
def Acyclic (edges : List FenceDep) : Prop :=
  ∀ c, ¬ FenceReachPlus edges c c

/-- Decidable single-edge membership check. -/
def hasFenceEdgeB (edges : List FenceDep) (a b : Nat) : Bool :=
  edges.any fun e => e.waiterCb == a && e.providerCb == b

theorem hasFenceEdgeB_iff (edges : List FenceDep) (a b : Nat) :
    hasFenceEdgeB edges a b = true ↔ HasFenceEdge edges a b := by
  unfold hasFenceEdgeB HasFenceEdge
  simp [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]

/-- Check every consecutive pair in `w` is an edge in `edges`. -/
def validFencePath (edges : List FenceDep) : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => hasFenceEdgeB edges a b && validFencePath edges (b :: rest)

/-- Verify that `w` is a genuine closed cycle `[c₀, c₁, ..., cₖ]` (`k ≥ 1`, `c₀ = cₖ`) in `edges`. -/
def isFenceCycle (edges : List FenceDep) (w : List Nat) : Bool :=
  match w with
  | [] | [_] => false
  | a :: rest =>
    match rest.getLast? with
    | some last => (a == last) && validFencePath edges (a :: rest)
    | none => false

/-- Tier decision for a cross-CB fence deadlock cycle witness. -/
def fenceCycleTier (edges : List FenceDep) (w : List Nat) : Tier :=
  if isFenceCycle edges w then .definite else .none

private theorem validFencePath_reaches_last (edges : List FenceDep) :
    ∀ (a : Nat) (rest : List Nat) (last : Nat),
      rest ≠ [] →
      rest.getLast? = some last →
      validFencePath edges (a :: rest) = true →
      FenceReachPlus edges a last
  | _, [], _, hne, _, _ => absurd rfl hne
  | a, [b], last, _, hlast, hpath => by
    simp only [List.getLast?, Option.some.injEq] at hlast
    subst hlast
    simp only [validFencePath, Bool.and_true] at hpath
    exact FenceReachPlus.single ((hasFenceEdgeB_iff edges a b).mp hpath)
  | a, b :: b2 :: tl, last, _, hlast, hpath => by
    unfold validFencePath at hpath
    simp only [Bool.and_eq_true] at hpath
    have hedge : HasFenceEdge edges a b := (hasFenceEdgeB_iff edges a b).mp hpath.1
    have hlast' : (b2 :: tl).getLast? = some last := by
      simpa [List.getLast?] using hlast
    have hrec := validFencePath_reaches_last edges b (b2 :: tl) last (List.cons_ne_nil _ _) hlast' hpath.2
    exact FenceReachPlus.step hedge hrec

/-- **Soundness of cross-CB fence cycle witness (`fenceCycle_witness_sound`)**:
Whenever `fenceCycleTier edges w = .definite`, there exists a command buffer `c ∈ w` with a
genuine non-empty dependency cycle `FenceReachPlus edges c c`. -/
theorem fenceCycle_witness_sound {edges : List FenceDep} {w : List Nat}
    (h : fenceCycleTier edges w = .definite) :
    ∃ c, c ∈ w ∧ FenceReachPlus edges c c := by
  unfold fenceCycleTier at h
  split at h
  · rename_i hcyc
    unfold isFenceCycle at hcyc
    cases w with
    | nil => cases hcyc
    | cons a rest =>
      cases rest with
      | nil => cases hcyc
      | cons b tl =>
        dsimp only at hcyc
        cases hlast : (b :: tl).getLast? with
        | none => rw [hlast] at hcyc; cases hcyc
        | some last =>
          rw [hlast] at hcyc
          simp only [Bool.and_eq_true, beq_iff_eq] at hcyc
          obtain ⟨heq, hpath⟩ := hcyc
          subst heq
          exact ⟨a, List.mem_cons_self,
            validFencePath_reaches_last edges a (b :: tl) a (List.cons_ne_nil _ _) hlast hpath⟩
  · cases h

/-- **Zero-FP on acyclic fence graphs (`acyclic_never_flagged`)**:
If the cross-CB fence dependency graph is acyclic (`Acyclic edges`), NO witness `w` can ever
produce a finding (`fenceCycleTier edges w = .none`). -/
theorem acyclic_never_flagged {edges : List FenceDep} (hacyc : Acyclic edges) (w : List Nat) :
    fenceCycleTier edges w = .none := by
  cases ht : fenceCycleTier edges w with
  | none => rfl
  | suspect =>
    unfold fenceCycleTier at ht
    split at ht <;> cases ht
  | definite =>
    obtain ⟨c, _, hcyc⟩ := fenceCycle_witness_sound ht
    exact absurd hcyc (hacyc c)

end AIRLean.Api.FenceRules
