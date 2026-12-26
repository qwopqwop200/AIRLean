import AIRLean.Api.ApiRules

/-!
# `MTLFence` Intra-Encoder Self-Wait & Cross-CB Cycle Deadlock Checker (`AIRLean.Api.FenceRules`)
-/

namespace AIRLean.Api.FenceRules
open AIRLean.ApiRules

/-! ## 1. Metal 3 intra-encoder self-wait -/

structure FenceOp where
  n : Nat
  enc : Nat
  cb : Nat
  q : Nat
  fence : Nat
  isUpdate : Bool
  mtl4Stages : Option Nat := none
  deriving DecidableEq, Repr

def isSelfWait (u w : FenceOp) : Bool :=
  u.isUpdate && !w.isUpdate && u.mtl4Stages.isNone && w.mtl4Stages.isNone &&
    u.enc == w.enc && u.fence == w.fence && decide (u.n < w.n)

def selfWaitTier (ops : List FenceOp) : Tier :=
  if ops.any (fun u => ops.any (isSelfWait u)) then .definite else .none

theorem selfWait_always_illegal (ops : List FenceOp) :
    selfWaitTier ops = .definite ↔
      ∃ u ∈ ops, ∃ w ∈ ops,
        u.isUpdate = true ∧ w.isUpdate = false ∧
        u.mtl4Stages = none ∧ w.mtl4Stages = none ∧
        u.enc = w.enc ∧ u.fence = w.fence ∧ u.n < w.n := by
  simp [selfWaitTier, isSelfWait, Option.isNone_iff_eq_none, and_assoc]

/-! ## 2. Cross-CB fence wait-for graph & cyclic deadlock witnesses -/

inductive FenceDepKind where
  | fenceWait (fence : Nat) | queueOrder (q : Nat)
  deriving DecidableEq, Repr

structure FenceDep where
  waiterCb : Nat
  providerCb : Nat
  kind : FenceDepKind
  deriving DecidableEq, Repr

def HasFenceEdge (edges : List FenceDep) (a b : Nat) : Prop :=
  ∃ e ∈ edges, e.waiterCb = a ∧ e.providerCb = b

inductive FenceReachPlus (edges : List FenceDep) : Nat → Nat → Prop
  | single {a b : Nat} : HasFenceEdge edges a b → FenceReachPlus edges a b
  | step {a b c : Nat} : HasFenceEdge edges a b → FenceReachPlus edges b c → FenceReachPlus edges a c

def Acyclic (edges : List FenceDep) : Prop := ∀ c, ¬ FenceReachPlus edges c c

def hasFenceEdgeB (edges : List FenceDep) (a b : Nat) : Bool :=
  edges.any fun e => e.waiterCb == a && e.providerCb == b

theorem hasFenceEdgeB_iff (edges : List FenceDep) (a b : Nat) :
    hasFenceEdgeB edges a b = true ↔ HasFenceEdge edges a b := by
  simp [hasFenceEdgeB, HasFenceEdge]

def validFencePath (edges : List FenceDep) : List Nat → Bool
  | [] | [_] => true
  | a :: b :: rest => hasFenceEdgeB edges a b && validFencePath edges (b :: rest)

def isFenceCycle (edges : List FenceDep) : List Nat → Bool
  | [] | [_] => false
  | a :: rest => match rest.getLast? with | some last => (a == last) && validFencePath edges (a :: rest) | none => false

def fenceCycleTier (edges : List FenceDep) (w : List Nat) : Tier :=
  if isFenceCycle edges w then .definite else .none

private theorem validFencePath_reaches_last (edges : List FenceDep) :
    ∀ (a : Nat) (rest : List Nat) (last : Nat),
      rest ≠ [] → rest.getLast? = some last → validFencePath edges (a :: rest) = true →
      FenceReachPlus edges a last
  | _, [], _, hne, _, _ => absurd rfl hne
  | a, [b], last, _, hlast, hpath => by
    simp_all [validFencePath, hasFenceEdgeB_iff]; exact .single hpath
  | a, b :: b2 :: tl, last, _, hlast, hpath => by
    unfold validFencePath at hpath; simp only [Bool.and_eq_true] at hpath
    exact .step ((hasFenceEdgeB_iff edges a b).mp hpath.1)
      (validFencePath_reaches_last edges b (b2 :: tl) last (List.cons_ne_nil _ _)
        (by simpa [List.getLast?] using hlast) hpath.2)

theorem fenceCycle_witness_sound {edges : List FenceDep} {w : List Nat}
    (h : fenceCycleTier edges w = .definite) : ∃ c, c ∈ w ∧ FenceReachPlus edges c c := by
  unfold fenceCycleTier at h; split at h
  · rename_i hcyc
    match w with
    | [] | [_] => cases hcyc
    | a :: b :: tl =>
      unfold isFenceCycle at hcyc; dsimp only at hcyc
      cases hlast : (b :: tl).getLast? with
      | none => simp [hlast] at hcyc
      | some last =>
        simp only [hlast, Bool.and_eq_true, beq_iff_eq] at hcyc
        obtain ⟨rfl, hpath⟩ := hcyc
        exact ⟨a, .head _, validFencePath_reaches_last edges a (b :: tl) a (List.cons_ne_nil _ _) hlast hpath⟩
  · cases h

theorem acyclic_never_flagged {edges : List FenceDep} (hacyc : Acyclic edges) (w : List Nat) :
    fenceCycleTier edges w = .none := by
  unfold fenceCycleTier; split
  · rename_i h; obtain ⟨c, _, hc⟩ := @fenceCycle_witness_sound edges w (by simp [fenceCycleTier, h])
    exact absurd hc (hacyc c)
  · rfl

end AIRLean.Api.FenceRules
