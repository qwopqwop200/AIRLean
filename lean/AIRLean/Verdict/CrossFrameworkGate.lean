import AIRLean.JsonUtil
import AIRLean.Verdict.Guards

/-! # 4-Way Cross-Framework Peer-Arbiter Gate (`Verdict/CrossFrameworkGate.lean`) -/

namespace AIRLean.Verdict.CrossFrameworkGate

open Lean AIRLean.Verdict
open AIRLean.JsonUtil (jArr jGet jStr)

inductive Framework where
  | mlx | torchMps | ggml | candle
  deriving DecidableEq, Repr, Inhabited

def Framework.ofString? : String → Option Framework
  | "mlx" => some .mlx
  | "torch" | "torch_mps" | "torch-mps" | "mps" | "pytorch" => some .torchMps
  | "ggml" | "llama.cpp" => some .ggml
  | "candle" => some .candle
  | _ => none

inductive MismatchKind where
  | value | special | index | exact | shape | dtype | tie | semantics | unknown
  deriving DecidableEq, Repr, Inhabited

def MismatchKind.isConfirmedEligible : MismatchKind → Bool
  | .value | .special | .index | .exact | .shape | .dtype => true
  | .tie | .semantics | .unknown => false

def MismatchKind.ofString : String → MismatchKind
  | "value" => .value | "special" => .special | "index" => .index | "exact" => .exact
  | "shape" => .shape | "dtype" => .dtype | "tie" => .tie | "semantics" => .semantics
  | _ => .unknown

inductive BoundStatus where
  | confirmed | within | unchecked | error
  deriving DecidableEq, Repr, Inhabited

def BoundStatus.ofString : String → BoundStatus
  | "confirmed" => .confirmed | "within" => .within | "error" => .error | _ => .unchecked

structure PeerResult where
  framework : Framework
  status : BoundStatus
  deriving DecidableEq, Repr, Inhabited

structure CrossFrameworkObs where
  blamed : Framework
  kind : MismatchKind
  reps : Nat
  freshReproduced : Bool
  blamedStatus : BoundStatus
  ownCpuStatus : BoundStatus := .unchecked
  peers : List PeerResult := []
  deriving DecidableEq, Repr, Inhabited

def hasIndependentPassingPeer (obs : CrossFrameworkObs) : Bool :=
  obs.peers.any fun p => p.framework != obs.blamed && p.status == .within

def hasArbiter (obs : CrossFrameworkObs) : Bool :=
  obs.ownCpuStatus == .within || hasIndependentPassingPeer obs

def conditions (obs : CrossFrameworkObs) : List (String × Bool) :=
  [("typed kind", obs.kind.isConfirmedEligible),
   ("3/3", decide (3 ≤ obs.reps)),
   ("fresh", obs.freshReproduced),
   ("blamed fails bound", obs.blamedStatus == .confirmed),
   ("independent peer or own CPU within", hasArbiter obs)]

def failingConditions (obs : CrossFrameworkObs) : List String :=
  (conditions obs).filterMap fun p => if p.2 then none else some p.1

def decideTier (obs : CrossFrameworkObs) : String :=
  if (conditions obs).all Prod.snd then CONFIRMED else SUSPECT

def CrossFrameworkObs.ofJson? (j : Json) : Option CrossFrameworkObs := do
  let blamed ← Framework.ofString? (jStr j "blamed")
  let reps : Nat := match strictInt (jGet j "reps") with | some (.ofNat n) => n | _ => 0
  let peers := (jArr j "peers").filterMap fun item =>
    (Framework.ofString? (jStr item "framework")).map fun fw =>
      { framework := fw, status := BoundStatus.ofString (jStr item "status") }
  pure {
    blamed, kind := MismatchKind.ofString (jStr j "kind"), reps,
    freshReproduced := pyEq (jGet j "fresh") (.str "REPRODUCED"),
    blamedStatus := BoundStatus.ofString (jStr j "blamed_status"),
    ownCpuStatus := BoundStatus.ofString (jStr j "own_cpu_status"), peers }

def rule (j : Json) : List (String × Bool) :=
  match CrossFrameworkObs.ofJson? j with
  | some obs => conditions obs
  | none => [("valid blamed framework", false)]

/-! ## Headline soundness theorems -/

theorem crossFramework_confirmed_sound {obs : CrossFrameworkObs}
    (h : decideTier obs = CONFIRMED) :
    obs.kind.isConfirmedEligible = true ∧
    3 ≤ obs.reps ∧
    obs.freshReproduced = true ∧
    obs.blamedStatus = .confirmed ∧
    (obs.ownCpuStatus = .within ∨
      ∃ p ∈ obs.peers, p.framework ≠ obs.blamed ∧ p.status = .within) := by
  unfold decideTier at h
  split at h
  · rename_i hall
    simp only [conditions, hasArbiter, hasIndependentPassingPeer, List.all_cons, List.all_nil,
      Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true,
      decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hall
    exact hall
  · simp [CONFIRMED, SUSPECT] at h

theorem crossFramework_no_peer_stays_suspect {obs : CrossFrameworkObs}
    (hcpu : obs.ownCpuStatus ≠ .within)
    (hpeers : ∀ p ∈ obs.peers, p.framework = obs.blamed ∨ p.status ≠ .within) :
    decideTier obs = SUSPECT := by
  have harb : hasArbiter obs = false := by
    simp only [hasArbiter, hasIndependentPassingPeer, Bool.or_eq_false_iff, beq_eq_false_iff_ne,
      List.any_eq_false, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
    exact ⟨hcpu, fun p hp ⟨hne, hst⟩ => (hpeers p hp).elim hne (· hst)⟩
  simp [decideTier, conditions, harb]

theorem crossFramework_self_peer_rejected (fw : Framework) (kind : MismatchKind)
    (reps : Nat) (fresh : Bool) (blamedSt : BoundStatus) :
    hasIndependentPassingPeer
      { blamed := fw, kind := kind, reps := reps, freshReproduced := fresh,
        blamedStatus := blamedSt, ownCpuStatus := .unchecked,
        peers := [{ framework := fw, status := .within }] } = false := by
  simp [hasIndependentPassingPeer]

theorem crossFramework_soft_kind_stays_suspect {obs : CrossFrameworkObs}
    (hsoft : obs.kind.isConfirmedEligible = false) :
    decideTier obs = SUSPECT := by
  simp [decideTier, conditions, hsoft]

end AIRLean.Verdict.CrossFrameworkGate
