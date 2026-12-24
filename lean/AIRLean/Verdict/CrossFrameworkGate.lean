import AIRLean.Verdict.Guards

/-!
# 4-Way Cross-Framework Peer-Arbiter Gate (`Verdict/CrossFrameworkGate.lean`)

Pure Lean verdict gate arbitrating 4-way differential testing across Apple Silicon GPU backends:
**MLX** vs **PyTorch MPS** vs **ggml** vs **Candle**.

A blamed framework `A` is promoted to `CONFIRMED` **if and only if** ALL four requirements hold:
1. **Typed mismatch kind**: `kind ∈ {value, special, index, exact, shape, dtype}` (never `tie`,
   `semantics`, or `unknown`).
2. **Reproducibility**: reproduced `≥ 3/3` times AND reproduced in a fresh process (`fresh = "REPRODUCED"`).
3. **Blamed fails proved bound**: exact rational/interval bound checker (`fuzzcheck` / `FpCert`)
   returns `BoundStatus.confirmed` on the blamed framework `A`.
4. **Independent peer or own CPU passes `within`**: at least one independent peer framework
   (`peer.framework ≠ A`, `peer.status = .within`) OR the blamed framework's own CPU backend
   (`ownCpuStatus = .within`) passes within the exact bound.

If no independent peer (and not own CPU) passes `within`, the finding strictly stays `SUSPECT`
(zero false positives by design).

## Headline theorems
* `crossFramework_confirmed_sound` — `decideTier obs = CONFIRMED` proves all 4 requirements,
  including an independent passing peer (`p.framework ≠ obs.blamed`) or passing own CPU
* `crossFramework_no_peer_stays_suspect` — when own CPU does not pass `within` and no independent
  peer passes `within`, `decideTier obs = SUSPECT`
* `crossFramework_self_peer_rejected` — listing the blamed framework itself as a peer cannot
  satisfy `hasIndependentPassingPeer`
* `crossFramework_soft_kind_stays_suspect` — soft/untyped mismatch kinds (`tie`, `semantics`,
  `unknown`) always stay `SUSPECT`
-/

namespace AIRLean.Verdict.CrossFrameworkGate

open Lean AIRLean.Verdict

/-- The four supported Apple Silicon GPU tensor frameworks in the 4-way peer arbiter. -/
inductive Framework where
  | mlx
  | torchMps
  | ggml
  | candle
  deriving DecidableEq, Repr, Inhabited

/-- Parse a framework name string (case-normalized token). -/
def Framework.ofString? : String → Option Framework
  | "mlx" => some .mlx
  | "torch" | "torch_mps" | "torch-mps" | "mps" | "pytorch" => some .torchMps
  | "ggml" | "llama.cpp" => some .ggml
  | "candle" => some .candle
  | _ => none

/-- Typed mismatch kind for cross-framework comparison. -/
inductive MismatchKind where
  | value
  | special
  | index
  | exact
  | shape
  | dtype
  | tie
  | semantics
  | unknown
  deriving DecidableEq, Repr, Inhabited

/-- Only hard/typed numeric or structural mismatch kinds are eligible for `CONFIRMED`.
Soft kinds (`tie`, `semantics`, `unknown`) always remain `SUSPECT`. -/
def MismatchKind.isConfirmedEligible : MismatchKind → Bool
  | .value | .special | .index | .exact | .shape | .dtype => true
  | .tie | .semantics | .unknown => false

/-- Parse a mismatch kind string. -/
def MismatchKind.ofString : String → MismatchKind
  | "value" => .value
  | "special" => .special
  | "index" => .index
  | "exact" => .exact
  | "shape" => .shape
  | "dtype" => .dtype
  | "tie" => .tie
  | "semantics" => .semantics
  | _ => .unknown

/-- Exact rational / interval bound evaluation status from Lean (`fuzzcheck` / `FpCert`). -/
inductive BoundStatus where
  | confirmed
  | within
  | unchecked
  | error
  deriving DecidableEq, Repr, Inhabited

/-- Parse a bound status string. -/
def BoundStatus.ofString : String → BoundStatus
  | "confirmed" => .confirmed
  | "within" => .within
  | "error" => .error
  | _ => .unchecked

/-- One peer framework's bound-check result on the exact same logical input tensor. -/
structure PeerResult where
  framework : Framework
  status : BoundStatus
  deriving DecidableEq, Repr, Inhabited

/-- Complete 4-way cross-framework differential observation for blaming framework `blamed`. -/
structure CrossFrameworkObs where
  blamed : Framework
  kind : MismatchKind
  reps : Nat
  freshReproduced : Bool
  blamedStatus : BoundStatus
  ownCpuStatus : BoundStatus := .unchecked
  peers : List PeerResult := []
  deriving DecidableEq, Repr, Inhabited

/-- True iff at least one peer framework strictly distinct from `obs.blamed` passes `within`. -/
def hasIndependentPassingPeer (obs : CrossFrameworkObs) : Bool :=
  obs.peers.any fun p => p.framework != obs.blamed && p.status == .within

/-- True iff either the blamed framework's own CPU backend OR an independent peer framework
passes `within`. -/
def hasArbiter (obs : CrossFrameworkObs) : Bool :=
  obs.ownCpuStatus == .within || hasIndependentPassingPeer obs

/-- Named gate conditions (matching `Verdict/Observed.lean` & `Verdict/FuzzGate.lean`). -/
def conditions (obs : CrossFrameworkObs) : List (String × Bool) :=
  [("typed kind", obs.kind.isConfirmedEligible),
   ("3/3", decide (3 ≤ obs.reps)),
   ("fresh", obs.freshReproduced),
   ("blamed fails bound", obs.blamedStatus == .confirmed),
   ("independent peer or own CPU within", hasArbiter obs)]

/-- Names of conditions that failed on `obs`. -/
def failingConditions (obs : CrossFrameworkObs) : List String :=
  (conditions obs).filterMap fun p => if p.2 then none else some p.1

/-- Pure Lean verdict decision: `CONFIRMED` iff every condition holds, otherwise `SUSPECT`. -/
def decideTier (obs : CrossFrameworkObs) : String :=
  if (conditions obs).all Prod.snd then CONFIRMED else SUSPECT

/-! ## JSON adapter (ready for `Verdict/Observed.lean` wiring) -/

private def jsonStr (j : Json) : String :=
  match j with
  | .str s => s
  | _ => ""

/-- Parse a `CrossFrameworkObs` from JSON observations (fail-closed on missing/unknown fields). -/
def CrossFrameworkObs.ofJson? (j : Json) : Option CrossFrameworkObs := do
  let blamed ← Framework.ofString? (jsonStr (get j "blamed"))
  let kind := MismatchKind.ofString (jsonStr (get j "kind"))
  let reps : Nat := match strictInt (get j "reps") with
    | some (.ofNat n) => n
    | _ => 0
  let freshReproduced := pyEq (get j "fresh") (.str "REPRODUCED")
  let blamedStatus := BoundStatus.ofString (jsonStr (get j "blamed_status"))
  let ownCpuStatus := BoundStatus.ofString (jsonStr (get j "own_cpu_status"))
  let peers : List PeerResult := match get j "peers" with
    | .arr a => a.toList.filterMap fun item =>
        match Framework.ofString? (jsonStr (get item "framework")) with
        | some fw => some { framework := fw, status := BoundStatus.ofString (jsonStr (get item "status")) }
        | none => none
    | _ => []
  pure { blamed, kind, reps, freshReproduced, blamedStatus, ownCpuStatus, peers }

/-- JSON rule adapter returning named `(condition, passed)` pairs (fails closed if `blamed` is invalid). -/
def rule (j : Json) : List (String × Bool) :=
  match CrossFrameworkObs.ofJson? j with
  | some obs => conditions obs
  | none => [("valid blamed framework", false)]

/-! ## Headline soundness theorems -/

/-- **Soundness of `CrossFrameworkGate.decideTier` at `CONFIRMED`**:
a blamed framework is `CONFIRMED` ONLY when:
1. the mismatch kind is typed (`value`/`special`/`index`/`exact`/`shape`/`dtype`),
2. reproduced `≥ 3/3` times AND in a fresh process,
3. the blamed framework fails the exact rational/interval bound (`blamedStatus = .confirmed`), AND
4. either own CPU passes `within` OR an independent peer framework (`p.framework ≠ obs.blamed`)
   passes `within`. -/
theorem crossFramework_confirmed_sound {obs : CrossFrameworkObs}
    (h : decideTier obs = CONFIRMED) :
    obs.kind.isConfirmedEligible = true ∧
    3 ≤ obs.reps ∧
    obs.freshReproduced = true ∧
    obs.blamedStatus = .confirmed ∧
    (obs.ownCpuStatus = .within ∨
      ∃ p ∈ obs.peers, p.framework ≠ obs.blamed ∧ p.status = .within) := by
  unfold decideTier at h
  have hall : (conditions obs).all Prod.snd = true := by
    split at h
    · assumption
    · simp [CONFIRMED, SUSPECT] at h
  simp only [conditions, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at hall
  rcases hall with ⟨hkind, hreps, hfresh, hblamed, harb⟩
  refine ⟨hkind, hreps, hfresh, hblamed, ?_⟩
  unfold hasArbiter hasIndependentPassingPeer at harb
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true, bne_iff_ne] at harb
  rcases harb with hcpu | ⟨p, hp, hne, hst⟩
  · exact Or.inl hcpu
  · exact Or.inr ⟨p, hp, hne, hst⟩

/-- **Zero-FP when no independent peer or own CPU passes**:
if own CPU does not pass `within` AND no independent peer framework passes `within`,
then `decideTier obs` MUST stay `SUSPECT` (never `CONFIRMED`). -/
theorem crossFramework_no_peer_stays_suspect {obs : CrossFrameworkObs}
    (hcpu : obs.ownCpuStatus ≠ .within)
    (hpeers : ∀ p ∈ obs.peers, p.framework = obs.blamed ∨ p.status ≠ .within) :
    decideTier obs = SUSPECT := by
  unfold decideTier
  have harb : hasArbiter obs = false := by
    unfold hasArbiter hasIndependentPassingPeer
    have hc : (obs.ownCpuStatus == .within) = false := by
      cases h : (obs.ownCpuStatus == .within) with
      | false => rfl
      | true => exact absurd (beq_iff_eq.mp h) hcpu
    have hp : (obs.peers.any fun p => p.framework != obs.blamed && p.status == .within) = false := by
      cases h : (obs.peers.any fun p => p.framework != obs.blamed && p.status == .within) with
      | false => rfl
      | true =>
        simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
        obtain ⟨p, hmem, hne, hst⟩ := h
        rcases hpeers p hmem with heq | hnst
        · exact absurd heq hne
        · exact absurd hst hnst
    simp [hc, hp]
  simp [conditions, harb]

/-- Self-arbitration is impossible: a peer entry for `obs.blamed` itself never counts as an
independent passing peer. -/
theorem crossFramework_self_peer_rejected (fw : Framework) (kind : MismatchKind)
    (reps : Nat) (fresh : Bool) (blamedSt : BoundStatus) :
    hasIndependentPassingPeer
      { blamed := fw, kind := kind, reps := reps, freshReproduced := fresh,
        blamedStatus := blamedSt, ownCpuStatus := .unchecked,
        peers := [{ framework := fw, status := .within }] } = false := by
  simp [hasIndependentPassingPeer]

/-- Soft or untyped mismatch kinds (`tie`, `semantics`, `unknown`) always stay `SUSPECT`. -/
theorem crossFramework_soft_kind_stays_suspect {obs : CrossFrameworkObs}
    (hsoft : obs.kind.isConfirmedEligible = false) :
    decideTier obs = SUSPECT := by
  simp [decideTier, conditions, hsoft]

end AIRLean.Verdict.CrossFrameworkGate
