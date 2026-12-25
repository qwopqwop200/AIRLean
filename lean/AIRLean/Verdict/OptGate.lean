import Lean.Data.Json
import AIRLean.IR.Parse
import AIRLean.Verdict.Assumptions
import AIRLean.Verdict.BarrierLint
import AIRLean.Verdict.FeatureCheck
import AIRLean.Verdict.PrecisionLint
import AIRLean.Overflow.ShiftAlignCheck

namespace AIRLean.Verdict.OptGate

/-!
# AI Kernel Auto-Optimization Verifier Gate (`AIRLean.Verdict.OptGate`)

Lean-decided acceptance gate for automated kernel optimization loops (`airlean verify-opt`,
`Cmd.NativeCli` / `AIRLean.Native.Pipeline`).

The native driver compiles candidate kernels, collects Lean Stage B safety findings, differential
outputs, and Lean `proveCheck --equiv` results, and sends the structured summary to `verdictcheck`
(`op = "opt_gate"`). Only this Lean decider emits the final verdict (`accept` / `reject` /
`unverified`) and rejection reasons.

Key invariants proved below:
* `decide_accept_implies_safe`: `accept` requires clean compile, zero strong safety findings,
  zero differential mismatches, and non-refuted equivalence.
* `decide_strict_accept_requires_proved`: in `strict` mode, `accept` requires a Lean `proved`
  equivalence verdict on an allowed equivalence tier.
* `decide_compile_fail_rejects`, `decide_safety_bug_rejects`, `decide_diff_mismatch_rejects`,
  `decide_equiv_refuted_rejects`: any compile error, strong safety finding, differential mismatch,
  or refuted equivalence unconditionally produces `reject`.
* `decide_strict_unproved_never_accepts`: in `strict` mode, an unproved/skipped equivalence never
  produces `accept`.
* `decide_monotone_strict`: enabling `strict` never weakens a `reject`/`unverified` into `accept`.
-/

open Lean

/-- Equivalence status reported by `proveCheck --equiv`. -/
inductive EquivStatus where
  | proved
  | refuted
  | unknown
  | skipped
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Equivalence tier requested or achieved for `proveCheck --equiv`. -/
inductive EquivTierKind where
  | bitExact
  | idealReal
  | boundedError
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Gate verdict emitted by `OptGate.decide`. -/
inductive OptVerdict where
  | accept
  | reject
  | unverified
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Fail-closed assurance badge emitted by `OptGate.classifyBadge`. -/
inductive AssuranceBadge where
  | ok
  | scoped
  | warn
  | tainted
  | fail
  deriving Repr, BEq, DecidableEq, Inhabited

def AssuranceBadge.toString : AssuranceBadge → String
  | .ok => "[OK]"
  | .scoped => "[SCOPED]"
  | .warn => "[WARN]"
  | .tainted => "[TAINTED]"
  | .fail => "[FAIL]"

/-- Canonical machine-readable rejection/unverified reason codes. -/
inductive RejectReason where
  | specDigestMismatch
  | compileFailed
  | safetyBug
  | suspectSafety
  | diffMismatch
  | equivRefuted
  | precisionRisk
  | equivTierDisallowed
  | unprovedInStrictMode
  | equivNotProved
  deriving Repr, BEq, DecidableEq, Inhabited

def EquivStatus.ofString : String → Option EquivStatus
  | "proved" => some .proved
  | "refuted" => some .refuted
  | "unknown" | "partial" => some .unknown
  | "skipped" | "none" | "" => some .skipped
  | _ => none

def EquivTierKind.ofString : String → Option EquivTierKind
  | "bit_exact" | "bit-exact" | "" => some .bitExact
  | "ideal_real" | "ideal-real" => some .idealReal
  | "bounded_error" | "bounded-error" => some .boundedError
  | _ => none

def OptVerdict.toString : OptVerdict → String
  | .accept => "accept"
  | .reject => "reject"
  | .unverified => "unverified"

def RejectReason.toString : RejectReason → String
  | .specDigestMismatch => "spec_digest_mismatch"
  | .compileFailed => "compile_failed"
  | .safetyBug => "safety_bug"
  | .suspectSafety => "suspect_safety"
  | .diffMismatch => "diff_mismatch"
  | .equivRefuted => "equiv_refuted"
  | .precisionRisk => "precision_risk"
  | .equivTierDisallowed => "equiv_tier_disallowed"
  | .unprovedInStrictMode => "unproved_in_strict_mode"
  | .equivNotProved => "equiv_not_proved"

def OptVerdict.exitCode : OptVerdict → Nat
  | .accept => 0
  | .reject => 1
  | .unverified => 3

/-- Input evidence and policy for the optimization verification gate. -/
structure OptGateReq where
  compileOk : Bool
  strongSafety : Nat
  suspectSafety : Nat := 0
  diffMismatch : Bool := false
  equivStatus : EquivStatus := .skipped
  equivTier : EquivTierKind := .bitExact
  precisionLeads : Nat := 0
  strict : Bool := true
  allowIdealReal : Bool := false
  allowBoundedError : Bool := false
  rejectSuspect : Bool := false
  rejectPrecisionRisk : Bool := false
  allowNoop : Bool := false
  uncomparedCount : Nat := 0
  fastMath : Bool := false
  skipProve : Bool := false
  baselineSha256 : Option String := none
  candidateSha256 : Option String := none
  specSha256 : Option String := none
  specSha256Mismatch : Bool := false
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Whether `req.equivTier` is permitted by the request's policy flags. -/
def OptGateReq.tierAllowed (req : OptGateReq) : Bool :=
  match req.equivTier with
  | .bitExact => true
  | .idealReal => req.allowIdealReal
  | .boundedError => req.allowBoundedError

/-- Explicit list of verification scope relaxations and bypass flags present in `req`. -/
def disclosedGaps (req : OptGateReq) : List String :=
  (if req.allowNoop then ["allow-noop"] else []) ++
  (if req.uncomparedCount > 0 then ["uncompared-buffers"] else []) ++
  (if req.fastMath then ["fast-math"] else []) ++
  (match req.equivTier with
   | .bitExact => []
   | .idealReal => ["equiv-tier:ideal-real"]
   | .boundedError => ["equiv-tier:bounded-error"]) ++
  (if req.skipProve then ["skip-prove"] else []) ++
  (if !req.strict then ["mode:fast"] else []) ++
  (if !req.rejectSuspect && req.suspectSafety > 0 then ["suspect-ignored"] else [])

/-- True when a verification bypass or relaxation taints strict assurance (`allow_noop`,
`skip_prove`, or non-strict `fast` mode). -/
def isTainted (req : OptGateReq) : Bool :=
  req.allowNoop || req.skipProve || !req.strict

/-- Canonical assumption IDs (from `AIRLean.Verdict.Assumptions`) relied upon by this gate request. -/
def assumptions (req : OptGateReq) : List String :=
  ["A-LLVM14", "A-MEM", "A-SIMD"] ++
  (if req.fastMath then ["A-APPLE-FLOAT"] else ["A-IEEE754"]) ++
  (if req.equivTier == .boundedError && req.fastMath then ["A-IEEE754"] else []) ++
  (if req.equivStatus != .skipped && !req.skipProve then
    ["A-PROVE-DISJOINT-BUFS", "A-OPAQUE-POINTWISE"]
   else []) ++
  (if req.equivTier == .idealReal then ["A-IDEAL-REAL"] else [])

/-- Fail-closed assurance badge classification derived purely in Lean from `req` and `verdict`. -/
def classifyBadge (req : OptGateReq) (verdict : OptVerdict) : AssuranceBadge :=
  match verdict with
  | .reject => .fail
  | .unverified => if isTainted req then .tainted else .scoped
  | .accept =>
    if isTainted req then .tainted
    else if req.precisionLeads > 0 || req.suspectSafety > 0 then .warn
    else if req.uncomparedCount > 0 || req.fastMath || req.equivTier != .bitExact then .scoped
    else .ok

/-- Gate output: Lean-decided verdict, ordered reason list, disclosed gaps, assumptions, badge, and digests. -/
structure OptGateRes where
  verdict : OptVerdict
  reasons : List RejectReason
  tainted : Bool := false
  disclosedGaps : List String := []
  assumptions : List String := []
  badge : AssuranceBadge := .fail
  baselineSha256 : Option String := none
  candidateSha256 : Option String := none
  specSha256 : Option String := none
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Collect hard rejection reasons that hold regardless of `strict` vs `fast` mode. -/
def hardRejectReasons (req : OptGateReq) : List RejectReason :=
  (if req.specSha256Mismatch then [.specDigestMismatch] else []) ++
  (if !req.compileOk then [.compileFailed] else []) ++
  (if req.strongSafety > 0 then [.safetyBug] else []) ++
  (if req.rejectSuspect && req.suspectSafety > 0 then [.suspectSafety] else []) ++
  (if req.diffMismatch then [.diffMismatch] else []) ++
  (if req.equivStatus == .refuted then [.equivRefuted] else []) ++
  (if req.rejectPrecisionRisk && req.precisionLeads > 0 then [.precisionRisk] else []) ++
  (if req.equivStatus == .proved && !req.tierAllowed then [.equivTierDisallowed] else [])

/-- Pure Lean decision rule for `airlean verify-opt`. -/
def decide (req : OptGateReq) : OptGateRes :=
  let hard := hardRejectReasons req
  let (verdict, reasons) : OptVerdict × List RejectReason :=
    if !hard.isEmpty then
      (.reject, hard)
    else
      match req.equivStatus with
      | .proved => (.accept, [])
      | .refuted => (.reject, [.equivRefuted])
      | .unknown | .skipped =>
        if req.strict then
          (.reject, [.unprovedInStrictMode])
        else
          (.unverified, [.equivNotProved])
  { verdict
    reasons
    tainted := isTainted req
    disclosedGaps := disclosedGaps req
    assumptions := assumptions req
    badge := classifyBadge req verdict
    baselineSha256 := req.baselineSha256
    candidateSha256 := req.candidateSha256
    specSha256 := req.specSha256 }

/-! ## Soundness & monotonicity theorems -/

private theorem equivStatus_beq_iff (a b : EquivStatus) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem hardRejectReasons_nil_iff (req : OptGateReq) :
    hardRejectReasons req = [] ↔
      req.specSha256Mismatch = false ∧
      req.compileOk = true ∧
      req.strongSafety = 0 ∧
      (req.rejectSuspect = true → req.suspectSafety = 0) ∧
      req.diffMismatch = false ∧
      req.equivStatus ≠ .refuted ∧
      (req.rejectPrecisionRisk = true → req.precisionLeads = 0) ∧
      (req.equivStatus = .proved → req.tierAllowed = true) := by
  unfold hardRejectReasons
  simp only [List.append_eq_nil_iff, ite_eq_right_iff, reduceCtorEq, imp_false,
    Bool.not_eq_true, Bool.and_eq_true, equivStatus_beq_iff,
    decide_eq_true_eq, Nat.not_lt, Nat.le_zero, not_and, Bool.not_eq_false']
  constructor
  · intro ⟨⟨⟨⟨⟨⟨⟨hsp, hc⟩, hs⟩, hss⟩, hd⟩, hr⟩, hpl⟩, ht⟩
    exact ⟨hsp, hc, hs, hss, hd, hr, hpl, ht⟩
  · intro ⟨hsp, hc, hs, hss, hd, hr, hpl, ht⟩
    exact ⟨⟨⟨⟨⟨⟨⟨hsp, hc⟩, hs⟩, hss⟩, hd⟩, hr⟩, hpl⟩, ht⟩

/-- Any `accept` verdict guarantees clean compilation, zero strong safety findings, zero
differential mismatches, and non-refuted equivalence. -/
theorem decide_accept_implies_safe (req : OptGateReq)
    (h : (decide req).verdict = .accept) :
    req.compileOk = true ∧ req.strongSafety = 0 ∧ req.diffMismatch = false ∧
      req.equivStatus ≠ .refuted := by
  unfold decide at h
  cases hh : (hardRejectReasons req).isEmpty with
  | false => simp [hh] at h
  | true =>
    have hnil : hardRejectReasons req = [] := List.isEmpty_iff.mp hh
    obtain ⟨_, hc, hs, _, hd, hr, _, _⟩ := (hardRejectReasons_nil_iff req).mp hnil
    exact ⟨hc, hs, hd, hr⟩

/-- In `strict` mode, `accept` requires a Lean `proved` equivalence verdict on an allowed tier. -/
theorem decide_strict_accept_requires_proved (req : OptGateReq)
    (hstrict : req.strict = true) (h : (decide req).verdict = .accept) :
    req.equivStatus = .proved ∧ req.tierAllowed = true := by
  unfold decide at h
  cases hh : (hardRejectReasons req).isEmpty with
  | false => simp [hh] at h
  | true =>
    have hnil : hardRejectReasons req = [] := List.isEmpty_iff.mp hh
    obtain ⟨_, _, _, _, _, _, _, ht⟩ := (hardRejectReasons_nil_iff req).mp hnil
    simp only [hh, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases he : req.equivStatus with
    | proved => exact ⟨rfl, ht he⟩
    | refuted => simp [he] at h
    | unknown => simp [he, hstrict] at h
    | skipped => simp [he, hstrict] at h

/-- A specification SHA-256 mismatch unconditionally produces `reject`. -/
theorem decide_spec_digest_mismatch_rejects (req : OptGateReq)
    (h : req.specSha256Mismatch = true) :
    (decide req).verdict = .reject := by
  unfold decide
  have hne : hardRejectReasons req ≠ [] := by
    intro hnil
    have := ((hardRejectReasons_nil_iff req).mp hnil).1
    simp [h] at this
  have his : (hardRejectReasons req).isEmpty = false := by
    cases hh : hardRejectReasons req with
    | nil => exact absurd hh hne
    | cons _ _ => rfl
  simp [his]

/-- Compilation failure unconditionally produces `reject`. -/
theorem decide_compile_fail_rejects (req : OptGateReq)
    (h : req.compileOk = false) :
    (decide req).verdict = .reject := by
  unfold decide
  have hne : hardRejectReasons req ≠ [] := by
    intro hnil
    have := ((hardRejectReasons_nil_iff req).mp hnil).2.1
    simp [h] at this
  have his : (hardRejectReasons req).isEmpty = false := by
    cases hh : hardRejectReasons req with
    | nil => exact absurd hh hne
    | cons _ _ => rfl
  simp [his]

/-- Any strong (`DEFINITE`/`CONFIRMED`) safety bug unconditionally produces `reject`. -/
theorem decide_safety_bug_rejects (req : OptGateReq)
    (h : req.strongSafety > 0) :
    (decide req).verdict = .reject := by
  unfold decide
  have hne : hardRejectReasons req ≠ [] := by
    intro hnil
    have := ((hardRejectReasons_nil_iff req).mp hnil).2.2.1
    omega
  have his : (hardRejectReasons req).isEmpty = false := by
    cases hh : hardRejectReasons req with
    | nil => exact absurd hh hne
    | cons _ _ => rfl
  simp [his]

/-- Any concrete differential mismatch unconditionally produces `reject`. -/
theorem decide_diff_mismatch_rejects (req : OptGateReq)
    (h : req.diffMismatch = true) :
    (decide req).verdict = .reject := by
  unfold decide
  have hne : hardRejectReasons req ≠ [] := by
    intro hnil
    have := ((hardRejectReasons_nil_iff req).mp hnil).2.2.2.2.1
    simp [h] at this
  have his : (hardRejectReasons req).isEmpty = false := by
    cases hh : hardRejectReasons req with
    | nil => exact absurd hh hne
    | cons _ _ => rfl
  simp [his]

/-- Any Lean-refuted equivalence counterexample unconditionally produces `reject`. -/
theorem decide_equiv_refuted_rejects (req : OptGateReq)
    (h : req.equivStatus = .refuted) :
    (decide req).verdict = .reject := by
  unfold decide
  have hne : hardRejectReasons req ≠ [] := by
    intro hnil
    exact ((hardRejectReasons_nil_iff req).mp hnil).2.2.2.2.2.1 h
  have his : (hardRejectReasons req).isEmpty = false := by
    cases hh : hardRejectReasons req with
    | nil => exact absurd hh hne
    | cons _ _ => rfl
  simp [his]

/-- In `strict` mode, an unproved or skipped equivalence never yields `accept`. -/
theorem decide_strict_unproved_never_accepts (req : OptGateReq)
    (hstrict : req.strict = true) (hne : req.equivStatus ≠ .proved) :
    (decide req).verdict ≠ .accept := by
  intro hacc
  exact hne (decide_strict_accept_requires_proved req hstrict hacc).1

/-- Tightening from `fast` (`strict = false`) to `strict = true` is monotone: anything accepted
under `strict = true` is also accepted under `strict = false`. -/
theorem decide_monotone_strict (req : OptGateReq)
    (h : (decide { req with strict := true }).verdict = .accept) :
    (decide { req with strict := false }).verdict = .accept := by
  have hhard : hardRejectReasons { req with strict := false } =
      hardRejectReasons { req with strict := true } := by
    rfl
  unfold decide at h ⊢
  rw [hhard]
  cases hh : (hardRejectReasons { req with strict := true }).isEmpty with
  | false => simp [hh] at h
  | true =>
    simp only [hh, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases he : req.equivStatus <;> simp [he] at h ⊢

/-- Untainted requests always run in `strict` mode with neither `allowNoop` nor `skipProve`. -/
theorem untainted_implies_strict_no_bypass (req : OptGateReq)
    (h : isTainted req = false) :
    req.strict = true ∧ req.allowNoop = false ∧ req.skipProve = false := by
  unfold isTainted at h
  cases hs : req.strict <;> cases hn : req.allowNoop <;> cases hp : req.skipProve <;>
    simp [hs, hn, hp] at h ⊢

/-- An `[OK]` assurance badge guarantees an accepted, strict, bit-exact, untainted run with zero
uncompared buffers and `-fno-fast-math`. -/
theorem badge_ok_implies_accepted_clean (req : OptGateReq)
    (h : classifyBadge req (decide req).verdict = .ok) :
    (decide req).verdict = .accept ∧
    req.strict = true ∧
    req.equivTier = .bitExact ∧
    req.allowNoop = false ∧
    req.uncomparedCount = 0 ∧
    req.fastMath = false ∧
    req.skipProve = false := by
  unfold classifyBadge at h
  cases hv : (decide req).verdict with
  | reject => simp [hv] at h
  | unverified =>
    simp only [hv] at h
    cases ht : isTainted req <;> simp [ht] at h
  | accept =>
    simp only [hv] at h
    cases ht : isTainted req with
    | true => simp [ht] at h
    | false =>
      obtain ⟨hstrict, hnoop, hskip⟩ := untainted_implies_strict_no_bypass req ht
      simp only [ht, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i _ hscoped
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hscoped
          obtain ⟨⟨hunc, hfm⟩, htier⟩ := hscoped
          have hunc0 : req.uncomparedCount = 0 := by omega
          have hfm0 : req.fastMath = false := by
            cases hfm' : req.fastMath with
            | false => rfl
            | true => exact absurd hfm' hfm
          have htier0 : req.equivTier = .bitExact := by
            cases htier' : req.equivTier with
            | bitExact => rfl
            | idealReal => exact absurd (by rw [htier']; decide) htier
            | boundedError => exact absurd (by rw [htier']; decide) htier
          exact ⟨rfl, hstrict, htier0, hnoop, hunc0, hfm0, hskip⟩

/-- Every assumption ID emitted by `OptGate.assumptions` is registered in `AIRLean.Verdict.Assumptions`. -/
theorem assumptions_all_known (req : OptGateReq) :
    ∀ id ∈ assumptions req, AIRLean.Verdict.Assumptions.isKnown id = true := by
  intro id hmem
  unfold assumptions at hmem
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with (((h1 | h2) | h3) | h4) | h5
  · rcases h1 with rfl | rfl | rfl <;> decide
  · split at h2 <;> simp at h2 <;> subst h2 <;> decide
  · split at h3 <;> simp at h3 <;> subst h3 <;> decide
  · split at h4
    · simp at h4; rcases h4 with rfl | rfl <;> decide
    · simp at h4
  · split at h5 <;> simp at h5 <;> subst h5 <;> decide

/-! ## JSON codecs for `verdictcheck` (`opt_gate` and `opt_lint`) -/

private def getBool (j : Json) (k : String) (d : Bool) : Except String Bool :=
  match j.getObjVal? k with
  | .error _ => pure d
  | .ok .null => pure d
  | .ok (.bool b) => pure b
  | .ok v => throw s!"opt_gate: {k} is not a bool: {v.compress}"

private def getNat (j : Json) (k : String) (d : Nat) : Except String Nat :=
  match j.getObjVal? k with
  | .error _ => pure d
  | .ok .null => pure d
  | .ok v =>
    match v.getInt? with
    | .ok i => if i ≥ 0 then pure i.toNat else throw s!"opt_gate: {k} is negative"
    | .error _ => throw s!"opt_gate: {k} is not an int: {v.compress}"

private def getStr (j : Json) (k : String) (d : String) : Except String String :=
  match j.getObjVal? k with
  | .error _ => pure d
  | .ok .null => pure d
  | .ok (.str s) => pure s
  | .ok v => throw s!"opt_gate: {k} is not a string: {v.compress}"

private def getOptStr (j : Json) (k : String) : Except String (Option String) :=
  match j.getObjVal? k with
  | .error _ => pure none
  | .ok .null => pure none
  | .ok (.str s) => pure (if s.isEmpty then none else some s)
  | .ok v => throw s!"opt_gate: {k} is not a string: {v.compress}"

def OptGateReq.ofJson (j : Json) : Except String OptGateReq := do
  let compileOk ← getBool j "compile_ok" false
  let strongSafety ← getNat j "strong_safety" 0
  let suspectSafety ← getNat j "suspect_safety" 0
  let diffMismatch ← getBool j "diff_mismatch" false
  let eqStr ← getStr j "equiv_status" "skipped"
  let some equivStatus := EquivStatus.ofString eqStr
    | throw s!"opt_gate: unknown equiv_status {eqStr}"
  let tierStr ← getStr j "equiv_tier" "bit_exact"
  let some equivTier := EquivTierKind.ofString tierStr
    | throw s!"opt_gate: unknown equiv_tier {tierStr}"
  let precisionLeads ← getNat j "precision_leads" 0
  let strict ← getBool j "strict" true
  let allowIdealReal ← getBool j "allow_ideal_real" false
  let allowBoundedError ← getBool j "allow_bounded_error" false
  let rejectSuspect ← getBool j "reject_suspect" false
  let rejectPrecisionRisk ← getBool j "reject_precision_risk" false
  let allowNoop ← getBool j "allow_noop" false
  let uncomparedCount ← getNat j "uncompared_count" 0
  let fastMath ← getBool j "fast_math" false
  let skipProve ← getBool j "skip_prove" false
  let baselineSha256 ← getOptStr j "baseline_sha256"
  let candidateSha256 ← getOptStr j "candidate_sha256"
  let specSha256 ← getOptStr j "spec_sha256"
  let specSha256Mismatch ← getBool j "spec_sha256_mismatch" false
  pure {
    compileOk, strongSafety, suspectSafety, diffMismatch,
    equivStatus, equivTier, precisionLeads, strict,
    allowIdealReal, allowBoundedError, rejectSuspect, rejectPrecisionRisk,
    allowNoop, uncomparedCount, fastMath, skipProve,
    baselineSha256, candidateSha256, specSha256, specSha256Mismatch
  }

abbrev OptGateReq.fromJson? := OptGateReq.ofJson

def OptGateRes.toJson (r : OptGateRes) : Json :=
  let digestFields : List (String × Json) :=
    (match r.baselineSha256 with | some h => [("baseline_sha256", .str h)] | none => []) ++
    (match r.candidateSha256 with | some h => [("candidate_sha256", .str h)] | none => []) ++
    (match r.specSha256 with | some h => [("spec_sha256", .str h)] | none => [])
  let optDigest : List (String × Json) :=
    if digestFields.isEmpty then [] else [("digests", Json.mkObj digestFields)]
  Json.mkObj ([
    ("verdict", .str r.verdict.toString),
    ("accepted", .bool (r.verdict == .accept)),
    ("exit_code", .num r.verdict.exitCode),
    ("reasons", .arr (r.reasons.map fun x => .str x.toString).toArray),
    ("tainted", .bool r.tainted),
    ("disclosed_gaps", .arr (r.disclosedGaps.map .str).toArray),
    ("assumptions", .arr (r.assumptions.map .str).toArray),
    ("assurance_badge", .str r.badge.toString),
    ("decider", .str "verdictcheck:opt_gate")
  ] ++ optDigest)

def answerGate (j : Json) : Except String Json := do
  let req ← OptGateReq.ofJson j
  pure (decide req).toJson

private def shiftOpStr : AIRLean.IR.BinOp → String
  | .shl => "shl"
  | .lshr => "lshr"
  | .ashr => "ashr"
  | _ => "other"

/-- Combined Lean static lint + feature-matrix query (`op = "opt_lint"`) on an AIR `.ll` module:
runs `PrecisionLint`, `BarrierLint`, `ShiftAlignCheck`, and `FeatureCheck` in one call. -/
def answerLint (j : Json) : Except String Json := do
  let text ← match j.getObjVal? "text" with
    | .ok (.str s) => pure s
    | _ => throw "opt_lint: text is not a string"
  let kernel? : Option String := match j.getObjVal? "kernel" with
    | .ok (.str s) => if s.isEmpty then none else some s
    | _ => none
  let m ← match AIRLean.IR.Parse.parseModule text.toUTF8 with
    | .ok m => pure m
    | .error e => throw s!"opt_lint: parse failed at line {e.line}: {e.msg}"
  let precLeads := PrecisionLint.ofModule m kernel?
  let barLeads : List (String × List BarrierLint.Lead) :=
    match kernel? with
    | some k => [(k, BarrierLint.leads m k)]
    | none => m.kernels.map fun ki => (ki.name, BarrierLint.leads m ki.name)
  let shiftLeads := AIRLean.Overflow.scanShiftCountLeads m
  let privAtomicLeads := AIRLean.Overflow.scanPrivateScopedAtomics m
  let feat := FeatureCheck.checkModuleFeatures m
  let precJson := precLeads.flatMap fun (_, ls) => ls.map fun p => Json.mkObj [
    ("function", .str p.function),
    ("line", .num p.line),
    ("trunc_line", .num p.truncLine),
    ("kind", .str p.kind),
    ("rule", .str p.rule),
    ("tier", .str p.tier),
    ("detail", .str p.detail)
  ]
  let barJson := barLeads.flatMap fun (kn, ls) => ls.map fun l => Json.mkObj [
    ("kernel", .str kn),
    ("line", .num l.line),
    ("barriers", .arr (l.barriers.map (.num ·)).toArray)
  ]
  let shiftJson := shiftLeads.map fun s => Json.mkObj [
    ("function", .str s.func),
    ("line", .num s.line),
    ("op", .str (shiftOpStr s.op)),
    ("width", .num s.width),
    ("amount", .num s.amount),
    ("tier", .str s.tier)
  ]
  let privAtomicJson := privAtomicLeads.map fun p => Json.mkObj [
    ("function", .str p.func),
    ("line", .num p.line),
    ("tier", .str p.tier)
  ]
  let featJson := Json.mkObj [
    ("stage_b", .bool feat.stageB),
    ("stage_c", .bool feat.stageC),
    ("prove", .bool feat.prove),
    ("overflow", .bool feat.overflow),
    ("nan", .bool feat.nan),
    ("all_supported", .bool feat.allSupported),
    ("disqualifiers", .arr (feat.disqualifiers.map fun (a, b) => Json.mkObj [
      ("issue", .str a), ("detail", .str b)
    ]).toArray)
  ]
  pure <| Json.mkObj [
    ("precision_leads", .arr precJson.toArray),
    ("barrier_leads", .arr barJson.toArray),
    ("shift_leads", .arr shiftJson.toArray),
    ("private_atomic_leads", .arr privAtomicJson.toArray),
    ("features", featJson)
  ]

end AIRLean.Verdict.OptGate
