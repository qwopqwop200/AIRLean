import AIRLean.JsonUtil
import AIRLean.IR.Parse
import AIRLean.Verdict.Assumptions
import AIRLean.Verdict.BarrierLint
import AIRLean.Verdict.FeatureCheck
import AIRLean.Verdict.PrecisionLintDefs
import AIRLean.Verdict.Py
import AIRLean.Overflow.ShiftAlignCheckDefs

/-! # AI Kernel Auto-Optimization Verifier Gate (`AIRLean.Verdict.OptGate`) -/

namespace AIRLean.Verdict.OptGate
open Lean AIRLean.JsonUtil

inductive EquivStatus where | proved | refuted | unknown | skipped
  deriving Repr, BEq, DecidableEq, Inhabited

inductive EquivTierKind where | bitExact | idealReal | boundedError
  deriving Repr, BEq, DecidableEq, Inhabited

inductive OptVerdict where | accept | reject | unverified
  deriving Repr, BEq, DecidableEq, Inhabited

inductive AssuranceBadge where | ok | scoped | warn | tainted | fail
  deriving Repr, BEq, DecidableEq, Inhabited

def AssuranceBadge.toString : AssuranceBadge → String
  | .ok => "[OK]" | .scoped => "[SCOPED]" | .warn => "[WARN]" | .tainted => "[TAINTED]" | .fail => "[FAIL]"

inductive RejectReason where
  | specDigestMismatch | compileFailed | safetyBug | suspectSafety | diffMismatch
  | equivRefuted | precisionRisk | equivTierDisallowed | unprovedInStrictMode | equivNotProved
  deriving Repr, BEq, DecidableEq, Inhabited

def EquivStatus.ofString : String → Option EquivStatus
  | "proved" => some .proved | "refuted" => some .refuted
  | "unknown" | "partial" => some .unknown | "skipped" | "none" | "" => some .skipped | _ => none

def EquivTierKind.ofString : String → Option EquivTierKind
  | "bit_exact" | "bit-exact" | "" => some .bitExact
  | "ideal_real" | "ideal-real" => some .idealReal
  | "bounded_error" | "bounded-error" => some .boundedError | _ => none

def OptVerdict.toString : OptVerdict → String
  | .accept => "accept" | .reject => "reject" | .unverified => "unverified"

def RejectReason.toString : RejectReason → String
  | .specDigestMismatch => "spec_digest_mismatch" | .compileFailed => "compile_failed"
  | .safetyBug => "safety_bug" | .suspectSafety => "suspect_safety"
  | .diffMismatch => "diff_mismatch" | .equivRefuted => "equiv_refuted"
  | .precisionRisk => "precision_risk" | .equivTierDisallowed => "equiv_tier_disallowed"
  | .unprovedInStrictMode => "unproved_in_strict_mode" | .equivNotProved => "equiv_not_proved"

def OptVerdict.exitCode : OptVerdict → Nat
  | .accept => 0 | .reject => 1 | .unverified => 3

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

def OptGateReq.tierAllowed (req : OptGateReq) : Bool :=
  match req.equivTier with | .bitExact => true | .idealReal => req.allowIdealReal | .boundedError => req.allowBoundedError

private def collectReasons {α : Type} (xs : List (Bool × α)) : List α :=
  xs.filterMap fun (c, r) => if c then some r else none

def disclosedGaps (req : OptGateReq) : List String :=
  collectReasons [
    (req.allowNoop, "allow-noop"), (req.uncomparedCount > 0, "uncompared-buffers"),
    (req.fastMath, "fast-math"), (req.equivTier == .idealReal, "equiv-tier:ideal-real"),
    (req.equivTier == .boundedError, "equiv-tier:bounded-error"), (req.skipProve, "skip-prove"),
    (!req.strict, "mode:fast"), (!req.rejectSuspect && req.suspectSafety > 0, "suspect-ignored")]

def isTainted (req : OptGateReq) : Bool := req.allowNoop || req.skipProve || !req.strict

def assumptions (req : OptGateReq) : List String :=
  ["A-LLVM14", "A-MEM", "A-SIMD"] ++
  (if req.fastMath then ["A-APPLE-FLOAT"] else ["A-IEEE754"]) ++
  (if req.equivTier == .boundedError && req.fastMath then ["A-IEEE754"] else []) ++
  (if req.equivStatus != .skipped && !req.skipProve then ["A-PROVE-DISJOINT-BUFS", "A-OPAQUE-POINTWISE"] else []) ++
  (if req.equivTier == .idealReal then ["A-IDEAL-REAL"] else [])

def classifyBadge (req : OptGateReq) (verdict : OptVerdict) : AssuranceBadge :=
  match verdict with
  | .reject => .fail
  | .unverified => if isTainted req then .tainted else .scoped
  | .accept =>
    if isTainted req then .tainted
    else if req.precisionLeads > 0 || req.suspectSafety > 0 then .warn
    else if req.uncomparedCount > 0 || req.fastMath || req.equivTier != .bitExact then .scoped
    else .ok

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

def hardRejectReasons (req : OptGateReq) : List RejectReason :=
  collectReasons [
    (req.specSha256Mismatch, .specDigestMismatch), (!req.compileOk, .compileFailed),
    (req.strongSafety > 0, .safetyBug), (req.rejectSuspect && req.suspectSafety > 0, .suspectSafety),
    (req.diffMismatch, .diffMismatch), (req.equivStatus == .refuted, .equivRefuted),
    (req.rejectPrecisionRisk && req.precisionLeads > 0, .precisionRisk),
    (req.equivStatus == .proved && !req.tierAllowed, .equivTierDisallowed)]

def decide (req : OptGateReq) : OptGateRes :=
  let hard := hardRejectReasons req
  let (verdict, reasons) : OptVerdict × List RejectReason :=
    if !hard.isEmpty then (.reject, hard)
    else match req.equivStatus with
      | .proved => (.accept, [])
      | .refuted => (.reject, [.equivRefuted])
      | .unknown | .skipped => if req.strict then (.reject, [.unprovedInStrictMode]) else (.unverified, [.equivNotProved])
  { verdict, reasons, tainted := isTainted req, disclosedGaps := disclosedGaps req,
    assumptions := assumptions req, badge := classifyBadge req verdict,
    baselineSha256 := req.baselineSha256, candidateSha256 := req.candidateSha256, specSha256 := req.specSha256 }

/-! ## Soundness & monotonicity theorems -/

private theorem collectReasons_eq_nil_iff {α : Type} (xs : List (Bool × α)) :
    collectReasons xs = [] ↔ ∀ p ∈ xs, p.1 = false := by
  simp only [collectReasons, List.filterMap_eq_nil_iff]
  refine ⟨fun h p hp => ?_, fun h p hp => by simp [h p hp]⟩
  cases hc : p.1 <;> first | rfl | (have := h p hp; simp [hc] at this)

private theorem equivStatus_beq_false (a b : EquivStatus) : (a == b) = false ↔ a ≠ b := by
  cases a <;> cases b <;> decide

private theorem hardRejectReasons_nil_iff (req : OptGateReq) :
    hardRejectReasons req = [] ↔
      req.specSha256Mismatch = false ∧ req.compileOk = true ∧ req.strongSafety = 0 ∧
      (req.rejectSuspect = true → req.suspectSafety = 0) ∧ req.diffMismatch = false ∧
      req.equivStatus ≠ .refuted ∧ (req.rejectPrecisionRisk = true → req.precisionLeads = 0) ∧
      (req.equivStatus = .proved → req.tierAllowed = true) := by
  rw [hardRejectReasons, collectReasons_eq_nil_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Bool.not_eq_false', Bool.and_eq_false_iff, Bool.not_eq_true',
    decide_eq_false_iff_not, Nat.not_lt, Nat.le_zero, equivStatus_beq_false]
  grind

theorem decide_accept_implies_safe (req : OptGateReq) (h : (decide req).verdict = .accept) :
    req.compileOk = true ∧ req.strongSafety = 0 ∧ req.diffMismatch = false ∧ req.equivStatus ≠ .refuted := by
  unfold decide at h; cases hh : (hardRejectReasons req).isEmpty
  · simp [hh] at h
  · have := (hardRejectReasons_nil_iff req).mp (List.isEmpty_iff.mp hh)
    exact ⟨this.2.1, this.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2.1⟩

theorem decide_strict_accept_requires_proved (req : OptGateReq)
    (hstrict : req.strict = true) (h : (decide req).verdict = .accept) :
    req.equivStatus = .proved ∧ req.tierAllowed = true := by
  unfold decide at h; cases hh : (hardRejectReasons req).isEmpty
  · simp [hh] at h
  · have ht := ((hardRejectReasons_nil_iff req).mp (List.isEmpty_iff.mp hh)).2.2.2.2.2.2.2
    simp only [hh, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases he : req.equivStatus <;> simp_all [hstrict]

private theorem decide_reject_of_hard_ne {req : OptGateReq} (hne : hardRejectReasons req ≠ []) :
    (decide req).verdict = .reject := by
  unfold decide; cases hh : hardRejectReasons req <;> first | exact absurd hh hne | rfl

theorem decide_spec_digest_mismatch_rejects (req : OptGateReq) (h : req.specSha256Mismatch = true) :
    (decide req).verdict = .reject :=
  decide_reject_of_hard_ne fun hnil => by have := (hardRejectReasons_nil_iff req).mp hnil; grind

theorem decide_compile_fail_rejects (req : OptGateReq) (h : req.compileOk = false) :
    (decide req).verdict = .reject :=
  decide_reject_of_hard_ne fun hnil => by have := (hardRejectReasons_nil_iff req).mp hnil; grind

theorem decide_safety_bug_rejects (req : OptGateReq) (h : req.strongSafety > 0) :
    (decide req).verdict = .reject :=
  decide_reject_of_hard_ne fun hnil => by have := (hardRejectReasons_nil_iff req).mp hnil; omega

theorem decide_diff_mismatch_rejects (req : OptGateReq) (h : req.diffMismatch = true) :
    (decide req).verdict = .reject :=
  decide_reject_of_hard_ne fun hnil => by have := (hardRejectReasons_nil_iff req).mp hnil; grind

theorem decide_equiv_refuted_rejects (req : OptGateReq) (h : req.equivStatus = .refuted) :
    (decide req).verdict = .reject :=
  decide_reject_of_hard_ne fun hnil => ((hardRejectReasons_nil_iff req).mp hnil).2.2.2.2.2.1 h

theorem decide_strict_unproved_never_accepts (req : OptGateReq)
    (hstrict : req.strict = true) (hne : req.equivStatus ≠ .proved) :
    (decide req).verdict ≠ .accept := fun hacc => hne (decide_strict_accept_requires_proved req hstrict hacc).1

theorem decide_monotone_strict (req : OptGateReq)
    (h : (decide { req with strict := true }).verdict = .accept) :
    (decide { req with strict := false }).verdict = .accept := by
  have hhard : hardRejectReasons { req with strict := false } = hardRejectReasons { req with strict := true } := rfl
  unfold decide at h ⊢; rw [hhard]
  cases hh : (hardRejectReasons { req with strict := true }).isEmpty
  · simp [hh] at h
  · simp only [hh, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases he : req.equivStatus <;> simp [he] at h ⊢

theorem untainted_implies_strict_no_bypass (req : OptGateReq) (h : isTainted req = false) :
    req.strict = true ∧ req.allowNoop = false ∧ req.skipProve = false := by unfold isTainted at h; grind

theorem badge_ok_implies_accepted_clean (req : OptGateReq)
    (h : classifyBadge req (decide req).verdict = .ok) :
    (decide req).verdict = .accept ∧ req.strict = true ∧ req.equivTier = .bitExact ∧
    req.allowNoop = false ∧ req.uncomparedCount = 0 ∧ req.fastMath = false ∧ req.skipProve = false := by
  unfold classifyBadge at h
  cases hv : (decide req).verdict <;> simp only [hv] at h
  · cases ht : isTainted req <;> simp only [ht, Bool.false_eq_true, ↓reduceIte] at h
    · obtain ⟨hstrict, hnoop, hskip⟩ := untainted_implies_strict_no_bypass req ht
      split at h; · cases h
      split at h; · cases h
      rename_i _ hscoped; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hscoped
      have htier : req.equivTier = .bitExact := by
        cases h' : req.equivTier <;> first | rfl | exact absurd (by rw [h']; decide) hscoped.2
      exact ⟨rfl, hstrict, htier, hnoop, by omega, by grind, hskip⟩
    · cases h
  · cases h
  · cases ht : isTainted req <;> simp [ht] at h

theorem assumptions_all_known (req : OptGateReq) :
    ∀ id ∈ assumptions req, AIRLean.Verdict.Assumptions.isKnown id = true := by
  intro id hmem; unfold assumptions at hmem; simp only [List.mem_append] at hmem
  rcases hmem with (((h1 | h2) | h3) | h4) | h5
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1; rcases h1 with rfl | rfl | rfl <;> decide
  · split at h2 <;> simp at h2 <;> subst h2 <;> decide
  · split at h3 <;> simp at h3 <;> subst h3 <;> decide
  · split at h4 <;> simp at h4; rcases h4 with rfl | rfl <;> decide
  · split at h5 <;> simp at h5 <;> subst h5 <;> decide

/-! ## JSON codecs for `verdictcheck` (`opt_gate` and `opt_lint`) -/

private def getBool := AIRLean.Verdict.jOptVal "opt_gate" asBool? "bool"
private def getNat := AIRLean.Verdict.jOptVal "opt_gate" asNat? "non-negative int"
private def getStr := AIRLean.Verdict.jOptVal "opt_gate" asStr? "string"
private def getOptStr (j : Json) (k : String) : Except String (Option String) :=
  (getStr j k "").map fun s => if s.isEmpty then none else some s

def OptGateReq.ofJson (j : Json) : Except String OptGateReq := do
  let eqStr ← getStr j "equiv_status" "skipped"
  let some equivStatus := EquivStatus.ofString eqStr | throw s!"opt_gate: unknown equiv_status {eqStr}"
  let tierStr ← getStr j "equiv_tier" "bit_exact"
  let some equivTier := EquivTierKind.ofString tierStr | throw s!"opt_gate: unknown equiv_tier {tierStr}"
  pure {
    compileOk := ← getBool j "compile_ok" false, strongSafety := ← getNat j "strong_safety" 0,
    suspectSafety := ← getNat j "suspect_safety" 0, diffMismatch := ← getBool j "diff_mismatch" false,
    equivStatus, equivTier, precisionLeads := ← getNat j "precision_leads" 0,
    strict := ← getBool j "strict" true, allowIdealReal := ← getBool j "allow_ideal_real" false,
    allowBoundedError := ← getBool j "allow_bounded_error" false,
    rejectSuspect := ← getBool j "reject_suspect" false,
    rejectPrecisionRisk := ← getBool j "reject_precision_risk" false,
    allowNoop := ← getBool j "allow_noop" false, uncomparedCount := ← getNat j "uncompared_count" 0,
    fastMath := ← getBool j "fast_math" false, skipProve := ← getBool j "skip_prove" false,
    baselineSha256 := ← getOptStr j "baseline_sha256", candidateSha256 := ← getOptStr j "candidate_sha256",
    specSha256 := ← getOptStr j "spec_sha256",
    specSha256Mismatch := ← getBool j "spec_sha256_mismatch" false }

def OptGateRes.toJson (r : OptGateRes) : Json :=
  let digestFields := jOptField "baseline_sha256" .str r.baselineSha256 ++
    jOptField "candidate_sha256" .str r.candidateSha256 ++ jOptField "spec_sha256" .str r.specSha256
  Json.mkObj ([
    ("verdict", .str r.verdict.toString), ("accepted", .bool (r.verdict == .accept)),
    ("exit_code", .num r.verdict.exitCode), ("reasons", jStrArr (r.reasons.map RejectReason.toString)),
    ("tainted", .bool r.tainted), ("disclosed_gaps", jStrArr r.disclosedGaps),
    ("assumptions", jStrArr r.assumptions), ("assurance_badge", .str r.badge.toString),
    ("decider", .str "verdictcheck:opt_gate")
  ] ++ if digestFields.isEmpty then [] else [("digests", Json.mkObj digestFields)])

def answerGate (j : Json) : Except String Json := do pure (decide (← OptGateReq.ofJson j)).toJson

private def shiftOpStr : AIRLean.IR.BinOp → String
  | .shl => "shl" | .lshr => "lshr" | .ashr => "ashr" | _ => "other"

def answerLint (j : Json) : Except String Json := do
  let text ← (reqStr j "text").mapError ("opt_lint: " ++ ·)
  let kernel? := jStrNE? j "kernel"
  let m ← match AIRLean.IR.Parse.parseModule text.toUTF8 with
    | .ok m => pure m | .error e => throw s!"opt_lint: parse failed at line {e.line}: {e.msg}"
  let barLeads : List (String × List BarrierLint.Lead) := match kernel? with
    | some k => [(k, BarrierLint.leads m k)]
    | none => m.kernels.map fun ki => (ki.name, BarrierLint.leads m ki.name)
  let feat := FeatureCheck.checkModuleFeatures m
  let precJson := (PrecisionLint.ofModule m kernel?).flatMap fun (_, ls) => ls.map fun p => Json.mkObj [
    ("function", .str p.function), ("line", .num p.line), ("trunc_line", .num p.truncLine),
    ("kind", .str p.kind), ("rule", .str p.rule), ("tier", .str p.tier), ("detail", .str p.detail)]
  let barJson := barLeads.flatMap fun (kn, ls) => ls.map fun l =>
    Json.mkObj [("kernel", .str kn), ("line", .num l.line), ("barriers", jNatArr l.barriers)]
  let shiftJson := (AIRLean.Overflow.scanShiftCountLeads m).map fun s => Json.mkObj [
    ("function", .str s.func), ("line", .num s.line), ("op", .str (shiftOpStr s.op)),
    ("width", .num s.width), ("amount", .num s.amount), ("tier", .str s.tier)]
  let privAtomicJson := (AIRLean.Overflow.scanPrivateScopedAtomics m).map fun p =>
    Json.mkObj [("function", .str p.func), ("line", .num p.line), ("tier", .str p.tier)]
  let featJson := Json.mkObj [
    ("stage_b", .bool feat.stageB), ("stage_c", .bool feat.stageC), ("prove", .bool feat.prove),
    ("overflow", .bool feat.overflow), ("nan", .bool feat.nan), ("all_supported", .bool feat.allSupported),
    ("disqualifiers", .arr (feat.disqualifiers.map fun (a, b) =>
      Json.mkObj [("issue", .str a), ("detail", .str b)]).toArray)]
  pure <| Json.mkObj [
    ("precision_leads", .arr precJson.toArray), ("barrier_leads", .arr barJson.toArray),
    ("shift_leads", .arr shiftJson.toArray), ("private_atomic_leads", .arr privAtomicJson.toArray),
    ("features", featJson)]

end AIRLean.Verdict.OptGate
