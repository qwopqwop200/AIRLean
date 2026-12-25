import Lean.Data.Json

/-!
# Verdict seal log (`AIRLEAN_SEAL_LOG`)

Every Lean decider appends a JSON seal record (`Seal.Record`) to the file named by
`AIRLEAN_SEAL_LOG` whenever it decides a `CONFIRMED` or `DEFINITE` verdict. At the end of
the native pipeline (`AIRLean.Native.Pipeline`), `verdictcheck` (`verify_seals`) reads that log
directly and runs `verifySeals` against every `CONFIRMED`/`DEFINITE` finding in the report. Any
finding without a matching record from its authorized Lean decider fails verification (exit 4).

This prevents unsealed findings from entering a report: a forged finding injected outside an
authorized decider (even with forged `details.lean` / `details.rule`) has no seal record in the
log and is rejected by Lean.

Proved:
* `verifySeals_ok`: when `verifySeals` returns no unsealed findings, every `CONFIRMED`/`DEFINITE`
  finding in the report has a matching record from an authorized decider of its producer, of the
  same kind, at least as strong a tier, matching kernel/AIR line/rule/observed when recorded, and
  matching session `nonce` and `dispatchKey` whenever required on the claim.
* `verifySeals_empty_rejects`: an empty seal log rejects any report containing a `CONFIRMED` or
  `DEFINITE` finding.
* `verifySeals_confirmed_needs_confirmed`: a `CONFIRMED` finding requires a `CONFIRMED` seal
  record (a `DEFINITE` record never suffices).
* `record_mismatch_nonce_rejected`: a seal record whose `nonce` differs from a claim's required
  session `nonce` is rejected.
* `record_mismatch_dispatchKey_rejected`: a seal record whose `dispatchKey` differs from a claim's
  required `dispatchKey` is rejected.
-/

namespace AIRLean.Verdict.Seal
open Lean

def CONFIRMED : String := "confirmed"
def DEFINITE : String := "definite"

def tierRank (t : String) : Nat :=
  if t == CONFIRMED then 0
  else if t == DEFINITE then 1
  else 2

def isStrong (t : String) : Bool := t == CONFIRMED || t == DEFINITE

/-- Stage-B rules replayed by `airlean-check` (`AIRLean.Rec.Cert` / `AIRLean.Check.Replay`). -/
def replayedRules : List String :=
  ["out-of-bounds", "null-access", "dead-object", "constant-write", "div-by-zero", "sdiv-overflow",
   "unreachable", "poison-use", "race-threadgroup", "race-device", "race-relaxed-flag", "race-texture",
   "barrier-divergence", "simdgroup-barrier-divergence", "misaligned", "inactive-lane-use", "uninit-use",
   "stale-tensor-use", "tensor-op-scope", "tensor-op-uniform",
   "non-resident", "infinite-loop"]

/-- One decision sealed by a Lean executable into `AIRLEAN_SEAL_LOG`. -/
structure Record where
  decider : String
  source : String
  kind : String
  tier : String
  kernel : String := ""
  line : Option Nat := none
  rule : String := ""
  observed : String := ""
  nonce : Option String := none
  dispatchKey : Option String := none
  deriving BEq, DecidableEq, Repr

/-- The fields of a report finding checked against the seal log. -/
structure Claim where
  source : String
  kind : String
  tier : String
  kernel : String
  line : Option Nat
  rule : String
  observed : String
  hasThread : Bool
  nonce : Option String := none
  dispatchKey : Option String := none
  deriving BEq, DecidableEq, Repr

def isOobKind (k : String) : Bool := k == "oob-read" || k == "oob-write"

/-- The `(decider, record.source)` pairs authorized to seal `c`. Empty: no Lean decider may
produce a `CONFIRMED`/`DEFINITE` finding for `c` (fail closed). -/
def allowed (c : Claim) : List (String × String) :=
  match c.source with
  | "sem" | "tensor-op" | "hazard-sem" | "api-residency" =>
    if c.tier == CONFIRMED && isOobKind c.kind &&
        (c.observed == "gpu-validation" || c.observed == "neighbour-fill" || c.observed == "fill") then
      [("verdictcheck", "triage")]
    else if c.hasThread && replayedRules.contains c.rule then
      [("airlean-check", c.source)]
    else []
  | "symb" =>
    if c.tier == CONFIRMED && isOobKind c.kind &&
        (c.observed == "gpu-validation" || c.observed == "neighbour-fill" || c.observed == "fill") then
      [("verdictcheck", "triage")]
    else if c.tier == DEFINITE then
      [("leaneval", "symb"), ("symbcheck", "symb")]
    else []
  | "lint" => [("verdictcheck", "lint")]
  | "launch" => [("verdictcheck", "launch")]
  | "gpu-validation" => [("verdictcheck", "gpu-validation")]
  | "gpu-nondeterminism" => [("verdictcheck", "gpu-nondeterminism")]
  | "diffexec" => [("verdictcheck", "diffexec")]
  | "live-validation" => [("verdictcheck", "live-validation")]
  | "non-interference" => [("verdictcheck", "non-interference")]
  | "layout-replay" => [("verdictcheck", "layout-replay")]
  | "build-fail" => [("verdictcheck", "build-fail")]
  | "op-cpu-check" => [("verdictcheck", "op-cpu-check")]
  | "kernel-identity" => [("verdictcheck", "kernel-identity")]
  | "api-lifetime" => [("apicheck", "api-lifetime")]
  | "api-concurrent" => [("apicheck", "api-concurrent")]
  | "api-validation" => [("apicheck", "api-validation")]
  | "hazard" => [("hazardcheck", "hazard")]
  | "hazard-launch" => [("hazardcheck", "hazard-launch")]
  | "hazard-gpu-error" => [("hazardcheck", "hazard-gpu-error")]
  | "hazard-host" => [("hazardcheck", "hazard-host")]
  | "hazard-unwritten" => [("hazardcheck", "hazard-unwritten")]
  | "fuzz" => [("fuzzcheck", "fuzz"), ("verdictcheck", "observed")]
  | "overflow" => [("overflowcheck", "overflow")]
  | "prove" => [("proveCheck", "prove")]
  | "wavecheck" => [("wavecheck", "wavecheck")]
  | "opt_gate" => [("verdictcheck", "opt_gate")]
  | "litmus_gate" => [("verdictcheck", "litmus_gate"), ("wavecheck", "litmus_gate")]
  | "observed" | "gpu-error" | "worker-crash" | "metamorphic" | "boundary-rows"
  | "large-stride" | "large-tensor" | "ggml" | "harness" | "call-order"
  | "random-invariant" | "ggml-exact" | "fused-dag" | "cross-framework" => [("verdictcheck", "observed")]
  | _ => []

/-- Trace-level or non-kernel sources whose decider may legitimately omit a single kernel name. -/
def kernelOptional (source : String) : Bool :=
  ["api-lifetime", "api-concurrent", "hazard", "hazard-launch", "hazard-gpu-error",
   "hazard-host", "hazard-unwritten", "fuzz", "observed", "gpu-error", "worker-crash",
   "metamorphic", "boundary-rows", "large-stride", "large-tensor", "ggml", "harness",
   "call-order", "random-invariant", "ggml-exact", "fused-dag", "cross-framework",
   "wavecheck", "opt_gate", "litmus_gate"].contains source

/-- Deciders/sources that always know an AIR line and must never wildcard-match `line = none`. -/
def lineRequired (decider source : String) : Bool :=
  decider == "airlean-check" || decider == "overflowcheck" ||
  decider == "leaneval" || decider == "symbcheck" ||
  (decider == "verdictcheck" && (source == "lint" || source == "triage"))

/-- Deciders/sources that verify a concrete rule and must bind `rule` explicitly on the seal record. -/
def ruleRequired (decider source : String) : Bool :=
  decider == "airlean-check" ||
  decider == "hazardcheck" ||
  (decider == "verdictcheck" &&
    (source == "launch" || source == "diffexec" || source == "triage" || source == "op-cpu-check"))

/-- Does `r.observed` witness `c.observed`? Triage records (`source = "triage"`) must carry an
explicit non-empty observation tag (`"gpu-validation"` or `"neighbour-fill"`), and `observed`
records (`source = "observed"`) must carry the verified observation path matching `c.observed`. -/
def observedMatches (r : Record) (c : Claim) : Bool :=
  if r.observed.isEmpty then r.source != "triage" && r.source != "observed"
  else r.observed == c.observed || (r.observed == "neighbour-fill" && c.observed == "fill")

/-- Does seal record `r` witness claim `c`? -/
def Record.matches (r : Record) (c : Claim) : Bool :=
  (allowed c).contains (r.decider, r.source) &&
  r.kind == c.kind &&
  isStrong r.tier &&
  decide (tierRank r.tier ≤ tierRank c.tier) &&
  (r.kernel == c.kernel || (r.kernel.isEmpty && kernelOptional c.source)) &&
  (r.line == c.line || (r.line.isNone && !lineRequired r.decider r.source)) &&
  (r.rule == c.rule || (r.rule.isEmpty && !ruleRequired r.decider r.source)) &&
  observedMatches r c &&
  (c.nonce.isNone || r.nonce == c.nonce) &&
  (c.dispatchKey.isNone || r.dispatchKey == c.dispatchKey)

/-- Consume the first record in `recs` satisfying `p`, returning the remaining records. -/
def consumeFirst (p : Record → Bool) : List Record → Option (List Record)
  | [] => none
  | r :: rs => if p r then some rs else (consumeFirst p rs).map (r :: ·)

/-- Match each strong claim in `claims` 1-to-1 against `records`, returning unsealed claims. -/
def verifySealsAux : List Record → List Claim → List Claim
  | _, [] => []
  | recs, c :: cs =>
    if isStrong c.tier then
      match consumeFirst (·.matches c) recs with
      | some rest => verifySealsAux rest cs
      | none => c :: verifySealsAux recs cs
    else verifySealsAux recs cs

/-- Claims of `claims` that are `CONFIRMED` or `DEFINITE` and have no matching unconsumed seal
record in `records`. Each record can witness at most one strong claim. -/
def verifySeals (records : List Record) (claims : List Claim) : List Claim :=
  verifySealsAux records claims

/-! ## Soundness proofs -/

theorem record_matches_spec {r : Record} {c : Claim} (h : r.matches c = true) :
    (r.decider, r.source) ∈ allowed c ∧
    r.kind = c.kind ∧
    isStrong r.tier = true ∧
    tierRank r.tier ≤ tierRank c.tier ∧
    (r.kernel = "" ∨ r.kernel = c.kernel) ∧
    (r.line = none ∨ r.line = c.line) ∧
    (r.rule = "" ∨ r.rule = c.rule) ∧
    observedMatches r c = true ∧
    (c.nonce.isSome = true → r.nonce = c.nonce) ∧
    (c.dispatchKey.isSome = true → r.dispatchKey = c.dispatchKey) := by
  unfold Record.matches at h
  simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, Bool.or_eq_true,
    beq_iff_eq, String.isEmpty_iff, Option.isNone_iff_eq_none] at h
  refine ⟨h.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2,
    ?_, ?_, ?_, h.1.1.2, ?_, ?_⟩
  · cases h.1.1.1.1.1.2 with
    | inl hk => exact .inr hk
    | inr hk => exact .inl hk.1
  · cases h.1.1.1.1.2 with
    | inl hl => exact .inr hl
    | inr hl => exact .inl hl.1
  · cases h.1.1.1.2 with
    | inl hr => exact .inr hr
    | inr hr => exact .inl hr.1
  · intro hsome
    cases h.1.2 with
    | inl hnone => simp [hnone] at hsome
    | inr heq => exact heq
  · intro hsome
    cases h.2 with
    | inl hnone => simp [hnone] at hsome
    | inr heq => exact heq

theorem record_matches_line_required {r : Record} {c : Claim}
    (h : r.matches c = true) (hl : lineRequired r.decider r.source = true) :
    r.line = c.line := by
  unfold Record.matches at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, hl, Bool.not_true,
    Bool.and_false, Bool.or_false] at h
  exact h.1.1.1.1.2

theorem record_matches_rule_required {r : Record} {c : Claim}
    (h : r.matches c = true) (hr : ruleRequired r.decider r.source = true) :
    r.rule = c.rule := by
  unfold Record.matches at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, hr, Bool.not_true,
    Bool.and_false, Bool.or_false] at h
  exact h.1.1.1.2

/-- A seal record whose `nonce` differs from a claim's required session `nonce` never matches. -/
theorem record_mismatch_nonce_rejected {r : Record} {c : Claim} {n : String}
    (hc : c.nonce = some n) (hne : r.nonce ≠ some n) :
    r.matches c = false := by
  cases hm : r.matches c with
  | false => rfl
  | true =>
    have hspec := (record_matches_spec hm).2.2.2.2.2.2.2.2.1
    have hsome : c.nonce.isSome = true := by simp [hc]
    have heq := hspec hsome
    rw [hc] at heq
    exact absurd heq hne

/-- A seal record whose `dispatchKey` differs from a claim's required `dispatchKey` never matches. -/
theorem record_mismatch_dispatchKey_rejected {r : Record} {c : Claim} {dk : String}
    (hc : c.dispatchKey = some dk) (hne : r.dispatchKey ≠ some dk) :
    r.matches c = false := by
  cases hm : r.matches c with
  | false => rfl
  | true =>
    have hspec := (record_matches_spec hm).2.2.2.2.2.2.2.2.2
    have hsome : c.dispatchKey.isSome = true := by simp [hc]
    have heq := hspec hsome
    rw [hc] at heq
    exact absurd heq hne

theorem consumeFirst_spec {p : Record → Bool} :
    ∀ {recs rest : List Record}, consumeFirst p recs = some rest →
      (∃ r ∈ recs, p r = true) ∧ (∀ x ∈ rest, x ∈ recs) ∧ rest.length + 1 = recs.length
  | [], _, h => by cases h
  | r :: rs, rest, h => by
    unfold consumeFirst at h
    split at h
    · next hp =>
      cases h
      exact ⟨⟨r, .head _, hp⟩, fun x hx => .tail _ hx, rfl⟩
    · cases hc : consumeFirst p rs with
      | none => rw [hc] at h; cases h
      | some rs' =>
        rw [hc] at h
        cases h
        obtain ⟨⟨w, hw, hpw⟩, hsub, hlen⟩ := consumeFirst_spec hc
        refine ⟨⟨w, .tail _ hw, hpw⟩, fun x hx => ?_, by simp [hlen]⟩
        cases hx with
        | head => exact .head _
        | tail _ hxt => exact .tail _ (hsub x hxt)

theorem verifySealsAux_ok :
    ∀ {recs : List Record} {claims : List Claim},
      verifySealsAux recs claims = [] →
      ∀ c ∈ claims, isStrong c.tier = true → ∃ r ∈ recs, r.matches c = true
  | _, [], _, _, hc, _ => by cases hc
  | recs, c :: cs, h, c', hc', hs' => by
    unfold verifySealsAux at h
    cases hst : isStrong c.tier with
    | false =>
      simp only [hst, Bool.false_eq_true, ↓reduceIte] at h
      cases hc' with
      | head => simp [hst] at hs'
      | tail _ hmem => exact verifySealsAux_ok h c' hmem hs'
    | true =>
      simp only [hst, ↓reduceIte] at h
      cases hcf : consumeFirst (·.matches c) recs with
      | none => rw [hcf] at h; cases h
      | some rest =>
        rw [hcf] at h
        obtain ⟨⟨w, hw, hmw⟩, hsub, _⟩ := consumeFirst_spec hcf
        cases hc' with
        | head => exact ⟨w, hw, hmw⟩
        | tail _ hmem =>
          obtain ⟨r, hr, hmr⟩ := verifySealsAux_ok h c' hmem hs'
          exact ⟨r, hsub r hr, hmr⟩

/-- When `verifySeals` returns no unsealed claims, every strong (`CONFIRMED`/`DEFINITE`) claim
in `claims` is witnessed by a matching record in `records` from an authorized Lean decider. -/
theorem verifySeals_ok {records : List Record} {claims : List Claim}
    (h : verifySeals records claims = []) :
    ∀ c ∈ claims, isStrong c.tier = true →
      ∃ r ∈ records, (r.decider, r.source) ∈ allowed c ∧ r.kind = c.kind ∧
        isStrong r.tier = true ∧ tierRank r.tier ≤ tierRank c.tier ∧
        (r.kernel = "" ∨ r.kernel = c.kernel) ∧ (r.line = none ∨ r.line = c.line) ∧
        (r.rule = "" ∨ r.rule = c.rule) ∧ observedMatches r c = true ∧
        (c.nonce.isSome = true → r.nonce = c.nonce) ∧
        (c.dispatchKey.isSome = true → r.dispatchKey = c.dispatchKey) := by
  intro c hc hs
  obtain ⟨r, hr, hm⟩ := verifySealsAux_ok h c hc hs
  exact ⟨r, hr, record_matches_spec hm⟩

/-- An empty seal log never accepts a report that contains a `CONFIRMED` or `DEFINITE` claim. -/
theorem verifySeals_empty_rejects {claims : List Claim} {c : Claim}
    (hc : c ∈ claims) (hs : isStrong c.tier = true) :
    verifySeals [] claims ≠ [] := by
  intro h
  have ⟨r, hr, _⟩ := verifySeals_ok h c hc hs
  cases hr

/-- Prove-mode claims are authorized exclusively for `proveCheck`. -/
theorem allowed_prove {c : Claim} (h : c.source = "prove") :
    allowed c = [("proveCheck", "prove")] := by
  simp [allowed, h]

/-- A `CONFIRMED` finding requires a `CONFIRMED` seal record (a `DEFINITE` record never suffices). -/
theorem verifySeals_confirmed_needs_confirmed {records : List Record} {claims : List Claim}
    (h : verifySeals records claims = []) {c : Claim} (hc : c ∈ claims) (ht : c.tier = CONFIRMED) :
    ∃ r ∈ records, r.tier = CONFIRMED ∧ (r.decider, r.source) ∈ allowed c ∧ r.kind = c.kind := by
  have hs : isStrong c.tier = true := by simp [isStrong, ht]
  obtain ⟨r, hr, hall, hkind, _, hrank, _, _, _, _, _, _⟩ := verifySeals_ok h c hc hs
  have hr0 : tierRank r.tier = 0 := by
    rw [ht] at hrank
    have hc0 : tierRank CONFIRMED = 0 := by decide
    omega
  have hrc : r.tier = CONFIRMED := by
    unfold tierRank at hr0
    split at hr0
    · exact beq_iff_eq.mp ‹_›
    · split at hr0 <;> omega
  exact ⟨r, hr, hrc, hall, hkind⟩

/-! ## JSON codec and log I/O -/

def optNonEmptyStr (j : Json) (k : String) : Option String :=
  match (j.getObjValAs? String k).toOption with
  | some s => if s.isEmpty then none else some s
  | none => none

def Record.toJson (r : Record) : Json :=
  let base : List (String × Json) := [
    ("decider", .str r.decider),
    ("source", .str r.source),
    ("kind", .str r.kind),
    ("tier", .str r.tier),
    ("kernel", .str r.kernel),
    ("line", match r.line with | some n => .num n | none => .null)
  ]
  let base := if r.rule.isEmpty then base else base ++ [("rule", .str r.rule)]
  let base := if r.observed.isEmpty then base else base ++ [("observed", .str r.observed)]
  let base := match r.nonce with
    | some n => if n.isEmpty then base else base ++ [("nonce", .str n)]
    | none => base
  let base := match r.dispatchKey with
    | some dk => if dk.isEmpty then base else base ++ [("dispatch_key", .str dk)]
    | none => base
  Json.mkObj base

def optNat (j : Json) : Option Nat :=
  match j with
  | .num n => if n.exponent == 0 && n.mantissa ≥ 0 then some n.mantissa.toNat else none
  | _ => none

def Record.ofJson? (j : Json) : Option Record := do
  let decider ← (j.getObjValAs? String "decider").toOption
  let source ← (j.getObjValAs? String "source").toOption
  let kind ← (j.getObjValAs? String "kind").toOption
  let tier ← (j.getObjValAs? String "tier").toOption
  let kernel := (j.getObjValAs? String "kernel").toOption.getD ""
  let line := optNat (j.getObjValD "line")
  let rule := (j.getObjValAs? String "rule").toOption.getD ""
  let observed := (j.getObjValAs? String "observed").toOption.getD ""
  let nonce := optNonEmptyStr j "nonce"
  let dispatchKey := optNonEmptyStr j "dispatch_key"
  pure { decider, source, kind, tier, kernel, line, rule, observed, nonce, dispatchKey }

def Claim.ofJson (j : Json) : Claim :=
  let det := j.getObjValD "details"
  let str (o : Json) (k : String) (d : String := "") : String :=
    (o.getObjValAs? String k).toOption.getD d
  let hasThread := match j.getObjValD "thread" with | .arr a => !a.isEmpty | _ => false
  let nonce := optNonEmptyStr j "nonce" <|> optNonEmptyStr det "nonce"
  let dispatchKey := optNonEmptyStr j "dispatch_key" <|> optNonEmptyStr det "dispatch_key"
  { source := str det "source" "sem",
    kind := str j "kind",
    tier := str j "tier",
    kernel := str j "kernel",
    line := optNat (j.getObjValD "line"),
    rule := str det "rule",
    observed := str det "observed",
    hasThread,
    nonce,
    dispatchKey }

def Claim.toJson (c : Claim) : Json :=
  let base : List (String × Json) := [
    ("source", .str c.source),
    ("kind", .str c.kind),
    ("tier", .str c.tier),
    ("kernel", .str c.kernel),
    ("line", match c.line with | some n => .num n | none => .null),
    ("rule", .str c.rule)
  ]
  let base := match c.nonce with
    | some n => if n.isEmpty then base else base ++ [("nonce", .str n)]
    | none => base
  let base := match c.dispatchKey with
    | some dk => if dk.isEmpty then base else base ++ [("dispatch_key", .str dk)]
    | none => base
  Json.mkObj base

def envNonEmpty (name : String) : IO (Option String) := do
  match ← IO.getEnv name with
  | some s => pure (if s.isEmpty then none else some s)
  | none => pure none

/-- Append seal record `r` to `AIRLEAN_SEAL_LOG` when that environment variable is set and
`r.tier` is `CONFIRMED` or `DEFINITE`. Automatically binds `AIRLEAN_SEAL_NONCE` when set in the
process environment and `r.nonce` is not already populated. Silently skips when `AIRLEAN_SEAL_LOG`
is unset. -/
def appendRecord (r : Record) : IO Unit := do
  unless isStrong r.tier do return
  let some path ← IO.getEnv "AIRLEAN_SEAL_LOG" | return
  if path.isEmpty then return
  let r ← do
    if r.nonce.isSome then pure r
    else
      match ← envNonEmpty "AIRLEAN_SEAL_NONCE" with
      | some n => pure { r with nonce := some n }
      | none => pure r
  let h ← IO.FS.Handle.mk path .append
  -- Single write of the complete newline-terminated JSON line for atomic O_APPEND across workers.
  h.write (r.toJson.compress ++ "\n").toUTF8
  h.flush

/-- Parse all valid seal records from a JSONL seal log file. Missing file: empty list (fail
closed when any strong finding is checked against it). -/
def readLog (path : String) : IO (List Record) := do
  if path.isEmpty then return []
  let text ← try IO.FS.readFile path catch _ => return []
  let mut out : List Record := []
  for line in text.splitOn "\n" do
    let t := line.trimAscii.toString
    unless t.isEmpty do
      if let .ok j := Json.parse t then
        if let some r := Record.ofJson? j then
          out := r :: out
  return out.reverse

/-- `verdictcheck` op `verify_seals`: prefers the process's `AIRLEAN_SEAL_LOG` and
`AIRLEAN_SEAL_NONCE` environment variables when set (so an active seal session cannot be redirected
or stripped by the JSON request), falling back to `"seal_log"` / `"nonce"` for standalone checks. -/
def answer (j : Json) : IO Json := do
  let reqPath := (j.getObjValAs? String "seal_log").toOption.getD ""
  let path := match (← IO.getEnv "AIRLEAN_SEAL_LOG") with
    | some p => p
    | none => reqPath
  let records ← readLog path
  let envNonce ← envNonEmpty "AIRLEAN_SEAL_NONCE"
  let reqNonce := optNonEmptyStr j "nonce"
  let fs := match j.getObjValD "findings" with
    | .arr a => a.toList
    | _ => []
  let claims := fs.map fun f =>
    let c := Claim.ofJson f
    match envNonce with
    | some en => { c with nonce := some en }
    | none => if c.nonce.isSome then c else { c with nonce := reqNonce }
  let bad := verifySeals records claims
  return Json.mkObj [
    ("ok", .bool bad.isEmpty),
    ("records", .num records.length),
    ("unsealed", .arr (bad.map Claim.toJson).toArray)
  ]

end AIRLean.Verdict.Seal
