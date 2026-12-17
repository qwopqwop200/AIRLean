import Lean.Data.Json

/-!
# Verdict seal log (`AIRLEAN_SEAL_LOG`)

Every Lean decider appends a JSON seal record (`Seal.Record`) to the file named by
`AIRLEAN_SEAL_LOG` whenever it decides a `CONFIRMED` or `DEFINITE` verdict. At the end of
`analyze.run_pipeline`, `verdictcheck` (`verify_seals`) reads that log directly and runs
`verifySeals` against every `CONFIRMED`/`DEFINITE` finding in the report. Any finding without a
matching record from its authorized Lean decider fails verification (exit 4).

This replaces Python's self-reported `details.lean` inference: a forged finding injected in
Python (even with forged `details.lean` / `details.rule`) has no seal record in the log and is
rejected by Lean.

Proved:
* `verifySeals_ok`: when `verifySeals` returns no unsealed findings, every `CONFIRMED`/`DEFINITE`
  finding in the report has a matching record from an authorized decider of its producer, of the
  same kind, at least as strong a tier, and matching kernel and AIR line when recorded.
* `verifySeals_empty_rejects`: an empty seal log rejects any report containing a `CONFIRMED` or
  `DEFINITE` finding.
* `verifySeals_confirmed_needs_confirmed`: a `CONFIRMED` finding requires a `CONFIRMED` seal
  record (a `DEFINITE` record never suffices).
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

/-- Stage-B rules replayed by `airlean-check` (`airlean/verify.py` `REPLAYED_RULES`). -/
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
  deriving BEq, DecidableEq, Repr

/-- The `(decider, record.source)` pairs authorized to seal `c`. Empty: no Lean decider may
produce a `CONFIRMED`/`DEFINITE` finding for `c` (fail closed). -/
def allowed (c : Claim) : List (String × String) :=
  match c.source with
  | "sem" | "tensor-op" | "hazard-sem" | "api-residency" =>
    if c.hasThread && replayedRules.contains c.rule then
      [("airlean-check", c.source)]
    else if c.tier == CONFIRMED && (c.observed == "gpu-validation" || c.observed == "fill") then
      [("verdictcheck", "triage")]
    else []
  | "symb" =>
    if c.tier == CONFIRMED && c.observed == "gpu-validation" then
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
  | "observed" | "gpu-error" | "worker-crash" | "metamorphic" | "boundary-rows"
  | "large-stride" | "large-tensor" | "ggml" | "harness" | "call-order"
  | "random-invariant" | "ggml-exact" => [("verdictcheck", "observed")]
  | _ => []

/-- Does seal record `r` witness claim `c`? -/
def Record.matches (r : Record) (c : Claim) : Bool :=
  (allowed c).contains (r.decider, r.source) &&
  r.kind == c.kind &&
  isStrong r.tier &&
  decide (tierRank r.tier ≤ tierRank c.tier) &&
  (r.kernel.isEmpty || r.kernel == c.kernel) &&
  (r.line.isNone || r.line == c.line)

/-- Claims of `claims` that are `CONFIRMED` or `DEFINITE` and have no matching seal record in
`records`. -/
def verifySeals (records : List Record) (claims : List Claim) : List Claim :=
  claims.filter fun c => isStrong c.tier && !(records.any (·.matches c))

/-! ## Soundness proofs -/

theorem record_matches_spec {r : Record} {c : Claim} (h : r.matches c = true) :
    (r.decider, r.source) ∈ allowed c ∧
    r.kind = c.kind ∧
    isStrong r.tier = true ∧
    tierRank r.tier ≤ tierRank c.tier ∧
    (r.kernel = "" ∨ r.kernel = c.kernel) ∧
    (r.line = none ∨ r.line = c.line) := by
  unfold Record.matches at h
  simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, Bool.or_eq_true,
    beq_iff_eq, String.isEmpty_iff, Option.isNone_iff_eq_none] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- When `verifySeals` returns no unsealed claims, every strong (`CONFIRMED`/`DEFINITE`) claim
in `claims` is witnessed by a matching record in `records` from an authorized Lean decider. -/
theorem verifySeals_ok {records : List Record} {claims : List Claim}
    (h : verifySeals records claims = []) :
    ∀ c ∈ claims, isStrong c.tier = true →
      ∃ r ∈ records, (r.decider, r.source) ∈ allowed c ∧ r.kind = c.kind ∧
        isStrong r.tier = true ∧ tierRank r.tier ≤ tierRank c.tier ∧
        (r.kernel = "" ∨ r.kernel = c.kernel) ∧ (r.line = none ∨ r.line = c.line) := by
  intro c hc hs
  have hmem : c ∉ verifySeals records claims := by simp [h]
  unfold verifySeals at hmem
  rw [List.mem_filter] at hmem
  have hany : records.any (·.matches c) = true := by
    cases hb : records.any (·.matches c)
    · exfalso; exact hmem ⟨hc, by simp [hs, hb]⟩
    · rfl
  rw [List.any_eq_true] at hany
  obtain ⟨r, hr, hm⟩ := hany
  exact ⟨r, hr, record_matches_spec hm⟩

/-- An empty seal log never accepts a report that contains a `CONFIRMED` or `DEFINITE` claim. -/
theorem verifySeals_empty_rejects {claims : List Claim} {c : Claim}
    (hc : c ∈ claims) (hs : isStrong c.tier = true) :
    verifySeals [] claims ≠ [] := by
  intro h
  have ⟨r, hr, _⟩ := verifySeals_ok h c hc hs
  cases hr

/-- A `CONFIRMED` finding requires a `CONFIRMED` seal record (a `DEFINITE` record never suffices). -/
theorem verifySeals_confirmed_needs_confirmed {records : List Record} {claims : List Claim}
    (h : verifySeals records claims = []) {c : Claim} (hc : c ∈ claims) (ht : c.tier = CONFIRMED) :
    ∃ r ∈ records, r.tier = CONFIRMED ∧ (r.decider, r.source) ∈ allowed c ∧ r.kind = c.kind := by
  have hs : isStrong c.tier = true := by simp [isStrong, ht]
  obtain ⟨r, hr, hall, hkind, _, hrank, _, _⟩ := verifySeals_ok h c hc hs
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

def Record.toJson (r : Record) : Json :=
  Json.mkObj [
    ("decider", .str r.decider),
    ("source", .str r.source),
    ("kind", .str r.kind),
    ("tier", .str r.tier),
    ("kernel", .str r.kernel),
    ("line", match r.line with | some n => .num n | none => .null)
  ]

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
  pure { decider, source, kind, tier, kernel, line }

def Claim.ofJson (j : Json) : Claim :=
  let det := j.getObjValD "details"
  let str (o : Json) (k : String) (d : String := "") : String :=
    (o.getObjValAs? String k).toOption.getD d
  let hasThread := match j.getObjValD "thread" with | .null => false | _ => true
  { source := str det "source" "sem",
    kind := str j "kind",
    tier := str j "tier",
    kernel := str j "kernel",
    line := optNat (j.getObjValD "line"),
    rule := str det "rule",
    observed := str det "observed",
    hasThread }

def Claim.toJson (c : Claim) : Json :=
  Json.mkObj [
    ("source", .str c.source),
    ("kind", .str c.kind),
    ("tier", .str c.tier),
    ("kernel", .str c.kernel),
    ("line", match c.line with | some n => .num n | none => .null),
    ("rule", .str c.rule)
  ]

/-- Append seal record `r` to `AIRLEAN_SEAL_LOG` when that environment variable is set and
`r.tier` is `CONFIRMED` or `DEFINITE`. Silently skips when `AIRLEAN_SEAL_LOG` is unset. -/
def appendRecord (r : Record) : IO Unit := do
  unless isStrong r.tier do return
  let some path ← IO.getEnv "AIRLEAN_SEAL_LOG" | return
  if path.isEmpty then return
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

/-- `verdictcheck` op `verify_seals`: `{"op": "verify_seals", "seal_log": PATH, "findings": [...]}`
-> `{"ok": Bool, "records": Nat, "unsealed": [...]}`. -/
def answer (j : Json) : IO Json := do
  let path := (j.getObjValAs? String "seal_log").toOption.getD ""
  let records ← readLog path
  let fs := match j.getObjValD "findings" with
    | .arr a => a.toList
    | _ => []
  let claims := fs.map Claim.ofJson
  let bad := verifySeals records claims
  return Json.mkObj [
    ("ok", .bool bad.isEmpty),
    ("records", .num records.length),
    ("unsealed", .arr (bad.map Claim.toJson).toArray)
  ]

end AIRLean.Verdict.Seal
