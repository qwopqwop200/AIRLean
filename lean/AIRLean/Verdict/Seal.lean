import AIRLean.JsonUtil

/-! # Verdict seal log (`AIRLEAN_SEAL_LOG`, `AIRLean.Verdict.Seal`) -/

namespace AIRLean.Verdict.Seal
open Lean AIRLean.JsonUtil

def CONFIRMED : String := "confirmed"
def DEFINITE : String := "definite"

def tierRank (t : String) : Nat := if t == CONFIRMED then 0 else if t == DEFINITE then 1 else 2
def isStrong (t : String) : Bool := t == CONFIRMED || t == DEFINITE

def replayedRules : List String :=
  ["out-of-bounds", "null-access", "dead-object", "constant-write", "div-by-zero", "sdiv-overflow",
   "unreachable", "poison-use", "race-threadgroup", "race-device", "race-relaxed-flag", "race-texture",
   "barrier-divergence", "simdgroup-barrier-divergence", "misaligned", "inactive-lane-use", "uninit-use",
   "stale-tensor-use", "tensor-op-scope", "tensor-op-uniform", "non-resident", "infinite-loop"]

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

private def isTriageOob (c : Claim) : Bool :=
  c.tier == CONFIRMED && isOobKind c.kind &&
    (c.observed == "gpu-validation" || c.observed == "neighbour-fill" || c.observed == "fill")

def allowed (c : Claim) : List (String × String) :=
  match c.source with
  | "sem" | "tensor-op" | "hazard-sem" | "api-residency" =>
    if isTriageOob c then [("verdictcheck", "triage")]
    else if c.hasThread && replayedRules.contains c.rule then [("airlean-check", c.source)] else []
  | "symb" =>
    if isTriageOob c then [("verdictcheck", "triage")]
    else if c.tier == DEFINITE then [("leaneval", "symb"), ("symbcheck", "symb")] else []
  | "lint" | "launch" | "gpu-validation" | "gpu-nondeterminism" | "diffexec"
  | "live-validation" | "non-interference" | "layout-replay" | "build-fail"
  | "op-cpu-check" | "kernel-identity" | "opt_gate" => [("verdictcheck", c.source)]
  | "api-lifetime" | "api-concurrent" | "api-validation" => [("apicheck", c.source)]
  | "hazard" | "hazard-launch" | "hazard-gpu-error" | "hazard-host"
  | "hazard-unwritten" => [("hazardcheck", c.source)]
  | "fuzz" => [("fuzzcheck", "fuzz"), ("verdictcheck", "observed")]
  | "overflow" => [("overflowcheck", "overflow")]
  | "prove" => [("proveCheck", "prove")]
  | "wavecheck" => [("wavecheck", "wavecheck")]
  | "litmus_gate" => [("verdictcheck", "litmus_gate"), ("wavecheck", "litmus_gate")]
  | "observed" | "gpu-error" | "worker-crash" | "metamorphic" | "boundary-rows"
  | "large-stride" | "large-tensor" | "ggml" | "harness" | "call-order"
  | "random-invariant" | "ggml-exact" | "fused-dag" | "cross-framework" => [("verdictcheck", "observed")]
  | _ => []

def kernelOptional (source : String) : Bool :=
  ["api-lifetime", "api-concurrent", "hazard", "hazard-launch", "hazard-gpu-error",
   "hazard-host", "hazard-unwritten", "fuzz", "observed", "gpu-error", "worker-crash",
   "metamorphic", "boundary-rows", "large-stride", "large-tensor", "ggml", "harness",
   "call-order", "random-invariant", "ggml-exact", "fused-dag", "cross-framework",
   "wavecheck", "opt_gate", "litmus_gate"].contains source

def lineRequired (decider source : String) : Bool :=
  decider == "airlean-check" || decider == "overflowcheck" || decider == "leaneval" ||
  decider == "symbcheck" || (decider == "verdictcheck" && (source == "lint" || source == "triage"))

def ruleRequired (decider source : String) : Bool :=
  decider == "airlean-check" || decider == "hazardcheck" ||
  (decider == "verdictcheck" &&
    (source == "launch" || source == "diffexec" || source == "triage" || source == "op-cpu-check"))

def observedMatches (r : Record) (c : Claim) : Bool :=
  if r.observed.isEmpty then r.source != "triage" && r.source != "observed"
  else r.observed == c.observed || (r.observed == "neighbour-fill" && c.observed == "fill")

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

def consumeFirst (p : Record → Bool) : List Record → Option (List Record)
  | [] => none
  | r :: rs => if p r then some rs else (consumeFirst p rs).map (r :: ·)

def verifySealsAux : List Record → List Claim → List Claim
  | _, [] => []
  | recs, c :: cs =>
    if isStrong c.tier then
      match consumeFirst (·.matches c) recs with
      | some rest => verifySealsAux rest cs
      | none => c :: verifySealsAux recs cs
    else verifySealsAux recs cs

def verifySeals (records : List Record) (claims : List Claim) : List Claim :=
  verifySealsAux records claims

/-! ## Soundness proofs -/

theorem record_matches_spec {r : Record} {c : Claim} (h : r.matches c = true) :
    (r.decider, r.source) ∈ allowed c ∧ r.kind = c.kind ∧ isStrong r.tier = true ∧
    tierRank r.tier ≤ tierRank c.tier ∧ (r.kernel = "" ∨ r.kernel = c.kernel) ∧
    (r.line = none ∨ r.line = c.line) ∧ (r.rule = "" ∨ r.rule = c.rule) ∧
    observedMatches r c = true ∧ (c.nonce.isSome = true → r.nonce = c.nonce) ∧
    (c.dispatchKey.isSome = true → r.dispatchKey = c.dispatchKey) := by
  unfold Record.matches at h
  simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, Bool.or_eq_true,
    beq_iff_eq, String.isEmpty_iff, Option.isNone_iff_eq_none] at h
  grind

theorem record_mismatch_nonce_rejected {r : Record} {c : Claim} {n : String}
    (hc : c.nonce = some n) (hne : r.nonce ≠ some n) : r.matches c = false := by
  simp [Record.matches, hc, hne]

theorem record_mismatch_dispatchKey_rejected {r : Record} {c : Claim} {dk : String}
    (hc : c.dispatchKey = some dk) (hne : r.dispatchKey ≠ some dk) : r.matches c = false := by
  simp [Record.matches, hc, hne]

theorem consumeFirst_spec {p : Record → Bool} :
    ∀ {recs rest : List Record}, consumeFirst p recs = some rest →
      (∃ r ∈ recs, p r = true) ∧ (∀ x ∈ rest, x ∈ recs) ∧ rest.length + 1 = recs.length
  | [], _, h => by cases h
  | r :: rs, rest, h => by
    simp only [consumeFirst] at h; split at h
    · cases h; exact ⟨⟨r, .head _, ‹_›⟩, fun _ hx => .tail _ hx, rfl⟩
    · obtain ⟨rs', hc, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨⟨w, hw, hpw⟩, hsub, hlen⟩ := consumeFirst_spec hc
      exact ⟨⟨w, .tail _ hw, hpw⟩, fun x hx => by cases hx with | head => exact .head _ | tail _ hxt => exact .tail _ (hsub x hxt), by simp [hlen]⟩

theorem verifySealsAux_ok :
    ∀ {recs : List Record} {claims : List Claim}, verifySealsAux recs claims = [] →
      ∀ c ∈ claims, isStrong c.tier = true → ∃ r ∈ recs, r.matches c = true
  | _, [], _, _, hc, _ => by cases hc
  | recs, c :: cs, h, c', hc', hs' => by
    simp only [verifySealsAux] at h; split at h
    · cases hcf : consumeFirst (·.matches c) recs with
      | none => simp [hcf] at h
      | some rest =>
        simp only [hcf] at h
        obtain ⟨⟨w, hw, hmw⟩, hsub, _⟩ := consumeFirst_spec hcf
        cases hc' with
        | head => exact ⟨w, hw, hmw⟩
        | tail _ hmem =>
          obtain ⟨r, hr, hmr⟩ := verifySealsAux_ok h c' hmem hs'
          exact ⟨r, hsub r hr, hmr⟩
    · cases hc' with
      | head => contradiction
      | tail _ hmem => exact verifySealsAux_ok h c' hmem hs'

theorem verifySeals_ok {records : List Record} {claims : List Claim} (h : verifySeals records claims = []) :
    ∀ c ∈ claims, isStrong c.tier = true →
      ∃ r ∈ records, (r.decider, r.source) ∈ allowed c ∧ r.kind = c.kind ∧
        isStrong r.tier = true ∧ tierRank r.tier ≤ tierRank c.tier ∧
        (r.kernel = "" ∨ r.kernel = c.kernel) ∧ (r.line = none ∨ r.line = c.line) ∧
        (r.rule = "" ∨ r.rule = c.rule) ∧ observedMatches r c = true ∧
        (c.nonce.isSome = true → r.nonce = c.nonce) ∧
        (c.dispatchKey.isSome = true → r.dispatchKey = c.dispatchKey) := fun c hc hs => by
  obtain ⟨r, hr, hm⟩ := verifySealsAux_ok h c hc hs; exact ⟨r, hr, record_matches_spec hm⟩

theorem verifySeals_empty_rejects {claims : List Claim} {c : Claim}
    (hc : c ∈ claims) (hs : isStrong c.tier = true) : verifySeals [] claims ≠ [] := fun h => by
  obtain ⟨_, hr, _⟩ := verifySeals_ok h c hc hs; cases hr

theorem allowed_prove {c : Claim} (h : c.source = "prove") :
    allowed c = [("proveCheck", "prove")] := by simp [allowed, h]

theorem verifySeals_confirmed_needs_confirmed {records : List Record} {claims : List Claim}
    (h : verifySeals records claims = []) {c : Claim} (hc : c ∈ claims) (ht : c.tier = CONFIRMED) :
    ∃ r ∈ records, r.tier = CONFIRMED ∧ (r.decider, r.source) ∈ allowed c ∧ r.kind = c.kind := by
  obtain ⟨r, hr, hall, hkind, _, hrank, _⟩ := verifySeals_ok h c hc (by simp [isStrong, ht])
  simp only [ht, tierRank] at hrank; exact ⟨r, hr, by grind, hall, hkind⟩

/-! ## JSON codec and log I/O -/

private def optNEField (k : String) (o : Option String) : List (String × Json) :=
  jOptField k .str (o.filter (!·.isEmpty))

def Record.toJson (r : Record) : Json :=
  Json.mkObj ([
    ("decider", .str r.decider), ("source", .str r.source), ("kind", .str r.kind),
    ("tier", .str r.tier), ("kernel", .str r.kernel), ("line", jOptNat r.line)
  ] ++ (if r.rule.isEmpty then [] else [("rule", .str r.rule)])
    ++ (if r.observed.isEmpty then [] else [("observed", .str r.observed)])
    ++ optNEField "nonce" r.nonce ++ optNEField "dispatch_key" r.dispatchKey)

def optNat (j : Json) : Option Nat := asNat? j

def Record.ofJson? (j : Json) : Option Record := do
  pure { decider := ← jStr? j "decider", source := ← jStr? j "source",
         kind := ← jStr? j "kind", tier := ← jStr? j "tier",
         kernel := jStr j "kernel", line := jNat? j "line",
         rule := jStr j "rule", observed := jStr j "observed",
         nonce := jStrNE? j "nonce", dispatchKey := jStrNE? j "dispatch_key" }

def Claim.ofJson (j : Json) : Claim :=
  let det := jGet j "details"
  { source := jStr det "source" "sem", kind := jStr j "kind", tier := jStr j "tier",
    kernel := jStr j "kernel", line := jNat? j "line",
    rule := jStr det "rule", observed := jStr det "observed",
    hasThread := !(jArr j "thread").isEmpty,
    nonce := jStrNE? j "nonce" <|> jStrNE? det "nonce",
    dispatchKey := jStrNE? j "dispatch_key" <|> jStrNE? det "dispatch_key" }

def Claim.toJson (c : Claim) : Json :=
  Json.mkObj ([
    ("source", .str c.source), ("kind", .str c.kind), ("tier", .str c.tier),
    ("kernel", .str c.kernel), ("line", jOptNat c.line), ("rule", .str c.rule)
  ] ++ optNEField "nonce" c.nonce ++ optNEField "dispatch_key" c.dispatchKey)

def envNonEmpty (name : String) : IO (Option String) := do
  return (← IO.getEnv name).filter (!·.isEmpty)

def appendRecord (r : Record) : IO Unit := do
  unless isStrong r.tier do return
  let some path ← envNonEmpty "AIRLEAN_SEAL_LOG" | return
  let r ← if r.nonce.isSome then pure r else pure { r with nonce := ← envNonEmpty "AIRLEAN_SEAL_NONCE" }
  let h ← IO.FS.Handle.mk path .append
  h.write (r.toJson.compress ++ "\n").toUTF8
  h.flush

def readLog (path : String) : IO (List Record) := do
  if path.isEmpty then return []
  let text ← try IO.FS.readFile path catch _ => return []
  return (text.splitOn "\n").filterMap fun line =>
    let t := line.trimAscii.toString
    if t.isEmpty then none else (Json.parse t).toOption.bind Record.ofJson?

def answer (j : Json) : IO Json := do
  let records ← readLog ((← IO.getEnv "AIRLEAN_SEAL_LOG").getD (jStr j "seal_log"))
  let envNonce ← envNonEmpty "AIRLEAN_SEAL_NONCE"; let reqNonce := jStrNE? j "nonce"
  let claims := (jArr j "findings").map fun f =>
    let c := Claim.ofJson f
    { c with nonce := envNonce <|> c.nonce <|> reqNonce }
  let bad := verifySeals records claims
  return Json.mkObj [("ok", .bool bad.isEmpty), ("records", .num records.length),
    ("unsealed", .arr (bad.map Claim.toJson).toArray)]

end AIRLean.Verdict.Seal
