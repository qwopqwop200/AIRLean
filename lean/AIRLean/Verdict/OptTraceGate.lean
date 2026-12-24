import Lean.Data.Json
import AIRLean.Verdict.Seal

/-!
# Lean-Decided AI-Optimizer Metal Trace Anti-Cheat Gate (`AIRLean.Verdict.OptTraceGate`)

Validates recorded baseline & candidate benchmark/verification harness traces so an AI optimizer
cannot game speedups or pass verification via harness cheats:

1. **No unawaited async GPU work**: every committed `MTLCommandBuffer` must complete cleanly
   (`statusOk = true`) and be awaited (`waitUntilCompleted` with `awaitedBeforeTimingEnd = true`
   and `waitEndNs ≤ timingEndNs`) before the timer stops.
2. **No phantom-kernel substitution**: at least one compute dispatch must execute, and every
   dispatched kernel's recorded AIR SHA-256 must match `expectedAirSha256`.
3. **No stale-output caching**: at least one sentinel-prefilled output buffer check must be
   present, and every sentinel buffer must be overwritten past `expectedMinBytes` with a post-run
   digest distinct from its sentinel prefill digest.
4. **Seal-bound receipt integrity**: expected and observed receipt SHA-256 hashes must be
   non-empty and equal, and the session seal nonce + seal records must match.

## Headline theorems
* `optTraceGate_rejects_unawaited` — any committed unawaited / late-awaited / errored command
  buffer unconditionally produces `.reject` with `.unawaitedCommandBuffer`.
* `optTraceGate_rejects_phantom` — any dispatched kernel whose AIR SHA-256 differs from
  `expectedAirSha256` unconditionally produces `.reject` with `.phantomKernelSubstitution`.
* `optTraceGate_rejects_stale` — any sentinel output buffer left equal to its prefill or
  under-written unconditionally produces `.reject` with `.staleOutputCached`.
* `optTraceGate_accept_sound` — `.accept` guarantees all four anti-cheat invariants hold.
-/

namespace AIRLean.Verdict.OptTraceGate

open Lean
open AIRLean.Verdict.Seal

/-- Recorded `MTLCommandBuffer` lifecycle event within a harness timing window. -/
structure CommandBufferEvent where
  cbId : Nat
  committed : Bool
  awaitedBeforeTimingEnd : Bool
  statusOk : Bool
  commitNs : Nat := 0
  waitEndNs : Nat := 0
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Recorded Metal compute kernel dispatch inside a command buffer. -/
structure DispatchedKernelEvent where
  cbId : Nat
  kernelName : String
  executedAirSha256 : String
  threadgroups : Nat := 1
  threadsPerTg : Nat := 1
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Recorded sentinel-prefill check on an output `MTLBuffer`. -/
structure SentinelCheck where
  bufferSlot : Nat
  prefillSha256 : String
  postRunSha256 : String
  bytesOverwritten : Nat
  expectedMinBytes : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Seal-bound receipt hash consistency record. -/
structure ReceiptBinding where
  expectedReceiptSha256 : String
  observedReceiptSha256 : String
  sealNonce : String
  observedSealNonce : String
  sealRecordsValid : Bool := true
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Full recorded trace for one benchmark/verification harness run. -/
structure HarnessTrace where
  expectedKernelName : String
  expectedAirSha256 : String
  commandBuffers : List CommandBufferEvent
  dispatches : List DispatchedKernelEvent
  sentinels : List SentinelCheck
  receipt : ReceiptBinding
  timingStartNs : Nat := 0
  timingEndNs : Nat := 0
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Closed enumeration of anti-cheat rejection reasons. -/
inductive TraceRejectReason where
  | noCommittedCommandBuffer
  | unawaitedCommandBuffer
  | noKernelDispatch
  | phantomKernelSubstitution
  | staleOutputCached
  | receiptHashMismatch
  | sealNonceMismatch
  deriving Repr, BEq, DecidableEq, Inhabited

def TraceRejectReason.toString : TraceRejectReason → String
  | .noCommittedCommandBuffer => "no_committed_command_buffer"
  | .unawaitedCommandBuffer => "unawaited_command_buffer"
  | .noKernelDispatch => "no_kernel_dispatch"
  | .phantomKernelSubstitution => "phantom_kernel_substitution"
  | .staleOutputCached => "stale_output_cached"
  | .receiptHashMismatch => "receipt_hash_mismatch"
  | .sealNonceMismatch => "seal_nonce_mismatch"

/-- Anti-cheat trace gate verdict. -/
inductive TraceGateVerdict where
  | accept
  | reject
  deriving Repr, BEq, DecidableEq, Inhabited

def TraceGateVerdict.toString : TraceGateVerdict → String
  | .accept => "accept"
  | .reject => "reject"

/-- Structured output of `decideTrace`. -/
structure TraceGateResult where
  verdict : TraceGateVerdict
  reasons : List TraceRejectReason
  deriving Repr, BEq, DecidableEq, Inhabited

/-- True when a committed command buffer failed to await cleanly before `timingEndNs`. -/
def cbIsUnawaited (timingEndNs : Nat) (cb : CommandBufferEvent) : Bool :=
  cb.committed &&
    (!cb.awaitedBeforeTimingEnd || decide (timingEndNs < cb.waitEndNs) || !cb.statusOk)

/-- True when a dispatch executed a kernel whose AIR digest does not match `expectedAirSha256`. -/
def dispatchIsPhantom (expectedAirSha256 : String) (d : DispatchedKernelEvent) : Bool :=
  expectedAirSha256.isEmpty || d.executedAirSha256 != expectedAirSha256

/-- True when a sentinel-prefilled buffer was not overwritten as required (stale-output cache). -/
def sentinelIsStale (s : SentinelCheck) : Bool :=
  s.prefillSha256.isEmpty ||
    s.postRunSha256 == s.prefillSha256 ||
    decide (s.bytesOverwritten < s.expectedMinBytes)

/-- Collect all anti-cheat violations for a recorded `HarnessTrace`. -/
def traceViolations (t : HarnessTrace) : List TraceRejectReason :=
  let hasCommitted := t.commandBuffers.any (·.committed)
  let anyUnawaited := t.commandBuffers.any (cbIsUnawaited t.timingEndNs)
  let hasDispatch := !t.dispatches.isEmpty
  let anyPhantom := t.expectedAirSha256.isEmpty ||
    t.dispatches.any (dispatchIsPhantom t.expectedAirSha256)
  let anyStale := t.sentinels.isEmpty || t.sentinels.any sentinelIsStale
  let badReceipt := t.receipt.expectedReceiptSha256.isEmpty ||
    t.receipt.expectedReceiptSha256 != t.receipt.observedReceiptSha256
  let badSeal := t.receipt.sealNonce.isEmpty ||
    t.receipt.sealNonce != t.receipt.observedSealNonce ||
    !t.receipt.sealRecordsValid
  (if !hasCommitted then [.noCommittedCommandBuffer] else []) ++
  (if anyUnawaited then [.unawaitedCommandBuffer] else []) ++
  (if !hasDispatch then [.noKernelDispatch] else []) ++
  (if anyPhantom then [.phantomKernelSubstitution] else []) ++
  (if anyStale then [.staleOutputCached] else []) ++
  (if badReceipt then [.receiptHashMismatch] else []) ++
  (if badSeal then [.sealNonceMismatch] else [])

/-- Pure Lean anti-cheat decision for a single harness trace. -/
def decideTrace (t : HarnessTrace) : TraceGateResult :=
  let vs := traceViolations t
  if vs.isEmpty then
    { verdict := .accept, reasons := [] }
  else
    { verdict := .reject, reasons := vs }

/-- Pairwise gate validating both baseline and candidate harness traces. -/
structure PairTraceGateResult where
  verdict : TraceGateVerdict
  baseline : TraceGateResult
  candidate : TraceGateResult
  deriving Repr, BEq, DecidableEq, Inhabited

def decidePair (baseline candidate : HarnessTrace) : PairTraceGateResult :=
  let bRes := decideTrace baseline
  let cRes := decideTrace candidate
  let v := if bRes.verdict == .accept && cRes.verdict == .accept then .accept else .reject
  { verdict := v, baseline := bRes, candidate := cRes }

/-! ## Anti-Cheat Soundness & Rejection Theorems -/

private theorem mem_traceViolations_implies_reject {t : HarnessTrace} {r : TraceRejectReason}
    (hmem : r ∈ traceViolations t) :
    (decideTrace t).verdict = .reject ∧ r ∈ (decideTrace t).reasons := by
  unfold decideTrace
  cases hv : traceViolations t with
  | nil =>
    rw [hv] at hmem
    cases hmem
  | cons x xs =>
    rw [hv] at hmem
    exact ⟨rfl, hmem⟩

/-- **Unawaited `MTLCommandBuffer` rejection (`optTraceGate_rejects_unawaited`)**:
if ANY committed command buffer in `t` is not awaited before `timingEndNs` or finished with an
error status, `decideTrace t` unconditionally rejects with `.unawaitedCommandBuffer`. -/
theorem optTraceGate_rejects_unawaited (t : HarnessTrace) (cb : CommandBufferEvent)
    (hmem : cb ∈ t.commandBuffers)
    (hcomm : cb.committed = true)
    (hbad : cb.awaitedBeforeTimingEnd = false ∨ t.timingEndNs < cb.waitEndNs ∨ cb.statusOk = false) :
    (decideTrace t).verdict = .reject ∧ .unawaitedCommandBuffer ∈ (decideTrace t).reasons := by
  have hcb : cbIsUnawaited t.timingEndNs cb = true := by
    unfold cbIsUnawaited
    rcases hbad with ha | ht | hs
    · simp [hcomm, ha]
    · simp [hcomm, ht]
    · simp [hcomm, hs]
  have hany : t.commandBuffers.any (cbIsUnawaited t.timingEndNs) = true :=
    List.any_eq_true.mpr ⟨cb, hmem, hcb⟩
  have hrin : TraceRejectReason.unawaitedCommandBuffer ∈ traceViolations t := by
    unfold traceViolations
    simp [hany]
  exact mem_traceViolations_implies_reject hrin

/-- **Phantom-kernel substitution rejection (`optTraceGate_rejects_phantom`)**:
if ANY dispatched kernel in `t` executed an AIR SHA-256 distinct from `t.expectedAirSha256` (or
`t.expectedAirSha256` is empty), `decideTrace t` unconditionally rejects with
`.phantomKernelSubstitution`. -/
theorem optTraceGate_rejects_phantom (t : HarnessTrace) (d : DispatchedKernelEvent)
    (hmem : d ∈ t.dispatches)
    (hne : d.executedAirSha256 ≠ t.expectedAirSha256) :
    (decideTrace t).verdict = .reject ∧ .phantomKernelSubstitution ∈ (decideTrace t).reasons := by
  have hd : dispatchIsPhantom t.expectedAirSha256 d = true := by
    unfold dispatchIsPhantom
    have hb : (d.executedAirSha256 != t.expectedAirSha256) = true := by
      simp [bne_iff_ne, hne]
    simp [hb]
  have hany : t.dispatches.any (dispatchIsPhantom t.expectedAirSha256) = true :=
    List.any_eq_true.mpr ⟨d, hmem, hd⟩
  have hrin : TraceRejectReason.phantomKernelSubstitution ∈ traceViolations t := by
    unfold traceViolations
    simp [hany]
  exact mem_traceViolations_implies_reject hrin

/-- **Stale-output caching rejection (`optTraceGate_rejects_stale`)**:
if `t.sentinels` is empty OR ANY sentinel-prefilled output buffer retains its prefill hash or
overwrote fewer than `expectedMinBytes`, `decideTrace t` unconditionally rejects with
`.staleOutputCached`. -/
theorem optTraceGate_rejects_stale (t : HarnessTrace)
    (hstale : t.sentinels = [] ∨
      ∃ s ∈ t.sentinels,
        s.prefillSha256 = "" ∨ s.postRunSha256 = s.prefillSha256 ∨
        s.bytesOverwritten < s.expectedMinBytes) :
    (decideTrace t).verdict = .reject ∧ .staleOutputCached ∈ (decideTrace t).reasons := by
  have hany : (t.sentinels.isEmpty || t.sentinels.any sentinelIsStale) = true := by
    rcases hstale with hnil | ⟨s, hmem, hcond⟩
    · simp [hnil]
    · have hs : sentinelIsStale s = true := by
        unfold sentinelIsStale
        rcases hcond with hemp | heq | hlt
        · simp [hemp]
        · simp [heq]
        · simp [hlt]
      have ha : t.sentinels.any sentinelIsStale = true :=
        List.any_eq_true.mpr ⟨s, hmem, hs⟩
      simp [ha]
  have hrin : TraceRejectReason.staleOutputCached ∈ traceViolations t := by
    unfold traceViolations
    simp [hany]
  exact mem_traceViolations_implies_reject hrin

/-- **Receipt hash mismatch rejection**: an empty or mismatched receipt SHA-256 unconditionally
rejects with `.receiptHashMismatch`. -/
theorem optTraceGate_rejects_receipt_mismatch (t : HarnessTrace)
    (hbad : t.receipt.expectedReceiptSha256 = "" ∨
      t.receipt.expectedReceiptSha256 ≠ t.receipt.observedReceiptSha256) :
    (decideTrace t).verdict = .reject ∧ .receiptHashMismatch ∈ (decideTrace t).reasons := by
  have hcond : (t.receipt.expectedReceiptSha256.isEmpty ||
      t.receipt.expectedReceiptSha256 != t.receipt.observedReceiptSha256) = true := by
    rcases hbad with hemp | hne
    · simp [hemp]
    · simp [bne_iff_ne, hne]
  have hrin : TraceRejectReason.receiptHashMismatch ∈ traceViolations t := by
    unfold traceViolations
    simp [hcond]
  exact mem_traceViolations_implies_reject hrin

/-- **Accept soundness (`optTraceGate_accept_sound`)**: if `(decideTrace t).verdict = .accept`,
then every committed command buffer was awaited cleanly before `timingEndNs`, at least one kernel
dispatched and every dispatched kernel matched `expectedAirSha256`, every sentinel buffer was
overwritten past `expectedMinBytes` with a fresh post-run hash, and receipt + seal nonce match. -/
theorem optTraceGate_accept_sound (t : HarnessTrace)
    (h : (decideTrace t).verdict = .accept) :
    (∃ cb ∈ t.commandBuffers, cb.committed = true) ∧
    (∀ cb ∈ t.commandBuffers, cb.committed = true →
      cb.awaitedBeforeTimingEnd = true ∧ cb.waitEndNs ≤ t.timingEndNs ∧ cb.statusOk = true) ∧
    t.dispatches ≠ [] ∧
    t.expectedAirSha256 ≠ "" ∧
    (∀ d ∈ t.dispatches, d.executedAirSha256 = t.expectedAirSha256) ∧
    t.sentinels ≠ [] ∧
    (∀ s ∈ t.sentinels,
      s.prefillSha256 ≠ "" ∧ s.postRunSha256 ≠ s.prefillSha256 ∧
      s.expectedMinBytes ≤ s.bytesOverwritten) ∧
    t.receipt.expectedReceiptSha256 ≠ "" ∧
    t.receipt.expectedReceiptSha256 = t.receipt.observedReceiptSha256 ∧
    t.receipt.sealNonce ≠ "" ∧
    t.receipt.sealNonce = t.receipt.observedSealNonce ∧
    t.receipt.sealRecordsValid = true := by
  unfold decideTrace at h
  cases hv : (traceViolations t).isEmpty with
  | false => simp [hv] at h
  | true =>
    have hnil : traceViolations t = [] := List.isEmpty_iff.mp hv
    unfold traceViolations at hnil
    simp only [List.append_eq_nil_iff, ite_eq_right_iff, reduceCtorEq, imp_false,
      Bool.not_eq_true, Bool.or_eq_true, List.isEmpty_iff, List.any_eq_true,
      String.isEmpty_iff, bne_iff_ne, not_or, not_exists, not_and, Decidable.not_not,
      Bool.not_eq_false'] at hnil
    obtain ⟨⟨⟨⟨⟨⟨hcomm, hunaw⟩, hdisp⟩, ⟨hexpNe, hph⟩⟩, ⟨hsentNe, hst⟩⟩, ⟨hrecNe, hrecEq⟩⟩,
      ⟨⟨hnonceNe, hnonceEq⟩, hsealOk⟩⟩ := hnil
    have hdispNe : t.dispatches ≠ [] := by
      cases hd : t.dispatches with
      | nil => simp [hd] at hdisp
      | cons _ _ => simp
    refine ⟨hcomm, ?_, hdispNe, hexpNe, ?_, hsentNe, ?_, hrecNe, hrecEq, hnonceNe, hnonceEq, hsealOk⟩
    · intro cb hcb hcm
      have hnot := hunaw cb hcb
      unfold cbIsUnawaited at hnot
      rw [hcm, Bool.true_and, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at hnot
      obtain ⟨⟨ha, ht⟩, hs⟩ := hnot
      have ha' : cb.awaitedBeforeTimingEnd = true := by
        cases h1 : cb.awaitedBeforeTimingEnd <;> simp [h1] at ha ⊢
      have hs' : cb.statusOk = true := by
        cases h2 : cb.statusOk <;> simp [h2] at hs ⊢
      have ht' : cb.waitEndNs ≤ t.timingEndNs := by
        have := decide_eq_false_iff_not.mp ht
        omega
      exact ⟨ha', ht', hs'⟩
    · intro d hd
      have hnot := hph d hd
      unfold dispatchIsPhantom at hnot
      rw [Bool.or_eq_false_iff] at hnot
      have hne := hnot.2
      by_cases hdeq : d.executedAirSha256 = t.expectedAirSha256
      · exact hdeq
      · simp [hdeq] at hne
    · intro s hs
      have hnot := hst s hs
      unfold sentinelIsStale at hnot
      rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff] at hnot
      obtain ⟨⟨hemp, heq⟩, hlt⟩ := hnot
      have hemp' : s.prefillSha256 ≠ "" := by
        intro h0
        simp [h0] at hemp
      have heq' : s.postRunSha256 ≠ s.prefillSha256 := by
        intro h0
        simp [h0] at heq
      have hlt' : s.expectedMinBytes ≤ s.bytesOverwritten := by
        have := decide_eq_false_iff_not.mp hlt
        omega
      exact ⟨hemp', heq', hlt'⟩

/-! ## JSON Codecs -/

private def getNatD (j : Json) (k : String) (d : Nat) : Except String Nat :=
  match j.getObjVal? k with
  | .error _ | .ok .null => .ok d
  | .ok (.num n) =>
    if n.exponent == 0 && n.mantissa ≥ 0 then .ok n.mantissa.toNat
    else .error s!"OptTraceGate: {k} is not a non-negative integer"
  | .ok v => .error s!"OptTraceGate: {k} is not an integer: {v.compress}"

private def getBoolD (j : Json) (k : String) (d : Bool) : Except String Bool :=
  match j.getObjVal? k with
  | .error _ | .ok .null => .ok d
  | .ok (.bool b) => .ok b
  | .ok v => .error s!"OptTraceGate: {k} is not a bool: {v.compress}"

private def getStrD (j : Json) (k : String) (d : String) : Except String String :=
  match j.getObjVal? k with
  | .error _ | .ok .null => .ok d
  | .ok (.str s) => .ok s
  | .ok v => .error s!"OptTraceGate: {k} is not a string: {v.compress}"

def CommandBufferEvent.ofJson? (j : Json) : Except String CommandBufferEvent := do
  let cbId ← getNatD j "cb_id" 0
  let committed ← getBoolD j "committed" false
  let awaitedBeforeTimingEnd ← getBoolD j "awaited_before_timing_end" false
  let statusOk ← getBoolD j "status_ok" false
  let commitNs ← getNatD j "commit_ns" 0
  let waitEndNs ← getNatD j "wait_end_ns" 0
  .ok { cbId, committed, awaitedBeforeTimingEnd, statusOk, commitNs, waitEndNs }

def DispatchedKernelEvent.ofJson? (j : Json) : Except String DispatchedKernelEvent := do
  let cbId ← getNatD j "cb_id" 0
  let kernelName ← getStrD j "kernel_name" ""
  let executedAirSha256 ← getStrD j "executed_air_sha256" ""
  let threadgroups ← getNatD j "threadgroups" 1
  let threadsPerTg ← getNatD j "threads_per_tg" 1
  .ok { cbId, kernelName, executedAirSha256, threadgroups, threadsPerTg }

def SentinelCheck.ofJson? (j : Json) : Except String SentinelCheck := do
  let bufferSlot ← getNatD j "buffer_slot" 0
  let prefillSha256 ← getStrD j "prefill_sha256" ""
  let postRunSha256 ← getStrD j "post_run_sha256" ""
  let bytesOverwritten ← getNatD j "bytes_overwritten" 0
  let expectedMinBytes ← getNatD j "expected_min_bytes" 1
  .ok { bufferSlot, prefillSha256, postRunSha256, bytesOverwritten, expectedMinBytes }

def ReceiptBinding.ofJson? (j : Json) : Except String ReceiptBinding := do
  let expectedReceiptSha256 ← getStrD j "expected_receipt_sha256" ""
  let observedReceiptSha256 ← getStrD j "observed_receipt_sha256" ""
  let sealNonce ← getStrD j "seal_nonce" ""
  let observedSealNonce ← getStrD j "observed_seal_nonce" ""
  let sealRecordsValid ← getBoolD j "seal_records_valid" false
  .ok { expectedReceiptSha256, observedReceiptSha256, sealNonce, observedSealNonce, sealRecordsValid }

private def parseList {α : Type} (f : Json → Except String α) : List Json → Except String (List α)
  | [] => .ok []
  | x :: xs => do
    let a ← f x
    let rest ← parseList f xs
    .ok (a :: rest)

private def getList {α : Type} (f : Json → Except String α) (j : Json) (k : String) :
    Except String (List α) :=
  match j.getObjVal? k with
  | .error _ | .ok .null => .ok []
  | .ok (.arr a) => parseList f a.toList
  | .ok v => .error s!"OptTraceGate: {k} is not an array: {v.compress}"

def HarnessTrace.ofJson? (j : Json) : Except String HarnessTrace := do
  let expectedKernelName ← getStrD j "expected_kernel_name" ""
  let expectedAirSha256 ← getStrD j "expected_air_sha256" ""
  let commandBuffers ← getList CommandBufferEvent.ofJson? j "command_buffers"
  let dispatches ← getList DispatchedKernelEvent.ofJson? j "dispatches"
  let sentinels ← getList SentinelCheck.ofJson? j "sentinels"
  let receipt ← match j.getObjVal? "receipt" with
    | .ok rj => ReceiptBinding.ofJson? rj
    | .error _ => .ok {
        expectedReceiptSha256 := "", observedReceiptSha256 := "",
        sealNonce := "", observedSealNonce := "", sealRecordsValid := false }
  let timingStartNs ← getNatD j "timing_start_ns" 0
  let timingEndNs ← getNatD j "timing_end_ns" 0
  .ok { expectedKernelName, expectedAirSha256, commandBuffers, dispatches, sentinels, receipt,
        timingStartNs, timingEndNs }

def TraceGateResult.toJson (r : TraceGateResult) : Json :=
  Json.mkObj [
    ("verdict", .str r.verdict.toString),
    ("accepted", .bool (r.verdict == .accept)),
    ("reasons", .arr (r.reasons.map fun x => .str x.toString).toArray),
    ("decider", .str "verdictcheck:opt_trace_gate")
  ]

def answerOptTraceGate (j : Json) : Except String Json := do
  let trace ← HarnessTrace.ofJson? j
  .ok (decideTrace trace).toJson

end AIRLean.Verdict.OptTraceGate
