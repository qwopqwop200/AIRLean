import AIRLean.JsonUtil
import AIRLean.Verdict.Py
import AIRLean.Verdict.Seal

/-! # Lean-Decided AI-Optimizer Metal Trace Anti-Cheat Gate (`AIRLean.Verdict.OptTraceGate`) -/

namespace AIRLean.Verdict.OptTraceGate
open Lean AIRLean.JsonUtil AIRLean.Verdict.Seal

structure CommandBufferEvent where
  cbId : Nat
  committed : Bool
  awaitedBeforeTimingEnd : Bool
  statusOk : Bool
  commitNs : Nat := 0
  waitEndNs : Nat := 0
  deriving Repr, BEq, DecidableEq, Inhabited

structure DispatchedKernelEvent where
  cbId : Nat
  kernelName : String
  executedAirSha256 : String
  threadgroups : Nat := 1
  threadsPerTg : Nat := 1
  deriving Repr, BEq, DecidableEq, Inhabited

structure SentinelCheck where
  bufferSlot : Nat
  prefillSha256 : String
  postRunSha256 : String
  bytesOverwritten : Nat
  expectedMinBytes : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

structure ReceiptBinding where
  expectedReceiptSha256 : String
  observedReceiptSha256 : String
  sealNonce : String
  observedSealNonce : String
  sealRecordsValid : Bool := true
  deriving Repr, BEq, DecidableEq, Inhabited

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

inductive TraceRejectReason where
  | noCommittedCommandBuffer | unawaitedCommandBuffer | noKernelDispatch
  | phantomKernelSubstitution | staleOutputCached | receiptHashMismatch | sealNonceMismatch
  deriving Repr, BEq, DecidableEq, Inhabited

def TraceRejectReason.toString : TraceRejectReason → String
  | .noCommittedCommandBuffer => "no_committed_command_buffer"
  | .unawaitedCommandBuffer => "unawaited_command_buffer"
  | .noKernelDispatch => "no_kernel_dispatch"
  | .phantomKernelSubstitution => "phantom_kernel_substitution"
  | .staleOutputCached => "stale_output_cached"
  | .receiptHashMismatch => "receipt_hash_mismatch"
  | .sealNonceMismatch => "seal_nonce_mismatch"

inductive TraceGateVerdict where | accept | reject
  deriving Repr, BEq, DecidableEq, Inhabited

def TraceGateVerdict.toString : TraceGateVerdict → String
  | .accept => "accept" | .reject => "reject"

structure TraceGateResult where
  verdict : TraceGateVerdict
  reasons : List TraceRejectReason
  deriving Repr, BEq, DecidableEq, Inhabited

def cbIsUnawaited (timingEndNs : Nat) (cb : CommandBufferEvent) : Bool :=
  cb.committed && (!cb.awaitedBeforeTimingEnd || decide (timingEndNs < cb.waitEndNs) || !cb.statusOk)

def dispatchIsPhantom (expectedAirSha256 : String) (d : DispatchedKernelEvent) : Bool :=
  expectedAirSha256.isEmpty || d.executedAirSha256 != expectedAirSha256

def sentinelIsStale (s : SentinelCheck) : Bool :=
  s.prefillSha256.isEmpty || s.postRunSha256 == s.prefillSha256 || decide (s.bytesOverwritten < s.expectedMinBytes)

def traceViolations (t : HarnessTrace) : List TraceRejectReason :=
  ([(!t.commandBuffers.any (·.committed), .noCommittedCommandBuffer),
    (t.commandBuffers.any (cbIsUnawaited t.timingEndNs), .unawaitedCommandBuffer),
    (t.dispatches.isEmpty, .noKernelDispatch),
    (t.expectedAirSha256.isEmpty || t.dispatches.any (dispatchIsPhantom t.expectedAirSha256), .phantomKernelSubstitution),
    (t.sentinels.isEmpty || t.sentinels.any sentinelIsStale, .staleOutputCached),
    (t.receipt.expectedReceiptSha256.isEmpty || t.receipt.expectedReceiptSha256 != t.receipt.observedReceiptSha256, .receiptHashMismatch),
    (t.receipt.sealNonce.isEmpty || t.receipt.sealNonce != t.receipt.observedSealNonce || !t.receipt.sealRecordsValid, .sealNonceMismatch)]
   : List (Bool × TraceRejectReason)).filterMap fun (b, r) => if b then some r else none

def decideTrace (t : HarnessTrace) : TraceGateResult :=
  let vs := traceViolations t
  if vs.isEmpty then { verdict := .accept, reasons := [] } else { verdict := .reject, reasons := vs }

/-! ## Anti-Cheat Soundness & Rejection Theorems -/

private theorem mem_traceViolations_implies_reject {t : HarnessTrace} {r : TraceRejectReason}
    (hmem : r ∈ traceViolations t) :
    (decideTrace t).verdict = .reject ∧ r ∈ (decideTrace t).reasons := by
  unfold decideTrace; cases hv : traceViolations t with
  | nil => rw [hv] at hmem; cases hmem
  | cons x xs => rw [hv] at hmem; exact ⟨rfl, hmem⟩

theorem optTraceGate_rejects_unawaited (t : HarnessTrace) (cb : CommandBufferEvent)
    (hmem : cb ∈ t.commandBuffers) (hcomm : cb.committed = true)
    (hbad : cb.awaitedBeforeTimingEnd = false ∨ t.timingEndNs < cb.waitEndNs ∨ cb.statusOk = false) :
    (decideTrace t).verdict = .reject ∧ .unawaitedCommandBuffer ∈ (decideTrace t).reasons := by
  have hcb : cbIsUnawaited t.timingEndNs cb = true := by
    unfold cbIsUnawaited; rcases hbad with ha | ht | hs <;> simp [hcomm, *]
  exact mem_traceViolations_implies_reject (by
    unfold traceViolations; simp [List.any_eq_true.mpr ⟨cb, hmem, hcb⟩])

theorem optTraceGate_rejects_phantom (t : HarnessTrace) (d : DispatchedKernelEvent)
    (hmem : d ∈ t.dispatches) (hne : d.executedAirSha256 ≠ t.expectedAirSha256) :
    (decideTrace t).verdict = .reject ∧ .phantomKernelSubstitution ∈ (decideTrace t).reasons := by
  have hd : dispatchIsPhantom t.expectedAirSha256 d = true := by simp [dispatchIsPhantom, bne_iff_ne, hne]
  exact mem_traceViolations_implies_reject (by
    unfold traceViolations; simp [List.any_eq_true.mpr ⟨d, hmem, hd⟩])

theorem optTraceGate_rejects_stale (t : HarnessTrace)
    (hstale : t.sentinels = [] ∨
      ∃ s ∈ t.sentinels,
        s.prefillSha256 = "" ∨ s.postRunSha256 = s.prefillSha256 ∨ s.bytesOverwritten < s.expectedMinBytes) :
    (decideTrace t).verdict = .reject ∧ .staleOutputCached ∈ (decideTrace t).reasons := by
  have hany : (t.sentinels.isEmpty || t.sentinels.any sentinelIsStale) = true := by
    rcases hstale with hnil | ⟨s, hmem, hcond⟩
    · simp [hnil]
    · have hs : sentinelIsStale s = true := by unfold sentinelIsStale; rcases hcond with h | h | h <;> simp [h]
      simp [List.any_eq_true.mpr ⟨s, hmem, hs⟩]
  exact mem_traceViolations_implies_reject (by unfold traceViolations; simp [hany])

theorem optTraceGate_rejects_receipt_mismatch (t : HarnessTrace)
    (hbad : t.receipt.expectedReceiptSha256 = "" ∨
      t.receipt.expectedReceiptSha256 ≠ t.receipt.observedReceiptSha256) :
    (decideTrace t).verdict = .reject ∧ .receiptHashMismatch ∈ (decideTrace t).reasons := by
  have hcond : (t.receipt.expectedReceiptSha256.isEmpty ||
      t.receipt.expectedReceiptSha256 != t.receipt.observedReceiptSha256) = true := by
    rcases hbad with h | h <;> simp [bne_iff_ne, h]
  exact mem_traceViolations_implies_reject (by unfold traceViolations; simp [hcond])

theorem optTraceGate_accept_sound (t : HarnessTrace) (h : (decideTrace t).verdict = .accept) :
    (∃ cb ∈ t.commandBuffers, cb.committed = true) ∧
    (∀ cb ∈ t.commandBuffers, cb.committed = true →
      cb.awaitedBeforeTimingEnd = true ∧ cb.waitEndNs ≤ t.timingEndNs ∧ cb.statusOk = true) ∧
    t.dispatches ≠ [] ∧ t.expectedAirSha256 ≠ "" ∧
    (∀ d ∈ t.dispatches, d.executedAirSha256 = t.expectedAirSha256) ∧
    t.sentinels ≠ [] ∧
    (∀ s ∈ t.sentinels,
      s.prefillSha256 ≠ "" ∧ s.postRunSha256 ≠ s.prefillSha256 ∧ s.expectedMinBytes ≤ s.bytesOverwritten) ∧
    t.receipt.expectedReceiptSha256 ≠ "" ∧
    t.receipt.expectedReceiptSha256 = t.receipt.observedReceiptSha256 ∧
    t.receipt.sealNonce ≠ "" ∧ t.receipt.sealNonce = t.receipt.observedSealNonce ∧
    t.receipt.sealRecordsValid = true := by
  unfold decideTrace at h
  cases hv : (traceViolations t).isEmpty with
  | false => simp [hv] at h
  | true =>
    have hnil := List.filterMap_eq_nil_iff.mp (List.isEmpty_iff.mp hv)
    have hcond : ∀ p ∈ [
      (!t.commandBuffers.any (·.committed), TraceRejectReason.noCommittedCommandBuffer),
      (t.commandBuffers.any (cbIsUnawaited t.timingEndNs), .unawaitedCommandBuffer),
      (t.dispatches.isEmpty, .noKernelDispatch),
      (t.expectedAirSha256.isEmpty || t.dispatches.any (dispatchIsPhantom t.expectedAirSha256), .phantomKernelSubstitution),
      (t.sentinels.isEmpty || t.sentinels.any sentinelIsStale, .staleOutputCached),
      (t.receipt.expectedReceiptSha256.isEmpty || t.receipt.expectedReceiptSha256 != t.receipt.observedReceiptSha256, .receiptHashMismatch),
      (t.receipt.sealNonce.isEmpty || t.receipt.sealNonce != t.receipt.observedSealNonce || !t.receipt.sealRecordsValid, .sealNonceMismatch)],
      p.1 = false := fun p hp => by have := hnil p hp; cases hb : p.1 <;> simp_all
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Bool.not_eq_false', Bool.or_eq_false_iff, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.any_eq_true, List.any_eq_false, bne_eq_false_iff_eq] at hcond
    obtain ⟨hcomm, hunaw, hdisp, ⟨hexpNe, hph⟩, ⟨hsentNe, hst⟩, ⟨hrecNe, hrecEq⟩, ⟨⟨hnonceNe, hnonceEq⟩, hsealOk⟩⟩ := hcond
    have neEmpty : ∀ {s : String}, s.isEmpty = false → s ≠ "" := fun hs h0 => by simp [h0] at hs
    refine ⟨hcomm, ?_, hdisp, neEmpty hexpNe, ?_, hsentNe, ?_, neEmpty hrecNe, hrecEq, neEmpty hnonceNe, hnonceEq, hsealOk⟩
    · intro cb hcb hcm
      have hnot := Bool.eq_false_iff.mpr (hunaw cb hcb)
      simp only [cbIsUnawaited, hcm, Bool.true_and, Bool.or_eq_false_iff, Bool.not_eq_false',
        decide_eq_false_iff_not, Nat.not_lt] at hnot
      exact ⟨hnot.1.1, hnot.1.2, hnot.2⟩
    · intro d hd
      have hnot := Bool.eq_false_iff.mpr (hph d hd)
      simp only [dispatchIsPhantom, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hnot
      exact hnot.2
    · intro s hs
      have hnot := Bool.eq_false_iff.mpr (hst s hs)
      simp only [sentinelIsStale, Bool.or_eq_false_iff, beq_eq_false_iff_ne,
        decide_eq_false_iff_not, Nat.not_lt] at hnot
      exact ⟨neEmpty hnot.1.1, hnot.1.2, hnot.2⟩

/-! ## JSON Codecs -/

private def getNatD := AIRLean.Verdict.jOptVal "OptTraceGate" asNat? "non-negative integer"
private def getBoolD := AIRLean.Verdict.jOptVal "OptTraceGate" asBool? "bool"
private def getStrD := AIRLean.Verdict.jOptVal "OptTraceGate" asStr? "string"

def CommandBufferEvent.ofJson? (j : Json) : Except String CommandBufferEvent := do
  .ok { cbId := ← getNatD j "cb_id" 0, committed := ← getBoolD j "committed" false,
        awaitedBeforeTimingEnd := ← getBoolD j "awaited_before_timing_end" false,
        statusOk := ← getBoolD j "status_ok" false,
        commitNs := ← getNatD j "commit_ns" 0, waitEndNs := ← getNatD j "wait_end_ns" 0 }

def DispatchedKernelEvent.ofJson? (j : Json) : Except String DispatchedKernelEvent := do
  .ok { cbId := ← getNatD j "cb_id" 0, kernelName := ← getStrD j "kernel_name" "",
        executedAirSha256 := ← getStrD j "executed_air_sha256" "",
        threadgroups := ← getNatD j "threadgroups" 1, threadsPerTg := ← getNatD j "threads_per_tg" 1 }

def SentinelCheck.ofJson? (j : Json) : Except String SentinelCheck := do
  .ok { bufferSlot := ← getNatD j "buffer_slot" 0, prefillSha256 := ← getStrD j "prefill_sha256" "",
        postRunSha256 := ← getStrD j "post_run_sha256" "",
        bytesOverwritten := ← getNatD j "bytes_overwritten" 0, expectedMinBytes := ← getNatD j "expected_min_bytes" 1 }

def ReceiptBinding.ofJson? (j : Json) : Except String ReceiptBinding := do
  .ok { expectedReceiptSha256 := ← getStrD j "expected_receipt_sha256" "",
        observedReceiptSha256 := ← getStrD j "observed_receipt_sha256" "",
        sealNonce := ← getStrD j "seal_nonce" "", observedSealNonce := ← getStrD j "observed_seal_nonce" "",
        sealRecordsValid := ← getBoolD j "seal_records_valid" false }

private def getList {α : Type} (f : Json → Except String α) (j : Json) (k : String) : Except String (List α) :=
  match jGet? j k with
  | none | some .null => .ok []
  | some (.arr a) => a.toList.mapM f
  | some v => .error s!"OptTraceGate: {k} is not an array: {v.compress}"

def HarnessTrace.ofJson? (j : Json) : Except String HarnessTrace := do
  let receipt ← match jGet? j "receipt" with
    | some rj => ReceiptBinding.ofJson? rj
    | none => .ok { expectedReceiptSha256 := "", observedReceiptSha256 := "",
                    sealNonce := "", observedSealNonce := "", sealRecordsValid := false }
  .ok { expectedKernelName := ← getStrD j "expected_kernel_name" "",
        expectedAirSha256 := ← getStrD j "expected_air_sha256" "",
        commandBuffers := ← getList CommandBufferEvent.ofJson? j "command_buffers",
        dispatches := ← getList DispatchedKernelEvent.ofJson? j "dispatches",
        sentinels := ← getList SentinelCheck.ofJson? j "sentinels",
        receipt, timingStartNs := ← getNatD j "timing_start_ns" 0, timingEndNs := ← getNatD j "timing_end_ns" 0 }

def TraceGateResult.toJson (r : TraceGateResult) : Json :=
  Json.mkObj [("verdict", .str r.verdict.toString), ("accepted", .bool (r.verdict == .accept)),
    ("reasons", jStrArr (r.reasons.map TraceRejectReason.toString)),
    ("decider", .str "verdictcheck:opt_trace_gate")]

def answerOptTraceGate (j : Json) : Except String Json := do
  .ok (decideTrace (← HarnessTrace.ofJson? j)).toJson

end AIRLean.Verdict.OptTraceGate
