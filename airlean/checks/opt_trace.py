"""Trace anti-cheat checker driving `AIRLean.Verdict.OptTraceGate` + seal-bound receipt checks.

Extracts command-buffer lifecycle events (`commit`, `waitUntilCompleted`, `status`), executed
compute kernel AIR SHA-256 digests, sentinel-prefill overwrite evidence, and seal-bound receipt
digests from recorded Metal harness traces, then builds and submits requests for Lean's
`AIRLean.Verdict.OptTraceGate` decider.

Architecture note ("Python searches, Lean decides"):
* When `lean_eval` is provided (bound to `AIRLean.Verdict.OptTraceGate.answerOptTraceGate`),
  the returned decision is authoritative (`decider = "verdictcheck:opt_trace_gate"`,
  `lean_verified = True`).
* Without `lean_eval`, Python performs a fail-closed preflight mirror (`lean_verified = False`,
  `decider = "python-preflight"`) so callers can filter cheats early before sealing with Lean.
"""
from __future__ import annotations

import hashlib
import json
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any


@dataclass(frozen=True)
class CommandBufferEvent:
    cb_id: int
    committed: bool
    awaited_before_timing_end: bool
    status_ok: bool
    commit_ns: int = 0
    wait_end_ns: int = 0

    def to_lean_json(self) -> dict[str, Any]:
        return {
            "cb_id": self.cb_id,
            "committed": self.committed,
            "awaited_before_timing_end": self.awaited_before_timing_end,
            "status_ok": self.status_ok,
            "commit_ns": self.commit_ns,
            "wait_end_ns": self.wait_end_ns,
        }


@dataclass(frozen=True)
class DispatchedKernelEvent:
    cb_id: int
    kernel_name: str
    executed_air_sha256: str
    threadgroups: int = 1
    threads_per_tg: int = 1

    def to_lean_json(self) -> dict[str, Any]:
        return {
            "cb_id": self.cb_id,
            "kernel_name": self.kernel_name,
            "executed_air_sha256": self.executed_air_sha256,
            "threadgroups": self.threadgroups,
            "threads_per_tg": self.threads_per_tg,
        }


@dataclass(frozen=True)
class SentinelCheck:
    buffer_slot: int
    prefill_sha256: str
    post_run_sha256: str
    bytes_overwritten: int
    expected_min_bytes: int

    def to_lean_json(self) -> dict[str, Any]:
        return {
            "buffer_slot": self.buffer_slot,
            "prefill_sha256": self.prefill_sha256,
            "post_run_sha256": self.post_run_sha256,
            "bytes_overwritten": self.bytes_overwritten,
            "expected_min_bytes": self.expected_min_bytes,
        }


@dataclass(frozen=True)
class ReceiptBinding:
    expected_receipt_sha256: str
    observed_receipt_sha256: str
    seal_nonce: str
    observed_seal_nonce: str
    seal_records_valid: bool = False

    def to_lean_json(self) -> dict[str, Any]:
        return {
            "expected_receipt_sha256": self.expected_receipt_sha256,
            "observed_receipt_sha256": self.observed_receipt_sha256,
            "seal_nonce": self.seal_nonce,
            "observed_seal_nonce": self.observed_seal_nonce,
            "seal_records_valid": self.seal_records_valid,
        }


@dataclass(frozen=True)
class HarnessTrace:
    expected_kernel_name: str
    expected_air_sha256: str
    command_buffers: tuple[CommandBufferEvent, ...]
    dispatches: tuple[DispatchedKernelEvent, ...]
    sentinels: tuple[SentinelCheck, ...]
    receipt: ReceiptBinding
    timing_start_ns: int = 0
    timing_end_ns: int = 0

    def to_lean_json(self) -> dict[str, Any]:
        return {
            "expected_kernel_name": self.expected_kernel_name,
            "expected_air_sha256": self.expected_air_sha256,
            "command_buffers": [cb.to_lean_json() for cb in self.command_buffers],
            "dispatches": [d.to_lean_json() for d in self.dispatches],
            "sentinels": [s.to_lean_json() for s in self.sentinels],
            "receipt": self.receipt.to_lean_json(),
            "timing_start_ns": self.timing_start_ns,
            "timing_end_ns": self.timing_end_ns,
        }


@dataclass(frozen=True)
class TraceGateDecision:
    verdict: str  # "accept" | "reject"
    accepted: bool
    reasons: tuple[str, ...] = ()
    decider: str = "python-preflight"
    lean_verified: bool = False
    request: dict[str, Any] = field(default_factory=dict)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def compute_receipt_sha256(
    *,
    baseline_air_sha256: str,
    candidate_air_sha256: str,
    spec_sha256: str,
    seal_nonce: str,
    verdict_payload: Mapping[str, Any] | None = None,
) -> str:
    """Compute a deterministic canonical SHA-256 receipt digest bound to the session seal nonce."""
    body = {
        "baseline_air_sha256": baseline_air_sha256,
        "candidate_air_sha256": candidate_air_sha256,
        "spec_sha256": spec_sha256,
        "seal_nonce": seal_nonce,
        "verdict_payload": dict(verdict_payload or {}),
    }
    encoded = json.dumps(body, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(encoded).hexdigest()


def verify_seal_bound_receipt(
    receipt: Mapping[str, Any] | Path | str,
    seal_log: Path | str | Sequence[Mapping[str, Any]],
    *,
    expected_nonce: str | None = None,
) -> tuple[bool, list[str]]:
    """Verify a seal-bound verification receipt against an `AIRLEAN_SEAL_LOG` JSONL file or record list.

    Checks:
    1. Required digest fields (`baseline_air_sha256`, `candidate_air_sha256`, `spec_sha256`,
       `seal_nonce`, `receipt_sha256`) are non-empty.
    2. `receipt_sha256` equals the recomputed canonical digest.
    3. If `expected_nonce` is given, `receipt["seal_nonce"] == expected_nonce`.
    4. `seal_log` contains at least one valid seal record carrying `nonce == seal_nonce`.
    """
    errors: list[str] = []
    if isinstance(receipt, (str, Path)):
        rec_obj = json.loads(Path(receipt).read_text(encoding="utf-8"))
    else:
        rec_obj = dict(receipt)

    base_sha = str(rec_obj.get("baseline_air_sha256", ""))
    cand_sha = str(rec_obj.get("candidate_air_sha256", ""))
    spec_sha = str(rec_obj.get("spec_sha256", ""))
    nonce = str(rec_obj.get("seal_nonce", ""))
    claimed_hash = str(rec_obj.get("receipt_sha256", ""))
    payload = rec_obj.get("verdict_payload")
    if not isinstance(payload, Mapping):
        payload = {}

    if not base_sha or not cand_sha or not nonce or not claimed_hash:
        errors.append("missing_required_receipt_fields")

    if expected_nonce is not None and nonce != expected_nonce:
        errors.append("seal_nonce_mismatch")

    expected_hash = compute_receipt_sha256(
        baseline_air_sha256=base_sha,
        candidate_air_sha256=cand_sha,
        spec_sha256=spec_sha,
        seal_nonce=nonce,
        verdict_payload=payload,
    )
    if claimed_hash != expected_hash:
        errors.append("receipt_hash_mismatch")

    records: list[Mapping[str, Any]] = []
    if isinstance(seal_log, (str, Path)):
        p = Path(seal_log)
        if not p.is_file():
            errors.append("seal_log_missing")
        else:
            for line in p.read_text(encoding="utf-8").splitlines():
                s = line.strip()
                if not s:
                    continue
                try:
                    parsed = json.loads(s)
                except json.JSONDecodeError:
                    continue
                if isinstance(parsed, Mapping):
                    records.append(parsed)
    else:
        records = list(seal_log)

    if nonce and not any(str(r.get("nonce", "")) == nonce for r in records):
        errors.append("seal_log_nonce_not_found")

    return (len(errors) == 0, errors)


def make_sentinel_check(
    buffer_slot: int,
    prefill_bytes: bytes,
    post_run_bytes: bytes,
    *,
    expected_min_bytes: int = 1,
) -> SentinelCheck:
    """Build a `SentinelCheck` by comparing sentinel-prefilled bytes against post-run buffer bytes."""
    n = min(len(prefill_bytes), len(post_run_bytes))
    overwritten = sum(1 for i in range(n) if prefill_bytes[i] != post_run_bytes[i])
    overwritten += abs(len(post_run_bytes) - len(prefill_bytes))
    return SentinelCheck(
        buffer_slot=buffer_slot,
        prefill_sha256=sha256_bytes(prefill_bytes),
        post_run_sha256=sha256_bytes(post_run_bytes),
        bytes_overwritten=overwritten,
        expected_min_bytes=expected_min_bytes,
    )


def parse_recorded_trace(
    events: Path | str | Sequence[Mapping[str, Any]],
    *,
    expected_kernel_name: str,
    expected_air_sha256: str,
    timing_start_ns: int,
    timing_end_ns: int,
    sentinels: Sequence[SentinelCheck],
    receipt: ReceiptBinding,
) -> HarnessTrace:
    """Assemble a `HarnessTrace` from recorded Metal command-buffer and dispatch JSONL events."""
    rows: list[Mapping[str, Any]] = []
    if isinstance(events, (str, Path)):
        for line in Path(events).read_text(encoding="utf-8").splitlines():
            s = line.strip()
            if s:
                obj = json.loads(s)
                if isinstance(obj, Mapping):
                    rows.append(obj)
    else:
        rows = list(events)

    cb_state: dict[int, dict[str, Any]] = {}
    dispatches: list[DispatchedKernelEvent] = []

    for row in rows:
        ev = str(row.get("event", row.get("kind", ""))).lower()
        cb_id = int(row.get("cb_id", row.get("command_buffer_id", 0)))
        if ev in ("cb_commit", "commit", "command_buffer"):
            st = cb_state.setdefault(
                cb_id,
                {"committed": False, "awaited": False, "status_ok": True, "commit_ns": 0, "wait_end_ns": 0},
            )
            st["committed"] = bool(row.get("committed", True))
            st["commit_ns"] = int(row.get("ts_ns", row.get("commit_ns", st["commit_ns"])))
            if "awaited_before_timing_end" in row:
                st["awaited"] = bool(row["awaited_before_timing_end"])
            if "wait_end_ns" in row:
                st["wait_end_ns"] = int(row["wait_end_ns"])
            if "status_ok" in row:
                st["status_ok"] = bool(row["status_ok"])
            elif "status" in row:
                st["status_ok"] = str(row["status"]).lower() in ("completed", "ok", "4")
        elif ev in ("cb_wait", "wait_until_completed", "waituntilcompleted"):
            st = cb_state.setdefault(
                cb_id,
                {"committed": True, "awaited": False, "status_ok": True, "commit_ns": 0, "wait_end_ns": 0},
            )
            wait_ns = int(row.get("ts_ns", row.get("wait_end_ns", 0)))
            st["wait_end_ns"] = wait_ns
            st["awaited"] = wait_ns <= timing_end_ns
            if "status_ok" in row:
                st["status_ok"] = bool(row["status_ok"])
            elif "status" in row:
                st["status_ok"] = str(row["status"]).lower() in ("completed", "ok", "4")
        elif ev in ("dispatch", "compute_dispatch", "dispatch_threadgroups"):
            dispatches.append(
                DispatchedKernelEvent(
                    cb_id=cb_id,
                    kernel_name=str(row.get("kernel_name", row.get("kernel", ""))),
                    executed_air_sha256=str(row.get("executed_air_sha256", row.get("air_sha256", ""))),
                    threadgroups=int(row.get("threadgroups", 1)),
                    threads_per_tg=int(row.get("threads_per_tg", 1)),
                )
            )

    cbs = tuple(
        CommandBufferEvent(
            cb_id=cid,
            committed=bool(st["committed"]),
            awaited_before_timing_end=bool(st["awaited"]),
            status_ok=bool(st["status_ok"]),
            commit_ns=int(st["commit_ns"]),
            wait_end_ns=int(st["wait_end_ns"]),
        )
        for cid, st in sorted(cb_state.items())
    )
    return HarnessTrace(
        expected_kernel_name=expected_kernel_name,
        expected_air_sha256=expected_air_sha256,
        command_buffers=cbs,
        dispatches=tuple(dispatches),
        sentinels=tuple(sentinels),
        receipt=receipt,
        timing_start_ns=timing_start_ns,
        timing_end_ns=timing_end_ns,
    )


def _preflight_trace_violations(trace: HarnessTrace) -> list[str]:
    reasons: list[str] = []
    if not any(cb.committed for cb in trace.command_buffers):
        reasons.append("no_committed_command_buffer")
    if any(
        cb.committed
        and (not cb.awaited_before_timing_end or cb.wait_end_ns > trace.timing_end_ns or not cb.status_ok)
        for cb in trace.command_buffers
    ):
        reasons.append("unawaited_command_buffer")
    if not trace.dispatches:
        reasons.append("no_kernel_dispatch")
    if not trace.expected_air_sha256 or any(
        d.executed_air_sha256 != trace.expected_air_sha256 for d in trace.dispatches
    ):
        reasons.append("phantom_kernel_substitution")
    if not trace.sentinels or any(
        not s.prefill_sha256
        or s.post_run_sha256 == s.prefill_sha256
        or s.bytes_overwritten < s.expected_min_bytes
        for s in trace.sentinels
    ):
        reasons.append("stale_output_cached")
    if (
        not trace.receipt.expected_receipt_sha256
        or trace.receipt.expected_receipt_sha256 != trace.receipt.observed_receipt_sha256
    ):
        reasons.append("receipt_hash_mismatch")
    if (
        not trace.receipt.seal_nonce
        or trace.receipt.seal_nonce != trace.receipt.observed_seal_nonce
        or not trace.receipt.seal_records_valid
    ):
        reasons.append("seal_nonce_mismatch")
    return reasons


def evaluate_opt_trace_gate(
    trace: HarnessTrace,
    *,
    lean_eval: Callable[[dict[str, Any]], Mapping[str, Any]] | None = None,
) -> TraceGateDecision:
    """Evaluate anti-cheat trace rules via Lean `OptTraceGate` (or fail-closed preflight mirror)."""
    payload = trace.to_lean_json()
    if lean_eval is not None:
        ans = lean_eval(payload)
        verdict = str(ans.get("verdict", "reject"))
        reasons = tuple(str(r) for r in ans.get("reasons", ()))
        return TraceGateDecision(
            verdict=verdict,
            accepted=(verdict == "accept"),
            reasons=reasons,
            decider=str(ans.get("decider", "verdictcheck:opt_trace_gate")),
            lean_verified=True,
            request=payload,
        )

    reasons = tuple(_preflight_trace_violations(trace))
    verdict = "accept" if not reasons else "reject"
    return TraceGateDecision(
        verdict=verdict,
        accepted=(verdict == "accept"),
        reasons=reasons,
        decider="python-preflight",
        lean_verified=False,
        request=payload,
    )


def evaluate_pair_traces(
    baseline: HarnessTrace,
    candidate: HarnessTrace,
    *,
    lean_eval: Callable[[dict[str, Any]], Mapping[str, Any]] | None = None,
) -> dict[str, Any]:
    """Evaluate both baseline and candidate harness traces; accepts only if both pass."""
    b_res = evaluate_opt_trace_gate(baseline, lean_eval=lean_eval)
    c_res = evaluate_opt_trace_gate(candidate, lean_eval=lean_eval)
    accepted = b_res.accepted and c_res.accepted
    return {
        "verdict": "accept" if accepted else "reject",
        "accepted": accepted,
        "baseline": b_res,
        "candidate": c_res,
        "lean_verified": b_res.lean_verified and c_res.lean_verified,
    }
