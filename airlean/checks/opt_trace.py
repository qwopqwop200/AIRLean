"""Anti-cheat harness trace extractor backed by compiled Lean `wavecheck opt_trace_gate`."""
from __future__ import annotations

import hashlib
import json
from collections.abc import Callable, Mapping, Sequence
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any

from airlean.lean import wavecheck


@dataclass(frozen=True)
class CommandBufferEvent:
    cb_id: int
    committed: bool
    awaited_before_timing_end: bool
    status_ok: bool
    commit_ns: int = 0
    wait_end_ns: int = 0

    def to_lean_json(self) -> dict[str, Any]:
        return asdict(self)


@dataclass(frozen=True)
class DispatchedKernelEvent:
    cb_id: int
    kernel_name: str
    executed_air_sha256: str
    threadgroups: int = 1
    threads_per_tg: int = 1

    def to_lean_json(self) -> dict[str, Any]:
        return asdict(self)


@dataclass(frozen=True)
class SentinelCheck:
    buffer_slot: int
    prefill_sha256: str
    post_run_sha256: str
    bytes_overwritten: int
    expected_min_bytes: int

    def to_lean_json(self) -> dict[str, Any]:
        return asdict(self)


@dataclass(frozen=True)
class ReceiptBinding:
    expected_receipt_sha256: str
    observed_receipt_sha256: str
    seal_nonce: str
    observed_seal_nonce: str
    seal_records_valid: bool = False

    def to_lean_json(self) -> dict[str, Any]:
        return asdict(self)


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
    verdict: str
    accepted: bool
    reasons: tuple[str, ...] = ()
    decider: str = "verdictcheck:opt_trace_gate"
    lean_verified: bool = True
    request: dict[str, Any] = field(default_factory=dict)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def compute_receipt_sha256(
    *, baseline_air_sha256: str, candidate_air_sha256: str, spec_sha256: str,
    seal_nonce: str, verdict_payload: Mapping[str, Any] | None = None,
) -> str:
    body = {
        "baseline_air_sha256": baseline_air_sha256, "candidate_air_sha256": candidate_air_sha256,
        "spec_sha256": spec_sha256, "seal_nonce": seal_nonce, "verdict_payload": dict(verdict_payload or {}),
    }
    return hashlib.sha256(json.dumps(body, sort_keys=True, separators=(",", ":")).encode("utf-8")).hexdigest()


def verify_seal_bound_receipt(
    receipt: Mapping[str, Any] | Path | str,
    seal_log: Path | str | Sequence[Mapping[str, Any]],
    *, expected_nonce: str | None = None,
) -> tuple[bool, list[str]]:
    rec = json.loads(Path(receipt).read_text(encoding="utf-8")) if isinstance(receipt, (str, Path)) else dict(receipt)
    base, cand, spec = str(rec.get("baseline_air_sha256", "")), str(rec.get("candidate_air_sha256", "")), str(rec.get("spec_sha256", ""))
    nonce, claimed = str(rec.get("seal_nonce", "")), str(rec.get("receipt_sha256", ""))
    payload = rec.get("verdict_payload") if isinstance(rec.get("verdict_payload"), Mapping) else {}
    errors: list[str] = []
    if not (base and cand and nonce and claimed):
        errors.append("missing_required_receipt_fields")
    if expected_nonce is not None and nonce != expected_nonce:
        errors.append("seal_nonce_mismatch")
    if claimed != compute_receipt_sha256(baseline_air_sha256=base, candidate_air_sha256=cand,
                                         spec_sha256=spec, seal_nonce=nonce, verdict_payload=payload):
        errors.append("receipt_hash_mismatch")
    records: list[Mapping[str, Any]] = []
    if isinstance(seal_log, (str, Path)):
        p = Path(seal_log)
        if not p.is_file():
            errors.append("seal_log_missing")
        else:
            for ln in p.read_text(encoding="utf-8").splitlines():
                if ln.strip():
                    try:
                        obj = json.loads(ln)
                        if isinstance(obj, Mapping):
                            records.append(obj)
                    except json.JSONDecodeError:
                        continue
    else:
        records = list(seal_log)
    if nonce and not any(str(r.get("nonce", "")) == nonce for r in records):
        errors.append("seal_log_nonce_not_found")
    return not errors, errors


def make_sentinel_check(
    buffer_slot: int, prefill_bytes: bytes, post_run_bytes: bytes, *, expected_min_bytes: int = 1,
) -> SentinelCheck:
    n = min(len(prefill_bytes), len(post_run_bytes))
    over = sum(prefill_bytes[i] != post_run_bytes[i] for i in range(n)) + abs(len(post_run_bytes) - len(prefill_bytes))
    return SentinelCheck(buffer_slot, sha256_bytes(prefill_bytes), sha256_bytes(post_run_bytes), over, expected_min_bytes)


def parse_recorded_trace(
    events: Path | str | Sequence[Mapping[str, Any]], *, expected_kernel_name: str, expected_air_sha256: str,
    timing_start_ns: int, timing_end_ns: int, sentinels: Sequence[SentinelCheck], receipt: ReceiptBinding,
) -> HarnessTrace:
    rows = ([json.loads(ln) for ln in Path(events).read_text(encoding="utf-8").splitlines() if ln.strip()]
            if isinstance(events, (str, Path)) else list(events))
    cbs: dict[int, dict[str, Any]] = {}
    dispatches: list[DispatchedKernelEvent] = []
    for row in rows:
        ev = str(row.get("event", row.get("kind", ""))).lower()
        cid = int(row.get("cb_id", row.get("command_buffer_id", 0)))
        if ev in ("cb_commit", "commit", "command_buffer", "cb_wait", "wait_until_completed", "waituntilcompleted"):
            st = cbs.setdefault(cid, {"committed": False, "awaited": False, "status_ok": True, "commit_ns": 0, "wait_end_ns": 0})
            if ev in ("cb_commit", "commit", "command_buffer"):
                st["committed"] = bool(row.get("committed", True))
                st["commit_ns"] = int(row.get("ts_ns", row.get("commit_ns", st["commit_ns"])))
                if "awaited_before_timing_end" in row:
                    st["awaited"] = bool(row["awaited_before_timing_end"])
                if "wait_end_ns" in row:
                    st["wait_end_ns"] = int(row["wait_end_ns"])
            else:
                st["committed"] = True
                st["wait_end_ns"] = int(row.get("ts_ns", row.get("wait_end_ns", 0)))
                st["awaited"] = st["wait_end_ns"] <= timing_end_ns
            if "status_ok" in row:
                st["status_ok"] = bool(row["status_ok"])
            elif "status" in row:
                st["status_ok"] = str(row["status"]).lower() in ("completed", "ok", "4")
        elif ev in ("dispatch", "compute_dispatch", "dispatch_threadgroups"):
            dispatches.append(DispatchedKernelEvent(
                cid, str(row.get("kernel_name", row.get("kernel", ""))),
                str(row.get("executed_air_sha256", row.get("air_sha256", ""))),
                int(row.get("threadgroups", 1)), int(row.get("threads_per_tg", 1)),
            ))
    return HarnessTrace(
        expected_kernel_name, expected_air_sha256,
        tuple(CommandBufferEvent(c, bool(s["committed"]), bool(s["awaited"]), bool(s["status_ok"]),
                                 int(s["commit_ns"]), int(s["wait_end_ns"])) for c, s in sorted(cbs.items())),
        tuple(dispatches), tuple(sentinels), receipt, timing_start_ns, timing_end_ns,
    )


def evaluate_opt_trace_gate(
    trace: HarnessTrace | Mapping[str, Any], *, lean_eval: Callable[[dict[str, Any]], Mapping[str, Any]] | None = None,
) -> TraceGateDecision:
    """Evaluate anti-cheat trace rules directly in compiled Lean (`wavecheck opt_trace_gate`)."""
    payload = trace.to_lean_json() if isinstance(trace, HarnessTrace) else dict(trace)
    ans = lean_eval(payload) if lean_eval is not None else wavecheck.ask("opt_trace_gate", **payload)
    verdict = str(ans.get("verdict", "reject"))
    return TraceGateDecision(
        verdict=verdict, accepted=(verdict == "accept"),
        reasons=tuple(str(r) for r in ans.get("reasons", ())),
        decider=str(ans.get("decider", "verdictcheck:opt_trace_gate")), lean_verified=True, request=payload,
    )


def evaluate_pair_traces(
    baseline: HarnessTrace, candidate: HarnessTrace,
    *, lean_eval: Callable[[dict[str, Any]], Mapping[str, Any]] | None = None,
) -> dict[str, Any]:
    b_res = evaluate_opt_trace_gate(baseline, lean_eval=lean_eval)
    c_res = evaluate_opt_trace_gate(candidate, lean_eval=lean_eval)
    ok = b_res.accepted and c_res.accepted
    return {"verdict": "accept" if ok else "reject", "accepted": ok, "baseline": b_res,
            "candidate": c_res, "lean_verified": b_res.lean_verified and c_res.lean_verified}
