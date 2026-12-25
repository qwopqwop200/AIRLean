"""Anti-cheat harness trace shim backed by compiled Lean `wavecheck opt_trace_gate`."""
from __future__ import annotations

import hashlib
import json
from collections.abc import Callable, Mapping, Sequence
from dataclasses import asdict, field, make_dataclass
from pathlib import Path
from typing import Any

from airlean.lean import wavecheck


class _LeanJson:
    def to_lean_json(self) -> dict[str, Any]:
        return {k: list(v) if isinstance(v, tuple) else v for k, v in asdict(self).items()}  # type: ignore[arg-type]

_jdc = lambda n, fs: make_dataclass(n, fs, bases=(_LeanJson,), frozen=True)
CommandBufferEvent = _jdc("CommandBufferEvent", [
    "cb_id", "committed", "awaited_before_timing_end", "status_ok", ("commit_ns", int, 0), ("wait_end_ns", int, 0),
])
DispatchedKernelEvent = _jdc("DispatchedKernelEvent", [
    "cb_id", "kernel_name", "executed_air_sha256", ("threadgroups", int, 1), ("threads_per_tg", int, 1),
])
SentinelCheck = _jdc("SentinelCheck", ["buffer_slot", "prefill_sha256", "post_run_sha256",
                                       "bytes_overwritten", "expected_min_bytes"])
ReceiptBinding = _jdc("ReceiptBinding", ["expected_receipt_sha256", "observed_receipt_sha256",
                                         "seal_nonce", "observed_seal_nonce", ("seal_records_valid", bool, False)])
HarnessTrace = _jdc("HarnessTrace", [
    "expected_kernel_name", "expected_air_sha256", "command_buffers", "dispatches", "sentinels", "receipt",
    ("timing_start_ns", int, 0), ("timing_end_ns", int, 0),
])
TraceGateDecision = make_dataclass(
    "TraceGateDecision",
    ["verdict", "accepted", ("reasons", tuple[str, ...], ()), ("decider", str, "verdictcheck:opt_trace_gate"),
     ("lean_verified", bool, True), ("request", dict[str, Any], field(default_factory=dict))],
    frozen=True,
)

def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()

def compute_receipt_sha256(
    *, baseline_air_sha256: str, candidate_air_sha256: str, spec_sha256: str,
    seal_nonce: str, verdict_payload: Mapping[str, Any] | None = None,
) -> str:
    body = {"baseline_air_sha256": baseline_air_sha256, "candidate_air_sha256": candidate_air_sha256,
            "spec_sha256": spec_sha256, "seal_nonce": seal_nonce, "verdict_payload": dict(verdict_payload or {})}
    return hashlib.sha256(json.dumps(body, sort_keys=True, separators=(",", ":")).encode("utf-8")).hexdigest()

def verify_seal_bound_receipt(
    receipt: Mapping[str, Any] | Path | str, seal_log: Path | str | Sequence[Mapping[str, Any]],
    *, expected_nonce: str | None = None,
) -> tuple[bool, list[str]]:
    rec = json.loads(Path(receipt).read_text(encoding="utf-8")) if isinstance(receipt, (str, Path)) else dict(receipt)
    base, cand, spec = (str(rec.get(k, "")) for k in ("baseline_air_sha256", "candidate_air_sha256", "spec_sha256"))
    nonce, claimed = str(rec.get("seal_nonce", "")), str(rec.get("receipt_sha256", ""))
    payload = rec.get("verdict_payload") if isinstance(rec.get("verdict_payload"), Mapping) else {}
    exp = compute_receipt_sha256(baseline_air_sha256=base, candidate_air_sha256=cand,
                                 spec_sha256=spec, seal_nonce=nonce, verdict_payload=payload)
    errors = [e for cond, e in ((not (base and cand and nonce and claimed), "missing_required_receipt_fields"),
                                (expected_nonce is not None and nonce != expected_nonce, "seal_nonce_mismatch"),
                                (claimed != exp, "receipt_hash_mismatch")) if cond]
    records: list[Mapping[str, Any]] = []
    if isinstance(seal_log, (str, Path)):
        if not (p := Path(seal_log)).is_file():
            errors.append("seal_log_missing")
        else:
            for ln in p.read_text(encoding="utf-8").splitlines():
                try:
                    if ln.strip() and isinstance(obj := json.loads(ln), Mapping):
                        records.append(obj)
                except json.JSONDecodeError:
                    pass
    else:
        records = list(seal_log)
    if nonce and not any(str(r.get("nonce", "")) == nonce for r in records):
        errors.append("seal_log_nonce_not_found")
    return not errors, errors

def make_sentinel_check(
    buffer_slot: int, prefill_bytes: bytes, post_run_bytes: bytes, *, expected_min_bytes: int = 1,
) -> SentinelCheck:
    over = sum(a != b for a, b in zip(prefill_bytes, post_run_bytes)) + abs(len(post_run_bytes) - len(prefill_bytes))
    return SentinelCheck(buffer_slot, sha256_bytes(prefill_bytes), sha256_bytes(post_run_bytes),
                         over, expected_min_bytes)

def parse_recorded_trace(
    events: Path | str | Sequence[Mapping[str, Any]], *, expected_kernel_name: str, expected_air_sha256: str,
    timing_start_ns: int, timing_end_ns: int, sentinels: Sequence[SentinelCheck], receipt: ReceiptBinding,
) -> HarnessTrace:
    rows = ([json.loads(ln) for ln in Path(events).read_text(encoding="utf-8").splitlines() if ln.strip()]
            if isinstance(events, (str, Path)) else list(events))
    cbs, dispatches = {}, []
    for row in rows:
        ev = str(row.get("event", row.get("kind", ""))).lower()
        cid = int(row.get("cb_id", row.get("command_buffer_id", 0)))
        if ev in ("cb_commit", "commit", "command_buffer", "cb_wait", "wait_until_completed", "waituntilcompleted"):
            st = cbs.setdefault(cid, {"committed": False, "awaited": False, "status_ok": True,
                                      "commit_ns": 0, "wait_end_ns": 0})
            if ev in ("cb_commit", "commit", "command_buffer"):
                st["committed"] = bool(row.get("committed", True))
                st["commit_ns"] = int(row.get("ts_ns", row.get("commit_ns", st["commit_ns"])))
                st["awaited"] = bool(row.get("awaited_before_timing_end", st["awaited"]))
                st["wait_end_ns"] = int(row.get("wait_end_ns", st["wait_end_ns"]))
            else:
                st["committed"], st["wait_end_ns"] = True, int(row.get("ts_ns", row.get("wait_end_ns", 0)))
                st["awaited"] = st["wait_end_ns"] <= timing_end_ns
            if "status_ok" in row:
                st["status_ok"] = bool(row["status_ok"])
            elif "status" in row:
                st["status_ok"] = str(row["status"]).lower() in ("completed", "ok", "4")
        elif ev in ("dispatch", "compute_dispatch", "dispatch_threadgroups"):
            dispatches.append(DispatchedKernelEvent(
                cid, str(row.get("kernel_name", row.get("kernel", ""))),
                str(row.get("executed_air_sha256", row.get("air_sha256", ""))),
                int(row.get("threadgroups", 1)), int(row.get("threads_per_tg", 1))))
    return HarnessTrace(
        expected_kernel_name, expected_air_sha256,
        tuple(CommandBufferEvent(c, bool(s["committed"]), bool(s["awaited"]), bool(s["status_ok"]),
                                 int(s["commit_ns"]), int(s["wait_end_ns"])) for c, s in sorted(cbs.items())),
        tuple(dispatches), tuple(sentinels), receipt, timing_start_ns, timing_end_ns,
    )

def evaluate_opt_trace_gate(
    trace: HarnessTrace | Mapping[str, Any], *, lean_eval: Callable[[dict[str, Any]], Mapping[str, Any]] | None = None,
) -> TraceGateDecision:
    payload = trace.to_lean_json() if isinstance(trace, HarnessTrace) else dict(trace)
    ans = lean_eval(payload) if lean_eval is not None else wavecheck.ask("opt_trace_gate", **payload)
    verdict = str(ans.get("verdict", "reject"))
    return TraceGateDecision(verdict, verdict == "accept", tuple(str(r) for r in ans.get("reasons", ())),
                             str(ans.get("decider", "verdictcheck:opt_trace_gate")), True, payload)

def evaluate_pair_traces(
    baseline: HarnessTrace, candidate: HarnessTrace, *,
    lean_eval: Callable[[dict[str, Any]], Mapping[str, Any]] | None = None,
) -> dict[str, Any]:
    b = evaluate_opt_trace_gate(baseline, lean_eval=lean_eval)
    c = evaluate_opt_trace_gate(candidate, lean_eval=lean_eval)
    ok = b.accepted and c.accepted
    return {"verdict": "accept" if ok else "reject", "accepted": ok, "baseline": b, "candidate": c,
            "lean_verified": b.lean_verified and c.lean_verified}
