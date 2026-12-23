"""Witness certificates for DEFINITE findings and their re-check.

A certificate is a small JSON document about one DEFINITE finding of the interpreter (or of the
launch check): the launch it was seen in (recording, dispatch key, kernel, code identity, grid),
the sha256 of the AIR the interpreter ran and of every input byte range it was given (and where
those bytes came from: the recording's snapshot, stage A's chained replay, a snapshot window, or
nothing), the witness thread(s), the rule and the fact checked (`offset 16384 >= size 16384`).
`analyze --witness DIR` writes one per DEFINITE finding (docs/findings.md, "Witness
certificates").

`airlean verify` re-checks one with Lean (`lean_check`, below). Verdicts: verified (exit 0);
refuted (exit 1: the replay does not show it, a bug in AIRLean or a recording that changed);
cannot check (exit 3: the recording, the AIR or the input bytes differ). The former Python
re-check in the interpreter is a test reference now (tests/verify_ref.py).

Version 2 adds what lets the Lean checker (`airlean-check` (`airlean-bin`),
lean/AIRLean/Rec/Cert.lean) read the launch and the bytes from the recording itself: the dispatch
line by byte offset and sha256, the source's sha256 and the library path, the AIR's path, the
number of bytes each input hash covers and each binding's tensor extent, the witness threadgroups, the fills of the bytes the
interpreter treats as unknown (generated, or an inexact snapshot) that a replay runs under
(`fill`: machine.FILLS, the fills every DEFINITE survives, machine._multi_fill), the schedule
choices (null until the Lean evaluator fills them) and the finding's tier. `airlean verify` runs
`airlean-check` (lean_check) and takes its verdict; a missing or stale executable is exit 4.
Version 1 certificates stay readable.

`airlean-check` replays the witness threadgroup of a stage-B finding (`replayed`: out of bounds,
null or dead access, division faults, `unreachable`, poison used as an address, divisor or
branch condition; races, with the partner's threadgroup; barrier divergence, misaligned access,
use of an inactive lane's or a never-written value) with the Lean evaluator
(lean/AIRLean/Check/Replay.lean, Check/Race.lean), under each fill.
An analysis keeps such a finding DEFINITE or CONFIRMED (from DEFINITE, or by triage) only when
Lean confirms it (lean_replay); a Lean refutation of a DEFINITE is a tool failure (exit 4).
"""
from __future__ import annotations

import hashlib
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

from airlean.dispatch import CONFIRMED, DEFINITE, SUSPECT, Dispatch, pid_of_origin
from airlean.lean.verdict import jsonable

SCHEMA = "airlean-witness"
VERSION = 2
FACT_KEYS = ("alloc", "size", "offset", "bytes", "rule", "use", "threadgroups_executed",
             "threadgroups_launched")
# what Lean's replay reads besides: where a poison-use faults, the other access of a race, the
# lines of a barrier divergence, the align of a misaligned access
CERT_FACT_KEYS = (*FACT_KEYS, "use_line", "other_line", "word_offset", "lines", "align",
                  "texture", "coord", "lod", "slice",
                  "scope_simdgroups", "launch_simdgroups", "scope_threads", "entered", "exited")
# the rules of the stage-B findings Lean replays (lean/AIRLean/Check/Replay.lean, claimOf): faults,
# races, barrier divergence, misaligned accesses, uses of inactive-lane and never-written values,
# values read past a bound tensor's storage, and Metal 4 tensor-op scope / uniform-entry rules
REPLAYED_RULES = ("out-of-bounds", "null-access", "dead-object", "constant-write", "div-by-zero", "sdiv-overflow",
                  "unreachable", "poison-use", "race-threadgroup", "race-device", "race-relaxed-flag",
                  "race-texture",
                  "barrier-divergence", "simdgroup-barrier-divergence", "misaligned", "inactive-lane-use", "uninit-use",
                  "stale-tensor-use", "tensor-op-scope", "tensor-op-uniform",
                  "non-resident", "infinite-loop")
VERIFIED, REFUTED, UNCHECKED = "verified", "refuted", "cannot check"


def _sha(b: bytes | None) -> str | None:
    return hashlib.sha256(b).hexdigest() if b is not None else None


def _bindings(d: Dispatch) -> list:
    return sorted(d.buffers, key=lambda b: b.index) + sorted(d.pointer_targets(), key=lambda r: r.buffer_id)


def _origin(orig, b) -> str:
    """Where the bytes the interpreter got for binding b came from (orig: the recorded binding)."""
    if orig is not None and orig.exact():
        return "snapshot"
    if b.exact():
        return "chained"
    return "window" if b.data is not None else "unknown"


def input_hashes(d: Dispatch, recorded: Dispatch | None = None) -> list:
    """One entry per binding and pointer target of `d` (the launch as the interpreter got it;
    recorded: as the recording has it, to tell snapshots from chained bytes)."""
    rec = {(b.index, b.buffer_id): b for b in _bindings(recorded)} if recorded is not None else {}
    out = []
    for b in _bindings(d):
        out.append({"index": b.index, "buffer_id": b.buffer_id, "length": b.length,
                    "from": _origin(rec.get((b.index, b.buffer_id)), b), "sha256": _sha(b.data),
                    "before_sha256": _sha(b.data_before),
                    "bytes": len(b.data) if b.data is not None else None,
                    "before_bytes": len(b.data_before) if b.data_before is not None else None,
                    # read as exact (an unordered GPU copy: narrowed, hazard.bindings.untaint)
                    "valid": bool(b.data_valid),
                    # the tensor storage bound there, as the interpreter took it
                    "extent": b.extent, "extent_src": b.extent_src})
    return out


def dispatch_lines(rec, keys: set) -> dict:
    """Dispatch.key() -> {"offset", "sha256"} of the first line of each of `keys` in the dispatch
    file of recording `rec`: the line's byte offset and the sha256 of its bytes without `\\n`."""
    out: dict = {}
    pos = 0
    with open(rec, "rb") as f:
        for raw in f:
            at, pos = pos, pos + len(raw)
            try:
                o = json.loads(raw)
                k = (o["pid"] if "pid" in o else pid_of_origin(str(o.get("origin", ""))),
                     o.get("epoch", 0), o.get("seq", 0))
                wanted = k in keys and k not in out
            except (ValueError, TypeError, AttributeError, RecursionError):
                continue
            if wanted:
                out[k] = {"offset": at, "sha256": _sha(raw.rstrip(b"\n"))}
    return out


def _from_definite(f) -> bool:
    """DEFINITE, or CONFIRMED from DEFINITE (analyze.confirm_by_fill)."""
    return f.tier == DEFINITE or (f.tier == CONFIRMED and (f.details or {}).get("promoted_from") == DEFINITE)


def certifiable(f) -> bool:
    """A DEFINITE finding (or one CONFIRMED from DEFINITE) of the interpreter with a witness
    thread, or of the launch check."""
    det = f.details or {}
    src = det.get("source", "sem")
    return _from_definite(f) and (
        src == "launch" or (src in ("sem", "tensor-op", "hazard-sem", "api-residency") and f.thread is not None)
    )


def replayed(f) -> bool:
    """A stage-B finding of a rule Lean replays (REPLAYED_RULES) with a witness thread, whose
    tier Lean decides (lean_replay): DEFINITE, or CONFIRMED (from DEFINITE, or a SUSPECT triage
    promoted)."""
    det = f.details or {}
    return (det.get("source", "sem") in ("sem", "tensor-op", "hazard-sem", "api-residency")
            and det.get("rule") in REPLAYED_RULES
            and f.tier in (DEFINITE, CONFIRMED) and f.thread is not None)


def _renamed(d: Dispatch, new: str) -> Dispatch:
    """Launch d with its kernel renamed to `new` in its source, as
    targets.driver.uniquify_kernel_names does (a whole-identifier substitution)."""
    import dataclasses
    pat = re.compile(r"\b" + re.escape(d.kernel) + r"\b")
    return dataclasses.replace(d, kernel=new, source=pat.sub(new, d.source or ""))


def _unrenamed(d: Dispatch) -> Dispatch | None:
    """Launch d as recorded if targets.driver.uniquify_kernel_names renamed it (`name__` and the
    first 10 hex digits of the recorded source's sha1), else None."""
    m = re.fullmatch(r"(.+)__([0-9a-f]{10})", d.kernel)
    if not m or not d.source:
        return None
    old = _renamed(d, m.group(1))
    if hashlib.sha1(old.source.encode()).hexdigest()[:10] != m.group(2) or _renamed(old, d.kernel).source != d.source:
        return None
    return old


def _bitcode_sha256(d: Dispatch, kernel: str) -> str | None:
    """SHA-256 of `kernel`'s LLVM bitcode slice inside `d.library_path` (metallib launches only)."""
    if d.library_kind != "metallib" or not d.library_path:
        return None
    from airlean.engine import sandbox
    if sandbox.untrusted():
        try:
            p = sandbox.library(d.library_path)
        except (ValueError, OSError):
            return None
    else:
        p = Path(d.library_path)
    if not p.is_file():
        return None
    try:
        from airlean.air.compile import list_metallib_functions
        fe = list_metallib_functions(p).get(kernel)
        if fe is None:
            return None
        with p.open("rb") as fh:
            fh.seek(fe.bitcode_offset)
            bc = fh.read(fe.bitcode_size)
        return _sha(bc)
    except Exception:  # noqa: BLE001 - non-MTLB or synthetic test path
        return None


def certificate(f, d: Dispatch, recorded: Dispatch | None, ll: str | None, rec,
                line: dict | None = None) -> dict:
    """The certificate of finding f, seen in launch d (with the inputs the interpreter got) of
    recording `rec`, whose AIR is the file `ll`; line: the launch's dispatch_lines entry. A
    launch the target driver renamed (uniquify_kernel_names) is named as recorded, with
    `renamed_to`: the name in the AIR."""
    from airlean import __version__
    from airlean.engine.pipeline import code_id
    from airlean.engine.runopts import FILLS
    det = f.details or {}
    threads = [jsonable(t) for t in (f.thread, f.other_thread) if t is not None]
    old = _unrenamed(d)
    shown = old or d
    bc_sha = _bitcode_sha256(shown, shown.kernel)
    trust = det.get("trust")
    hw_build = (getattr(d, "extra", None) or {}).get("_hw_build")
    from airlean.hw.registry import (
        is_nax_build,
        is_nax_conv2d_layout_verified,
        is_nax_coop_tensor_layout_verified,
    )
    nax_fields = (
        {
            "nax": True,
            "nax_coop_verified": is_nax_coop_tensor_layout_verified(hw_build),
            "nax_conv2d_verified": is_nax_conv2d_layout_verified(hw_build),
        }
        if is_nax_build(hw_build)
        else {}
    )
    return {"schema": SCHEMA, "schema_version": VERSION, "airlean_version": __version__,
            "recording": str(Path(rec).resolve()) if rec else None,
            **nax_fields,
            "dispatch": {"pid": d.pid, "epoch": d.epoch, "seq": d.seq, "kernel": shown.kernel,
                         "code": code_id(shown), "kind": d.dispatch_kind, "grid": list(d.grid),
                         "tpt": list(d.threads_per_threadgroup), "line": line,
                         "source_sha256": _sha(shown.source.encode()) if shown.source is not None else None,
                         "library_path": d.library_path,
                         **({"renamed_to": d.kernel} if old else {})},
            "air_sha256": _sha(Path(ll).read_bytes()) if ll and Path(ll).is_file() else None,
            "air_path": str(Path(ll).resolve()) if ll else None,
            **({"bitcode_sha256": bc_sha} if bc_sha is not None else {}),
            "inputs": input_hashes(d, recorded),
            "witness": {"threadgroups": list({json.dumps(t[0]): t[0] for t in threads}.values()),
                        "fill": list(FILLS)},
            "schedule": {"barrier_phase_order": None, "simd_lane_order": None},
            "finding": {"kind": f.kind, "tier": f.tier, "line": f.line, "source": det.get("source", "sem"),
                        "thread": jsonable(f.thread), "other_thread": jsonable(f.other_thread),
                        "fact": {k: det[k] for k in CERT_FACT_KEYS if k in det},
                        **({"trust": trust} if trust is not None else {}),
                        "address": f.address, "message": f.message}}


DECIDERS = ("fuzzcheck", "observed", "apicheck", "hazardcheck", "overflowcheck")


def decider_certificate(decider: str, finding: dict, payload: dict, *,
                        rec: str | Path | None = None, dispatch: dict | None = None,
                        air_path: str | Path | None = None) -> dict:
    """Build a version-2 `airlean-witness` certificate for any non-stage-B Lean decider
    (`fuzzcheck`, `observed`, `apicheck`, `hazardcheck`, `overflowcheck`), re-verified by
    `airlean verify` (`airlean-check` / `AIRLean.Rec.DeciderCert`)."""
    from airlean import __version__
    from airlean.lean import verdict as _verdict
    if decider not in DECIDERS:
        raise ValueError(f"unsupported decider {decider!r}; expected one of {DECIDERS}")
    fdict = dict(finding)
    if "trust" not in fdict:
        ans = _verdict.decide("trust record", {
            "op": "trust", "source": fdict.get("source", decider),
            "kind": fdict.get("kind", ""), "rule": fdict.get("rule", "")})
        fdict["trust"] = ans["trust"]
    if isinstance(payload.get("text"), str):
        ll_path = None
        ll_sha = _sha(payload["text"].encode())
    else:
        ll_path = str(Path(air_path).resolve()) if air_path else None
        ll_sha = _sha(Path(air_path).read_bytes()) if air_path and Path(air_path).is_file() else None
    return {
        "schema": SCHEMA,
        "schema_version": VERSION,
        "airlean_version": __version__,
        "decider": decider,
        "recording": str(Path(rec).resolve()) if rec else None,
        "dispatch": dispatch or {"kernel": fdict.get("kernel") or decider, "seq": 0},
        **({"air_path": ll_path} if ll_path else {}),
        **({"air_sha256": ll_sha} if ll_sha else {}),
        "finding": fdict,
        "payload": payload,
    }


def _safe_token(v) -> str:
    return re.sub(r"[^A-Za-z0-9._-]+", "_", str(v)).strip("._-") or "x"


def file_name(cert: dict, n: int) -> str:
    d, f = cert.get("dispatch") or {}, cert["finding"]
    kind = _safe_token(f["kind"])
    kernel = _safe_token(str(d.get("kernel") or cert.get("decider") or "kernel")[:60])
    seq_v = d.get("seq", 0)
    seq = seq_v if isinstance(seq_v, int) and not isinstance(seq_v, bool) else _safe_token(seq_v)
    line_v = f.get("line")
    line = (
        line_v if (line_v is None or (isinstance(line_v, int) and not isinstance(line_v, bool)))
        else _safe_token(line_v)
    )
    return f"{n:03d}-{kind}-{kernel}-seq{seq}-line{line}.json"


# --------------------------------------------------------------------------- the Lean check

_LEAN_VERDICTS = {"verified": VERIFIED, "refuted": REFUTED, "cannot check": UNCHECKED}


_REPLAY_LIMIT_FLAGS = (
    ("max_bytes", "--max-bytes", "AIRLEAN_REPLAY_MAX_BYTES"),
    ("max_steps", "--max-steps", "AIRLEAN_REPLAY_MAX_STEPS"),
    ("max_moves", "--max-moves", "AIRLEAN_REPLAY_MAX_MOVES"),
    ("max_trace", "--max-trace", "AIRLEAN_REPLAY_MAX_TRACE"),
    ("max_releases", "--max-releases", "AIRLEAN_REPLAY_MAX_RELEASES"),
)


def _limit_dict(limits: dict | None = None) -> dict[str, int]:
    import os

    from airlean.errors import UsageError
    out: dict[str, int] = {}
    cfg = limits or {}
    for key, _flag, env in _REPLAY_LIMIT_FLAGS:
        val = cfg.get(key)
        from_env = False
        if val is None and (ev := os.environ.get(env)):
            from_env = True
            try:
                val = int(ev)
            except ValueError as exc:
                raise UsageError(f"{env} must be an integer, got {ev!r}") from exc
        if val is not None:
            if isinstance(val, bool):
                raise UsageError(f"replay limit {key!r} must be a non-negative integer, got {val!r}")
            try:
                n = int(val)
            except (TypeError, ValueError) as exc:
                raise UsageError(f"replay limit {key!r} must be an integer, got {val!r}") from exc
            if n < 0:
                what = env if from_env else f"replay limit {key!r}"
                raise UsageError(f"{what} must be >= 0, got {n}")
            out[key] = n
    return out


def _limit_args(limits: dict | None = None) -> list[str]:
    vals = _limit_dict(limits)
    out: list[str] = []
    for key, flag, _env in _REPLAY_LIMIT_FLAGS:
        if key in vals:
            out.extend([flag, str(vals[key])])
    return out


def _verified_rcp_file() -> Path | None:
    """Return this host GPU's raw reciprocal table (`airlean/lean/monitor.py`) ONLY when the running
    hardware build matches a verified profile with `allows_measured_tags=True` and `fp32_ftz=True`
    (and host tables are not disabled via `AIRLEAN_NO_HOST_TABLES`). Fails closed to None otherwise."""
    from airlean.hw import registry
    from airlean.lean import monitor as monitorlean
    from airlean.tools import doctor
    rcp = monitorlean.rcp_file()
    if rcp is None:
        return None
    try:
        build = doctor.current_build()
    except Exception:  # noqa: BLE001 - no Metal device / PyObjC
        return None
    if not build or not any(build):
        return None
    prof = registry.profile_for(*build)
    if prof is None or not prof.allows_measured_tags or not prof.fp32_ftz:
        return None
    return rcp


def _cert_uses_tables(cert: dict | None, *, has_math: bool, has_rcp: bool) -> bool:
    """True when `airlean-check` received `--math`/`--rcp` and the certificate's AIR calls a tabled
    math function or fast fp32 division (so `details.math_tables` triggers `cap_untested`)."""
    if not cert or (not has_math and not has_rcp):
        return False
    air_path = cert.get("air_path")
    if not air_path:
        return False
    import os

    from airlean.lean import stageb as leanstageb
    try:
        st = os.stat(air_path)
    except OSError:
        return False
    return (
        (has_math and leanstageb._tabled(str(air_path), st.st_size, st.st_mtime_ns))
        or (has_rcp and leanstageb._uses_fast_fdiv(str(air_path), st.st_size, st.st_mtime_ns))
    )


def lean_check_serve(cert_path=None, rec=None, *, cert_json: dict | None = None,
                     limits: dict | None = None, retries: int = 1, rcp=...) -> tuple:
    """(verdict, reason) using `airlean-check --serve` persistent JSONL server mode (`V29a`).

    Reuses one `airlean-check --serve` worker process per `(argv, seal_log, untrusted)` via
    `airlean.lean.exe.run` and automatically restarts on transient process error.
    """
    from airlean.errors import ToolError
    from airlean.gpu import mathtab
    from airlean.lean import exe as leanexe
    leanexe.require("airlean-check", "the witness replay")
    math = mathtab.table_file(measure_missing=False)
    rcp_path = _verified_rcp_file() if rcp is ... else (Path(rcp) if rcp else None)
    server_args: list[str] = ["--serve"]
    if math:
        server_args.extend(["--math", str(math)])
    if rcp_path:
        server_args.extend(["--rcp", str(rcp_path)])
    req: dict = {}
    if cert_json is not None:
        req["cert_json"] = cert_json
    elif cert_path is not None:
        req["cert"] = str(cert_path)
    else:
        raise ValueError("lean_check_serve requires cert_path or cert_json")
    if rec is not None:
        req["recording"] = str(rec)
    req.update(_limit_dict(limits))
    payload = json.dumps(req)
    last_err: Exception | None = None
    for attempt in range(retries + 1):
        try:
            raw = leanexe.run("airlean-check", [payload], args=tuple(server_args), timeout=3600)[0]
            ans = json.loads(raw)
            verdict = ans.get("verdict")
            exit_code = ans.get("exit")
            why = str(ans.get("reason", ""))
            if verdict not in _LEAN_VERDICTS or exit_code != {"verified": 0, "refuted": 1}.get(verdict, 3):
                raise ToolError(f"airlean-check --serve bad response: {raw[-300:]}")
            return _LEAN_VERDICTS[verdict], why
        except (OSError, leanexe.LeanError, ValueError) as exc:
            last_err = exc
            if attempt >= retries:
                break
    raise ToolError(f"airlean-check --serve failed ({type(last_err).__name__}: {last_err})") from None


def lean_check(cert_path, rec=None, *, limits: dict | None = None, serve: bool = False, rcp=...) -> tuple:
    """(verdict, reason) of `airlean-check` (lean/Cmd/AirCheck.lean) on a certificate file. Its
    output is one line `VERDICT: REASON`; anything else, or an executable that is not built or
    is stale (leanexe.require), is a tool failure (ToolError). When `serve=True`, delegates to
    persistent `airlean-check --serve` mode (`lean_check_serve`) with exact verdict parity."""
    if serve:
        return lean_check_serve(cert_path, rec, limits=limits, rcp=rcp)
    from airlean.engine import sandbox
    from airlean.errors import ToolError
    from airlean.gpu import mathtab
    from airlean.lean import exe as leanexe
    leanexe.require("airlean-check", "the witness replay")
    math = mathtab.table_file(measure_missing=False)     # as stage B's finder measured them
    rcp_path = _verified_rcp_file() if rcp is ... else (Path(rcp) if rcp else None)
    untrusted = sandbox.untrusted()
    timeout = min(3600, sandbox.TIMEOUT) if untrusted else 3600
    preexec = (
        sandbox.rlimit_preexec(
            cpu_seconds=sandbox.UNTRUSTED_CPU_LIMIT,
            fsize_bytes=sandbox.UNTRUSTED_FSIZE_LIMIT,
            as_bytes=sandbox.UNTRUSTED_AS_LIMIT,
        )
        if untrusted
        else None
    )
    try:
        r = subprocess.run([*leanexe.cmd("airlean-check"), str(cert_path), *(["--recording", str(rec)] if rec else []),
                            *(["--math", str(math)] if math else []),
                            *(["--rcp", str(rcp_path)] if rcp_path else []), *_limit_args(limits)],
                           capture_output=True, text=True, timeout=timeout,
                           env=sandbox.scrub_env({"LEAN_ABORT_ON_PANIC": "1"}, allow_airlean=True),
                           preexec_fn=preexec)
    except (subprocess.TimeoutExpired, OSError) as exc:
        raise ToolError(f"airlean-check failed ({type(exc).__name__}: {exc})") from exc
    verdict, _, why = r.stdout.strip().partition(": ")
    if verdict not in _LEAN_VERDICTS or r.returncode != {"verified": 0, "refuted": 1}.get(verdict, 3):
        raise ToolError(f"airlean-check failed (exit {r.returncode}): {(r.stdout + r.stderr).strip()[-300:]}")
    return _LEAN_VERDICTS[verdict], why


def lean_replay(findings: list, certs: list, stats, failures: list | None = None) -> None:
    """Lean decides stage-B findings: each of `findings` (replayed) keeps its
    tier only if `airlean-check` confirms its certificate (`certs`: (finding, certificate) of
    those that have one) by replaying the witness; otherwise SUSPECT. details.lean holds Lean's
    verdict and reason, stats counts them (lean:verified, lean:refuted, lean:cannot check). A
    refutation of a finding the interpreter called DEFINITE is an AIRLean bug: said on stderr,
    and a tool failure (leanexe.disagree: appended to `failures`, or a ToolError; a Mismatch
    under pytest). Without the built executable a ToolError (exit 4)."""
    if not findings:
        return
    from airlean.gpu import mathtab
    from airlean.lean import exe as leanexe
    leanexe.require("airlean-check", "the witness replay of the interpreter's findings")
    math_path = mathtab.table_file(measure_missing=False)
    rcp_path = _verified_rcp_file()
    cert_of = {id(f): c for f, c in certs}
    with tempfile.TemporaryDirectory(prefix="airlean-replay-") as tmp:
        for k, f in enumerate(findings):
            c = cert_of.get(id(f))
            if c is None or not c.get("recording"):
                verdict, why = UNCHECKED, "no witness certificate (no recording, or no witness thread)"
            else:
                p = Path(tmp) / f"{k}.json"
                p.write_text(json.dumps(c))
                verdict, why = lean_check(p, serve=True, rcp=rcp_path)
            stats[f"lean:{verdict}"] += 1
            if verdict == UNCHECKED:
                key = " ".join((why or "unknown").split())[:120]
                stats[f"lean:cannot check:{key}"] += 1
            f.details = dict(f.details or {}, lean=f"{verdict}: {why}")
            if verdict == VERIFIED:
                if _cert_uses_tables(c, has_math=math_path is not None, has_rcp=rcp_path is not None):
                    f.details["math_tables"] = True
                continue
            definite = _from_definite(f)
            f.tier = SUSPECT
            if verdict == REFUTED and definite:
                msg = f"Lean refutes {f.kind} at line {f.line} of {f.kernel} (an AIRLean bug?): {why}"
                print(f"[lean] {msg}", file=sys.stderr)
                leanexe.disagree(msg, failures)
