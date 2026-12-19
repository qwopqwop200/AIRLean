"""The former Python re-check of a witness certificate (`verify`): it reads the
launch from the recording again, rebuilds the inputs (replaying the chain on the GPU when the
certificate says the bytes came from it), checks every hash, checks that the witness thread
lies in the grid and that the fact is out of range of a size the recording gives that binding,
then re-runs the witness threadgroup(s) in the interpreter (tests/sem_ref) and requires the same
finding. `airlean verify` takes Lean's verdict alone (airlean.verify.lean_check); this is a test
of the interpreter and of the certificate's contents (tests/core/test_verify.py,
tests/lean/test_lean_replay.py, tests/recorder/test_verify_gpu.py). AIRLean does not use it."""
from __future__ import annotations

import hashlib
import re
from pathlib import Path
from typing import Optional

from airlean.dispatch import DEFINITE, Dispatch
from airlean.verdict import jsonable
from airlean.verify import (REFUTED, SCHEMA, UNCHECKED, VERIFIED, _renamed, _sha, input_hashes)

READS = (1, 2)              # versions verify reads


def _rename_of(d: Dispatch) -> str:
    """The name uniquify_kernel_names gives recorded launch d."""
    return f"{d.kernel}__{hashlib.sha1((d.source or '').encode()).hexdigest()[:10]}"



def _launch_ok(cert: dict, d: Dispatch) -> Optional[str]:
    from airlean.pipeline import code_id
    c = cert["dispatch"]
    have = {"kernel": d.kernel, "code": code_id(d), "kind": d.dispatch_kind, "grid": list(d.grid),
            "tpt": list(d.threads_per_threadgroup)}
    bad = [k for k, v in have.items() if c.get(k) != v]
    return f"the recorded launch differs in {', '.join(bad)}" if bad else None


def _thread_in_grid(d: Dispatch, t) -> Optional[str]:
    """Why witness thread t = (threadgroup, thread) is not a thread of launch d, or None."""
    try:
        tg, tid = ([int(x) for x in v] for v in t)
    except (TypeError, ValueError):
        return f"witness {t!r} is not (threadgroup, thread)"
    tpg = (list(d.threadgroups_per_grid()) + [1, 1, 1])[:3]
    tpt = (list(d.threads_per_threadgroup) + [1, 1, 1])[:3]
    grid = (list(d.threads_per_grid()) + [1, 1, 1])[:3]
    for k in range(3):
        if not (0 <= tg[k] < tpg[k] and 0 <= tid[k] < tpt[k]):
            return f"witness thread {tid} of threadgroup {tg} lies outside the launch"
        if d.dispatch_kind == "threads" and tg[k] * tpt[k] + tid[k] >= grid[k]:
            return f"witness thread {tid} of threadgroup {tg} lies past the grid"
    return None


def _fact_ok(cert: dict, d: Dispatch) -> Optional[str]:
    """Checks of the fact that need no interpreter: an out-of-bounds access lies outside a size
    the recording gives its binding; a launch over 2^32-1 threads along an axis has one."""
    f = cert["finding"]
    fact = f.get("fact") or {}
    if f["kind"] in ("oob-read", "oob-write") and all(k in fact for k in ("offset", "bytes", "size")):
        o, n, size = fact["offset"], fact["bytes"], fact["size"]
        if 0 <= o and o + n <= size:
            return f"the access [{o}, {o + n}) lies inside size {size}"
        m = _BUFFER.match(str(fact.get("alloc", "")))
        if m:
            b = d.buffer(int(m.group(1)))
            sizes = {b.length, b.logical_length, b.alloc_length,
                     (b.alloc_length or 0) - b.offset} if b is not None else set()
            if size not in sizes:
                return f"size {size} is not a size the recording gives {m.group(0)}"
    if f["kind"] == "launch-limit" and f.get("source") == "launch":
        if not any(n > 0xFFFFFFFF for n in d.threads_per_grid()):
            return "no axis of the grid has more than 2^32-1 threads"
    return None


_BUFFER = re.compile(r"buffer\((\d+)\)")
_INPUT_KEYS = {"index", "from", "sha256", "before_sha256"}


def _malformed(cert: dict) -> bool:
    """The certificate lacks a field verify reads, or has one of the wrong type."""
    c, f, inputs = cert.get("dispatch"), cert.get("finding"), cert.get("inputs")
    if not (isinstance(c, dict) and {"pid", "epoch", "seq"} <= c.keys() and isinstance(f, dict)
            and {"kind", "line"} <= f.keys() and isinstance(f.get("fact") or {}, dict)
            and isinstance(inputs, list)
            and all(isinstance(x, dict) and _INPUT_KEYS <= x.keys() for x in inputs)):
        return True
    alloc = str((f.get("fact") or {}).get("alloc", ""))
    return alloc.startswith("buffer(") and not _BUFFER.match(alloc)


def _same(f, want: dict) -> bool:
    det = f.details or {}
    return (f.kind == want["kind"] and f.line == want["line"] and f.tier == DEFINITE
            and jsonable(f.thread) == want.get("thread")
            and jsonable(f.other_thread) == want.get("other_thread")
            and all(det.get(k) == v for k, v in (want.get("fact") or {}).items()))


def _untaint(launches: list, ds: list, rec) -> list:
    """`launches` (with snapshots) after the step analyze_dispatches takes before stage A
    (hazard.bindings.untaint), so they read the bytes analyze read; ds: the dispatches of
    recording rec."""
    from airlean.hazard.bindings import untaint
    untaint(launches, rec, peers=ds)
    return launches


def _load(cert: dict, rec) -> tuple:
    """(the certified launch with its snapshots, the recording's dispatches without them, full)."""
    from airlean.recording import read_without_snapshots
    ds, full = read_without_snapshots(rec)
    c = cert["dispatch"]
    key = (c["pid"], c["epoch"], c["seq"])
    hit = [d for d in ds if d.key() == key]
    return (_untaint([full(hit[0])], ds, rec)[0] if hit else None), ds, full


def _inputs(cert: dict, d: Dispatch, ds: list, full, rec, gpu: bool) -> tuple:
    """(d with the inputs the certificate names, None) or (None, why not)."""
    if not any(x["from"] == "chained" for x in cert["inputs"]):
        return d, None
    if not gpu:
        return None, "the certificate's inputs come from stage A's chained replay, which needs the GPU"
    from airlean.analyze import chain_sources, recording_events
    from airlean.gpucheck import check_dispatches, with_reconstructed_inputs
    chain = _untaint([full(x) for x in chain_sources(ds, {d.key()})], ds, rec)
    chks = check_dispatches(chain, validate=False, plain_isolate=False, dedupe=False,
                            events=recording_events(rec),
                            keep=lambda c: (0, 0) if c.dispatch.key() == d.key() else None)
    chk = next((c for c in chks if c.dispatch.key() == d.key()), None)
    if chk is None or not chk.inputs_exact:
        return None, "the chained replay did not rebuild the inputs"
    return with_reconstructed_inputs(d, chk), None


def verify(cert: dict, rec=None, *, gpu: bool = True, time_limit: float = 120) -> tuple:
    """(verdict, reason) for certificate `cert` (VERIFIED, REFUTED or UNCHECKED). rec: the
    recording (default: the one the certificate names)."""
    if cert.get("schema") != SCHEMA or cert.get("schema_version") not in READS or _malformed(cert):
        return UNCHECKED, f"not a version-1 or -2 {SCHEMA} document"
    rec = rec or cert.get("recording")
    if not rec or not Path(rec).exists():
        return UNCHECKED, f"recording not found: {rec}"
    d, ds, full = _load(cert, rec)
    if d is None:
        return UNCHECKED, "the recording has no launch with the certificate's key"
    why = _launch_ok(cert, d)
    if why:
        return UNCHECKED, why
    if (new := cert["dispatch"].get("renamed_to")) is not None:
        # renamed by the target driver: the AIR was compiled from the renamed source
        if not d.source or new != _rename_of(d):
            return UNCHECKED, "the certificate renames the kernel otherwise than the target driver"
        d = _renamed(d, new)
    want = cert["finding"]
    for t in (want.get("thread"), want.get("other_thread")):
        if t is not None and (why := _thread_in_grid(d, t)):
            return REFUTED, why
    why = _fact_ok(cert, d)
    if why:
        return REFUTED, why
    if want["kind"] == "launch-limit" and want.get("source") == "launch":   # _fact_ok checked it
        return VERIFIED, "the grid exceeds 2^32-1 threads along an axis (no interpreter needed)"
    d, why = _inputs(cert, d, ds, full, rec, gpu)
    if d is None:
        return UNCHECKED, why
    got = input_hashes(d)
    if [(x["index"], x["sha256"], x["before_sha256"]) for x in got] != \
            [(x["index"], x["sha256"], x["before_sha256"]) for x in cert["inputs"]]:
        return UNCHECKED, "the input bytes differ from the certificate's"
    from airlean.pipeline import analyze_dispatch, ll_for_dispatch
    from sem_ref import SemOptions
    ll, how = ll_for_dispatch(d, None)
    if ll is None:
        return UNCHECKED, f"no AIR for the kernel: {how}"
    if _sha(Path(ll).read_bytes()) != cert.get("air_sha256"):
        return UNCHECKED, "the AIR differs from the certificate's (another toolchain or library)"
    tgs = [tuple(t[0]) for t in (want.get("thread"), want.get("other_thread")) if t is not None]
    r = analyze_dispatch(d, None, tg_sample=list(dict.fromkeys(tgs)),
                         options=SemOptions(time_limit=time_limit))
    if r.unsupported or r.error:
        return UNCHECKED, f"the interpreter did not finish: {r.unsupported or r.error}"
    if any(_same(f, want) for f in r.findings):
        return VERIFIED, f"the witness threadgroup(s) {tgs} show it again"
    return REFUTED, f"the witness threadgroup(s) {tgs} do not show it"
