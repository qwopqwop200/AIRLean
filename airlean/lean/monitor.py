"""Lean's taint monitor checks stage B's DEFINITE findings
(docs/lean.md, "Taint monitor in the evaluator").

A stage B finding of a kind the monitor decides (MONITORED) is DEFINITE because the finder's
taint says its address, divisor, condition or value is exact on an untainted path. `check` asks
`monitorcheck` (`airlean-bin`, lean/Cmd/MonitorCheck.lean, lean/AIRLean/Sem/Monitor.lean) to decide the same
launch: it writes the launch (`write_launch`: the AIR, the dispatch line, the threadgroups up to
the last witness's, the seed and options); monitorcheck builds the case memory from it
(lean/AIRLean/Rec/Case.lean), runs the monitor and reads the
tier Lean gives the same kind at the same line. `details.lean_monitor` says what Lean said:
"definite", "suspect", "not found", or "unchecked: <why>" (no case; a construct the check does
not model before the finding, where Lean's run stops: it decides only what it reached).

Lean decides: a finding stays DEFINITE only when Lean's run gives it DEFINITE too. One Lean reports
SUSPECT or not at all in a complete run is a disagreement, an AIRLean bug: a tool failure (exit 4;
leanexe.Mismatch under pytest). One Lean could not check (no case, or a partial run that did not
reach it) becomes SUSPECT (`lean_monitor_lowered`). A missing or stale monitorcheck, a crash, an
answer it cannot read or an `error` answer (it could not read the case: not a construct it does
not model, which is `unsupported`) stops the run (ToolError, exit 4).
"""
from __future__ import annotations

import functools
import json
import os
import tempfile
import threading
import zlib
from pathlib import Path

from airlean.dispatch import DEFINITE, SUSPECT
from airlean.errors import ToolError
from airlean.lean import exe as leanexe
from airlean.paths import CACHE

# finding kinds whose tier the monitor decides (Monitor.lean: accesses, division, unreachable and
# poison-like uses)
MONITORED = frozenset({"oob-read", "oob-write", "div-by-zero", "undef-use", "uninit-read",
                       "int-overflow", "inactive-lane-read", "oob-tensor", "oob-annotated"})
# the launch's input bytes: monitorcheck reads them from the dispatch line and holds them dense
# (about 16 bytes of memory per input byte at most); sparse buffers start at
# 256 MiB (`runopts.SPARSE_FROM`), which the case does not take
MAX_BYTES = 128 << 20
MAX_THREADGROUPS = 256      # threadgroups up to the last witness's
MAX_STEPS = 50_000_000      # interpreted instructions of a run the monitor covers (leanstageb)
# the options a case records (docs/developer.md#differential-tests-of-the-lean-evaluator); monitorcheck reads ftz (None: the module's)
OPTION_KEYS = ("ftz", "races", "strict_memflags", "report_suspect", "exit_before_barrier",
               "max_records_per_word")


@functools.cache
def _rcp_file_cached() -> Path | None:
    """Cached lookup of this host GPU's reciprocal table."""
    from airlean.gpu import fastdiv
    key = fastdiv._key()
    if key is None:
        return None
    src = CACHE / "rcp" / f"{key}.bin"
    p = src.with_suffix(".raw")
    if not p.exists():
        try:
            t = zlib.decompress(src.read_bytes())
        except (OSError, zlib.error):
            return None
        if len(t) != fastdiv.N:
            return None
        tmp = p.with_suffix(f".tmp{os.getpid()}.{threading.get_ident()}")
        try:
            tmp.write_bytes(t)
            os.replace(tmp, p)
        except BaseException:
            tmp.unlink(missing_ok=True)
            raise
    return p


def rcp_file() -> Path | None:
    """The reciprocal table of this GPU (airlean/gpu/fastdiv.py) as the raw bytes monitorcheck
    reads, written next to the cached compressed one; None when there is none or when
    `AIRLEAN_NO_HOST_TABLES` is set (foreign-hardware recording)."""
    if os.environ.get("AIRLEAN_NO_HOST_TABLES"):
        return None
    return _rcp_file_cached()


rcp_file.cache_clear = _rcp_file_cached.cache_clear  # type: ignore[attr-defined]


def run(cases: list, timeout: float = 1800) -> list:
    """monitorcheck's answer (a dict per case: status, findings) for each case directory."""
    if not cases:
        return []
    exe = leanexe.require("monitorcheck", "stage B's DEFINITE findings (the taint monitor)")
    rcp = rcp_file()
    # the math tables, if measured (stage B's finder measures them when a launch needs them)
    from airlean.gpu import mathtab
    math = mathtab.table_file(measure_missing=False)
    args = (["--math", str(math)] if math else []) + (["--rcp", str(rcp)] if rcp else [])
    try:
        lines = leanexe.run(exe, [str(c) for c in cases], args=args, timeout=timeout)
        out = [json.loads(x) for x in lines]
    except (leanexe.LeanError, OSError, ValueError) as e:
        raise ToolError(f"monitorcheck failed ({type(e).__name__}: {e})") from None
    if len(out) != len(cases) or not all(isinstance(x, dict) for x in out):
        raise ToolError(f"monitorcheck failed: {len(out)} answers to {len(cases)} cases")
    return out


def _tg_prefix(res, findings) -> list:
    """The threadgroups stage B ran, up to the last one a finding's witness is in (all
    for a finding without a witness)."""
    run = [tuple(c) for c in res.threadgroups_run]
    last = -1
    for f in findings:
        tg = tuple(f.thread[0]) if f.thread else None
        last = max(last, run.index(tg) if tg in run else len(run) - 1)
    return run[:last + 1]


def no_case(ll, d) -> str | None:
    """Why the monitor cannot take launch `d` of the AIR file `ll`, or None. Resources (an
    encoder's useResource list: every indirect command buffer launch has one) are reached only
    through pointers; those a pointer the host stored points into are the case's, but a pointer
    the kernel forms from other data could reach the rest."""
    from airlean.hazard.bindings import _forms_pointers
    if len(d.pointer_targets()) < len(d.resources) and _forms_pointers(ll, d.kernel):
        return "stored pointers (resources, pointer fixups)"
    if 0 in d.threads_per_threadgroup or 0 in d.threads_per_grid():
        return "no threads"
    from airlean.dispatch import stored

    def _slen(v) -> int:
        return 0 if v is None else len(v)

    def _snap_bytes(b) -> int:
        return _slen(stored(b, "data")) + _slen(stored(b, "data_before"))

    def _buf_bytes(b) -> int:
        dlen = _slen(stored(b, "data"))
        blen = _slen(stored(b, "data_before"))
        return max(b.alloc_length or 0, b.offset + max(b.length, dlen), dlen + blen)

    ref_targets = {id(r) for r in d.pointer_targets()}
    tex_bids = {t.get("buffer") for t in ((d.extra or {}).get("textures") or ()) if t.get("buffer")}
    inb = (sum(_buf_bytes(b) for b in d.buffers)
           + sum(_buf_bytes(r) if (id(r) in ref_targets
                                   or (r.buffer_id and r.buffer_id in tex_bids
                                       and (r.extra or {}).get("resident") == "texture"))
                 else _snap_bytes(r) for r in d.resources)
           + sum(len(b.data) for b in d.bytes_args))
    return f"inputs of {inb} bytes" if inb > MAX_BYTES else None


def write_launch(path: Path, ll, d, tgs, max_steps: int, seed: int, opt, case=None,
                 gaps=None) -> None:
    """The launch directory monitorcheck and leaneval build their case from
    (lean/AIRLean/Rec/Case.lean, FinderCase.lean): the path of the kernel's AIR file `ll` (Lean
    parses what the kernel uses of it, lean/AIRLean/IR/Kernel.lean), the dispatch line
    (`Dispatch.to_json`, its snapshots in files: `snapshots`, [buffers or resources, position,
    data or data_before, file]) and the run's threadgroups, seed, step budget and options, the
    sparse span and page (`runopts.SPARSE_FROM`, `PAGE`). leaneval's: `case`, keys added to its
    case (`findings_only`, the multi-fill pattern `fill`, ...); `gaps` ({buffer id: mask over its
    bytes}), the bytes an access-set run seeds uninitialised (`hazard.access`)."""
    import copy
    import os
    import shutil

    from airlean.dispatch import DiskBytes, LazyBytes, active_content_store, stored
    from airlean.engine import runopts
    path.mkdir(parents=True, exist_ok=True)
    # Strip snapshots before to_dict() so LazyBytes are never loaded or base64-encoded just to be
    # discarded; hardlink DiskBytes directly from ContentStore for zero-copy handoff to Lean.
    d_bare = copy.copy(d)
    for kind in ("buffers", "resources"):
        stripped = []
        for b in getattr(d, kind):
            b2 = copy.copy(b)
            b2.data = None
            b2.data_before = None
            stripped.append(b2)
        setattr(d_bare, kind, stripped)
    line, snaps = d_bare.to_dict(), []
    for kind in ("buffers", "resources"):
        for i, b in enumerate(getattr(d, kind)):
            for k in ("data", "data_before"):
                v = stored(b, k)
                if v is not None:
                    name = f"{kind[0]}{i}{k[4:]}.bin"
                    dst = path / name
                    if isinstance(v, DiskBytes):
                        try:
                            os.link(v.path, dst)
                        except OSError:
                            shutil.copyfile(v.path, dst)
                    elif isinstance(getattr(v, "src", None), tuple) and v.src and v.src[0] == "pack":
                        ref = active_content_store().put_blob(v)
                        try:
                            os.link(ref.path, dst)
                        except OSError:
                            shutil.copyfile(ref.path, dst)
                    else:
                        dst.write_bytes(v.get() if isinstance(v, LazyBytes) else v)
                    snaps.append([kind, i, k, name])
                    line[kind][i][k] = None
    (path / "dispatch.json").write_text(json.dumps(line) + "\n")
    files = []
    for k, (bid, m) in enumerate((gaps or {}).items()):
        (path / f"gap{k}.bin").write_bytes(bytes(m))
        files.append([bid, f"gap{k}.bin"])
    opts_out = {k: getattr(opt, k, None) for k in OPTION_KEYS}
    opt_nax = getattr(opt, "nax", None)
    opt_nax_coop = getattr(opt, "nax_coop_verified", None)
    opt_nax_conv = getattr(opt, "nax_conv2d_verified", None)
    if opts_out.get("ftz") is None or opt_nax is None:
        from airlean.hw.registry import (
            default_ftz_for,
            is_nax_build,
            is_nax_conv2d_layout_verified,
            is_nax_coop_tensor_layout_verified,
        )
        hw_build = (getattr(d, "extra", None) or {}).get("_hw_build")
        if opts_out.get("ftz") is None:
            opts_out["ftz"] = default_ftz_for(hw_build)
        if opt_nax is None:
            opt_nax = is_nax_build(hw_build)
            if opt_nax_coop is None:
                opt_nax_coop = is_nax_coop_tensor_layout_verified(hw_build)
            if opt_nax_conv is None:
                opt_nax_conv = is_nax_conv2d_layout_verified(hw_build)
    if opt_nax is True:
        # Explicit SemOptions(nax=True) override: default layout verification flags to True
        # unless explicitly set to False; Lean itself remains fail-closed if omitted in JSON.
        if opt_nax_coop is None:
            opt_nax_coop = True
        if opt_nax_conv is None:
            opt_nax_conv = True
    if opt_nax:
        opts_out["nax"] = True
        opts_out["nax_coop_verified"] = bool(opt_nax_coop)
        opts_out["nax_conv2d_verified"] = bool(opt_nax_conv)
    (path / "launch.json").write_text(json.dumps({
        "air": str(Path(ll).resolve()), "dispatch": "dispatch.json", "kernel": d.kernel,
        "threadgroups": [list(c) for c in tgs], "seed": seed, "max_steps_per_thread": max_steps,
        "options": opts_out,
        "max_buffer_bytes": opt.max_buffer_bytes,
        "sparse_from": runopts.SPARSE_FROM, "page": runopts.PAGE, "snapshots": snaps,
        **({"case": case} if case else {}), **({"gaps": files} if files else {})}))


def lean_tiers(ll, d, res, findings, max_steps: int, seed: int, opt) -> tuple:
    """({(kind, line): tier} of the monitor's findings, cut) for the launch, or (None, why).
    cut: "" or why Lean's run stopped early (its findings are then those of a prefix of stage
    B's run), or what it did not compute (a value it went on without, a thread it stopped at a
    fault where stage B's run goes on)."""
    tgs = _tg_prefix(res, findings)
    if len(tgs) > MAX_THREADGROUPS:
        return None, f"{len(tgs)} threadgroups before the witness"
    # the monitor checks only runs stage B completed: none of a launch whose run did not
    # get through a threadgroup, or stopped in the last one the witnesses need
    if not tgs:
        return None, "no case: no threadgroup ran"
    if res.unsupported is not None and len(tgs) == len(res.threadgroups_run):
        return None, f"no case: stage B: {res.unsupported}"
    why = no_case(ll, d)
    if why:
        return None, f"no case: {why}"
    with tempfile.TemporaryDirectory(prefix="airlean-monitor-") as tmp:
        write_launch(Path(tmp), ll, d, tgs, max_steps, seed, opt)
        got = run([Path(tmp)])[0]
    if got.get("status") == "error":
        # not a construct it does not model: it could not read the launch (a reader bug)
        raise ToolError(f"monitorcheck failed on {d.kernel}: {got.get('reason', '')}")
    if got.get("status") != "ok":
        return None, got.get("reason") or got.get("status", "error")
    cut = got.get("cut") or ""
    if got.get("unknown"):
        cut = f"{cut}; " if cut else ""
        cut += f"not computed: {got['unknown']}"
    return ({(f["kind"], f["line"]): f["tier"] for f in got.get("findings", [])}, cut)


def check(ll, d, res, *, max_steps_per_thread: int = 2_000_000, seed: int = 0,
          options=None, **_kw) -> None:
    """Lean's monitor decides the DEFINITE findings of res (run_dispatch's result for d, whose
    AIR file is `ll`) of the MONITORED kinds: the ones it does not give DEFINITE become SUSPECT
    (module docstring)."""
    # tensor-op findings are decided by airlean-check (monitorcheck does not model Metal 4 tensor ops)
    todo = [f for f in res.findings if f.tier == DEFINITE and f.kind in MONITORED
            and (f.details or {}).get("source", "sem") != "tensor-op"]
    if not todo:
        return
    leanexe.require("monitorcheck", "stage B's DEFINITE findings (the taint monitor)")
    from airlean.engine.runopts import SemOptions
    tiers, why = lean_tiers(ll, d, res, todo, max_steps_per_thread, seed,
                            options or SemOptions())
    for f in todo:
        if tiers is None:
            said = f"unchecked: {why}"
        else:
            said = tiers.get((f.kind, f.line), "not found")
            if said != DEFINITE and why:
                # Lean's run stopped early: it may not have reached this finding (or its
                # DEFINITE instance)
                said = f"unchecked: {said} in a partial run: {why}"
        f.details = dict(f.details or {}, lean_monitor=said)
        if said == DEFINITE:
            continue
        f.tier = SUSPECT
        f.details["lean_monitor_lowered"] = True
        if not said.startswith("unchecked"):
            leanexe.disagree(f"Lean's monitor does not support DEFINITE {f.kind} at line {f.line} "
                             f"in {f.kernel}: {said}")
