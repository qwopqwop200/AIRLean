"""Differential test cases for the Lean evaluator (format: docs/developer.md#differential-tests-of-the-lean-evaluator).

A case is one launch as the Python interpreter (tests/sem_ref) ran it: the AIR, the kernel, the
grid, the memory every binding points into right after the interpreter's setup (bytes, and
which bytes are generated), the threadgroups to run, and the interpreter's results (final
memory, findings, step counts, optionally the instruction trace of one thread). An evaluator
reads cases and prints its own results; `compare` prints the first divergence per case.

    AIRLEAN_LEANDIFF=DIR pytest ...      # every interpreter run_dispatch call exports a case into DIR
    python tests/leandiff.py collect [--out DIR] [--no-tests] [--airsmith N]
    python tests/leandiff.py subset SRC DST [--budget BYTES] [--max-case BYTES]
    python tests/leandiff.py refresh CASE_OR_DIR...    # record the interpreter's results again
    python tests/leandiff.py compare --exe CMD CASE_OR_DIR...
    python tests/leandiff.py eval [--no-steps]   # an evaluator: the Python interpreter
    python tests/leandiff.py stub      # an evaluator: replays the recorded results

The interpreter is observed from outside, as tests/leancheck.py does: `_install` wraps three
Machine methods, in a process that uses this module only, so nothing is added to a normal run.
"""
from __future__ import annotations

import argparse
import collections
import contextlib
import copy
import hashlib
import itertools
import json
import os
import re
import shlex
import shutil
import subprocess
import sys
import tarfile
import tempfile
import threading
import traceback
from pathlib import Path

if __name__ == "__main__":       # run as a script: this checkout's airlean first
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from trim_ref import trim_air  # noqa: E402

from airlean.dispatch import BufferBinding, BytesBinding, Dispatch, _finite_or_not  # noqa: E402
from airlean.paths import OUT, REPO  # noqa: E402

ENV = "AIRLEAN_LEANDIFF"
FORMAT = 1
MAX_CASE_BYTES = 256 << 10   # AIR, memory and trace of one case
MAX_THREADGROUPS = 64        # threadgroups a case runs (the caller's sample is cut after these)
MAX_STEPS = 1_000_000        # interpreted instructions of one run (more: the launch is skipped)
TRACE_LIMIT = 2000           # trace entries kept
# result fields, in the order compare checks them
FIELDS = ("threadgroups", "trace", "steps_per_threadgroup", "steps", "findings", "memory")
STEP_FIELDS = ("steps_per_threadgroup", "steps")    # left out by `eval --no-steps`
FINDING_KEYS = ("kind", "tier", "line", "thread", "other_thread", "fact")   # what is compared
MEM_KINDS = ("buffer", "bytes", "absent")   # allocations the interpreter's setup fills
OPTION_KEYS = ("races", "strict_memflags", "report_suspect", "exit_before_barrier",
               "max_records_per_word")
TEST_FILES = ("tests/sem/test_sem_kernels.py", "tests/sem/test_sem_control.py", "tests/sem/test_sem_pointers.py",
              "tests/sem/test_sem_simd_extra.py", "tests/sem/test_sem_sync.py", "tests/sem/test_sem_extent.py",
              "tests/sem/test_sem_ir.py", "tests/sem/test_sem_tiers.py", "tests/sem/test_taint_memory.py",
              "tests/symb/test_overflow.py", "tests/core/test_golden.py", "tests/targets/test_regression_known.py",
              "tests/sem/test_regression_fp.py", "tests/sem/test_texture_race_simd_barrier.py")

# counts Machine runs, which the export adds to
GC_TEST = "tests/sem/test_sem_ir.py::test_gc_gen0_threshold_raised_only_while_running"

HOME = str(Path.home()).encode()
_local = threading.local()     # busy: exporting; obs: the _Obs of the running interpreter;
                               # source: where exported cases come from (else the pytest test)
_lock = threading.Lock()
_installed = False


class Skip(Exception):
    """The launch is outside what a case can hold (the reason is logged, not an error)."""


# --------------------------------------------------------------------------- observing a run

class _Obs:
    """What one interpreter run shows besides its SemResult: the setup's memory (or, for a
    replay, the memory to load into it), steps per threadgroup and one thread's trace."""

    def __init__(self, memory=None, trace_thread=None, trace_limit=TRACE_LIMIT, paged=False):
        self.memory = memory            # replay: [(name, bytes, state bytes)] in setup order
        self.M = None
        self.allocs = []                # setup's MEM_KINDS allocations, uid order
        self.init = []                  # their (bytes, state) after setup (and loading);
                                        # (None, None) for a sparse buffer the case pages
        self.files = []                 # the case's files: (entry with its "file", bytes, state)
        self.paged = paged              # sparse buffers as their page fill (`_pageable`)
        self.tg_steps = {}
        self.target = tuple(map(tuple, trace_thread)) if trace_thread else None
        self.limit = trace_limit
        self.trace = []
        self.pending = {}               # id(frame registers) -> trace entry waiting for its value
        self.truncated = False

    def after_setup(self, M, copy=True):
        """copy=False: `init` holds the allocations' own arrays (nothing runs on them after)."""
        self.M = M
        self.allocs = [a for a in M.allocs if a.kind in MEM_KINDS]
        paged = {id(a) for a in self.allocs if self.paged and _pageable(a, M, self.allocs)}
        for a in self.allocs:
            if a.sparse is not None and id(a) not in paged:
                # every page, as the run would fill it on first access (`Machine._fill_page`
                # depends on the seed, the store and the page only): a case holds dense bytes
                M.touch(a.sparse, 0, a.sparse.size)
        if self.memory is not None:
            names = [m[0] for m in self.memory]
            if names != [a.name for a in self.allocs]:
                raise RuntimeError(f"case memory {names} does not match the setup's "
                                   f"{[a.name for a in self.allocs]}")
            for a, (_, data, state) in zip(self.allocs, self.memory):
                if a.size != len(data) or a.sbase + a.size > len(a.data):
                    raise RuntimeError(f"{a.name}: {a.size} bytes, the case has {len(data)}")
                # a view's file holds its part of its MTLBuffer's bytes (`sbase`)
                a.data[a.sbase:a.sbase + a.size] = data
                a.state[a.sbase:a.sbase + a.size] = state
            for a in self.allocs:
                a.clean = a.state.count(1) == len(a.state)
            # a buffer texture's bytes at the launch's start are the case's (`texture._place`)
            for t in getattr(M, "textures", ()):
                if t.back is not None:
                    a, o, _ = t.back
                    t.snap = bytes(a.data[o:o + len(t.snap)])
        self.init = [(None, None) if id(a) in paged
                     else (bytes(a.data), bytes(a.state)) if copy else (a.data, a.state)
                     for a in self.allocs]

    def wrap(self, M, cf):
        """Trace the target thread: every closure of cf records its line and its result value,
        read once the instruction has finished, i.e. when the thread runs its next instruction
        in the same frame (after a call returns, a barrier or collective completes), or at the
        end of the run."""
        if self.target is None:
            return
        fn = M.module.functions[cf.name]
        for cb, b in zip(cf.blocks, fn.blocks):
            body = [ins for ins in b.instrs if ins.op != "phi"]
            assert len(body) == len(cb.code), (cf.name, b.label)
            for k, ins in enumerate(body):
                cb.code[k] = self._traced(cb.code[k], ins, cb.dsts[k])

    def _traced(self, f, ins, d):
        tg, lid = self.target
        obs, line, ty = self, ins.line, ins.ty

        def g(fr):
            th = fr.th
            if th.lid == lid and th.tg == tg and th.tgs.lin >= 0:   # not a static initialiser
                R = fr.R
                p = obs.pending.pop(id(R), None)
                if p is not None:
                    obs.read(*p)
                if len(obs.trace) < obs.limit:
                    e = [line]
                    obs.trace.append(e)
                    if d >= 0 and ty is not None:
                        obs.pending[id(R)] = (e, R, fr.S, d, ty)
                else:
                    obs.truncated = True
            return f(fr)
        return g

    def read(self, e, R, S, d, ty):
        e.append(_enc_value(self, ty, R[d]))
        tag = _shadow_tag(S[d])
        if tag:
            e.append(tag)

    def flush(self):
        for p in self.pending.values():
            self.read(*p)
        self.pending = {}

    def label(self, a) -> str:
        """aK for the case's allocation K, @name for a global, threadgroup(N) for a threadgroup
        argument, alloca %x@fn for an alloca of function fn, else the kind (null, gpuva)."""
        for k, x in enumerate(self.allocs):
            if x is a:
                return f"a{k}"
        if a.kind in ("tg", "global"):
            m = re.search(r"@\S+$", a.name) or re.match(r"threadgroup\(\d+\)", a.name)
            return m.group(0) if m else a.kind
        m = re.match(r"alloca (%\S+) .* in (\S+)$", a.name) if a.kind == "alloca" else None
        return f"alloca {m.group(1)}@{m.group(2)}" if m else a.kind


def _view(a, b) -> bytes:
    """The bytes of allocation `a` in `b`, its store's data or state (a view's part of its
    MTLBuffer)."""
    return bytes(b) if a.sbase == 0 and len(b) == a.size else bytes(b[a.sbase:a.sbase + a.size])


@contextlib.contextmanager
def _observed(obs):
    """Machines this thread runs inside the block report to obs."""
    _install()
    _local.obs = obs
    try:
        yield obs
    finally:
        _local.obs = None


def _install():
    """Wrap Machine.setup, get_cfunc and run_tg (once per process) to call the observer of the
    running thread, if any (other threads, e.g. gpucheck's, run unobserved)."""
    from sem_ref.machine import Machine
    global _installed
    with _lock:
        if _installed:
            return
        _installed = True
    orig = {k: getattr(Machine, k) for k in ("setup", "get_cfunc", "run_tg")}

    def setup(M):
        orig["setup"](M)
        obs = getattr(_local, "obs", None)
        if obs is not None:
            obs.after_setup(M)

    def get_cfunc(M, name):
        obs = getattr(_local, "obs", None)
        new = obs is not None and name not in M.cfuncs
        cf = orig["get_cfunc"](M, name)
        if new:
            obs.wrap(M, cf)
        return cf

    def run_tg(M, tgs, threads, ready=None):
        obs = getattr(_local, "obs", None)
        if obs is None:
            return orig["run_tg"](M, tgs, threads, ready)
        s0 = M.total_steps
        try:
            return orig["run_tg"](M, tgs, threads, ready)
        finally:
            obs.tg_steps[tgs.coord] = obs.tg_steps.get(tgs.coord, 0) + M.total_steps - s0

    Machine.setup, Machine.get_cfunc, Machine.run_tg = setup, get_cfunc, run_tg


def _enc_value(obs, ty, v):
    """A register value as the trace gives it: a scalar's bit pattern as an unsigned integer
    (floats too), a pointer as [allocation, offset], a vector or aggregate as a list of leaves."""
    from sem_ref.layout import Codec
    from sem_ref.state import PTR_CENTER, PTR_SHIFT
    M = obs.M
    try:
        c = M.codec(ty)
        out = []
        for (_, k, n), x in zip(c.leaves, c.flat_values(v)):
            if k == "ptr":
                uid = x >> PTR_SHIFT
                if uid <= 0 or uid >= len(M.allocs):
                    out.append(["null", x])
                else:
                    a = M.allocs[uid]
                    out.append([obs.label(a), x - (uid << PTR_SHIFT) - PTR_CENTER])
            else:
                b = bytearray(n)
                Codec.enc_leaf(k, n, x, b, 0)
                out.append(int.from_bytes(b, "little"))
    except Exception:   # noqa: BLE001  (a value the codec cannot hold, e.g. <N x i1>)
        return None
    return out if c.kind in ("vec", "agg") else out[0]


def _shadow_tag(s):
    """'' for an exact value, else t (generated data), a (approximate), a Bad kind, or one
    tag per element joined by commas."""
    from sem_ref.state import Bad
    if not s:
        return ""
    if s.__class__ is tuple:
        tags = [_shadow_tag(x) or "0" for x in s]
        return ",".join(tags) if any(t != "0" for t in tags) else ""
    if isinstance(s, Bad):
        return s.kind
    return {1: "t", 2: "a"}.get(s, "t")


def _run(module, d, tgs, seed, max_steps, opt, obs):
    """One interpreter run of the threadgroups `tgs` (no multi-fill re-runs)."""
    from sem_ref.machine import _run_once
    with _observed(obs):
        res, _ = _run_once(module, d, list(tgs), max_steps, seed, opt)
    obs.flush()
    return res


def _result(res, obs) -> dict:
    """The run as an evaluator reports it (docs/developer.md#differential-tests-of-the-lean-evaluator), memory as bytes."""
    from airlean.engine.verify import FACT_KEYS
    if res.unsupported is not None:
        return {"status": "unsupported", "reason": res.unsupported}
    tgs = [list(c) for c in res.threadgroups_run]
    mem = {}
    for k, (a, (b0, _)) in enumerate(zip(obs.allocs, obs.init)):
        if b0 is not None and _view(a, a.data) != _view(a, b0):
            mem[str(k)] = _view(a, a.data)
    out = {"status": "ok", "threadgroups": tgs, "steps": res.steps,
           "steps_per_threadgroup": [obs.tg_steps.get(tuple(c), 0) for c in tgs],
           "memory": mem, "findings": sorted(
               (_jsonable({"kind": f.kind, "tier": f.tier, "line": f.line, "thread": f.thread,
                           "other_thread": f.other_thread,
                           "fact": {k: f.details[k] for k in FACT_KEYS if k in (f.details or {})}})
                for f in res.findings), key=_finding_key)}
    if obs.target is not None:
        out["trace"] = obs.trace
        if obs.truncated:
            out["trace_truncated"] = True
    return out


def _jsonable(x):
    return json.loads(json.dumps(x, default=str))


def _finding_key(f) -> str:
    return json.dumps(f, sort_keys=True)


def _opts(opt, **kw):
    o = copy.copy(opt)
    o.fills, o.tg_extra_time, o.time_limit, o.max_total_steps = (), 0, None, MAX_STEPS
    for k, v in kw.items():
        setattr(o, k, v)
    return o


# --------------------------------------------------------------------------- export

def capturing(run_dispatch):
    """run_dispatch that also exports each call as a case into $AIRLEAN_LEANDIFF."""
    def run(module, d, *, tg_sample="auto", max_steps_per_thread=2_000_000, seed=0, options=None):
        res = run_dispatch(module, d, tg_sample=tg_sample, max_steps_per_thread=max_steps_per_thread,
                           seed=seed, options=options)
        from airlean.engine.runopts import SemOptions
        capture(os.environ[ENV], module, d, tg_sample, max_steps_per_thread, seed,
                options or SemOptions())
        return res
    run.capturing = True
    return run


def capturing_leanstageb(run_dispatch):
    """leanstageb.run_dispatch that also exports each call as a case into $AIRLEAN_LEANDIFF."""
    def run(ll, d, *, tg_sample="auto", max_steps_per_thread=2_000_000, seed=0, options=None):
        res = run_dispatch(ll, d, tg_sample=tg_sample, max_steps_per_thread=max_steps_per_thread,
                           seed=seed, options=options)
        from air_ref.parse import load_kernel

        from airlean.engine.runopts import SemOptions
        try:
            mod = load_kernel(str(ll), d.kernel)
        except Exception as e:  # noqa: BLE001
            _log(os.environ[ENV], {"kernel": d.kernel, "skipped": f"load_kernel: {e}"})
            return res
        capture(os.environ[ENV], mod, d, tg_sample, max_steps_per_thread, seed,
                options or SemOptions())
        return res
    run.capturing = True
    return run


def capture_all() -> None:
    """Make both sem_ref.run_dispatch and airlean.lean.stageb.run_dispatch export every call
    into $AIRLEAN_LEANDIFF (tests/conftest.py does this when the variable is set, before the test
    modules import run_dispatch)."""
    import sem_ref
    from sem_ref import machine

    from airlean.lean import stageb as leanstageb
    if not getattr(machine.run_dispatch, "capturing", False):
        sem_ref.run_dispatch = machine.run_dispatch = capturing(machine.run_dispatch)
    if not getattr(leanstageb.run_dispatch, "capturing", False):
        leanstageb.run_dispatch = capturing_leanstageb(leanstageb.run_dispatch)


def capture(out_dir, module, d, tg_sample, max_steps, seed, opt) -> None:
    """Export one run_dispatch call as a case under out_dir (installed by tests/conftest.py when
    AIRLEAN_LEANDIFF is set). Never raises: a launch that cannot be a case is logged in
    out_dir/log.jsonl with the reason (as is every case exported)."""
    if getattr(_local, "busy", False):
        return
    _local.busy = True
    try:
        name = export(Path(out_dir), module, d, tg_sample, max_steps, seed, opt)
        _log(out_dir, {"kernel": d.kernel, "case": name})
    except Skip as e:
        _log(out_dir, {"kernel": d.kernel, "skipped": str(e)})
    except Exception as e:   # noqa: BLE001  (an export bug must not change the run it watches)
        _log(out_dir, {"kernel": d.kernel, "error": f"{type(e).__name__}: {e}",
                       "where": traceback.format_exc(limit=-3)})
    finally:
        _local.busy = False


def _log(out_dir, entry):
    entry["source"] = _source()
    Path(out_dir).mkdir(parents=True, exist_ok=True)
    with open(Path(out_dir) / "log.jsonl", "a") as f:
        f.write(json.dumps(entry) + "\n")


def _source() -> str:
    t = getattr(_local, "source", None) or os.environ.get("PYTEST_CURRENT_TEST")
    return t.rsplit(" (", 1)[0] if t else Path(sys.argv[0]).name


def export(out_dir: Path, module, d, tg_sample, max_steps, seed, opt, *,
           max_bytes: int = MAX_CASE_BYTES, max_tgs: int = MAX_THREADGROUPS,
           max_total_steps: int = MAX_STEPS, aliasing: bool = False) -> str:
    """Write the case of this launch to out_dir/<name>/ (unless it exists) and return name;
    Skip when it cannot be one (inputs or case over max_bytes; the first max_tgs threadgroups of
    the sample run; a run of more than max_total_steps instructions). aliasing: allocations may
    be views of part of an MTLBuffer or share its bytes (`sbase`, `store`), memory may hold
    pointers the host stored (`slots`) and textures may be bound (`textures`); the taint monitor
    models them, the Lean evaluator does not yet."""
    from air_ref import air_file
    from sem_ref.machine import Machine

    from airlean.hazard.bindings import _forms_pointers
    # resources (an encoder's useResource list: every indirect command buffer launch has one)
    # are reached only through pointers the kernel forms from data; without them they are not
    # part of the launch's meaning, and the case leaves them out. With aliasing, those a pointer
    # the host stored points into are the case's (`slots`); a pointer the kernel forms from
    # other data could reach the rest
    untargeted = len(d.pointer_targets()) < len(d.resources) if aliasing else bool(d.resources)
    if (not aliasing and d.pointer_fixups) or (untargeted and _forms_pointers(air_file(module), d.kernel)):
        raise Skip("stored pointers (resources, pointer fixups)")
    if 0 in d.threads_per_threadgroup or 0 in d.threads_per_grid():
        raise Skip("no threads")
    inb = (sum(max(b.alloc_length or 0, b.offset + b.length, len(b.data or b"")) for b in d.buffers)
           + sum(len(b.data) for b in d.bytes_args))
    if inb > max_bytes:
        raise Skip(f"inputs of {inb} bytes")
    air = module.text or Path(module.source_path).read_text()
    o = _opts(opt, max_total_steps=max_total_steps)
    tgs = list(itertools.islice(Machine(module, d, o, seed, max_steps).tg_list(tg_sample),
                                max_tgs))
    obs = _Obs()
    res = _run(module, d, tgs, seed, max_steps, o, obs)
    direct = _result(res, obs)
    if direct["status"] != "ok":
        raise Skip(f"interpreter: {direct['reason']}")
    if not res.threadgroups_run:
        raise Skip("no threadgroup ran")
    case = _case(module, d, obs, res, seed, max_steps, aliasing=aliasing)
    if module.text:
        case["parser"] = "parse_module"
    text = trim_air(air, d.kernel, set(module.functions) | set(module.static_inits or ()))
    witness = next((f["thread"] for f in direct["findings"] if f["thread"]), None)
    case["trace_thread"] = witness or [list(res.threadgroups_run[0]), [0, 0, 0]]
    out_dir.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=out_dir, prefix=".tmp-") as tmp:
        tmp = Path(tmp) / "case"
        _write(tmp, case, text, obs.files)
        replay = evaluate(tmp, max_total_steps)
        why = divergence(tmp, case, direct, {k: v for k, v in replay.items() if k != "trace"})
        if why:
            raise Skip(f"the case does not replay: {why}")
        case["expect"] = _store_expect(tmp, replay)
        size = sum(p.stat().st_size for p in tmp.iterdir()) + len(json.dumps(case))
        if size > max_bytes:
            raise Skip(f"case of {size} bytes")
        h = hashlib.sha256(json.dumps({k: v for k, v in case.items() if k != "source"},
                                      sort_keys=True).encode())
        for p in sorted(tmp.iterdir()):
            if p.name != "case.json":
                h.update(p.read_bytes())
        name = f"{re.sub(r'[^A-Za-z0-9_.-]', '_', d.kernel)[:48]}-{h.hexdigest()[:10]}"
        (tmp / "case.json").write_text(json.dumps(case, indent=1) + "\n")
        with contextlib.suppress(OSError):    # exists already: the same case from another run
            tmp.rename(out_dir / name)
    return name


def _case(module, d, obs, res, seed, max_steps, stored=False, aliasing=False, uninit=False) -> dict:
    """The case of the launch `obs` watched; its allocations' files, `(entry, bytes, states)`,
    in `obs.files`. `stored`: also stored pointers (the interpreter's, in the holders' bytes),
    views of one MTLBuffer and the textures' setup (`texture_args`): the Lean finder's case,
    which `leaneval` builds itself from the launch in production (lean/AIRLean/Rec/
    FinderCase.lean), pinned to this by tests/lean/test_lean_finder_case.py; an export's replay cannot
    rebuild them. `aliasing`: allocations of one MTLBuffer each
    with its bytes (`sbase`, `store`) and stored pointers in this run's encoding (`slots`; the
    taint monitor's cases: monitorcheck builds them itself from the launch in production,
    lean/AIRLean/Rec/Case.lean, which tests/lean/test_lean_case.py pins to this). `uninit`: bytes of
    state 0 are allowed (`uninit` runs: an access-set run of the inter-dispatch checker seeds
    them, `hazard.access`)."""
    M = obs.M
    allocs, obs.files = [], []
    shared = collections.Counter(a.store_id for a in obs.allocs)
    views_of, holders = _views(obs, made=not uninit) if stored else ({}, [])
    resources = {id(a) for a in getattr(M, "resource_allocs", {}).values()}
    for k, (a, (data, state)) in enumerate(zip(obs.allocs, obs.init)):
        extra = {}
        if data is None:
            allocs.append(_sparse(k, a, obs))
            continue
        if k in views_of:
            extra["view"] = list(views_of[k])
        elif any(h == k for h, _ in views_of.values()):
            pass                                # holds the bytes of views (`_views`)
        elif any(a.data is x.data and (not aliasing or x.store_id != a.store_id)
                 for x in obs.allocs if x is not a):
            raise Skip(f"{a.name}: shares its bytes with another allocation")
        elif len(a.data) != a.size or a.sbase:
            if not (stored or aliasing) or a.sbase + a.size > len(a.data):
                raise Skip(f"{a.name}: a view of part of its bytes (logical length or offset)")
            data, state = data[a.sbase:a.sbase + a.size], state[a.sbase:a.sbase + a.size]
        if id(a) in resources:
            extra["resource"] = True
        gen, stale, unset = _states(a.name, state, uninit)
        view = "view" in extra
        entry = {"id": k, "name": a.name, "kind": a.kind, "space": a.space, "size": a.size,
                 **({} if view else {"file": f"a{k}.bin"}),
                 "generated": [] if view else gen,
                 "stale": [] if view else stale,
                 **({"uninit": unset} if unset and not view else {}),
                 **({"abase": a.abase} if a.abase else {}),
                 # a view's offset in its MTLBuffer's bytes (`Alloc.sbase`)
                 **({"sbase": a.sbase} if aliasing and a.sbase else {}),
                 # the MTLBuffer, when another allocation is in it too (compile._addr_exact),
                 # or a stored pointer may point into it (the replay's buffer id)
                 **({"store": str(a.store_id)} if shared[a.store_id] > 1 or
                    (aliasing and a.kind == "buffer") else {}), **extra}
        allocs.append(entry)
        if not view:
            obs.files.append((entry, data, state))
    # the holders made for views no device view covers (`_views`), after every allocation
    for j, (data, ks) in enumerate(holders):
        a = obs.allocs[ks[0]]
        data, state = obs.init[ks[0]]       # the store's bytes after setup
        gen, stale, _unset = _states(a.name, state, False)
        entry = {**_holder(obs, len(obs.allocs) + j, data, ks), "generated": gen, "stale": stale}
        allocs.append(entry)
        obs.files.append((entry, data, state))
    ids = {id(a): k for k, a in enumerate(obs.allocs)}
    binds = []
    for idx, (a, b, wflag) in sorted(M.buffer_views.items()):
        whole = a.kind == "buffer" and bool(b.buffer_id) and b.logical_length is None
        binds.append({"index": idx, "kind": "buffer", "alloc": ids[id(a)], "whole": whole,
                      "offset": M.view_start.get(idx, 0), "length": b.length, "writable": wflag[0],
                      **({"extent": b.extent, "extent_src": b.extent_src} if b.extent else {})})
    for k, a in enumerate(obs.allocs):
        if a.kind == "bytes":
            binds.append({"index": a.index, "kind": "bytes", "alloc": k})
        elif a.kind == "absent":
            binds.append({"index": int(re.match(r"absent buffer\((\d+)\)", a.name).group(1)),
                          "kind": "absent", "alloc": k})
    binds += [{"index": i, "kind": "nil"} for i in d.nil_buffers if i not in M.buffer_views]
    if stored or aliasing:
        # (the taint monitor maps raw GPU addresses into the allocations the case holds)
        extra = {"gpu_addresses": [[lo, hi, ids[id(a)], start]
                                   for lo, hi, a, start in getattr(M, "ga_table", ())
                                   if stored or id(a) in ids],
                 "non_resident": [[lo, hi] for lo, hi, _ in getattr(M, "nonres", ())]}
    else:
        extra = {}
    if aliasing and d.pointer_fixups:
        extra.update(slots=_slots(M, d, obs.allocs), pointer_fixups=_jsonable(d.pointer_fixups))
    if not stored and (d.extra or {}).get("textures"):
        extra["textures"] = _jsonable(d.extra["textures"])
    return {**extra, "format": FORMAT, "source": _source(), "air": "kernel.ll", "kernel": d.kernel,
            "dispatch": d.dispatch_kind, "grid": list(d.grid),
            "threadgroup_size": list(d.threads_per_threadgroup),
            "threadgroups_per_grid": list(d.threadgroups_per_grid()),
            "threadgroups": [list(c) for c in res.threadgroups_run],
            "seed": seed, "max_steps_per_thread": max_steps,
            "options": {"ftz": M.ftz, **{k: getattr(M.opt, k) for k in OPTION_KEYS}},
            "function_constants": _jsonable({k: _nonfinite(e) for k, e in
                                             (d.function_constants or {}).items()}),
            "threadgroup_memory": {str(k): v for k, v in (d.threadgroup_memory or {}).items()},
            "allocs": allocs, "bindings": sorted(binds, key=lambda b: b["index"]),
            # the finder's textures as the setup made them (`LeanEval.setupTextures`)
            **({"texture_args": _textures(M, obs)} if stored and M.textures else {})}


def setup_facts(M, obs, made=True) -> dict:
    """What the messages of the Lean finder's findings and the access sets need of the setup
    `obs` watched (`leanstageb.Launch`): the allocations of the case, the bindings (index,
    allocation, offset of the binding in it, writable), the buffers not made resident, the
    notes, whether bytes were generated, whether the case pages or has views, and the
    threadgroup memory. leaneval reports them for a launch it sets up itself (`Rec.FinderCase`);
    this is the reference tests/lean/test_lean_finder_case.py pins them to."""
    ids = {id(a): k for k, a in enumerate(obs.allocs)}
    resources = {id(a) for a in getattr(M, "resource_allocs", {}).values()}
    views, holders = _views(obs, made=made)
    return {
        "allocs": [{"name": a.name, "size": a.size, "space": a.space, "kind": a.kind,
                    "abase": a.abase, "store": a.store_id if isinstance(a.store_id, str) else None,
                    "ext_in": list(a.ext_in) if a.ext_in else None, "ext_src": a.ext_src,
                    "resource": id(a) in resources, "sbase": a.sbase,
                    "view": list(views[k]) if k in views else None}
                   for k, a in enumerate(obs.allocs)]
                  + [{"name": (a := obs.allocs[ks[0]]).name, "size": len(data), "space": 1,
                      "kind": "buffer", "abase": a.abase - a.sbase,
                      "store": a.store_id if isinstance(a.store_id, str) else None,
                      "ext_in": None, "ext_src": None, "resource": False, "sbase": 0,
                      "view": None, "holder": True} for data, ks in holders],
        "bindings": [[idx, ids[id(a)], M.view_start.get(idx, 0), bool(w[0])]
                     for idx, (a, _b, w) in M.buffer_views.items()],
        "non_resident": [list(x) for x in getattr(M, "nonres", ())],
        "notes": list(M.res.notes), "generated": bool(M.generated),
        "paged": any(a.sparse is not None for a in obs.allocs),
        "views": bool(views),
        "tg": [[name, size] for _uid, size, name in M.tg_globals + M.tg_params]}


_TEX_KEYS = ("type", "pixel_format", "width", "height", "depth", "mipmap_levels", "array_length", "sample_count")


def _textures(M, obs) -> list:
    """The launch's textures as the interpreter's setup made them (`texture.setup`, `_place`), for
    the Lean finder (lean/AIRLean/Sem/Texture.lean, LeanEval.setupTextures): per texture
    argument its recorded entry and the case allocation span a 2D texture is made from."""
    kas = [ka for ka in M.kinfo.args if ka.kind == "texture"]
    if len(kas) != len(M.textures):
        raise Skip("textures: not one per texture argument")
    ids = {id(a): k for k, a in enumerate(obs.allocs)}
    out = []
    for ka, tex in zip(kas, M.textures):
        e = tex.e
        t = {"arg": ka.index, "name": tex.name, "bound": e is not None,
             "described": e is not None and "type" in e}
        for k in _TEX_KEYS:
            if e is not None and k in e:
                v = e[k]
                if v.__class__ is not int or v < 0:
                    raise Skip(f"{tex.name}: {k} {v!r}")
                t[k] = v
        t["back"] = None
        if tex.back is not None:
            a, o, bpr = tex.back
            k = ids.get(id(a))
            if k is None or a.sbase:
                raise Skip(f"{tex.name}: made from bytes the case does not hold")
            if bytes(obs.init[k][0][o:o + len(tex.snap)]) != tex.snap:
                raise Skip(f"{tex.name}: its bytes changed after it was made")
            t["back"] = {"alloc": k, "offset": o, "bytes_per_row": bpr}
        out.append(t)
    return out


def _views(obs, made=False) -> tuple:
    """Allocations that share one MTLBuffer's bytes (`Machine._link_views`: the MTLBuffer bound
    in the device and the constant space, or with logical lengths): (K -> [H, at] for each but
    their holder H, which holds the bytes, the view's from offset `at` on; the holders made).
    The holder is the one device view, from the MTLBuffer's first byte to its last (views of all
    of it may have its tensor extent, the store's): the
    interpreter records the accesses of the device views for race detection, in records the
    views share, which the finder mirrors only so. Else, with `made`, an allocation of the whole
    store made for the views (lean/AIRLean/Rec/Views.lean), case allocation len(obs.allocs) + j
    for the j-th of the holders made, `(data, views)`; skip otherwise."""
    groups = {}
    for k, a in enumerate(obs.allocs):
        groups.setdefault(id(a.data), []).append(k)
    out, holders = {}, []
    for ks in groups.values():
        if len(ks) < 2:
            continue
        vs = [obs.allocs[k] for k in ks]
        size = len(vs[0].data)
        dev = [k for k in ks if obs.allocs[k].space == 1]
        h = obs.allocs[dev[0]] if len(dev) == 1 else None
        inside = not any(a.sbase + a.size > size or a.ext_any or a.ext_in for a in vs)
        # views of the whole MTLBuffer with its tensor extent (`_storage_extent`: one per store)
        whole = all(not a.sbase and a.size == size and (a.ext_in, a.ext_any, a.ext_src) ==
                    (vs[0].ext_in, vs[0].ext_any, vs[0].ext_src) for a in vs)
        if h is not None and not h.sbase and h.size == size and (inside or whole):
            out.update({k: (dev[0], obs.allocs[k].sbase) for k in ks if k != dev[0]})
            continue
        if made and inside and _holdable(obs, vs):
            out.update({k: (len(obs.allocs) + len(holders), obs.allocs[k].sbase) for k in ks})
            holders.append((vs[0].data, ks))
            continue
        raise Skip(f"{vs[0].name}: views of one MTLBuffer other than one device view of all "
                   f"of it and views inside it without a tensor extent")
    return out, holders


def _holdable(obs, vs) -> bool:
    """`Rec.Views.holdable`: views a holder made for them can hold."""
    M = obs.M
    resources = {id(a) for a in getattr(M, "resource_allocs", {}).values()}
    return (all(a.sparse is None and a.kind == "buffer" and id(a) not in resources
                and a.sbase % 4 == 0 for a in vs)
            and not (M.d.pointer_fixups and _slots(M, M.d, obs.allocs)) and not M.textures)


def _holder(obs, k, data, ks) -> dict:
    """`Rec.Views.holderJson`: the holder made for views `ks` as case allocation `k`, with its
    race records (`Alloc.trk_w`, `trk_r` of its device views)."""
    M, a = obs.M, obs.allocs[ks[0]]
    w = any(obs.allocs[x].space == 1 for x in ks)
    r = w and any(wf[0] for v, _b, wf in M.buffer_views.values() if any(v is obs.allocs[x] for x in ks))
    return {"id": k, "name": a.name, "kind": "buffer", "space": 1, "size": len(data),
            "file": f"a{k}.bin", "holder": [w, r],
            **({"abase": a.abase - a.sbase} if a.abase != a.sbase else {}),
            **({"store": str(a.store_id)} if a.store_id is not None else {})}


def _pageable(a, M, allocs) -> bool:
    """Whether sparse buffer `a` can be a case's page fill (`_sparse`): a view of the whole
    store, without stored pointers, sharing its bytes with no other allocation."""
    sp = a.sparse
    return (sp is not None and not a.sbase and a.size == sp.size and (0, sp.size) in sp.gen
            and not M.d.pointer_fixups and not M.d.resources
            and not any(x.data is a.data for x in allocs if x is not a))


def _sparse(k, a, obs) -> dict:
    """Sparse buffer `a` (machine.Sparse) as case allocation `k`: how its pages are filled (Lean's
    Sem.Sparse fills them as Machine._fill_page does), its snapshot windows as files (obs.files),
    and how many pages the interpreter may fill (`max_buffer_bytes` less the dense buffers and
    the pages of the sparse ones the case holds in full, two bytes per byte)."""
    from sem_ref import machine
    sp, M = a.sparse, obs.M
    windows = []
    for j, (off, snap, st) in enumerate(sp.windows):
        windows.append({"offset": off, "state": st, "file": f"a{k}w{j}.bin"})
        obs.files.append((windows[-1], bytes(snap), None))
    return {"id": k, "name": a.name, "kind": a.kind, "space": a.space, "size": a.size,
            "generated": [], "stale": [], **({"abase": a.abase} if a.abase else {}),
            "sparse": {"page": machine.PAGE, "seed": f"{M.seed}:{sp.key}:",
                       "type_name": sp.type_name or "", "type_size": sp.type_size,
                       "fill": M.fill or "", "gen": [list(g) for g in sp.gen], "windows": windows,
                       "ext": list(sp.ext) if sp.ext is not None else None,
                       "limit": max(0, M.opt.max_buffer_bytes - M.dense_bytes - M.sparse_bytes)
                       // (2 * machine.PAGE)}}


def _slots(M, d, allocs) -> list:
    """`[holder, offset, target, target offset, host]` (allocations of the case) of each pointer
    the setup stored (the pointer fixups `Machine._setup_pointer_targets` applied), read back from
    the holder's bytes; `host`, the 8 bytes the host stored there as a little-endian number, when
    the recording has them. An 8-byte integer holder keeps the GPU address: no slot."""
    from sem_ref.machine import applied_fixups
    from sem_ref.state import PTR_CENTER, PTR_SHIFT, RAW_UIDS
    ids = {id(a): k for k, a in enumerate(allocs)}
    held = {a.index: a for a in allocs if a.kind == "bytes"}
    out = []
    for f, how in applied_fixups(d.pointer_fixups, M.holder_types):
        if how == "raw":
            continue        # the GPU address, which `Machine.ga_table` follows (`gpu_addresses`)
        idx, off = int(f["index"]), int(f["offset"])
        if f.get("in") == "bytes":
            ha, pos = held.get(idx), off
        else:
            v = M.buffer_views.get(idx)
            ha, pos = (v[0] if v else None), M.view_start.get(idx, 0) + off
        if ha is None or pos < 0 or pos + 8 > len(ha.data):
            continue
        x = int.from_bytes(ha.data[pos:pos + 8], "little")
        uid = x >> PTR_SHIFT
        if uid < RAW_UIDS:
            continue                    # not applied: a raw GPU address
        t = M.allocs[uid] if uid < len(M.allocs) else None
        if id(ha) not in ids or id(t) not in ids:
            raise Skip("a stored pointer in or into memory the case does not hold")
        src = (d.bytes_args if f.get("in") == "bytes" else d.buffers)
        rec = next((b.data for b in src if b.index == idx), None)
        host = [int.from_bytes(rec[off:off + 8], "little")] if rec and 0 <= off <= len(rec) - 8 else []
        out.append([ids[id(ha)], pos - ha.sbase, ids[id(t)], x - (uid << PTR_SHIFT) - PTR_CENTER, *host])
    return out


def _nonfinite(e):
    """A function-constant entry with inf and NaN as the recorder's strings (JSON has none)."""
    def f(v):
        if isinstance(v, float) and (v != v or v in (float("inf"), float("-inf"))):
            return "nan" if v != v else ("inf" if v > 0 else "-inf")
        return v
    if isinstance(e, dict) and "value" in e:
        v = e["value"]
        return {**e, "value": [f(x) for x in v] if isinstance(v, list) else f(v)}
    return e


def _states(name, state, uninit=False) -> tuple:
    """The runs of generated (2), stale (4) and, with `uninit`, uninitialised (0) bytes of an
    allocation's states after setup; Skip unless every state is one of those or 1. One NumPy
    pass per state value, no copy of a large buffer."""
    import numpy as np
    v = np.frombuffer(state, np.uint8)
    one = int(np.count_nonzero(v == 1))
    if one == len(v):
        return [], [], []
    masks = [v == 2, v == 4] + ([v == 0] if uninit else [])
    if one + sum(int(np.count_nonzero(m)) for m in masks) != len(v):
        bad = set(bytes(state).translate(None, bytes([1, 2, 4] + [0] * uninit)))
        raise Skip(f"{name}: byte states {sorted(bad)} after setup")
    runs = [np.flatnonzero(np.diff(m.astype(np.int8), prepend=0, append=0)).reshape(-1, 2).tolist()
            for m in masks]
    return tuple(runs + [[]] * (3 - len(runs)))


def _write(tmp: Path, case: dict, text: str, allocs) -> None:
    tmp.mkdir(parents=True)
    (tmp / "kernel.ll").write_text(text)
    for a, data, _ in allocs:
        (tmp / a["file"]).write_bytes(data)
    (tmp / "case.json").write_text(json.dumps(case) + "\n")


def _store_expect(tmp: Path, r: dict) -> dict:
    e = {k: v for k, v in r.items() if k not in ("memory", "trace")}
    e["memory"] = {}
    for k, data in r["memory"].items():
        (tmp / f"out{k}.bin").write_bytes(data)
        e["memory"][k] = f"out{k}.bin"
    if "trace" in r:
        (tmp / "trace.json").write_text(json.dumps(r["trace"], separators=(",", ":")) + "\n")
        e["trace"] = "trace.json"
    return e


# --------------------------------------------------------------------------- reading cases

def load_case(path) -> dict:
    return json.loads((Path(path) / "case.json").read_text())


def _dispatch(case: dict, path: Path) -> Dispatch:
    """The launch whose setup gives the case's allocations (their bytes are then loaded)."""
    bufs, byts, nil = [], [], []
    # the recorded GPU addresses of whole MTLBuffers, which `Machine.ga_table` follows
    ga = {k: lo for lo, _hi, k, start in case.get("gpu_addresses", []) if start == 0}
    for b in case["bindings"]:
        if b["kind"] == "buffer":
            a = case["allocs"][b["alloc"]]
            w = b["whole"]
            # a view with a logical length: the same MTLBuffer (offset `abase`) as the others
            view = not w and ("store" in a or "sbase" in a or a["size"] != b["length"])
            store = a.get("store", f"a{a['id']}")
            bufs.append(BufferBinding(index=b["index"], length=b["length"],
                                      offset=b["offset"] if w else a.get("abase", 0) if view else 0,
                                      buffer_id=store if w or view else "",
                                      alloc_length=a["size"] if w else None,
                                      logical_length=a["size"] if view else None,
                                      extent=b.get("extent"), extent_src=b.get("extent_src"),
                                      gpu_address=ga[b["alloc"]] + b["offset"] if w and b["alloc"] in ga else None))
        elif b["kind"] == "bytes":
            byts.append(BytesBinding(index=b["index"],
                                     data=(path / case["allocs"][b["alloc"]]["file"]).read_bytes()))
        elif b["kind"] == "nil":
            nil.append(b["index"])
    # the MTLBuffers stored pointers point into that no binding binds (`resource <id>`)
    res = [BufferBinding(index=-1, length=a["size"], buffer_id=a["store"], alloc_length=a["size"],
                         gpu_address=ga.get(a["id"]))
           for a in case["allocs"] if a["name"].startswith("resource ")]
    return Dispatch(kernel=case["kernel"], dispatch_kind=case["dispatch"], grid=tuple(case["grid"]),
                    threads_per_threadgroup=tuple(case["threadgroup_size"]),
                    threadgroup_memory=dict(case["threadgroup_memory"]), buffers=bufs,
                    bytes_args=byts, nil_buffers=nil, resources=res,
                    pointer_fixups=case.get("pointer_fixups", []),
                    extra={"textures": case["textures"]} if "textures" in case else {},
                    function_constants={k: _finite_or_not(e)
                                        for k, e in case["function_constants"].items()})


def _memory(case: dict, path: Path) -> list:
    out = []
    for a in case["allocs"]:
        data = (path / a["file"]).read_bytes()
        state = bytearray([1]) * len(data)
        for s, key in ((2, "generated"), (4, "stale")):
            for lo, hi in a[key]:
                state[lo:hi] = bytes([s]) * (hi - lo)
        out.append((a["name"], data, state))
    return out


def evaluate(path, max_total_steps: int = MAX_STEPS) -> dict:
    """Run the Python interpreter on a case (the `eval` evaluator); memory as bytes."""
    from air_ref.parse import load_kernel, parse_module

    from airlean.engine.runopts import SemOptions
    path = Path(path)
    case = load_case(path)
    if case.get("parser") == "parse_module":
        module = parse_module((path / case["air"]).read_text(), case["air"])
    else:
        module = load_kernel(str(path / case["air"]), case["kernel"], use_cache=False)
    o = case["options"]
    opt = _opts(SemOptions(), **{k: o[k] for k in OPTION_KEYS}, ftz=o["ftz"],
                max_total_steps=max_total_steps)
    obs = _Obs(_memory(case, path), case.get("trace_thread"))
    res = _run(module, _dispatch(case, path), case["threadgroups"], case["seed"],
               case["max_steps_per_thread"], opt, obs)
    return _result(res, obs)


def expected(path) -> dict:
    """The case's recorded results (the `stub` evaluator); memory as bytes."""
    path = Path(path)
    e = dict(load_case(path)["expect"])
    e["memory"] = {k: (path / f).read_bytes() for k, f in e["memory"].items()}
    if "trace" in e:
        e["trace"] = json.loads((path / e["trace"]).read_text())
    return e


# --------------------------------------------------------------------------- comparing

def divergence(path, case: dict, want: dict, got: dict):
    """The first difference between a case's recorded results `want` and an evaluator's `got`
    (memory as bytes), as text; None when they agree on every field `got` has."""
    path = Path(path)
    if got.get("status") == "unsupported" and "fault" in got:
        return _fault_divergence(want, got["fault"])
    if got.get("status") != "ok":
        return f"status {got.get('status')!r}: {got.get('reason', '')}"
    for key in FIELDS:
        if key not in got:
            continue
        w, g = want.get(key), got[key]
        if key == "memory":
            why = _memory_divergence(path, case, w, g)
        elif key == "findings":
            why = _list_divergence([_finding_text(x) for x in w], [_finding_text(x) for x in g])
        elif key == "steps":
            why = None if w == g else f"python {w} evaluator {g}"
        else:
            k, why = _seq_divergence(w, g)
            if k is not None and key == "steps_per_threadgroup":
                why += f" (threadgroup {want['threadgroups'][k]})"
        if why:
            return f"{key}: {why}"
    return None


def _finding_text(f: dict) -> str:
    """A finding as compared: its FINDING_KEYS (an evaluator may add more, e.g. for messages)."""
    return json.dumps({k: f.get(k) for k in FINDING_KEYS}, sort_keys=True)


def _seq_divergence(w: list, g: list):
    """(index, text) of the first differing entry; (None, text) when one list is a prefix of
    the other; (None, None) when they are equal."""
    k = next((k for k, (a, b) in enumerate(zip(w, g)) if a != b), None)
    if k is not None:
        return k, f"entry {k}: python {w[k]} evaluator {g[k]}"
    if len(w) != len(g):
        return None, f"{len(w)} entries in python, {len(g)} in the evaluator"
    return None, None


def _list_divergence(w: list, g: list):
    miss = [x for x in w if x not in g]
    extra = [x for x in g if x not in w]
    if miss:
        return f"missing {miss[0]}" + (f" (+{len(miss) - 1} more)" if len(miss) > 1 else "")
    if extra:
        return f"extra {extra[0]}" + (f" (+{len(extra) - 1} more)" if len(extra) > 1 else "")
    return None


# A fault an evaluator stopped at -> the interpreter's finding kinds that report it, and whether
# at the same line (poison is reported where it is made, the fault is where it is used).
FAULT_FINDINGS = {
    "oob-read": (("oob-read",), True), "oob-write": (("oob-write",), True),
    "div-by-zero": (("div-by-zero",), True), "uninit-read": (("uninit-read",), False),
    "poison-use": (("undef-use", "int-overflow", "uninit-read", "inactive-lane-read",
                    "oob-tensor"), False),
    "nonterminating": (("nonterminating", "infinite-loop"), False)}


def _fault_divergence(want: dict, fault: dict):
    """None when the interpreter reports the fault an evaluator stopped at (the run after it is
    not compared), else the text."""
    kinds, same_line = FAULT_FINDINGS.get(fault.get("kind"), ((), True))
    if any(f["kind"] in kinds and (not same_line or f["line"] == fault.get("line"))
           for f in want.get("findings", [])):
        return None
    return f"fault: the evaluator stopped at {fault.get('kind')} on line {fault.get('line')}" \
        " where python reports none"


def _memory_divergence(path, case, w: dict, g: dict):
    for a in case["allocs"]:
        k = str(a["id"])
        if k not in w and k not in g:
            continue
        init = None
        if k not in w or k not in g:
            init = (path / a["file"]).read_bytes()
        x, y = w.get(k, init), g.get(k, init)
        if x != y:
            if len(x) != len(y):
                return f"a{k} ({a['name']}): {len(x)} bytes in python, {len(y)} in the evaluator"
            i = next(i for i in range(len(x)) if x[i] != y[i])
            return (f"a{k} ({a['name']}) byte {i}: python {x[i:i + 8].hex()} evaluator "
                    f"{y[i:i + 8].hex()}")
    return None


def to_json(r: dict) -> dict:
    return {**r, "memory": {k: v.hex() for k, v in r.get("memory", {}).items()}} if "memory" in r else r


def from_json(r: dict) -> dict:
    return {**r, "memory": {k: bytes.fromhex(v) for k, v in r["memory"].items()}} if "memory" in r else r


ARCHIVE = Path(__file__).resolve().parent / "data" / "leandiff.tar.gz"
_UNPACKED: dict[Path, Path] = {}


def _cache_root() -> Path:
    base = Path(os.environ.get("AIRLEAN_OUT") or (REPO / "out")) / "cache"
    try:
        base.mkdir(parents=True, exist_ok=True)
        return base
    except OSError:
        return Path(tempfile.gettempdir())


def _ready_matches(dest: Path) -> bool:
    marker = dest / ".ready"
    if not marker.is_file():
        return False
    try:
        want = int(marker.read_text(encoding="utf-8").strip())
    except ValueError:
        return False
    return want > 0 and sum(1 for _ in dest.glob("*/case.json")) == want


def unpack_archive(archive: Path = ARCHIVE) -> Path:
    """Unpack a `leandiff.tar.gz` archive once per content SHA-256 into a shared cache directory
    (atomic across parallel pytest-xdist workers, outside $TMPDIR so macOS dirhelper cannot
    purge mtime=1970 archive entries while leaving `.ready` behind)."""
    archive = Path(archive).resolve()
    cached = _UNPACKED.get(archive)
    if cached is not None and _ready_matches(cached):
        return cached
    digest = hashlib.sha256(archive.read_bytes()).hexdigest()[:16]
    root = _cache_root()
    dest = root / f"airlean-leandiff-{digest}"
    if not _ready_matches(dest):
        tmp = root / f"airlean-leandiff-{digest}.tmp-{os.getpid()}-{threading.get_ident()}"
        if tmp.exists():
            shutil.rmtree(tmp, ignore_errors=True)
        tmp.mkdir(parents=True, exist_ok=True)
        try:
            with tarfile.open(archive, "r:gz") as tf:
                tf.extractall(tmp, filter="data")
            n_cases = sum(1 for _ in tmp.glob("*/case.json"))
            (tmp / ".ready").write_text(f"{n_cases}\n", encoding="utf-8")
            try:
                os.replace(tmp, dest)
            except OSError:
                # Another xdist worker finished concurrently or dest was stale/partial
                if not _ready_matches(dest):
                    shutil.copytree(tmp, dest, dirs_exist_ok=True)
                    (dest / ".ready").write_text(f"{n_cases}\n", encoding="utf-8")
        finally:
            if tmp.exists():
                shutil.rmtree(tmp, ignore_errors=True)
    _UNPACKED[archive] = dest
    return dest


def corpus_dir() -> Path:
    """Path to the committed `leandiff` case directory (unpacked transparently from
    `tests/data/leandiff.tar.gz.tar.gz`, or using `tests/data/leandiff.tar.gz/` directly if present)."""
    plain = ARCHIVE.with_suffix("").with_suffix("")
    if plain.is_dir() and any(plain.iterdir()):
        return plain
    return unpack_archive(ARCHIVE)


def case_dirs(paths) -> list:
    out = []
    for p in map(Path, paths):
        if p.is_file() and p.name.endswith(".tar.gz"):
            p = unpack_archive(p)
        elif not p.exists() and Path(f"{p}.tar.gz").is_file():
            p = unpack_archive(Path(f"{p}.tar.gz"))
        out += [p] if (p / "case.json").exists() else sorted(
            c.parent for c in p.rglob("case.json") if ".tmp-" not in str(c.relative_to(p)))
    return out


def results(exe: str, cases: list, timeout: float = 3600):
    """Run evaluator `exe` (a command line) once on `cases`; yield (case, result, divergence)
    for each, the divergence None when the result agrees."""
    p = subprocess.Popen(shlex.split(exe), stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)

    def feed():
        with contextlib.suppress(BrokenPipeError):
            for c in cases:
                p.stdin.write(f"{c}\n")
            p.stdin.close()
    threading.Thread(target=feed, daemon=True).start()
    timer = threading.Timer(timeout, p.kill)
    timer.start()
    try:
        for c in cases:
            line = p.stdout.readline()
            if not line:
                yield c, {"status": "error"}, "no result (the evaluator stopped)"
                continue
            try:
                got = from_json(json.loads(line))
                yield c, got, divergence(c, load_case(c), expected(c), got)
            except (ValueError, KeyError, TypeError, OSError) as e:
                yield c, {"status": "error"}, f"bad result: {type(e).__name__}: {e}"
    finally:
        timer.cancel()
        if p.poll() is None:
            with contextlib.suppress(OSError):
                p.kill()
        with contextlib.suppress(OSError):
            p.wait(timeout=10)
        for pipe in (p.stdout, p.stdin):
            if pipe is not None:
                with contextlib.suppress(OSError, ValueError):
                    pipe.close()


def compare(exe: str, paths, timeout: float = 3600, out=sys.stdout) -> int:
    """Print the first divergence of evaluator `exe` from the recorded results of each case
    under `paths`; 0 when every case agrees or is unsupported, 1 otherwise."""
    cases = case_dirs(paths)
    counts = {"agree": 0, "diverge": 0, "inexact": 0, "unsupported": 0, "error": 0}
    fields = dict.fromkeys(FIELDS, 0)
    nfind = undecided = 0
    for c, got, why in results(exe, cases, timeout):
        st = got.get("status")
        nfind += len(got.get("findings") or ())
        undecided += st == "ok" and "findings_unsupported" in got
        if st == "unsupported" and (why is None or "fault" not in got):
            counts["unsupported"] += 1
            continue
        for k in FIELDS:
            fields[k] += k in got
        if why is None:
            counts["agree"] += 1
        elif st == "ok" and got.get("inexact") and not why.startswith("findings"):
            # the evaluator's run is one of several the semantics allows (an undef it chose, an
            # approximate float result, ...): a difference is not a disagreement
            counts["inexact"] += 1
            print(f"{c}: inexact ({', '.join(got['inexact'])}): {why}", file=out)
        else:
            counts["diverge" if st in ("ok", "unsupported") else "error"] += 1
            print(f"{c}: {why}", file=out)
    print(f"{len(cases)} cases: " + ", ".join(f"{v} {k}" for k, v in counts.items())
          + "; compared fields: " + (", ".join(f"{k} {v}" for k, v in fields.items() if v)
                                     or "none")
          + (f"; {nfind} findings, findings not decided in {undecided}"
             if fields["findings"] or undecided else ""), file=out)
    return 1 if counts["diverge"] or counts["error"] else 0


def serve(fn) -> None:
    """The evaluator protocol for a Python function: case paths on stdin, one JSON line each."""
    for line in sys.stdin:
        path = line.strip()
        if not path:
            continue
        try:
            r = to_json(fn(path))
        except Exception as e:   # noqa: BLE001
            r = {"status": "error", "reason": f"{type(e).__name__}: {e}"}
        print(json.dumps({"case": path, **r}), flush=True)


# --------------------------------------------------------------------------- corpus

def collect(out: Path, tests: bool = True, airsmith: int = 0, pytest_args=()) -> None:
    """Export the tests' and airsmith's launches into out, then replay every case under out
    (also those exported by other runs, e.g. the GPU gate) in a fresh interpreter, drop those
    that differ, and print what is there and why launches were not exported."""
    out.mkdir(parents=True, exist_ok=True)
    env = {**os.environ, ENV: str(out.resolve()), "PYTHONPATH": str(REPO)}
    if tests:
        files = [f for f in TEST_FILES if (REPO / f).exists()]
        subprocess.run([sys.executable, "-m", "pytest", "-q", "-p", "no:cacheprovider", "-m",
                        "not gpu and not corpus and not slow", *files, "--deselect", GC_TEST,
                        *pytest_args],
                       cwd=REPO, env=env, timeout=120)
    if airsmith:
        _airsmith(out, airsmith)
    for c, _, why in results(f"{sys.executable} {Path(__file__).resolve()} eval", case_dirs([out])):
        if why:     # e.g. a test that monkeypatched the interpreter while the case was exported
            shutil.rmtree(c)
            _log(c.parent, {"kernel": c.name, "skipped": f"a fresh replay differs: {why}"})
    _summary(out)


def _airsmith(out: Path, n: int) -> None:
    """Export airsmith programs 0..n-1 in each generator mode, every threadgroup (as its stage-B
    oracle runs them)."""
    sys.path.insert(0, str(REPO / "tests"))
    import airsmith
    from air_ref.parse import load_kernel

    from airlean.air.compile import compile_metal
    from airlean.engine.runopts import SemOptions
    with tempfile.TemporaryDirectory() as tmp:
        for seed in range(n):
            for mode in ("plain", "ext", "wide", "more"):
                p = airsmith.generate(seed, **({} if mode == "plain" else {mode: True}))
                ll = compile_metal(text=p.src, out_dir=tmp)
                _local.source = f"airsmith seed {seed} {mode}"
                capture(out, load_kernel(str(ll), "k", use_cache=False), airsmith.dispatch(p),
                        "all", 2_000_000, 0, SemOptions())
    _local.source = None


def _summary(out: Path) -> None:
    rows = [json.loads(x) for log in out.rglob("log.jsonl") for x in log.read_text().splitlines()]
    why = {}
    for r in rows:
        if "case" not in r:
            k = r.get("skipped") or r.get("error")
            k = re.sub(r"\d+", "N", k.split(":")[0] if "error" in r else k)[:90]
            why[k] = why.get(k, 0) + 1
    n = len(case_dirs([out]))
    size = sum(p.stat().st_size for p in out.rglob("*") if p.is_file())
    print(f"{n} cases, {size >> 10} KiB in {out}; {len(rows)} launches seen")
    for k, v in sorted(why.items(), key=lambda kv: -kv[1]):
        print(f"  {v:5d} not exported: {k}")


def subset(src: Path, dst: Path, budget: int, max_case: int) -> None:
    """Copy small cases (at most max_case bytes) from src to dst within `budget` bytes: one per
    kernel and AIR, taken in turn from each source (test file, airsmith mode), smallest first."""
    groups = {}
    for c in case_dirs([src]):
        case = load_case(c)
        m = re.match(r"airsmith seed \d+ (\w+)", case["source"])
        g = f"airsmith {m.group(1)}" if m else case["source"].split("::")[0]
        if any(HOME in p.read_bytes() for p in c.iterdir()):
            continue            # a path of this machine (e.g. in a string constant)
        groups.setdefault(g, []).append((sum(p.stat().st_size for p in c.iterdir()), str(c), c,
                                         case["kernel"], (c / case["air"]).read_bytes()))
    queues = [sorted(v) for _, v in sorted(groups.items())]
    total, seen, n = 0, set(), 0
    while any(queues):
        for q in queues:
            while q:
                size, _, c, kernel, air = q.pop(0)
                if (kernel, air) in seen or size > max_case or total + size > budget:
                    continue
                seen.add((kernel, air))
                total += size
                shutil.copytree(c, dst / c.name, dirs_exist_ok=True)
                n += 1
                break
    print(f"{n} cases, {total >> 10} KiB in {dst}")


def refresh(paths) -> None:
    """Record the interpreter's current results in the cases under `paths`."""
    for c in case_dirs(paths):
        case = load_case(c)
        r = evaluate(c)
        if r["status"] != "ok":
            raise SystemExit(f"{c}: {r['reason']}")
        for p in list(c.glob("out*.bin")) + list(c.glob("trace.json")):
            p.unlink()
        case["expect"] = _store_expect(c, r)
        (c / "case.json").write_text(json.dumps(case, indent=1) + "\n")


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(prog="python tests/leandiff.py", description=__doc__.split("\n\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    c = sub.add_parser("collect", help="export the corpus (tests, airsmith) into --out")
    c.add_argument("--out", type=Path, default=OUT / "leandiff")
    c.add_argument("--no-tests", action="store_true", help="skip the pytest files (TEST_FILES)")
    c.add_argument("--airsmith", type=int, default=0, metavar="N", help="also airsmith seeds 0..N-1")
    c.add_argument("pytest_args", nargs="*", help="more pytest arguments (after --)")
    s = sub.add_parser("subset", help="copy small cases, one per kernel, up to a byte budget")
    s.add_argument("src", type=Path)
    s.add_argument("dst", type=Path)
    s.add_argument("--budget", type=int, default=700_000, help="bytes in all (default 700000)")
    s.add_argument("--max-case", type=int, default=24_000, help="bytes per case (default 24000)")
    m = sub.add_parser("compare", help="run an evaluator on cases and print the first divergences")
    m.add_argument("--exe", required=True, help="evaluator command line (docs/developer.md#differential-tests-of-the-lean-evaluator)")
    m.add_argument("--timeout", type=float, default=3600)
    m.add_argument("cases", nargs="+", help="case directories or directories holding cases")
    r = sub.add_parser("refresh", help="record the interpreter's current results in cases")
    r.add_argument("cases", nargs="+")
    e = sub.add_parser("eval", help="evaluator: the Python interpreter")
    e.add_argument("--no-steps", action="store_true",
                   help="leave the step counts out (compare then does not check them)")
    sub.add_parser("stub", help="evaluator: the recorded results")
    a = ap.parse_args(argv)
    if a.cmd == "collect":
        collect(a.out, not a.no_tests, a.airsmith, a.pytest_args)
    elif a.cmd == "subset":
        subset(a.src, a.dst, a.budget, a.max_case)
    elif a.cmd == "refresh":
        refresh(a.cases)
    elif a.cmd == "compare":
        return compare(a.exe, a.cases, a.timeout)
    elif a.cmd == "eval" and a.no_steps:
        serve(lambda p: {k: v for k, v in evaluate(p).items() if k not in STEP_FIELDS})
    else:
        serve(evaluate if a.cmd == "eval" else expected)
    return 0


if __name__ == "__main__":
    sys.exit(main())
