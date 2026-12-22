"""`airlean export REC --seq N`: a standalone, redacted repro bundle of one recorded launch.
docs/usage.md, "Repro bundles".

The bundle:
  run.py       replays the launch with PyObjC alone (a copy of airlean/report/bundle_run.py) and
               follows the repro exit contract: 1 reproduced, 0 not reproduced, 2 cannot run
  launch.json  the kernel, its code, the launch geometry, the bytes arguments, the buffers and
               their bindings, the checks run.py runs, and what the export saw
  kernel.metal or kernel.metallib (one function). Apple code is never bundled: an Apple
               bundle names the system library it loads and the macOS build instead
  buffers/     the input bytes the symptoms need; a buffer without a file starts as zeros
  README.md    what the bundle shows and how to run it

How it is made:
  1. The launch's inputs must be exact: the recorded snapshots, or stage A's chained replay,
     and the bytes before the offset of a buffer bound at one (unknown_prefix).
  2. Its symptoms: what run.py sees on the bundle with every input (GPU), plus the interpreter's
     CONFIRMED and DEFINITE findings on the same launch (stage B; not for Apple code).
  3. Redaction: each buffer in turn is replaced by zeros, and stays so only if the symptoms stay
     exactly the same: none lost and none new.
  4. Minimisation: the grid is halved along each axis while the symptoms stay the same. The
     recorded grid stays in launch.json (`run.py --recorded`).
So every claim of the bundle was observed again on the bundle as written.
"""
from __future__ import annotations

import base64
import json
import plistlib
import re
import shutil
import subprocess
import sys
from collections import Counter
from dataclasses import dataclass, field
from pathlib import Path

from airlean.dispatch import CONFIRMED, DEFINITE, BufferBinding, Dispatch
from airlean.errors import ToolError, UsageError

RUN = Path(__file__).parent / "bundle_run.py"
MAX_STEPS = 16              # run.py runs the minimiser may spend
SEM_TIME_LIMIT = 60.0       # interpreter seconds per run of the launch
RUN_TIMEOUT = 1800          # seconds for one run.py --observe
APPLE_FRAMEWORKS = ("MetalPerformanceShaders", "MetalPerformanceShadersGraph")


@dataclass
class Bundle:
    d: Dispatch                 # the recorded launch, its inputs exact
    code: dict                  # launch.json "code"
    code_file: object           # code["file"]: its text (str), or a file to copy (Path)
    ll: Path | None          # the launch's AIR, for the interpreter (None: not analysed)
    allocs: dict                # buffer name -> the bytes of the whole MTLBuffer
    bindings: list              # launch.json "bindings"
    grid: tuple
    checks: list
    environment: dict
    resources: list = field(default_factory=list)
    pointer_fixups: list = field(default_factory=list)
    redacted: set = field(default_factory=set)

    def data(self, name: str) -> bytes:
        return bytes(len(self.allocs[name])) if name in self.redacted else self.allocs[name]


class _OneLL:
    """pipeline.AirIndex with one AIR file for every kernel."""

    def __init__(self, ll):
        self.ll = Path(ll)

    def find(self, _kernel):
        return self.ll


# --------------------------------------------------------------------------- the launch

def launch(ds: list, seq: int, pid: int | None) -> Dispatch:
    hits = [d for d in ds if d.seq == seq and (pid is None or d.pid == pid)]
    if not hits:
        some = ", ".join(f"{d.seq} {d.kernel}" for d in ds[:10]) + (", ..." if len(ds) > 10 else "")
        raise UsageError(f"no launch with seq {seq}" + (f" in process {pid}" if pid is not None else "")
                         + f" (launches: {some or 'none'})")
    if len(hits) > 1:
        raise UsageError(f"{len(hits)} launches have seq {seq}; choose one with --pid "
                         f"({', '.join(str(d.pid) for d in hits)})")
    return hits[0]


def _safe_name(kernel: str, limit: int = 60) -> str:
    return re.sub(r"[^\w.-]", "_", str(kernel))[:limit] or "kernel"


def _has_atomics(ll) -> bool:
    if ll is None:
        return True
    from airlean.lean import verdict
    return verdict.decide("the atomics of the kernel's AIR", {"op": "atomics", "ll": str(ll)})["atomics"] is not False


def exact_inputs(ds: list, full, d: Dispatch, rec) -> Dispatch:
    """`d` with every input exact: its snapshots, or the bytes stage A's chained replay gives
    them (GPU); ToolError when some input stays unknown. ds: the recording's dispatches without
    snapshots, full(x): x with them (airlean.record.reader.read_without_snapshots)."""
    from airlean.analyze import _inputs_exact, chain_sources, recording_events
    if _inputs_exact(d):
        return d
    from airlean.gpu.check import check_dispatches, with_reconstructed_inputs
    chain = [d if x.key() == d.key() else full(x) for x in chain_sources(ds, {d.key()})]
    res = check_dispatches(chain, validate=False, workers=1, events=recording_events(rec),
                           only={d.key()})
    chk = next((r for r in res if r.dispatch.key() == d.key()), None)
    d2 = with_reconstructed_inputs(d, chk) if chk is not None else d
    if not _inputs_exact(d2):
        unknown = [b.index for b in d2.buffers if not b.exact()]
        raise ToolError(f"the inputs of launch {d.seq} ({d.kernel}) are not known exactly "
                        f"(buffers {unknown}): a bundle would replay other data than the program had")
    return d2


def unknown_prefix(d: Dispatch) -> list:
    """Indexes of the buffers whose MTLBuffer has bytes before every binding's offset that no
    valid snapshot holds (data_before is not kept past the snapshot cap, and an earlier launch
    may have changed it): a bundle would have zeros there. Read before any chained replay."""
    groups: dict = {}
    for b in d.buffers:
        groups.setdefault(b.buffer_id or f"#{b.index}", []).append(b)
    out = []
    for bs in groups.values():
        start = min(b.offset for b in bs)
        if start and not any(b.data_valid and len(b.data_before or b"") >= start for b in bs):
            out.append(min(b.index for b in bs))
    return sorted(out)


def compile_options(opts: dict) -> dict:
    """The MTLCompileOptions run.py sets, languageVersion as MTLLanguageVersion."""
    out = {k: opts[k] for k in ("mathMode", "fastMathEnabled", "mathFloatingPointFunctions",
                                "preprocessorMacros") if opts.get(k) is not None}
    lv = opts.get("languageVersion")
    if isinstance(lv, str) and lv.replace(".", "").isdigit():
        maj, mnr = (lv.split(".") + ["0"])[:2]
        lv = (int(maj) << 16) | int(mnr)
    if isinstance(lv, int) and lv:
        out["languageVersion"] = lv
    return out


def code_of(d: Dispatch, air) -> tuple:
    """(launch.json "code", the file to copy, the AIR for the interpreter) of launch `d`; `air`:
    an .ll to use instead of the code the recording names."""
    from airlean.engine.pipeline import apple_origin, ll_for_dispatch
    why = apple_origin(d)
    if why:
        lib = d.library_path or ""
        if not (lib.startswith("/System/") and Path(lib).is_file()):
            raise ToolError(f"launch {d.seq} runs Apple code ({why}) that is not a file under "
                            f"/System/: a bundle cannot load it")
        return {"kind": "system", "path": lib}, None, None
    if d.source and not air:
        from airlean.air.compile import without_line_markers
        ll, how = ll_for_dispatch(d, None)
        return ({"kind": "source", "file": "kernel.metal",
                 "compile_options": compile_options(d.compile_options or {})},
                without_line_markers(d.source), ll)
    if air:
        ll = Path(air)
    else:
        ll, how = ll_for_dispatch(d, None)
        if ll is None:
            raise ToolError(f"no AIR for {d.kernel}: {how}")
    from airlean.gpu.runner import assemble_ll
    return {"kind": "metallib", "file": "kernel.metallib"}, assemble_ll(ll), Path(ll)


def allocations(d: Dispatch) -> tuple:
    """(buffer name -> bytes of the whole MTLBuffer, bindings) of `d`: one buffer per
    recorded MTLBuffer, so bindings that share one still share it."""
    groups: dict = {}
    for b in sorted(d.buffers, key=lambda b: b.index):
        groups.setdefault(b.buffer_id or f"#{b.index}", []).append(b)
    allocs, bindings = {}, []
    for bs in groups.values():
        name = f"b{bs[0].index}"
        data = bytearray(max(max(b.offset + b.length, b.alloc_length or 0) for b in bs))
        for b in bs:
            if b.data_before:
                n = min(len(b.data_before), b.offset)
                data[:n] = b.data_before[:n]
        for b in bs:
            if b.data:
                n = min(len(b.data), b.length)
                data[b.offset:b.offset + n] = b.data[:n]
            bindings.append({"index": b.index, "buffer": name, "offset": b.offset, "length": b.length,
                             **({"extent": list(b.extent), "extent_src": b.extent_src} if b.extent else {})})
        allocs[name] = bytes(data)
    return allocs, sorted(bindings, key=lambda x: x["index"])


def allocations_full(d: Dispatch) -> tuple:
    """(allocs, bindings, resources, pointer_fixups) of `d`.

    Includes both bound buffers and pointer-reachable `d.resources`, rewriting `d.pointer_fixups`
    targets from recorded `buffer_id` strings to bundle buffer names (`b0`, `r0`, ...).
    """
    allocs, bindings = allocations(d)
    id_to_name: dict[str, str] = {}
    groups: dict[str, list] = {}
    for b in sorted(d.buffers, key=lambda b: b.index):
        key = b.buffer_id or f"#{b.index}"
        groups.setdefault(key, []).append(b)
    for key, bs in groups.items():
        id_to_name[key] = f"b{bs[0].index}"

    resources: list[dict] = []
    r_idx = 0
    for r in (d.resources or []):
        key = r.buffer_id or f"__res{r_idx}"
        if key not in id_to_name:
            name = f"r{r_idx}"
            r_idx += 1
            size = max(r.offset + r.length, r.alloc_length or 0)
            data = bytearray(size)
            if r.data_before:
                n = min(len(r.data_before), r.offset)
                data[:n] = r.data_before[:n]
            if r.data:
                data[r.offset:r.offset + min(len(r.data), r.length)] = r.data[:r.length]
            allocs[name] = bytes(data)
            id_to_name[key] = name
        resources.append({"buffer": id_to_name[key], "usage": "rw"})

    fixups: list[dict] = []
    for fx in (d.pointer_fixups or []):
        tgt_id = str(fx["target"])
        if tgt_id not in id_to_name:
            raise ToolError(f"launch {d.seq}: pointer fixup target {tgt_id!r} was not recorded")
        where = str(fx["in"])
        if where == "resource":
            holder_id = str(fx["buffer"])
            if holder_id not in id_to_name:
                raise ToolError(f"launch {d.seq}: pointer fixup holder {holder_id!r} was not recorded")
            fixups.append({
                "in": "resource",
                "buffer": id_to_name[holder_id],
                "offset": int(fx["offset"]),
                "target": id_to_name[tgt_id],
                "target_offset": int(fx["target_offset"]),
            })
        else:
            fixups.append({
                "in": where,
                "index": int(fx["index"]),
                "offset": int(fx["offset"]),
                "target": id_to_name[tgt_id],
                "target_offset": int(fx["target_offset"]),
            })
    return allocs, bindings, resources, fixups


def function_constants(d: Dispatch) -> list:
    from airlean.gpu.runner import constant_bytes
    out = []
    for k, spec in (d.function_constants or {}).items():
        dt, raw = constant_bytes(spec)
        out.append({"index": int(k) if str(k).isdigit() else None, "name": spec.get("name", k),
                    "type": dt, "raw": base64.b64encode(raw).decode()})
    return out


def environment(d: Dispatch, rec, apple: bool) -> dict:
    """Where the launch was recorded and exported: versions, no paths."""
    from airlean import __version__
    from airlean.cli import host_environment, recorded_environment
    from airlean.engine.pipeline import library_version
    host = host_environment()
    env = {"airlean": __version__,
           "exported_on": {k: host.get(k) for k in ("macos", "macos_build", "gpu", "metal_compiler", "xcode")},
           "recorded_on": [{k: v for k, v in e.items() if k != "executable"} for e in recorded_environment(rec)]}
    lib = library_version(d.library_path) if d.library_path and not apple else None
    if lib:
        env["library"] = lib
    if apple:
        env["apple_frameworks"] = {f: _framework_version(f) for f in APPLE_FRAMEWORKS}
    return env


def _framework_version(name: str) -> str | None:
    p = Path(f"/System/Library/Frameworks/{name}.framework/Versions/A/Resources/version.plist")
    try:
        v = plistlib.loads(p.read_bytes())
    except (OSError, ValueError):
        return None
    return " ".join(str(v[k]) for k in ("CFBundleShortVersionString", "SourceVersion", "BuildVersion")
                    if k in v) or None


# --------------------------------------------------------------------------- writing, observing

def standalone(b: Bundle) -> Dispatch:
    """The bundle's launch as a Dispatch, for the interpreter."""
    d = b.d
    bufs = []
    for x in b.bindings:
        data = b.data(x["buffer"])
        bufs.append(BufferBinding(index=x["index"], length=x["length"], offset=x["offset"],
                                  buffer_id=x["buffer"], alloc_length=len(data),
                                  data=data[x["offset"]:x["offset"] + x["length"]], data_valid=True,
                                  data_before=data[:x["offset"]] or None, extent=x.get("extent"),
                                  extent_src=x.get("extent_src")))
    res_bufs = []
    for r in b.resources:
        data = b.data(r["buffer"])
        res_bufs.append(BufferBinding(index=-1, length=len(data), offset=0, buffer_id=r["buffer"],
                                      alloc_length=len(data), data=data, data_valid=True))
    return Dispatch(kernel=d.kernel, library_kind="metallib", compile_options=d.compile_options,
                    function_constants=d.function_constants, dispatch_kind=d.dispatch_kind,
                    grid=tuple(b.grid), threads_per_threadgroup=tuple(d.threads_per_threadgroup),
                    threadgroup_memory=dict(d.threadgroup_memory), buffers=bufs,
                    resources=res_bufs, pointer_fixups=list(b.pointer_fixups),
                    bytes_args=list(d.bytes_args), origin="airlean export")


def write(b: Bundle, out: Path, expect=(), found=()) -> None:
    """Write the bundle into folder `out` (its buffers/ is rewritten)."""
    out.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(RUN, out / "run.py")
    if isinstance(b.code_file, str):
        (out / b.code["file"]).write_text(b.code_file)
    elif b.code_file is not None:
        shutil.copyfile(b.code_file, out / b.code["file"])
    shutil.rmtree(out / "buffers", ignore_errors=True)
    (out / "buffers").mkdir()
    buffers = []
    for name, data in b.allocs.items():
        keep = name not in b.redacted
        if keep:
            (out / "buffers" / f"{name}.bin").write_bytes(data)
        buffers.append({"name": name, "size": len(data), "file": f"buffers/{name}.bin" if keep else None})
    d = b.d
    launch_json = {
        "format": "airlean-bundle", "format_version": 1, "kernel": d.kernel, "code": b.code,
        "function_constants": function_constants(d), "dispatch_kind": d.dispatch_kind,
        "grid": list(b.grid), "recorded_grid": list(d.grid),
        "threads_per_threadgroup": list(d.threads_per_threadgroup),
        "threadgroup_memory": {str(k): int(v) for k, v in d.threadgroup_memory.items()},
        "bytes": [{"index": x.index, "data": base64.b64encode(x.data).decode()} for x in d.bytes_args],
        "buffers": buffers, "bindings": b.bindings,
        **({"resources": b.resources} if b.resources else {}),
        **({"pointer_fixups": b.pointer_fixups} if b.pointer_fixups else {}),
        "checks": b.checks,
        "expect": [list(k) for k in sorted(expect)],
        "interpreter": [{"kind": f.kind, "tier": f.tier, "line": f.line, "message": _tidy(f.message)}
                        for f in found],
        "environment": b.environment}
    (out / "launch.json").write_text(json.dumps(launch_json, indent=1) + "\n")


def _tidy(text: str) -> str:
    from airlean.cli import tidy
    return tidy(text)


def _bundle_builds(b: Bundle) -> list[tuple[str, str, str, str]]:
    from airlean.tools import doctor
    builds: list[tuple[str, str, str, str]] = []
    env = getattr(b, "environment", None) or {}
    for e in env.get("recorded_on") or []:
        if isinstance(e, dict) and (e.get("gpu_family") or e.get("macos") or e.get("macos_build") or e.get("gpu")):
            builds.append((
                str(e.get("gpu_family") or ""),
                str(e.get("macos") or ""),
                str(e.get("macos_build") or ""),
                str(e.get("gpu") or ""),
            ))
    builds.append(doctor.current_build())
    return list(dict.fromkeys(builds))


def interpreter(b: Bundle) -> list:
    """Stage B's CONFIRMED and DEFINITE findings on the bundle's launch, on its default sample of
    threadgroups (every oracle run repeats it, so the cost stays bounded), each kept only when
    airlean-check replays its witness, as in analyze_dispatches."""
    if b.ll is None:
        return []
    from airlean.analyze import _cap_untested_builds, certificates, launches_file
    from airlean.engine.findings import gate_preview, guard_tiers
    from airlean.engine.pipeline import analyze_dispatch, tag_code
    from airlean.engine.runopts import SemOptions
    from airlean.engine.verify import lean_replay, replayed
    from airlean.lean import seal
    d = standalone(b)
    with seal.session() as seal_log:
        rep = analyze_dispatch(d, _OneLL(b.ll), prefer_index=True, tg_sample="auto",
                               options=SemOptions(time_limit=SEM_TIME_LIMIT, tg_extra_time=0))
        if fs := [f for f in tag_code(rep.findings, d) if replayed(f)]:
            with launches_file(None, [d], {d.key()}) as path:
                lean_replay(fs, certificates(fs, [d], [d], [rep], path, keep=replayed), Counter())
        _cap_untested_builds(rep.findings, _bundle_builds(b))
        gate_preview(rep.findings, preview=False)
        guarded = guard_tiers(rep.findings)
        seal.verify_seals(guarded, seal_log)
    return [f for f in guarded if f.tier in (CONFIRMED, DEFINITE)]


def observe(b: Bundle, out: Path) -> tuple:
    """(symptom keys, run.py's symptoms, the interpreter's findings) of the bundle as written to
    `out`. run.py runs as the bundle's user runs it: no AIRLean on its path (python -I)."""
    write(b, out)
    try:
        r = subprocess.run([sys.executable, "-I", str(out / "run.py"), "--observe"], cwd=out,
                           capture_output=True, text=True, timeout=RUN_TIMEOUT)
    except subprocess.TimeoutExpired:
        raise ToolError(f"run.py of the bundle did not end within {RUN_TIMEOUT} s") from None
    if r.returncode != 0:
        raise ToolError(f"run.py of the bundle cannot run: {(r.stdout + r.stderr).strip()[-1500:]}")
    try:
        seen = json.loads(r.stdout.strip().splitlines()[-1])
    except (IndexError, ValueError):
        raise ToolError(f"run.py of the bundle printed no result: {r.stdout.strip()[-500:]!r}") from None
    found = interpreter(b)
    keys = {(s["check"], s["kind"], s["where"]) for s in seen}
    keys |= {("interpreter", f.kind, f"AIR line {f.line}") for f in found}
    return frozenset(keys), seen, found


# --------------------------------------------------------------------------- export

def halved(d: Dispatch, grid: tuple, axis: int) -> tuple | None:
    """`grid` with half of the threadgroups along `axis` left out, the last ones; None for one
    threadgroup. For a grid of threads a partial last threadgroup stays partial."""
    g = list(grid)
    if d.dispatch_kind in ("threadgroups", "indirect"):
        if g[axis] <= 1:
            return None
        g[axis] //= 2
        return tuple(g)
    t = max(1, int(d.threads_per_threadgroup[axis]))
    groups = -(-g[axis] // t)
    if groups <= 1:
        return None
    g[axis] -= (groups - groups // 2) * t
    return tuple(g)


def _check_exportable_launch(d: Dispatch, seq: int) -> None:
    if d.dispatch_kind not in ("threads", "threadgroups", "indirect"):
        raise ToolError(f"launch {seq} has unsupported dispatch_kind {d.dispatch_kind!r}")
    if any(int(x) <= 0 for x in d.grid) or any(int(x) <= 0 for x in d.threads_per_threadgroup):
        raise ToolError(f"launch {seq} has empty grid {list(d.grid)} or threadgroup {list(d.threads_per_threadgroup)}")
    ex = d.extra or {}
    if ex.get("textures"):
        raise ToolError(f"launch {seq} binds textures, which repro bundles do not support")
    if ex.get("samplers"):
        raise ToolError(f"launch {seq} binds sampler states, which repro bundles do not support")
    if any((b.extra or {}).get("attribute_stride") is not None for b in d.buffers) or any(
        b.attribute_stride is not None for b in d.bytes_args
    ):
        raise ToolError(f"launch {seq} uses attribute_stride bindings, which repro bundles do not support")


def export(rec, seq: int, out=None, *, pid: int | None = None, air=None, minimise: bool = True,
           log=print) -> Path:
    """Write the bundle of launch `seq` of recording `rec` to folder `out` (default
    out/results/bundles/<kernel>-<seq>); returns the folder."""
    from airlean.engine.pipeline import apple_origin
    if air is not None and not Path(air).is_file():
        raise UsageError(f"no AIR file at {air}")
    from airlean.record.reader import read_without_snapshots
    ds, full = read_without_snapshots(rec)
    d = full(launch(ds, seq, pid))
    if out is None:
        from airlean.paths import results
        out = results("bundles", f"{_safe_name(d.kernel, 60)}-{d.seq}")
    out = Path(out).absolute()
    if out.exists() and any(out.iterdir()):
        raise UsageError(f"{out} exists and is not empty")
    _check_exportable_launch(d, seq)
    apple = apple_origin(d) is not None
    code, code_file, ll = code_of(d, air)
    if unknown := unknown_prefix(d):
        raise ToolError(f"the bytes before the offset of buffer(s) {unknown} of launch {seq} are not "
                        f"known (no valid snapshot): a bundle would replay other bytes there")
    d = exact_inputs(ds, full, d, rec)
    del ds
    allocs, bindings, resources, pointer_fixups = allocations_full(d)
    atomics = _has_atomics(ll)
    b = Bundle(d=d, code=code, code_file=code_file, ll=ll, allocs=allocs, bindings=bindings,
               resources=resources, pointer_fixups=pointer_fixups,
               grid=tuple(d.grid), checks=["validation", "neighbour"] + ([] if atomics else ["repeat"]),
               environment=environment(d, rec, apple))
    try:
        _make(b, out, minimise, log)
    except BaseException:
        shutil.rmtree(out, ignore_errors=True)      # never leave a bundle that was not checked
        raise
    return out


def export_pair(
    rec,
    seq_a: int,
    seq_b: int,
    out=None,
    *,
    pid: int | None = None,
    relation: str = "concurrent-encoder",
    air_a=None,
    air_b=None,
    log=print,
) -> Path:
    """Write a 2-launch inter-dispatch repro bundle (`format_version: 2`, `pair: [A, B]`)
    sharing common buffers by `buffer_id`."""
    from airlean.engine.pipeline import apple_origin
    from airlean.record.reader import read_without_snapshots

    if relation not in ("concurrent-encoder", "same-encoder", "cross-cb"):
        raise UsageError(f"unknown inter-dispatch relation {relation!r}")
    if air_a is not None and not Path(air_a).is_file():
        raise UsageError(f"no AIR file at {air_a}")
    if air_b is not None and not Path(air_b).is_file():
        raise UsageError(f"no AIR file at {air_b}")
    ds, full = read_without_snapshots(rec)
    da = full(launch(ds, seq_a, pid))
    db = full(launch(ds, seq_b, pid))

    if out is None:
        from airlean.paths import results
        out = results("bundles", f"{_safe_name(da.kernel, 30)}-{da.seq}-{_safe_name(db.kernel, 30)}-{db.seq}")
    out = Path(out).absolute()
    if out.exists() and any(out.iterdir()):
        raise UsageError(f"{out} exists and is not empty")

    for seq_i, di in ((seq_a, da), (seq_b, db)):
        _check_exportable_launch(di, seq_i)
    code_a, file_a, ll_a = code_of(da, air_a)
    code_b, file_b, ll_b = code_of(db, air_b)
    for seq_i, di in ((seq_a, da), (seq_b, db)):
        if unknown := unknown_prefix(di):
            raise ToolError(
                f"the bytes before the offset of buffer(s) {unknown} of launch {seq_i} are not "
                f"known (no valid snapshot): a bundle would replay other bytes there"
            )
    da = exact_inputs(ds, full, da, rec)
    db = exact_inputs(ds, full, db, rec)
    del ds
    if code_a.get("file"):
        ext_a = Path(code_a["file"]).suffix
        code_a = {**code_a, "file": f"kernel_a{ext_a}"}
    if code_b.get("file"):
        ext_b = Path(code_b["file"]).suffix
        code_b = {**code_b, "file": f"kernel_b{ext_b}"}

    # Merge buffers across launch A and launch B by buffer_id so shared MTLBuffers stay shared.
    shared_allocs: dict[str, bytearray] = {}
    shared_populated: dict[str, bytearray] = {}
    id_to_name: dict[str, str] = {}
    next_id = 0

    def _fill_unpopulated(buf: bytearray, mask: bytearray, start: int, src: bytes) -> None:
        if not src:
            return
        end = start + len(src)
        pos = mask.find(0, start, end)
        while pos != -1:
            run_end = mask.find(1, pos, end)
            if run_end == -1:
                run_end = end
            buf[pos:run_end] = src[pos - start:run_end - start]
            mask[pos:run_end] = b"\x01" * (run_end - pos)
            pos = mask.find(0, run_end, end)

    def _merge_buf(key: str, buf_obj) -> str:
        nonlocal next_id
        need = max(buf_obj.offset + buf_obj.length, buf_obj.alloc_length or 0)
        if key not in id_to_name:
            name = f"b{next_id}"
            next_id += 1
            id_to_name[key] = name
            buf = bytearray(need)
            mask = bytearray(need)
            shared_allocs[name] = buf
            shared_populated[name] = mask
        else:
            name = id_to_name[key]
            buf = shared_allocs[name]
            mask = shared_populated[name]
            if need > len(buf):
                grow = need - len(buf)
                buf.extend(b"\0" * grow)
                mask.extend(b"\0" * grow)
        if buf_obj.data_before:
            n = min(len(buf_obj.data_before), buf_obj.offset)
            _fill_unpopulated(buf, mask, 0, buf_obj.data_before[:n])
        if buf_obj.data:
            n = min(len(buf_obj.data), buf_obj.length)
            _fill_unpopulated(buf, mask, buf_obj.offset, buf_obj.data[:n])
        return name

    def _spec_for(d: Dispatch, code: dict, tag: str) -> dict:
        bindings = []
        for b in sorted(d.buffers, key=lambda x: x.index):
            key = b.buffer_id or f"{tag}#{b.index}"
            name = _merge_buf(key, b)
            bindings.append({
                "index": b.index,
                "buffer": name,
                "offset": b.offset,
                "length": b.length,
                **({"extent": list(b.extent), "extent_src": b.extent_src} if b.extent else {}),
            })
        resources = []
        for r in (d.resources or []):
            key = r.buffer_id or f"{tag}#res{next_id}"
            name = _merge_buf(key, r)
            resources.append({"buffer": name, "usage": "rw"})
        fixups = []
        for fx in (d.pointer_fixups or []):
            tgt = str(fx["target"])
            if tgt not in id_to_name:
                raise ToolError(f"launch {d.seq}: pointer fixup target {tgt!r} was not recorded")
            where = str(fx["in"])
            if where == "resource":
                holder = str(fx["buffer"])
                if holder not in id_to_name:
                    raise ToolError(f"launch {d.seq}: pointer fixup holder {holder!r} was not recorded")
                fixups.append({
                    "in": "resource",
                    "buffer": id_to_name[holder],
                    "offset": int(fx["offset"]),
                    "target": id_to_name[tgt],
                    "target_offset": int(fx["target_offset"]),
                })
            else:
                fixups.append({
                    "in": where,
                    "index": int(fx["index"]),
                    "offset": int(fx["offset"]),
                    "target": id_to_name[tgt],
                    "target_offset": int(fx["target_offset"]),
                })
        return {
            "seq": d.seq,
            "kernel": d.kernel,
            "code": code,
            "function_constants": function_constants(d),
            "dispatch_kind": d.dispatch_kind,
            "grid": list(d.grid),
            "threads_per_threadgroup": list(d.threads_per_threadgroup),
            "threadgroup_memory": {str(k): int(v) for k, v in d.threadgroup_memory.items()},
            "bytes": [{"index": x.index, "data": base64.b64encode(x.data).decode()} for x in d.bytes_args],
            "bindings": bindings,
            **({"resources": resources} if resources else {}),
            **({"pointer_fixups": fixups} if fixups else {}),
        }

    spec_a = _spec_for(da, code_a, "a")
    spec_b = _spec_for(db, code_b, "b")
    env = environment(da, rec, apple_origin(da) is not None or apple_origin(db) is not None)
    atomics = _has_atomics(ll_a) or _has_atomics(ll_b)

    try:
        out.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(RUN, out / "run.py")
        for code, cf in ((code_a, file_a), (code_b, file_b)):
            if isinstance(cf, str):
                (out / code["file"]).write_text(cf, encoding="utf-8")
            elif cf is not None:
                shutil.copyfile(cf, out / code["file"])
        (out / "buffers").mkdir(exist_ok=True)
        buf_entries = []
        for name, raw_buf in shared_allocs.items():
            data = bytes(raw_buf)
            if data.strip(b"\0"):
                (out / "buffers" / f"{name}.bin").write_bytes(data)
                buf_entries.append({"name": name, "size": len(data), "file": f"buffers/{name}.bin"})
            else:
                buf_entries.append({"name": name, "size": len(data), "file": None})

        launch_json = {
            "format": "airlean-bundle",
            "format_version": 2,
            "relation": relation,
            "pair": [spec_a, spec_b],
            "buffers": buf_entries,
            "checks": ["validation", "neighbour"] + ([] if atomics else ["repeat"]),
            "expect": [],
            "interpreter": [],
            "environment": env,
        }
        (out / "launch.json").write_text(json.dumps(launch_json, indent=1) + "\n", encoding="utf-8")

        r = subprocess.run([sys.executable, "-I", str(out / "run.py"), "--observe"], cwd=out,
                           capture_output=True, text=True, timeout=RUN_TIMEOUT)
        if r.returncode != 0:
            raise ToolError(f"run.py of the pair bundle cannot run: {(r.stdout + r.stderr).strip()[-1500:]}")
        out_lines = r.stdout.strip().splitlines()
        if not out_lines:
            raise ToolError(f"run.py of the pair bundle produced no output: {r.stderr.strip()[-1000:]}")
        try:
            seen = json.loads(out_lines[-1])
        except ValueError as exc:
            raise ToolError(f"run.py of the pair bundle emitted invalid JSON: {exc}") from exc
        keys = sorted({(s["check"], s["kind"], s["where"]) for s in seen})
        launch_json["expect"] = [list(k) for k in keys]
        (out / "launch.json").write_text(json.dumps(launch_json, indent=1) + "\n", encoding="utf-8")
        (out / "README.md").write_text(
            f"# Inter-dispatch repro bundle: {da.kernel} (#{da.seq}) + {db.kernel} (#{db.seq})\n\n"
            f"Relation: `{relation}`. Run with `python3 run.py`.\n\n"
            f"Observed on export: {_said(keys)}.\n",
            encoding="utf-8",
        )
        log(f"pair bundle ({relation}): {da.kernel} #{da.seq} + {db.kernel} #{db.seq} -> {out} ({_said(keys)})")
    except BaseException:
        shutil.rmtree(out, ignore_errors=True)
        raise
    return out


def _make(b: Bundle, out: Path, minimise: bool, log) -> None:
    d, allocs = b.d, b.allocs
    target, seen, found = observe(b, out)
    log(f"launch {d.seq}: {d.kernel}, grid {list(d.grid)} ({d.dispatch_kind}), threadgroup "
        f"{list(d.threads_per_threadgroup)}; with every input: {_said(target)}")
    for name in sorted(allocs, key=lambda n: -len(allocs[n])):
        b.redacted.add(name)
        if allocs[name].strip(b"\0"):   # zeros already: nothing to check
            keys, s2, f2 = observe(b, out)
            if keys != target:
                b.redacted.discard(name)
                continue
            seen, found = s2, f2
    steps = 0
    if minimise and target:
        for axis in sorted(range(3), key=lambda i: -b.grid[i]):
            while steps < MAX_STEPS and (g := halved(d, b.grid, axis)):
                old, b.grid = b.grid, g
                steps += 1
                keys, s2, f2 = observe(b, out)
                if keys != target:
                    b.grid = old
                    break
                seen, found = s2, f2
    write(b, out, target, found)
    (out / "README.md").write_text(readme(b, seen, found))
    for line in manifest(b, out, seen, found):
        log(line)


def _said(keys) -> str:
    return "; ".join(" ".join(x for x in k if x) for k in sorted(keys)) or "nothing"


def manifest(b: Bundle, out: Path, seen: list, found: list) -> list:
    from airlean.cli import shown_path, size_text
    files = sorted(p for p in out.rglob("*") if p.is_file())
    lines = [f"bundle: {shown_path(out)}/ ({size_text(sum(p.stat().st_size for p in files))})"]
    lines += [f"  {p.relative_to(out)}: {size_text(p.stat().st_size)}" for p in files]
    for name in sorted(b.redacted):
        lines.append(f"  {name}: {size_text(len(b.allocs[name]))} left out, zeros in the bundle")
    if tuple(b.grid) != tuple(b.d.grid):
        lines.append(f"  grid {list(b.grid)} (recorded: {list(b.d.grid)}; run.py --recorded runs that)")
    lines += [f"run.py saw: {_said([(s['check'], s['kind'], s['where'])])}" for s in seen]
    lines += [f"the interpreter: {f.tier.upper()} {f.kind} at AIR line {f.line}" for f in found]
    if not seen and not found:
        lines.append("the bundle shows nothing: run.py exits 0")
    lines.append(f"run it: python3 {shown_path(out / 'run.py')}  (exit 1 reproduced, 0 not, 2 cannot run)")
    return lines


def readme(b: Bundle, seen: list, found: list) -> str:
    d, env, apple = b.d, b.environment, b.code["kind"] == "system"
    host = env["exported_on"]
    what = sorted({s["kind"] for s in seen} | {f.kind for f in found})
    title = f"{', '.join(what) or 'no symptom'} in {d.kernel}"
    grid = (f"`python3 run.py --recorded` runs the recorded grid {list(d.grid)} instead of "
            f"{list(b.grid)}." if tuple(b.grid) != tuple(d.grid) else "")
    lines = [f"# Repro bundle: {title}", "",
             f"One Metal compute launch, recorded by a program and exported by AIRLean {env['airlean']} "
             f"(`airlean export`). It runs with Python 3 and PyObjC alone "
             f"(`pip install pyobjc-framework-Metal`):", "", "    python3 run.py", "",
             ("Exit status: 1 reproduced, 0 not reproduced, 2 cannot run. " + grid).strip(), "",
             "## What it shows", "",
             f"On the machine that exported it ({host.get('gpu')}, macOS {host.get('macos')} "
             f"{host.get('macos_build')}), run.py saw:", ""]
    lines += [f"- {_said([(s['check'], s['kind'], s['where'])])}: {_tidy(s['detail'])}" for s in seen] \
        or ["- nothing"]
    if b.ll is not None:
        lines += ["", "AIRLean's interpreter, on the same launch:", ""]
        lines += [f"- {f.tier.upper()} {f.kind} at AIR line {f.line}: {_tidy(f.message)}" for f in found] \
            or ["- no CONFIRMED or DEFINITE finding"]
    lines += ["", "Each of these was seen again on the bundle as it is: with the buffers it leaves out "
                  "filled with zeros, and with its grid. The export kept a change only when the "
                  "symptoms stayed exactly the same.", "", "## Contents", "",
              f"- `run.py`: the replay and its checks; `launch.json`: kernel `{d.kernel}`, "
              f"{d.dispatch_kind} grid {list(b.grid)}, threadgroup {list(d.threads_per_threadgroup)}, "
              f"the bindings and the bytes arguments"]
    if b.code.get("file"):
        lines.append(f"- `{b.code['file']}`: the kernel's code")
    for name, data in b.allocs.items():
        idx = ", ".join(str(x["index"]) for x in b.bindings if x["buffer"] == name)
        where_desc = f"bound at {idx}" if idx else "resource (useResource)"
        lines.append(f"- buffer {name} ({where_desc}, {len(data)} bytes): " +
                     ("left out; run.py fills it with zeros" if name in b.redacted
                      else f"`buffers/{name}.bin`"))
    lines += ["", "Recorded on: " + ("; ".join(", ".join(f"{k} {v}" for k, v in e.items() if v)
                                                for e in env["recorded_on"]) or "unknown")]
    if env.get("library"):
        lines.append(f"Library: {env['library']}")
    if apple:
        fw = ", ".join(f"{k} {v}" for k, v in env["apple_frameworks"].items() if v)
        lines += ["", "## Apple code", "",
                  f"The kernel is Apple's: `{b.code['path']}` of macOS {host.get('macos_build')}. It "
                  f"is not in the bundle: run.py loads it from that path, so it runs the same code "
                  f"only on that macOS build. Frameworks: {fw or 'unknown'}.", "",
                  "For a Feedback Assistant report, attach this folder and a sysdiagnose taken with "
                  "the Feedback Assistant app. An out-of-bounds write reachable from sandboxed or "
                  "untrusted content may qualify for the Apple Security Bounty instead."]
    return "\n".join(lines) + "\n"
