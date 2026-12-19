"""The taint monitor's case built by Lean from the launch (lean/AIRLean/Rec/Case.lean, `monitorcheck
--case` on airlean/lean/monitor.py's launch directory) against the Python reference it replaced: the
interpreter's setup (`Machine.setup`) exported by `leandiff._case` with `aliasing`. Field by field,
the files byte for byte (but for the 8 bytes of a stored pointer, which monitorcheck rewrites, and
the name of a store without a buffer id, which names the interpreter's allocation id); a launch one
side refuses the other refuses too.

Launches: those of the committed cases (tests/data/leandiff.tar.gz), their bytes given as snapshots, exact
or not; launches of a small kernel with windows, invalid snapshots, whole buffers with bytes before
the offset and extents, two bindings of one buffer, views with logical lengths, setBytes, nil and
unbound buffers, stored pointers and resources (`VARIANTS`); and every launch set up by the tests
imported below (stored pointers, resources, views, textures; `compare_setups`)."""
from __future__ import annotations

import json
import struct
import subprocess
from pathlib import Path

import leandiff
import pytest
from air_ref import air_file
from air_ref.parse import load_kernel, parse_module
from conftest import lean_bin
from sem_ref import SemOptions
from sem_ref.machine import Machine, SemResult, StopDispatch
from test_lean_monitor import (  # noqa: F401 - their launches are compared here
    monitorcheck,
    test_launches_with_textures,
    test_pointer_stored_by_the_host,
    test_resources_only_a_formed_pointer_reaches,
    test_unbound_or_nil_buffer,
    test_views_of_one_buffer_share_bytes,
)
from test_sem_ir import (  # noqa: F401
    mod,
    test_nan_stored_through_one_view_is_seen_through_an_alias,
    test_taint_written_through_one_view_is_seen_through_an_alias,
)
from test_sem_pointers import (  # noqa: F401
    ll,
    test_buffer_bound_to_nil_is_a_null_pointer,
    test_bytes_after_the_window_are_unknown,
    test_bytes_inside_the_window_are_exact,
    test_fixup_in_a_byte_buffer_is_applied_but_tainted,
    test_fixup_in_numeric_data_is_not_applied,
    test_index_read_through_a_raw_address_is_exact,
    test_pointer_into_a_buffer_not_made_resident,
    test_pointer_into_the_middle_of_a_buffer,
    test_pointer_to_a_bound_buffer_shares_its_allocation,
    test_raw_pointer_into_a_recorded_binding_is_translated,
    test_resolved_pointers_are_followed,
    test_unknown_target_contents_make_it_suspect,
    test_window_of_another_binding_of_the_same_buffer_stays_exact,
)

from airlean.dispatch import BufferBinding, BytesBinding, Dispatch
from airlean.lean import monitor as monitorlean

CASES = Path(__file__).resolve().parents[1] / "data" / "leandiff"
pytestmark = [pytest.mark.lean]
IGNORED = ("source", "parser", "trace_thread", "expect", "air")   # "air": the case's copy or the launch's file


def python_case(M):
    """`leandiff._case` with aliasing of Machine M right after its setup: (case, files) or the
    reason it refuses (a `Skip`)."""
    obs = leandiff._Obs()
    obs.after_setup(M)
    res = SemResult()
    res.threadgroups_run = [(0, 0, 0)]
    try:
        case = leandiff._case(M.module, M.d, obs, res, M.seed, M.max_steps, aliasing=True)
    except leandiff.Skip as e:
        return str(e)
    return case, {e["file"]: bytes(data) for e, data, _ in obs.files}


def normal(case: dict, files: dict) -> tuple:
    """The case without what the two sides may write differently (module docstring)."""
    case = {k: v for k, v in case.items() if k not in IGNORED}
    names = {}
    for a in case["allocs"]:
        if "store" in a and a["store"].startswith("#"):
            a["store"] = names.setdefault(a["store"], f"#{len(names)}")
    files = dict(files)
    for h, pos, *_ in case.get("slots", ()):
        f = bytearray(files[f"a{h}.bin"])
        f[pos:pos + 8] = bytes(8)
        files[f"a{h}.bin"] = bytes(f)
    return case, files


def lean_cases(dirs: list) -> list:
    """`monitorcheck --case` on launch directories: (case, files) or the reason it refuses."""
    exe = lean_bin("monitorcheck") / "monitorcheck"
    r = subprocess.run([str(exe), "--case"], input="".join(f"{p}\n" for p in dirs),
                       capture_output=True, text=True, timeout=1800)
    assert r.returncode == 0, r.stderr[-2000:]
    out = []
    for p, line in zip(dirs, r.stdout.splitlines(), strict=True):
        got = json.loads(line)
        assert got["status"] in ("ok", "unsupported"), got
        if got["status"] != "ok":
            out.append(got["reason"])
            continue
        case = json.loads((p / "case" / "case.json").read_text())
        out.append((case, {a["file"]: (p / "case" / a["file"]).read_bytes() for a in case["allocs"]}))
    return out


def compare(launches: list, tmp: Path) -> int:
    """Compare Python's and Lean's case of each launch (a Machine right after its setup, and its
    `python_case` then); the number compared with a case."""
    dirs = []
    for k, (M, _) in enumerate(launches):
        p = tmp / f"launch{k}"
        monitorlean.write_launch(p, air_file(M.module), M.d, [(0, 0, 0)], M.max_steps,
                                 M.seed, M.opt)
        dirs.append(p)
    n = 0
    for (M, want), got in zip(launches, lean_cases(dirs), strict=True):
        where = f"{M.d.kernel} {[(b.index, b.buffer_id) for b in M.d.buffers]}"
        assert isinstance(want, str) == isinstance(got, str), (where, want if isinstance(want, str) else got)
        if isinstance(want, str):
            continue
        (wc, wf), (gc, gf) = normal(*want), normal(*got)
        for key in sorted(set(wc) | set(gc)):
            assert wc.get(key) == gc.get(key), (where, key, wc.get(key), gc.get(key))
        assert wf == gf, where
        n += 1
    return n


def set_up(M) -> tuple:
    """(M, its python_case) right after its setup."""
    M.setup()
    return M, python_case(M)


# launches the monitor refuses before any setup (a formed pointer could reach a resource)
NO_SETUP = {"test_resources_only_a_formed_pointer_reaches[True]"}


@pytest.fixture
def compare_setups(monkeypatch, tmp_path, request):
    """Every launch the test sets up (a Machine of seeded generated values, no sparse store, not
    an export's replay, which loads the case's memory after the setup) is compared after it."""
    seen = []
    leandiff._install()
    setup = Machine.setup
    # the Lean finder sets the launch up in Lean: stage B runs in the interpreter, whose setup
    # is the reference
    from sem_ref import run_dispatch_ll
    monkeypatch.setattr("airlean.lean.stageb.run_dispatch", run_dispatch_ll)   # the interpreter's

    def spy(M):
        setup(M)
        obs = getattr(leandiff._local, "obs", None)
        if (M.fill is None and not any(a.sparse is not None for a in M.allocs)
                and (obs is None or obs.memory is None)):
            seen.append((M, python_case(M)))
    monkeypatch.setattr(Machine, "setup", spy)
    yield
    monkeypatch.setattr(Machine, "setup", setup)
    assert bool(seen) != (request.node.name in NO_SETUP), "no launch was set up"
    compare(seen, tmp_path / "cmp")


@pytest.fixture(autouse=True)
def _imported(request):
    """The imported tests run with `compare_setups`."""
    if request.node.function.__module__ != __name__:
        request.getfixturevalue("compare_setups")


@pytest.mark.parametrize("exact", [True, False])
def test_committed_cases(exact, tmp_path):
    """The launches of the committed cases, their allocations' bytes as the snapshots (exact, or
    recorded but not valid: then generated)."""
    launches = []
    for c in leandiff.case_dirs([CASES]):
        case = leandiff.load_case(c)
        m = (parse_module((c / case["air"]).read_text(), case["air"])
             if case.get("parser") == "parse_module"
             else load_kernel(str(c / case["air"]), case["kernel"], use_cache=False))
        d = leandiff._dispatch(case, c)
        for b in d.buffers:
            a = case["allocs"][next(x["alloc"] for x in case["bindings"] if x.get("index") == b.index)]
            data = (c / a["file"]).read_bytes()
            lo = b.offset if b.alloc_length else 0
            b.data, b.data_valid = data[lo:lo + b.length], exact
            if lo:
                b.data_before = data[:lo]
        try:
            launches.append(set_up(Machine(m, d, SemOptions(), case["seed"], case["max_steps_per_thread"])))
        except StopDispatch:
            continue
    assert compare(launches, tmp_path) >= 70


B = bytes(range(64))
GA = 0x1_0000_0000


def _bb(i, n, **kw):
    return BufferBinding(i, n, **{"data": B[:n], "data_valid": True, **kw})


def _fixup(where, idx, off, tgt, toff):
    return {"in": where, "index": idx, "offset": off, "target": tgt, "target_offset": toff}


# (type name of `in`, bindings, other Dispatch fields); a pointer's 8 bytes hold a GPU address
VARIANTS = {
    "plain": ("int", [_bb(0, 16), _bb(1, 16)], {}),
    "invalid": ("int", [_bb(0, 16, data=None), _bb(1, 16, data_valid=False)], {}),
    "window": ("float", [_bb(0, 16), _bb(1, 64, data=B[:16])], {}),
    "half": ("half", [_bb(0, 16), _bb(1, 64, data=None)], {}),
    "whole": ("int", [_bb(0, 16, buffer_id="y", alloc_length=40, extent=[0, 16], extent_src="torch-output"),
                      _bb(1, 16, buffer_id="x", offset=16, alloc_length=64, data_before=B[:16],
                          extent=[8, 40], extent_src="torch-input", gpu_address=GA + 16)], {}),
    "shared": ("int", [_bb(0, 16, buffer_id="x", alloc_length=64),
                       _bb(1, 16, buffer_id="x", offset=32, alloc_length=64, data_valid=False)], {}),
    "views": ("int", [_bb(0, 16, buffer_id="x", logical_length=16),
                      _bb(1, 16, buffer_id="x", offset=8, logical_length=12)], {}),
    "bytes": ("int", [_bb(0, 16)], {"bytes_args": [BytesBinding(1, B[:12])]}),
    "nil": ("int", [], {"nil_buffers": [1]}),
    "stored-bytes": ("uchar", [_bb(0, 16, buffer_id="y", alloc_length=16, gpu_address=GA)], {
        "bytes_args": [BytesBinding(1, struct.pack("<3Q", GA + 0x1004, GA + 0x2000, GA + 8))],
        "resources": [_bb(-1, 32, buffer_id="r", offset=8, alloc_length=48, data_before=B[:8],
                          gpu_address=GA + 0x1008),
                      _bb(-1, 16, buffer_id="q", alloc_length=16, gpu_address=GA + 0x2000,
                          extra={"resident": "none"})],
        "pointer_fixups": [_fixup("bytes", 1, 0, "r", 4), _fixup("bytes", 1, 8, "q", 0),
                           _fixup("bytes", 1, 16, "y", 8)]}),
    "stored-buffer": ("Args", [_bb(0, 16, buffer_id="y", alloc_length=16),
                               _bb(1, 32, buffer_id="a", alloc_length=32, gpu_address=GA + 0x3000,
                                   data=struct.pack("<4Q", GA + 4, GA + 0x4000, GA + 0x5000, 7))], {
        "resources": [_bb(-1, 16, buffer_id="r", alloc_length=16, data_valid=False)],
        "pointer_fixups": [_fixup("buffer", 1, 0, "y", 4), _fixup("buffer", 1, 8, "r", 0),
                           _fixup("buffer", 1, 8, "y", 12), _fixup("buffer", 1, 16, "nowhere", 0)]}),
    # a function constant of a buffer the kernel does not have, non-finite: the line holds the
    # recorder's strings (`Dispatch.to_json`), the case JSON's non-finite numbers
    "constants": ("int", [_bb(0, 16), _bb(1, 16)], {"function_constants": {
        "0": {"type": "float", "value": float("inf")}, "1": {"type": "float", "value": float("nan")},
        "2": {"type": "float2", "value": [float("-inf"), 1.5]}}}),
    "raw": ("ulong", [_bb(0, 16, buffer_id="y", alloc_length=16, gpu_address=GA),
                      _bb(1, 16, buffer_id="a", alloc_length=16)],
            {"pointer_fixups": [_fixup("buffer", 1, 0, "y", 4)]}),
}


@pytest.mark.parametrize("variant", list(VARIANTS))
def test_launch_variants(variant, tmp_path):
    tn, bufs, extra = VARIANTS[variant]
    m = mod("  ret void").text.replace('!"int", !"air.arg_name", !"in"', f'!"{tn}", !"air.arg_name", !"in"')
    d = Dispatch(kernel="k", dispatch_kind="threads", grid=(4, 1, 1), threads_per_threadgroup=(4, 1, 1),
                 buffers=bufs, **extra)
    assert compare([set_up(Machine(parse_module(m, "t.ll"), d, SemOptions(), 3, 1000))], tmp_path) == 1


def test_nonfinite_function_constants_round_trip():
    """`Dispatch.to_json` writes inf and NaN as the recorder writes them, which `from_json` reads."""
    d = Dispatch(kernel="k", function_constants={"0": {"type": "float", "value": float("-inf")},
                                                 "1": {"type": "float2", "value": [float("nan"), 2.0]}})
    line = d.to_json()
    assert "Infinity" not in line and "NaN" not in line
    fc = Dispatch.from_json(line).function_constants
    assert fc["0"]["value"] == float("-inf") and fc["1"]["value"][0] != fc["1"]["value"][0]


def test_refusals_agree(tmp_path):
    """A launch the case cannot hold (a view longer than its MTLBuffer's span) is refused by both."""
    d = Dispatch(kernel="k", dispatch_kind="threads", grid=(4, 1, 1), threads_per_threadgroup=(4, 1, 1),
                 buffers=[_bb(0, 16, buffer_id="x", logical_length=64), _bb(1, 16, buffer_id="x")])
    M, want = set_up(Machine(mod("  ret void"), d, SemOptions(), 0, 1000))
    assert isinstance(want, str)
    assert compare([(M, want)], tmp_path) == 0
