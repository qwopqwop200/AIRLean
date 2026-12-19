"""The Lean finder's case built by Lean from the launch (lean/AIRLean/Rec/FinderCase.lean, `leaneval
--case` on airlean/lean/stageb.py's launch directory) against the Python reference it replaced: the
interpreter's setup (`Machine.setup`) exported by `leandiff._case` with `stored` and a paged
observer, as stage B, the access-set runs and stage D's reference run made it (the NaN and
precision searches: an observer that does not page), and `leandiff.setup_facts`. Field by field, the files byte for byte (but
for the 8 bytes of a stored pointer: the export wrote the interpreter's address there, with the
allocations' `uid`, leaneval writes its own from `slots`, which must be the pointers
`leandiff._slots` reads back), and the setup's facts Python's messages read (`setup.json`: the
allocations, the bindings, the buffers not made resident, the notes, whether bytes were
generated); a launch one side refuses the other refuses too.

Launches: those of the committed cases (tests/data/leandiff.tar.gz), exact or not, with the case keys and
options of stage B, stage D (`diffexec.lean_run`) and the NaN searches (`nanlean.observe`); the variants of
tests/lean/test_lean_case.py; sparse buffers (paged, and ones a case cannot page); an access-set run's
gaps (`hazard.access._seed`); and every launch set up by the tests imported below
(`compare_setups`)."""
from __future__ import annotations

import json
import subprocess
from pathlib import Path

import leandiff
import numpy as np
import pytest
from air_ref import air_file
from air_ref.parse import load_kernel, parse_module
from conftest import lean_bin
from hazard_ref import _seed
from sem_ref import SemOptions
from sem_ref.machine import Machine, SemResult, StopDispatch
from test_lean_case import VARIANTS, _bb
from test_lean_monitor import (  # noqa: F401 - their launches are compared here
    monitorcheck,
    test_launches_with_textures,
    test_pointer_stored_by_the_host,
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
    test_fixup_in_a_byte_buffer_is_applied_but_tainted,
    test_pointer_into_a_buffer_not_made_resident,
    test_pointer_into_the_middle_of_a_buffer,
    test_pointer_to_a_bound_buffer_shares_its_allocation,
    test_raw_pointer_into_a_recorded_binding_is_translated,
    test_resolved_pointers_are_followed,
    test_window_of_another_binding_of_the_same_buffer_stays_exact,
)

from airlean.dispatch import Dispatch
from airlean.lean import monitor as monitorlean

CASES = Path(__file__).resolve().parents[1] / "data" / "leandiff"
pytestmark = [pytest.mark.lean]
IGNORED = {"source", "parser", "trace_thread", "expect", "air"}   # "air": the case's copy or the launch's file
KEYS = {"findings_only": True}
# the case keys of each run that sets a launch up in Lean: stage B's, stage D's reference run
# (`diffexec.lean_run`; its options set ftz) and the NaN and precision searches (`nanlean.observe`)
MODES = {"stage-b": KEYS,
         "diffexec": {"diffexec": {"mc_seed": 1000, "mc_rel": 2.0 ** -10, "round": 4, "noapprox": False,
                                   "stop_after_ms": 60000}},
         "nan": {"bits": 7}}


def python_case(M, gaps=None, keys=KEYS):
    """`leandiff._case` with `stored` of Machine M right after its setup (and `gaps` seeded), as
    leanstageb, diffexec and nanlean made it (`keys`: the case keys of `MODES`; the NaN searches
    held sparse buffers whole, and Lean's evaluator refuses a sparse buffer there): (case, files,
    slots, setup facts) or the reason it refuses."""
    if gaps:
        _seed(M, gaps)
    paged = "bits" not in keys
    obs = leandiff._Obs(paged=paged)
    allocs = [a for a in M.allocs if a.kind in leandiff.MEM_KINDS]
    unpaged = [a for a in allocs if a.sparse is not None and not leandiff._pageable(a, M, allocs)]
    if unpaged:
        return f"sparse buffers the case cannot page: {[a.name for a in unpaged]}"
    assert paged or not any(a.sparse is not None for a in allocs), "the NaN searches page no buffer"
    obs.after_setup(M)
    res = SemResult()
    res.threadgroups_run = [(0, 0, 0)]
    try:
        case = leandiff._case(M.module, M.d, obs, res, M.seed, M.max_steps, stored=True,
                              uninit=bool(gaps))
        slots = leandiff._slots(M, M.d, obs.allocs) if M.d.pointer_fixups else []
    except leandiff.Skip as e:
        return str(e)
    case.update(keys, **({"access": {}} if gaps else {}))
    setup = leandiff.setup_facts(M, obs)
    del setup["tg"]                 # leaneval's, from its own setup (`LeanEval.withSetup`)
    return case, {e["file"]: bytes(data) for e, data, _ in obs.files}, slots, setup


def normal(case: dict, files: dict, slots: list) -> tuple:
    """The case without what the two sides write differently (module docstring)."""
    case = {k: v for k, v in case.items() if k not in IGNORED | {"slots"}}
    names = {}
    for a in case["allocs"]:
        a.pop("uid", None)
        if "store" in a and a["store"].startswith("#"):
            a["store"] = names.setdefault(a["store"], f"#{len(names)}")
        if "sparse" in a and a["sparse"]["type_size"] is None:
            a["sparse"]["type_size"] = 4
    views = {a["id"]: a["view"] for a in case["allocs"] if "view" in a}
    files = dict(files)
    for h, pos, *_ in slots:
        if h in views:
            h, pos = views[h][0], views[h][1] + pos
        f = bytearray(files[f"a{h}.bin"])
        f[pos:pos + 8] = bytes(8)
        files[f"a{h}.bin"] = bytes(f)
    return case, files


def lean_cases(dirs: list) -> list:
    """`leaneval --case` on launch directories: (case, files, slots, setup) or the reason it
    refuses."""
    exe = lean_bin("leaneval") / "leaneval"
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
        d = p / "case"
        case = json.loads((d / "case.json").read_text())
        files = {f.name: f.read_bytes() for f in d.glob("a*.bin")}
        out.append((case, files, case.get("slots", []), json.loads((d / "setup.json").read_text())))
    return out


def compare(launches: list, tmp: Path) -> int:
    """Compare Python's and Lean's case of each launch ((Machine right after its setup, its
    `python_case`, the gaps, the case keys)); the number compared with a case."""
    dirs = []
    for k, (M, _, gaps, keys) in enumerate(launches):
        p = tmp / f"launch{k}"
        keys = dict(keys, **({"access": {}} if gaps else {}))
        monitorlean.write_launch(p, air_file(M.module), M.d, [(0, 0, 0)], M.max_steps,
                                 M.seed, M.opt, case=keys, gaps=gaps)
        dirs.append(p)
    n = 0
    for (M, want, _, _), got in zip(launches, lean_cases(dirs), strict=True):
        where = f"{M.d.kernel} {[(b.index, b.buffer_id) for b in M.d.buffers]}"
        assert isinstance(want, str) == isinstance(got, str), (where, want if isinstance(want, str) else got)
        if isinstance(want, str):
            continue
        wcase, wfiles, wslots, wsetup = want
        gcase, gfiles, gslots, gsetup = got
        assert [s[:4] for s in wslots] == [s[:4] for s in gslots], where
        (wc, wf), (gc, gf) = normal(wcase, wfiles, wslots), normal(gcase, gfiles, gslots)
        for key in sorted(set(wc) | set(gc)):
            assert wc.get(key) == gc.get(key), (where, key, wc.get(key), gc.get(key))
        assert wf == gf, (where, sorted(k for k in wf if wf[k] != gf.get(k)))
        for st in (wsetup, gsetup):
            names = {}
            for a in st["allocs"]:
                if (a["store"] or "").startswith("#"):
                    a["store"] = names.setdefault(a["store"], f"#{len(names)}")
        for key in sorted(set(wsetup) | set(gsetup)):
            assert wsetup.get(key) == gsetup.get(key), (where, key, wsetup.get(key), gsetup.get(key))
        n += 1
    return n


def set_up(M, gaps=None, keys=KEYS) -> tuple:
    M.setup()
    return M, python_case(M, gaps, keys), gaps, keys


@pytest.fixture
def compare_setups(monkeypatch, tmp_path):
    """Every launch the test sets up (a Machine of seeded generated values, not an export's replay)
    is compared after it."""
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
        if M.fill is None and (obs is None or obs.memory is None):
            seen.append((M, python_case(M), None, KEYS))
    monkeypatch.setattr(Machine, "setup", spy)
    yield
    monkeypatch.setattr(Machine, "setup", setup)
    assert seen, "no launch was set up"
    compare(seen, tmp_path / "cmp")


@pytest.fixture(autouse=True)
def _imported(request):
    """The imported tests run with `compare_setups`."""
    if request.node.function.__module__ != __name__:
        request.getfixturevalue("compare_setups")


@pytest.mark.parametrize("mode", list(MODES))
@pytest.mark.parametrize("exact", [True, False])
def test_committed_cases(exact, mode, tmp_path):
    """The launches of the committed cases, their allocations' bytes as the snapshots (exact, or
    recorded but not valid: then generated), set up as each run that sets them up in Lean does."""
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
            opt = SemOptions(ftz=True) if mode == "diffexec" else SemOptions()
            launches.append(set_up(Machine(m, d, opt, case["seed"], case["max_steps_per_thread"]),
                                   keys=MODES[mode]))
        except StopDispatch:
            continue
    assert compare(launches, tmp_path) >= 70


BIG = 256 << 20
SPARSE = {
    # a paged sparse buffer, a window of exact bytes, a tensor extent
    "paged": ("float", [_bb(0, 16), _bb(1, 64, buffer_id="s", alloc_length=BIG, data=bytes(range(32)),
                                         extent=[0, 4096], extent_src="torch-input")], {}),
    "paged-half": ("half", [_bb(0, 16), _bb(1, 64, buffer_id="s", alloc_length=BIG, data=None)], {}),
    "offset": ("int", [_bb(0, 16), _bb(1, 64, buffer_id="s", offset=64, alloc_length=BIG,
                                      data_valid=False)], {}),
    # two views of one MTLBuffer with a logical length (a dense store of the 24 bytes they
    # span): neither is all of it, the case holds it in a holder made for them (`Rec.Views`)
    "views": ("int", [_bb(0, 16, buffer_id="s", alloc_length=BIG),
                      _bb(1, 16, buffer_id="s", offset=8, alloc_length=BIG, logical_length=12)], {}),
    # one from an offset that is not a multiple of 4: refused
    "views-unaligned": ("int", [_bb(0, 16, buffer_id="s", alloc_length=BIG),
                                _bb(1, 16, buffer_id="s", offset=6, alloc_length=BIG, logical_length=12)], {}),
}
# by both: views other than the finder's (`leandiff._views`)
REFUSED = {"views-unaligned", "sparse-views-unaligned"}


@pytest.mark.parametrize("variant", list(VARIANTS) + [f"sparse-{k}" for k in SPARSE])
def test_launch_variants(variant, tmp_path):
    tn, bufs, extra = VARIANTS.get(variant) or SPARSE[variant.removeprefix("sparse-")]
    m = mod("  ret void").text.replace('!"int", !"air.arg_name", !"in"', f'!"{tn}", !"air.arg_name", !"in"')
    d = Dispatch(kernel="k", dispatch_kind="threads", grid=(4, 1, 1), threads_per_threadgroup=(4, 1, 1),
                 buffers=bufs, **extra)
    want = 0 if variant in REFUSED else 1
    assert compare([set_up(Machine(parse_module(m, "t.ll"), d, SemOptions(), 3, 1000))], tmp_path) == want


def test_access_gaps(tmp_path):
    """An access-set run's gaps: their exact and generated bytes start uninitialised (`uninit`)."""
    gap = np.zeros(48, bool)
    gap[4:20] = True
    gap[40:48] = True
    d = Dispatch(kernel="k", dispatch_kind="threads", grid=(4, 1, 1), threads_per_threadgroup=(4, 1, 1),
                 buffers=[_bb(0, 16, buffer_id="x", alloc_length=48),
                          _bb(1, 16, buffer_id="y", offset=16, alloc_length=48, data_valid=False)])
    M = Machine(mod("  ret void"), d, SemOptions(), 5, 1000)
    assert compare([set_up(M, {"x": gap, "y": gap})], tmp_path) == 1


def test_large_generated_fill(tmp_path):
    """Whole MTLBuffers over 4096 bytes prefilled with generated bytes before their snapshots (one
    recorded but not valid): the setup generated bytes, in Lean's case, the interpreter's and the
    access-set runs' reference (`tests/perf_ref.py` `setup_machine`, numpy's fill of large regions)."""
    from perf_ref import setup_machine
    n = 8192
    d = Dispatch(kernel="k", dispatch_kind="threads", grid=(4, 1, 1), threads_per_threadgroup=(4, 1, 1),
                 buffers=[_bb(0, n, buffer_id="y", alloc_length=n, data=bytes(n)),
                          _bb(1, n, buffer_id="x", alloc_length=n, data=bytes(n), data_valid=False)])
    launch = set_up(Machine(mod("  ret void"), d, SemOptions(), 5, 1000))
    assert launch[0].generated and compare([launch], tmp_path) == 1
    R = setup_machine()(mod("  ret void"), d, SemOptions(), 5, 1000)
    R.setup()
    assert R.generated
