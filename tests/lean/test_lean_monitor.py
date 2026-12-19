"""The Lean taint monitor run on the Lean evaluator (lean/AIRLean/Sem/Monitor.lean)
against the Python interpreter, through `lake exe airlean-bin monitorcheck`
(lean/Cmd/MonitorCheck.lean) on tests/leandiff.py cases.

For each case Lean models, the tier of every finding both report (kind and line) must agree, up to
the documented model choices of docs/lean.md ("Taint monitor in the evaluator"), and the shadow tag
of every value the traced thread produced must agree while both traces run the same lines.
"""
from __future__ import annotations

import json
import shutil
import subprocess
from pathlib import Path

import leandiff
import numpy as np
import pytest
from air_ref import air_file
from conftest import lean_bin
from sem_ref import SemOptions, run_dispatch

from airlean.dispatch import DEFINITE, SUSPECT, BufferBinding, Dispatch
from airlean.lean import monitor as monitorlean

ROOT = Path(__file__).resolve().parents[2]
CASES = leandiff.corpus_dir()
pytestmark = pytest.mark.lean


def run_monitor(exe: Path, cases: list[Path], tables: bool = True, math: Path | None = None) -> list[dict]:
    """monitorcheck on `cases`, with this GPU's reciprocal table and, with `tables`, its math
    tables (the committed cases' expectations were recorded without them) or those in `math`."""
    from airlean.gpu import mathtab
    rcp = monitorlean.rcp_file()
    math = math or (mathtab.table_file(measure_missing=False) if tables else None)
    r = subprocess.run([str(exe)] + (["--math", str(math)] if math else []) + (["--rcp", str(rcp)] if rcp else []),
                       input="".join(f"{c}\n" for c in cases), capture_output=True, text=True,
                       timeout=1800)
    assert r.returncode == 0, r.stderr[-2000:]
    return [json.loads(x) for x in r.stdout.splitlines()]


def _tag(t: str) -> str:
    """One tag per element, or one for all when they are equal (Python keeps a scalar shadow for
    a whole vector where Lean keeps one per element, and the other way round)."""
    xs = t.split(",")
    return xs[0] if len(set(xs)) == 1 else t


def compare(case: Path, got: dict) -> dict:
    """Lean's findings and trace tags against the interpreter's recorded ones (`expect`).
    Returns lists of disagreements: `tier` (kind, line, Lean's tier, Python's), `lean_only`,
    `python_only` (findings one side does not report) and `tags` (index, line, Lean, Python)."""
    want = leandiff.expected(case)
    py = {(f["kind"], f["line"]): f["tier"] for f in want.get("findings", [])}
    lean = {(f["kind"], f["line"]): f["tier"] for f in got.get("findings", [])}
    out = {"tier": [], "lean_only": [], "python_only": [], "tags": [], "trace_end": None}
    for k, t in sorted(lean.items()):
        if k not in py:
            out["lean_only"].append((*k, t))
        elif py[k] != t:
            out["tier"].append((*k, t, py[k]))
    out["python_only"] = sorted((*k, t) for k, t in py.items() if k not in lean)
    pt, lt = want.get("trace") or [], got.get("trace") or []
    for i, (p, q) in enumerate(zip(pt, lt)):
        if p[0] != q[0]:
            out["trace_end"] = (i, p[0], q[0])
            break
        if q[1:] == ["!"]:      # Lean stopped at a fault there
            break
        a = _tag(q[1]) if len(q) > 1 else ""
        b = _tag(p[2]) if len(p) > 2 else ""
        if a != b:
            out["tags"].append((i, p[0], a, b))
    return out


@pytest.fixture(scope="module")
def monitorcheck() -> Path:
    return lean_bin("monitorcheck") / "monitorcheck"


def weaker(lean: str, py: str) -> bool:
    """Lean's tag says exact where Python's does not, for the value or an element of it (races
    are not modelled: Python tags racing reads `race`)."""
    ls, ps = lean.split(","), py.split(",")
    if len(ls) == 1:        # one shadow for the whole value
        ls = ls * len(ps)
    if len(ps) == 1:
        ps = ps * len(ls)
    return any(a in ("", "0") and b not in ("", "0", "race") for a, b in zip(ls, ps))


def known_tier() -> set:
    """Tier disagreements on the committed cases: none, except without this GPU's reciprocal
    table, where idx_div's fast-math division on an index path (exact in the recorded Python
    run) is approximate in Lean."""
    if monitorlean.rcp_file():
        return set()
    return {("idx_div", "oob-write", 101, "suspect", "definite")}


def test_weaker():
    assert weaker("", "t") and weaker("t,0", "t,a") and weaker("0,0", "a")
    assert not weaker("a", "") and not weaker("", "race") and not weaker("t", "a,0")


def test_monitor_matches_interpreter(monitorcheck):
    """Lean never says exact where Python does not, and its tiers are Python's up to the model
    choices above. Lean may be more tainted (its measured approximations are coarser)."""
    cases = leandiff.case_dirs([CASES])
    got = run_monitor(monitorcheck, cases, tables=False)
    tiers, weak, lean_only, ok = set(), [], set(), 0
    for c, g in zip(cases, got):
        assert g["status"] in ("ok", "unsupported"), (c.name, g)
        if g["status"] != "ok":
            continue
        ok += 1
        d = compare(c, g)
        name = c.name.rsplit("-", 1)[0]
        # a run cut short (an unsupported construct) sees only a prefix of Python's, and one
        # that did not compute some values (float SIMD reductions) is unknown from there: a
        # SUSPECT where Python has a DEFINITE is not a disagreement
        partial = g.get("cut") or g.get("unknown")
        tiers |= {(name, *x) for x in d["tier"] if not (partial and x[2] == "suspect")}
        weak += [(name, *x) for x in d["tags"] if weaker(x[2], x[3])]
        lean_only |= {(name, *x) for x in d["lean_only"]}
    assert ok >= 70
    assert tiers == known_tier()
    assert weak == []
    assert lean_only == set()


@pytest.mark.parametrize("measured", [False, True])
def test_simdgroup_matrix_multiply(monitorcheck, tmp_path, measured):
    """simdgroup_matrix fills, loads and stores move exact elements; a multiply-accumulate is a
    collective whose results the monitor computes as the replay does. Without the GPU's math
    tables (`--math`) a product is not computed: the run goes on past it with the results unknown
    (tainted), so a fault after it whose address does not depend on them can still be decided.
    With them every value the traced thread made has the interpreter's tag (sgmm_frag_lane), and
    a load with a negative origin is a DEFINITE out-of-bounds read in both (sgmm_neg_origin)."""
    from test_lean_mathtab import synthetic
    math = None
    if measured:
        math = tmp_path / "tab.bin"
        math.write_bytes(synthetic())
    cases = [CASES / "sgmm_frag_lane-303393fa49", CASES / "sgmm_neg_origin-9f21243b9b"]
    lane, neg = run_monitor(monitorcheck, cases, tables=False, math=math)
    assert lane["status"] == "ok" and lane["cut"] is None, lane
    assert lane["unknown"] == (None if measured else "simdgroup_matrix"), lane
    assert (compare(cases[0], lane)["tags"] == []) == measured
    assert neg["unknown"] is None and {(f["kind"], f["tier"]) for f in neg["findings"]} == \
        {("oob-read", DEFINITE), ("oob-write", DEFINITE)}, neg


def test_simdgroup_matrix_address_taint(monitorcheck, tmp_path):
    """sgmm_neg_origin with its origin and stride bytes (setBytes `o`) generated: the element
    addresses are not exact (`matAddrSh`), so the load's and the store's out-of-bounds accesses
    are SUSPECT."""
    case = tmp_path / "c"
    shutil.copytree(CASES / "sgmm_neg_origin-9f21243b9b", case)
    j = json.loads((case / "case.json").read_text())
    j["allocs"][2]["generated"] = [[0, 32]]
    (case / "case.json").write_text(json.dumps(j))
    (got,) = run_monitor(monitorcheck, [case], tables=False)
    assert {(f["kind"], f["tier"]) for f in got["findings"]} == \
        {("oob-read", SUSPECT), ("oob-write", SUSPECT)}, got


# A threadgroup array and a kernel where thread i reads tg[(i + 1) % 4], then (after a barrier
# or not) writes tg[i], and stores 1 to out[the value read].
TG = "@tg = internal addrspace(3) global [64 x i32] undef, align 4\n"
NEXT = """  %n = add i32 %gid, 1
  %m = and i32 %n, 3
  %tp = getelementptr inbounds [64 x i32], [64 x i32] addrspace(3)* @tg, i32 0, i32 %m
  %v = load i32, i32 addrspace(3)* %tp, align 4
{bar}  %wp = getelementptr inbounds [64 x i32], [64 x i32] addrspace(3)* @tg, i32 0, i32 %gid
  store i32 0, i32 addrspace(3)* %wp, align 4
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %v
  store i32 1, i32 addrspace(1)* %p, align 4
  ret void"""
BAR = "  call void @air.wg.barrier(i32 2, i32 1, i32 1)\n"


def launch(body, extra=""):
    from test_sem_ir import mod
    n = 4
    d = Dispatch(kernel="k", dispatch_kind="threads", grid=(n, 1, 1),
                 threads_per_threadgroup=(n, 1, 1),
                 buffers=[BufferBinding(0, 4 * n, data=bytes(4 * n), data_valid=True),
                          BufferBinding(1, 4 * n, data=np.arange(n, dtype=np.int32).tobytes(),
                                        data_valid=True)])
    return mod(body, extra), d


def monitor_kinds(monitorcheck, tmp_path, m, d) -> dict:
    name = leandiff.export(tmp_path, m, d, "all", 100_000, 0, SemOptions(), aliasing=True)
    got = run_monitor(monitorcheck, [tmp_path / name])[0]
    assert got["status"] == "ok", got
    return {f["kind"]: f["tier"] for f in got["findings"]}


@pytest.mark.parametrize("bar", [False, True])
def test_uninitialised_threadgroup_read_or_race(monitorcheck, tmp_path, bar):
    """Without a barrier each read races with its neighbour's write: no uninitialised read (a
    race symptom, Machine.finalize_uninit); with one, every read is a genuine uninitialised read
    in every schedule, DEFINITE in both."""
    m, d = launch(NEXT.format(bar=BAR if bar else ""), TG)
    py = {f.kind: f.tier for f in run_dispatch(m, d, tg_sample="all").findings}
    lean = monitor_kinds(monitorcheck, tmp_path, m, d)
    if bar:
        assert py["uninit-read"] == lean["uninit-read"] == DEFINITE
    else:
        assert "race" in py and "uninit-read" not in py and "uninit-read" not in lean


# Thread i reads in[i + 8] (past the end), then writes out[i + 8] at an exact address.
OOB_THEN_OOB = """  %a = add i32 %gid, 8
  %ip = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %a
  %v = load i32, i32 addrspace(1)* %ip, align 4
  %op = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %a
  store i32 %v, i32 addrspace(1)* %op, align 4
  %op2 = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  store i32 %v, i32 addrspace(1)* %op2, align 4
  ret void"""


def test_thread_goes_on_after_an_out_of_bounds_access(monitorcheck, tmp_path):
    """Like the interpreter, a thread goes on after an out-of-bounds access (the load gives an
    unknown value, the store writes nothing): the later DEFINITE out-of-bounds write is found
    too (MLX rader_fft, regress_mlx4740_fft), and the unknown value stored is not one."""
    m, d = launch(OOB_THEN_OOB)
    py = {f.kind: f.tier for f in run_dispatch(m, d, tg_sample="all").findings}
    lean = monitor_kinds(monitorcheck, tmp_path, m, d)
    assert py == lean == {"oob-read": DEFINITE, "oob-write": DEFINITE}


@pytest.mark.slow
def test_launch_over_64_mib_is_checked(monitorcheck):
    """The monitor builds the case memory from the launch (no case files), so a launch with
    inputs over 64 MiB and under monitorlean.MAX_BYTES (MLX #4807's merge sort, 67 MB; N77,
    106 MB) is checked: its DEFINITE out-of-bounds write stays DEFINITE. Past MAX_BYTES it is
    unchecked."""
    m, d = launch("""  %i = add i32 %gid, 4
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %i
  store i32 1, i32 addrspace(1)* %p, align 4
  ret void""")
    n = 110 << 20
    d.buffers[1] = BufferBinding(1, n, data=bytes(n), data_valid=True)
    r = run_dispatch(m, d)
    monitorlean.check(air_file(m), d, r)
    (f,) = [f for f in r.findings if f.kind == "oob-write"]
    assert f.tier == DEFINITE and f.details["lean_monitor"] == DEFINITE, f.details
    assert monitorlean.no_case(air_file(m), d) is None
    d.buffers[1] = BufferBinding(1, monitorlean.MAX_BYTES, data=None)
    assert monitorlean.no_case(air_file(m), d).startswith("inputs of ")


# the address of `in` through private memory: its roots are unknown
VIA_ALLOCA = """  %a = alloca i32 addrspace(1)*, align 8
  store i32 addrspace(1)* %in, i32 addrspace(1)** %a, align 8
  %in1 = load i32 addrspace(1)*, i32 addrspace(1)** %a, align 8
"""


@pytest.mark.parametrize("via", [False, True], ids=["direct", "via-alloca"])
@pytest.mark.parametrize("nil", [True, False])
def test_unbound_or_nil_buffer(monitorcheck, tmp_path, nil, via):
    """A read through a buffer bound to nil is a DEFINITE null access; one through a buffer the
    recording says nothing about (unbound, address 0 on the GPU) is SUSPECT, in both, also when
    the address's roots are unknown (it went through private memory)."""
    m, d = launch((VIA_ALLOCA if via else "") + """  %p = getelementptr inbounds i32, i32 addrspace(1)* {in}, i32 %gid
  %v = load i32, i32 addrspace(1)* %p, align 4
  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  store i32 %v, i32 addrspace(1)* %q, align 4
  ret void""".replace("{in}", "%in1" if via else "%in"))
    d.buffers = d.buffers[:1]
    if nil:
        d.nil_buffers = [1]
    py = {f.kind: f.tier for f in run_dispatch(m, d, tg_sample="all").findings}
    lean = monitor_kinds(monitorcheck, tmp_path, m, d)
    assert py == lean == {"oob-read": DEFINITE if nil else SUSPECT}


@pytest.mark.parametrize("forms", [False, True])
def test_resources_only_a_formed_pointer_reaches(monitorcheck, tmp_path, forms):
    """An encoder's useResource list (every indirect command buffer launch has one) matters only
    to a kernel that forms pointers from data (`_forms_pointers`): without one the case leaves
    the resources out and Lean checks it; with one it is not a case."""
    m, d = launch(("  %wild = inttoptr i64 64 to i32 addrspace(1)*\n" if forms else "") + OOB_THEN_OOB)
    d.resources = [BufferBinding(-1, 64, data=bytes(64), data_valid=True, buffer_id="r")]
    if forms:
        with pytest.raises(leandiff.Skip, match="stored pointers"):
            leandiff.export(tmp_path, m, d, "all", 100_000, 0, SemOptions())
    else:
        assert monitor_kinds(monitorcheck, tmp_path, m, d) == {"oob-read": DEFINITE, "oob-write": DEFINITE}


def test_thread_goes_on_after_a_division_by_zero(monitorcheck, tmp_path):
    """Like the interpreter, a thread goes on after a division by zero (an unknown result): the
    second division by zero is found too."""
    m, d = launch("""  %z = sub i32 %gid, %gid
  %a = udiv i32 1, %z
  %b = udiv i32 2, %z
  %c = add i32 %a, %b
  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  store i32 %c, i32 addrspace(1)* %q, align 4
  ret void""")
    py = {(f.kind, f.line, f.tier) for f in run_dispatch(m, d, tg_sample="all").findings}
    name = leandiff.export(tmp_path, m, d, "all", 100_000, 0, SemOptions())
    got = run_monitor(monitorcheck, [tmp_path / name])[0]
    lean = {(f["kind"], f["line"], f["tier"]) for f in got["findings"]}
    assert len(py) == 2 and py == lean


def test_fill_down_from_an_inactive_lane(monitorcheck, tmp_path):
    """shuffle_and_fill_down with a constant filling operand: the last active lane reads the next
    lane's value (not the filling one), and that lane is inactive: a DEFINITE inactive-lane
    read in both (PyTorch #207536; Lean tainted it as if it read the filling operand)."""
    m, d = launch("""  %v = call i32 @air.simd_shuffle_and_fill_down.s.i32(i32 %gid, i32 0, i16 1, i16 32)
  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  store i32 %v, i32 addrspace(1)* %q, align 4
  ret void""", "declare i32 @air.simd_shuffle_and_fill_down.s.i32(i32, i32, i16, i16)\n")
    py = {f.kind: f.tier for f in run_dispatch(m, d, tg_sample="all").findings}
    lean = monitor_kinds(monitorcheck, tmp_path, m, d)
    assert py == lean == {"inactive-lane-read": DEFINITE}


def test_check_confirms_and_lowers(monitorcheck, monkeypatch, tmp_path):
    """monitorlean.check: a DEFINITE oob-write Lean also finds stays DEFINITE (lean_monitor
    "definite"); one Lean does not support is a tool failure (a Mismatch under pytest, a
    ToolError outside it); one Lean cannot check (no case, or a partial run without it) is
    SUSPECT; without monitorcheck the run stops."""
    from airlean.errors import ToolError
    from airlean.lean import exe as leanexe
    m, d = launch("""  %i = add i32 %gid, 4
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %i
  store i32 1, i32 addrspace(1)* %p, align 4
  ret void""")

    def checked():
        r = run_dispatch(m, d)
        monitorlean.check(air_file(m), d, r)
        return next(f for f in r.findings if f.kind == "oob-write")
    f = checked()
    assert f.tier == DEFINITE and f.details["lean_monitor"] == DEFINITE
    monkeypatch.setattr(monitorlean, "lean_tiers", lambda *a: ({("oob-write", f.line): SUSPECT}, ""))
    with pytest.raises(leanexe.Mismatch, match="does not support DEFINITE oob-write"):
        checked()
    monkeypatch.setattr(leanexe, "strict", lambda: False)
    with pytest.raises(ToolError, match="does not support DEFINITE oob-write"):
        checked()
    monkeypatch.setattr(leanexe, "strict", lambda: True)
    monkeypatch.setattr(monitorlean, "lean_tiers", lambda *a: (None, "unsupported: atomic"))
    f = checked()
    assert f.tier == SUSPECT and f.details["lean_monitor"] == "unchecked: unsupported: atomic"
    # a partial run (cut short, or with values Lean does not compute) decides only DEFINITE
    monkeypatch.setattr(monitorlean, "lean_tiers", lambda *a: ({}, "unsupported: atomic"))
    f = checked()
    assert f.tier == SUSPECT and f.details["lean_monitor_lowered"]
    assert f.details["lean_monitor"] == "unchecked: not found in a partial run: unsupported: atomic"
    monkeypatch.setattr(leanexe, "BIN", tmp_path)
    with pytest.raises(ToolError, match="needs `lake exe monitorcheck`: no monitorcheck"):
        checked()


# Every thread stores 16 to out[4] (byte 16 of the MTLBuffer), reads it back as in[0] and writes
# out[in[0] + gid]: out of bounds only if the store reached `in`.
THROUGH_VIEW = """  %p0 = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 4
  store i32 16, i32 addrspace(1)* %p0, align 4
  %v = load i32, i32 addrspace(1)* %in, align 4
  %a = add i32 %v, %gid
  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %a
  store i32 1, i32 addrspace(1)* %q, align 4
  ret void"""
# Every thread stores to out[in[5] & 3] (in[5]: generated bytes, so the address is not exact and
# all of out may have been written), then writes out[in[0] + gid + 4] (in[0] = 4): out of bounds,
# with an address that is not exact either, since in[0] is out[4].
TAINTED_VIEW = """  %gp = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 5
  %g = load i32, i32 addrspace(1)* %gp, align 4
  %j = and i32 %g, 3
  %p0 = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %j
  store i32 16, i32 addrspace(1)* %p0, align 4
  %v = load i32, i32 addrspace(1)* %in, align 4
  %b = add i32 %v, %gid
  %a = add i32 %b, 4
  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %a
  store i32 1, i32 addrspace(1)* %q, align 4
  ret void"""
MEM = np.arange(16, dtype=np.int32).tobytes()


@pytest.mark.parametrize("how,body,want", [("views", THROUGH_VIEW, DEFINITE), ("spaces", THROUGH_VIEW, DEFINITE),
                                           ("tainted", TAINTED_VIEW, SUSPECT)])
def test_views_of_one_buffer_share_bytes(monitorcheck, tmp_path, how, body, want):
    """Bindings of one MTLBuffer share its bytes and their shadows (`Machine._link_views`):
    views with logical lengths (out: bytes 0 to 31, in: 16 to 47), or the whole buffer bound in
    the device and the constant address space (in at offset 16). Lean's views are allocations of
    their own that pass every write to the others, a store's bytes and shadows, and what a write
    through an address that is not exact may have changed (`tainted`: in's bytes 32 to 47 are
    not recorded)."""
    from air_ref.parse import parse_module
    from test_sem_ir import DECLS, DL, HDR, MD
    hdr, md = HDR, MD
    if how == "spaces":
        hdr = hdr.replace("i32 addrspace(1)* %in", "i32 addrspace(2)* %in")
        md = md.replace("i32 addrspace(1)*, i32 addrspace(1)*, i32", "i32 addrspace(1)*, i32 addrspace(2)*, i32")
        md = md.replace('!"air.read", !"air.address_space", i32 1', '!"air.read", !"air.address_space", i32 2')
        body = body.replace("i32 addrspace(1)* %in", "i32 addrspace(2)* %in")
    m = parse_module(DL + hdr + body + "\n}\n" + DECLS + md, "t.ll")
    whole = how == "spaces"
    view = {} if whole else {"logical_length": 32}
    bufs = [BufferBinding(0, 64, buffer_id="0xb", alloc_length=64, data=MEM[:32 if how == "tainted" else 64],
                          data_valid=True, **view),
            BufferBinding(1, 48, offset=16, buffer_id="0xb", alloc_length=64,
                          data=None if how == "tainted" else MEM[16:], data_valid=True, **view)]
    d = Dispatch(kernel="k", dispatch_kind="threads", grid=(4, 1, 1), threads_per_threadgroup=(4, 1, 1),
                 buffers=bufs)
    py = {f.kind: f.tier for f in run_dispatch(m, d, tg_sample="all").findings
          if f.kind in monitorlean.MONITORED}
    lean = monitor_kinds(monitorcheck, tmp_path, m, d)
    assert py == lean == {"oob-write": want}


# `in` holds a pointer the host stored (an argument buffer) to the 8 ints of resource `src`.
STORED = {
    # every thread reads src[gid + 6] through it: out of bounds from thread 2 on
    "pointer": """  %s = load i32 addrspace(1)*, i32 addrspace(1)* addrspace(1)* %in, align 8
  %i = add i32 %gid, 6
  %q = getelementptr inbounds i32, i32 addrspace(1)* %s, i32 %i
  %v = load i32, i32 addrspace(1)* %q, align 4
  %o = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  store i32 %v, i32 addrspace(1)* %o, align 4
  ret void""",
    # the pointer's low 32 bits as an index: 0 in the interpreter's encoding, not on the GPU
    "integer": """  %h = bitcast i32 addrspace(1)* addrspace(1)* %in to i64 addrspace(1)*
  %x = load i64, i64 addrspace(1)* %h, align 8
  %t = trunc i64 %x to i32
  %b = add i32 %t, %gid
  %i = add i32 %b, 4
  %o = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %i
  store i32 1, i32 addrspace(1)* %o, align 4
  ret void""",
    # an 8-byte integer holder (`ulong`): its GPU address read as a pointer; out[src[gid + 4]]
    # is out of bounds
    "integer-holder": """  %s = load i32 addrspace(1)*, i32 addrspace(1)* addrspace(1)* %in, align 8
  %i = add i32 %gid, 4
  %q = getelementptr inbounds i32, i32 addrspace(1)* %s, i32 %i
  %v = load i32, i32 addrspace(1)* %q, align 4
  %o = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %v
  store i32 1, i32 addrspace(1)* %o, align 4
  ret void""",
}


@pytest.mark.parametrize("how", list(STORED))
def test_pointer_stored_by_the_host(monitorcheck, tmp_path, how):
    """Argument buffers (`Machine._setup_pointer_targets`): the case holds the resource, where
    the setup stored each pointer and the bytes the host stored there; Lean stores its own
    pointer there. A pointer loaded from it is exact, so the read past `src` is DEFINITE in both;
    its bytes read as an integer are the GPU address the host stored (as the replay reads them),
    so the write they index is DEFINITE too. A holder of 8-byte integers keeps the GPU address,
    which Lean maps through the recorded `gpu_address` ranges (`gaSubst`) as the interpreter's
    `ga_table` does: the write indexed by what it reads in `src` is DEFINITE."""
    from air_ref.parse import parse_module
    from test_sem_ir import DECLS, DL, HDR, MD
    hdr = HDR.replace("i32 addrspace(1)* %in", "i32 addrspace(1)* addrspace(1)* %in")
    md = MD.replace("i32 addrspace(1)*, i32 addrspace(1)*, i32", "i32 addrspace(1)*, i32 addrspace(1)* addrspace(1)*, i32")
    md = md.replace('i32 4, !"air.arg_type_name", !"int", !"air.arg_name", !"in"',
                    'i32 8, !"air.arg_type_name", !"%s", !"air.arg_name", !"in"'
                    % ("ulong" if how == "integer-holder" else "int*"))
    m = parse_module(DL + hdr + STORED[how] + "\n}\n" + DECLS + md, "t.ll")
    d = Dispatch(kernel="k", dispatch_kind="threads", grid=(4, 1, 1), threads_per_threadgroup=(4, 1, 1),
                 buffers=[BufferBinding(0, 16, buffer_id="out", alloc_length=16, data=bytes(16), data_valid=True),
                          BufferBinding(1, 8, buffer_id="args", alloc_length=8, data_valid=True,
                                        data=(0x10000080000).to_bytes(8, "little"))],
                 resources=[BufferBinding(-1, 32, buffer_id="src", alloc_length=32, data_valid=True,
                                          data=np.arange(8, dtype=np.int32).tobytes(), gpu_address=0x10000080000)],
                 pointer_fixups=[{"in": "buffer", "index": 1, "offset": 0, "target": "src", "target_offset": 0}])
    py = {f.kind: f.tier for f in run_dispatch(m, d, tg_sample="all").findings}
    kind = "oob-read" if how == "pointer" else "oob-write"
    assert py == {kind: DEFINITE}
    name = leandiff.export(tmp_path, m, d, "all", 100_000, 0, SemOptions(), aliasing=True)
    case = json.loads((tmp_path / name / "case.json").read_text())
    if how == "integer-holder":
        assert "slots" not in case or case["slots"] == []
        assert case["gpu_addresses"] == [[0x10000080000, 0x10000080020, 2, 0]]
    else:
        # in[0] points to byte 0 of `src`; the host stored its GPU address there
        assert case["slots"] == [[1, 0, 2, 0, 0x10000080000]]
        (tmp_path / name / "a1.bin").write_bytes(bytes(8))     # Lean stores the pointer itself
    (got,) = run_monitor(monitorcheck, [tmp_path / name])
    lean = {f["kind"]: f["tier"] for f in got["findings"]}
    assert lean == py and got["unknown"] is None and got["cut"] is None, got


# Every thread polls in[0] (1) with an atomic add of 0 until it is not 0, then writes out[gid + 4].
POLL = """  br label %loop
loop:
  %v = atomicrmw add i32 addrspace(1)* %in, i32 0 monotonic
  %c = icmp eq i32 %v, 0
  br i1 %c, label %loop, label %done
done:
  %i = add i32 %gid, 4
  %q = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %i
  store i32 1, i32 addrspace(1)* %q, align 4
  ret void"""


def test_atomic_values_are_computed(monitorcheck, tmp_path):
    """The monitor computes an atomic as the interpreter does, in its order, and keeps the result
    and the allocation's bytes unknown (tainted): the polling loop ends (with a result of zero it
    would spin to the step budget, leaving the write after it unchecked), and the write after
    it, whose address does not depend on the atomic, is DEFINITE in both."""
    m, d = launch(POLL)
    d.buffers[1].data = np.ones(4, dtype=np.int32).tobytes()
    py = {f.kind: f.tier for f in run_dispatch(m, d, tg_sample="all").findings}
    name = leandiff.export(tmp_path, m, d, "all", 100_000, 0, SemOptions())
    (got,) = run_monitor(monitorcheck, [tmp_path / name])
    assert got["cut"] is None and got["unknown"] == "atomic", got
    assert py == {f["kind"]: f["tier"] for f in got["findings"]} == {"oob-write": DEFINITE}


def test_error_answer_is_a_tool_failure(monitorcheck, monkeypatch, tmp_path):
    """monitorcheck answering `error` for a case (it could not read what the export wrote: a bug
    of the reader or the export, not a construct it does not model) stops the run (exit 4)
    instead of leaving the finding SUSPECT."""
    from airlean.errors import ToolError
    m, d = launch("""  %i = add i32 %gid, 4
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %i
  store i32 1, i32 addrspace(1)* %p, align 4
  ret void""")
    name = leandiff.export(tmp_path, m, d, "all", 100_000, 0, SemOptions())
    case = tmp_path / name / "case.json"
    j = json.loads(case.read_text())
    del j["bindings"]
    case.write_text(json.dumps(j))
    (got,) = run_monitor(monitorcheck, [tmp_path / name])
    assert got["status"] == "error", got
    monkeypatch.setattr(monitorlean, "run", lambda cases: [got])
    r = run_dispatch(m, d)
    with pytest.raises(ToolError, match="monitorcheck failed on k: .*bindings"):
        monitorlean.check(air_file(m), d, r)


@pytest.mark.gpu
def test_fast_division_matches_interpreter(monitorcheck):
    """FastDiv.fdiv against tests/sem_ref/fastdiv.py, bit for bit, on edge cases (zeros, denormals,
    infinities, NaN, the largest and smallest exponents) and random bit patterns."""
    rcp = monitorlean.rcp_file()
    if rcp is None:
        pytest.skip("no reciprocal table of this GPU")
    from sem_ref.fastdiv import fast_div
    from sem_ref.layout import f32_bits, f32_from_bits
    g = fast_div()
    edge = [0, 0x80000000, 1, 0x807FFFFF, 0x800000, 0x3F800000, 0x7F7FFFFF, 0x7F800000,
            0xFF800000, 0x7FC00000, 0x3F7FFFFF, 0x00FFFFFF, 0x7E800000, 0x7F000000, 0x01000000]
    rng = np.random.default_rng(3)
    xs = [(a, b) for a in edge for b in edge] + \
        list(zip(rng.integers(0, 1 << 32, 4000).tolist(), rng.integers(0, 1 << 32, 4000).tolist()))
    r = subprocess.run([str(monitorcheck), "--fdiv", str(rcp)], capture_output=True, text=True,
                       input="".join(f"{a} {b}\n" for a, b in xs), timeout=600)
    got = [int(x) for x in r.stdout.split()]
    want = [f32_bits(g(f32_from_bits(a), f32_from_bits(b))) for a, b in xs]
    bad = [(hex(a), hex(b), hex(u), hex(v)) for (a, b), u, v in zip(xs, got, want) if u != v]
    assert len(got) == len(xs) and bad == []


TEXTURED = {
    # a texel of a texture of its own (unknown) stored; the write past o does not rest on it
    "unknown-texel": ("texture2d<float, access::read> t [[texture(0)]]",
                      "o[i] = int(t.read(uint2(i, 0)).x); o[i + 1] = 1;", (125, 32), None, "oob-write", DEFINITE),
    # the address rests on that texel: unknown (zero in Lean's run)
    "unknown-index": ("texture2d<uint, access::read> t [[texture(0)]]", "o[t.read(uint2(i, 0)).x + 8u] = 1;",
                      (53, 8), None, "oob-write", SUSPECT),
    # the address rests on a size query, which is exact
    "query": ("texture2d<uint, access::read> t [[texture(0)]]", "o[i + t.get_width() - 7u] = 1;",
              (53, 8), None, "oob-write", DEFINITE),
    # a texel of a texture made from the bound buffer `raw` indexes src out of bounds
    "buffer-texel": ("texture2d<uint, access::read> t [[texture(0)]], device const uint* raw [[buffer(1)]], "
                     "device const int* src [[buffer(2)]]", "o[i] = src[t.read(uint2(i, 0)).x];",
                     (53, 8), "raw", "oob-read", DEFINITE),
    # the texel after this launch stored 200 there: not the launch's bytes (no texture fence
    # orders the store before the read: the old texel or 200), unknown. The finder does not
    # take it (docs/lean.md, "What the finder does not take"): the launch is not analysed
    "written-texel": ("texture2d<uint, access::read> t [[texture(0)]], device uint* raw [[buffer(1)]], "
                      "device const int* src [[buffer(2)]]",
                      "raw[i] = 200u; o[i] = src[t.read(uint2(i, 0)).x];", (53, 8), "raw", "oob-read", None),
    # its writes change raw's bytes: not modelled
    "writable": ("texture2d<uint, access::read_write> t [[texture(0)]], device const uint* raw [[buffer(1)]]",
                 "t.write(uint4(1), uint2(i, 0)); o[i + 1] = int(raw[i]);", (53, 8), "raw", "oob-write", SUSPECT),
}


@pytest.mark.toolchain
@pytest.mark.parametrize("how", list(TEXTURED))
def test_launches_with_textures(how, tmp_path, monkeypatch):
    """Textures as the replay models them (`Check/Texture.lean`, tests/lean/test_lean_texture.py): size
    queries exact, a texel of a read-only texture made from a bound buffer exact while its bytes
    are the launch's and exact, other texels unknown; a writable texture made from a bound buffer
    ends the run. Lean's tier of the finding (asked also where the interpreter's is SUSPECT)."""
    import struct

    from test_lean_texture import OUT, _buf, _tex, run
    lean = {}
    check = monitorlean.check

    def spy(ll, d, res, **kw):
        tiers, why = monitorlean.lean_tiers(ll, d, res, res.findings, 2_000_000, 0, SemOptions())
        lean.update(tiers or {}, why=why)
        return check(ll, d, res, **kw)
    monkeypatch.setattr(monitorlean, "check", spy)
    params, body, (fmt, w), bid, kind, want = TEXTURED[how]
    raw = struct.pack("<8I", 0, 1, 2, 3, 4, 5, 6, 100)
    bufs = [_buf(0, bytes(32), "0xa")] + ([_buf(1, raw, "raw"), _buf(2, bytes(32), "0xc")] if bid else [])
    out = run(tmp_path, f"{params}, {OUT}", body, bufs, [_tex(0, fmt, w, 1, bid, 32 if bid else None)], threads=8)
    if want is None:        # the finder does not take it; the interpreter (as the reference
        if out.not_analysed:  # stage B of test_lean_finder_case) finds it SUSPECT
            assert out.findings == [] and "a texel an exact store changed" in out.not_analysed[0][1]
            return
        want = SUSPECT
    (f,) = [f for f in out.findings if f.kind == kind]
    assert f.tier == want, f
    assert (lean.get((kind, f.line)) == DEFINITE) == (want == DEFINITE), lean
    if how == "writable":
        assert (
            "a writable texture made from buffer raw" in lean["why"]
            or "aliased buffer texture write" in lean["why"]
        ), lean


def test_sdiv_overflow_on_uninit_dividend_stays_suspect(monitorcheck, tmp_path):
    """An uninitialised dividend whose bits equal INT_MIN divided by -1 must NOT yield a
    DEFINITE finding: its bits vary between runs (`Sh.bitsExact`, E3 mutant kill)."""
    body = """  %a = alloca i32, align 4
  %u = load i32, i32* %a, align 4
  %z = xor i32 %u, %u
  %v = or i32 %z, -2147483648
  %q = sdiv i32 %v, -1
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  store i32 %q, i32 addrspace(1)* %p, align 4
  ret void"""
    m, d = launch(body)
    lean = monitor_kinds(monitorcheck, tmp_path, m, d)
    assert lean.get("div-by-zero") == SUSPECT, lean
