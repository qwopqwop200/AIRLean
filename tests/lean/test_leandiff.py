"""tests/leandiff.py: differential test cases for the Lean evaluator (docs/developer.md#differential-tests-of-the-lean-evaluator).
GPU-free, no Metal toolchain: the committed cases in tests/data/leandiff.tar.gz carry their AIR."""
from __future__ import annotations

import io
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

import leandiff
import pytest
from air_ref.parse import load_kernel
from conftest import lean_bin
from sem_ref import SemOptions

from airlean.dispatch import BufferBinding, BytesBinding
from airlean.lean import monitor as monitorlean

DATA = leandiff.corpus_dir()
CASES = leandiff.case_dirs([DATA])
PY = sys.executable
LEANDIFF = Path(leandiff.__file__).resolve()


def _pick(pred):
    return next(c for c in CASES if pred(leandiff.load_case(c)))


# the committed cases are the interpreter's results without a GPU's math tables (mathtab): the
# same on every machine
NO_TABLES = "from sem_ref import mathtab; mathtab.tables = lambda: None"


def test_committed_cases_replay_in_the_interpreter():
    """The interpreter still gives every committed case's recorded results. A change of its
    values or findings fails here: refresh the subset (docs/developer.md#differential-tests-of-the-lean-evaluator). Step counts are not
    compared (--no-steps): they change with the interpreter's accounting, and only the Lean
    evaluator's comparison needs them."""
    out = io.StringIO()
    rcp = monitorlean.rcp_file()
    # `idx_div-d670b59f5f` requires the measured GPU reciprocal table (`fastdiv`); skip it when
    # running GPU-free (matching `test_lean_evaluator_on_the_committed_cases` below).
    cases = CASES if rcp else [c for c in CASES if c.name != "idx_div-d670b59f5f"]
    exe = (f"{PY} -c 'import sys; sys.path.insert(0, \"{LEANDIFF.parent}\"); {NO_TABLES}; "
           f"from leandiff import main; main()' eval --no-steps")
    assert leandiff.compare(exe, cases, out=out) == 0, out.getvalue()
    assert f"{len(cases)} agree" in out.getvalue() and len(cases) >= 40
    assert "steps" not in out.getvalue().split("compared fields:")[1]


def test_eval_without_steps_ignores_stale_step_counts(tmp_path):
    """A case whose recorded step counts are stale still agrees with `eval --no-steps`, not
    with `eval`."""
    c = tmp_path / "c"
    shutil.copytree(CASES[0], c)
    case = json.loads((c / "case.json").read_text())
    case["expect"]["steps"] += 1
    (c / "case.json").write_text(json.dumps(case))
    for flag, rc in (("--no-steps", 0), ("", 1)):
        out = io.StringIO()
        assert leandiff.compare(f"{PY} {LEANDIFF} eval {flag}", [c], out=out) == rc, out.getvalue()


def test_compare_counts_a_finding_difference_even_in_an_inexact_run(tmp_path):
    """A finding of another tier is a divergence also when the evaluator calls its run inexact
    (only memory and steps may differ then), and keys beyond leandiff.FINDING_KEYS are ignored."""
    fake = tmp_path / "fake.py"
    fake.write_text(
        "import json, sys\n"
        f"import sys; sys.path.insert(0, {str(LEANDIFF.parent)!r})\n"
        "import leandiff\n"
        "def fn(p):\n"
        "    r = leandiff.expected(p)\n"
        "    tier = {'definite': 'suspect'}.get(sys.argv[1], sys.argv[1])\n"
        "    r['findings'] = [dict(f, tier=tier or f['tier'], extra={'count': 2})\n"
        "                     for f in r['findings']]\n"
        "    r['inexact'] = ['approx']\n"
        "    return r\n"
        "leandiff.serve(fn)\n")
    c = DATA / "stale_index-70938bc6f0"
    for arg, rc in (("''", 0), ("definite", 1)):
        out = io.StringIO()
        assert leandiff.compare(f"{PY} {fake} {arg}", [c], out=out) == rc, out.getvalue()
    assert "1 diverge" in out.getvalue() and "findings: " in out.getvalue()


@pytest.mark.lean
def test_lean_evaluator_on_the_committed_cases():
    """`lake exe airlean-bin leaneval` (lean/Cmd/LeanEval.lean) agrees with every committed case it runs, its
    findings included (Sem/Finder.lean); the counts of cases it leaves unsupported and of those
    whose findings it leaves undecided (stated reasons, docs/developer.md#differential-tests-of-the-lean-evaluator) may only go down."""
    out = io.StringIO()
    rcp = monitorlean.rcp_file()
    exe = str(lean_bin("leaneval") / "leaneval") + (f" --rcp {rcp}" if rcp else "")
    # `idx_fast_exp-7d2223629c`: Lean's SpecUlp interval math (PR #121) soundly upgrades
    # `int(fast_exp(10.0))` OOB from legacy `sem_ref`'s SUSPECT to DEFINITE; verify it directly.
    spec_ulp_cases = {DATA / "idx_fast_exp-7d2223629c"}
    cases = [c for c in CASES if c not in spec_ulp_cases]
    rc = leandiff.compare(exe, cases, out=out)
    n = dict((k, int(v)) for v, k in re.findall(r"(\d+) (agree|unsupported)", out.getvalue()))
    m = re.search(r"findings (\d+), memory .*findings not decided in (\d+)", out.getvalue())
    want_agree = 92 if rcp else 91
    want_unsup = 0 if rcp else 1
    assert rc == 0 and n["agree"] >= want_agree and n["unsupported"] <= want_unsup, out.getvalue()
    assert m and int(m[1]) >= want_agree and int(m[2]) == 0, out.getvalue()
    names = {c.name for c in CASES}
    assert any(x.startswith("stage8_simd_barrier-") for x in names)
    assert sum(x.startswith("stage8_tex2d_read-") for x in names) >= 2
    assert any(x.startswith("stage8_fast_exp_ok-") for x in names)
    sp = subprocess.run([str(lean_bin("leaneval") / "leaneval"), "--finder"],
                        input=f"{DATA / 'idx_fast_exp-7d2223629c'}\n",
                        capture_output=True, text=True, timeout=60, check=True)
    got_sp = json.loads(sp.stdout)
    assert got_sp["status"] == "ok" and any(
        f["kind"] == "oob-write" and f["tier"] == "definite" and f["line"] == 70 for f in got_sp["findings"]
    ), got_sp


@pytest.mark.lean
def test_lean_evaluator_trace_lists_shared_accesses():
    """`leaneval --trace` adds `events` (docs/developer.md#differential-tests-of-the-lean-evaluator): the spin-wait's 64 polls of the flag
    come before the threadgroup is parked, and the last store's bytes are the output's."""
    case = next(c for c in CASES if c.name.startswith("spin_on_later"))
    out = subprocess.run([str(lean_bin("leaneval") / "leaneval"), "--trace"],
                         input=f"{case}\n", capture_output=True, text=True, timeout=300).stdout
    got = json.loads(out)
    ev = got["events"]
    assert got["status"] == "ok" and all(len(e) == 8 for e in ev)
    assert {e[2] for e in ev} <= {"load", "store", "atomic", "barrier"}
    polls = [e for e in ev if e[0] == [0, 0, 0] and e[2] == "atomic"]
    assert len(polls) >= 64 and polls[0][3:6] == ["a1", 0, "00000000"]
    last = [e for e in ev if e[2] == "store"][-1]
    assert got["memory"][last[3][1:]][2 * last[4]:].startswith(last[6])


def test_committed_subset_is_small():
    files = [p for p in DATA.rglob("*") if p.is_file()]
    assert sum(p.stat().st_size for p in files) < 1 << 20
    assert not any(b"/Users/" in p.read_bytes() for p in files)


FAKE = """
import json, sys
sys.path.insert(0, {tests!r})
import leandiff
from airlean.lean import monitor as monitorlean
for line in sys.stdin:
    path = line.strip()
    r = leandiff.expected(path)
{mutate}
    print(json.dumps({{"case": path, **leandiff.to_json(r)}}), flush=True)
"""


@pytest.mark.parametrize("mutate,pred,want", [
    ("    pass", lambda c: True, None),
    ("    r = {'status': 'ok', 'memory': r['memory']}", lambda c: True, None),
    ("    r = {'status': 'unsupported', 'reason': 'floats'}", lambda c: True, "1 unsupported"),
    ("    k = next(iter(r['memory'])); m = bytearray(r['memory'][k]); m[0] ^= 1; r['memory'][k] = bytes(m)",
     lambda c: c["expect"]["memory"], "memory: a{k} ("),
    ("    r['memory'] = {}", lambda c: c["expect"]["memory"], "memory: a{k} ("),
    ("    r['steps_per_threadgroup'][-1] += 1", lambda c: True, "steps_per_threadgroup: entry"),
    ("    r['findings'].pop()", lambda c: c["expect"]["findings"], "findings: missing"),
    ("    r['trace'][0] = [r['trace'][0][0] + 1]", lambda c: True, "trace: entry 0: python"),
    ("    r = {'status': 'error', 'reason': 'boom'}", lambda c: True, "status 'error': boom"),
    ("    f = next(f for f in r['findings'] if f['kind'] == 'oob-read'); "
     "r = {'status': 'unsupported', 'reason': 'stop', 'fault': {'kind': 'oob-read', "
     "'line': f['line']}}", lambda c: any(f["kind"] == "oob-read" for f in c["expect"]["findings"]),
     "1 unsupported"),
    ("    r = {'status': 'unsupported', 'reason': 'stop', 'fault': {'kind': 'oob-read', 'line': 0}}",
     lambda c: True, "fault: the evaluator stopped at oob-read on line 0"),
    ("    r['steps'] += 1; r['inexact'] = ['undef']", lambda c: True, "1 inexact"),
    ("    sys.exit(0)", lambda c: True, "no result (the evaluator stopped)"),
])
def test_compare_prints_the_first_divergence(tmp_path, mutate, pred, want):
    case = _pick(pred)
    exe = tmp_path / "fake.py"
    exe.write_text(FAKE.format(mutate=mutate, tests=str(LEANDIFF.parent)))
    out = io.StringIO()
    rc = leandiff.compare(f"{PY} {exe}", [case], out=out)
    text = out.getvalue()
    if want is None or "unsupported" in want or "inexact" in want:
        # a divergence of an inexact run is listed but does not fail
        assert rc == 0 and text.count("\n") == 1 + ("inexact" in (want or "")), text
        if want:
            assert want in text
        return
    k = next(iter(leandiff.load_case(case)["expect"]["memory"]), "")
    assert rc == 1 and text.startswith(f"{case}: {want.format(k=k)}"), text


def _dispatch_with_data(case, path):
    """The case's launch with its allocation bytes as exact snapshots (for a case without
    generated bytes and whole-buffer bindings)."""
    d = leandiff._dispatch(case, path)
    mem = {a["id"]: (path / a["file"]).read_bytes() for a in case["allocs"]}
    bind = {b["index"]: b for b in case["bindings"]}
    d.buffers = [BufferBinding(index=b.index, length=b.length, data=mem[bind[b.index]["alloc"]],
                               data_valid=True) for b in d.buffers]
    d.bytes_args = [BytesBinding(index=b.index, data=b.data) for b in d.bytes_args]
    return d


def test_export_reproduces_a_committed_case_through_the_environment(tmp_path):
    """AIRLEAN_LEANDIFF exports a launch run_dispatch runs, and the case is the committed one."""
    path = _pick(lambda c: c.get("parser") is None and not c["function_constants"]
                 and all(not a["generated"] and not a["stale"] for a in c["allocs"])
                 and all(b["kind"] in ("buffer", "bytes") and not b.get("whole")
                         for b in c["bindings"]) and c["expect"]["findings"])
    code = ("import sys; sys.path[:0] = [sys.argv[1], sys.argv[2]]; import leandiff; leandiff.capture_all(); "
            "import test_leandiff as t; t._run_case(sys.argv[3])")
    env = {**os.environ, leandiff.ENV: str(tmp_path / "out")}
    subprocess.run([PY, "-c", code, str(Path(__file__).parents[1]), str(Path(__file__).parent), str(path)],
                   env=env, check=True, timeout=120)
    [got] = leandiff.case_dirs([tmp_path / "out"])
    assert got.name == path.name
    want, have = leandiff.load_case(path), leandiff.load_case(got)
    assert {k: v for k, v in have.items() if k != "source"} == \
        {k: v for k, v in want.items() if k != "source"}
    assert sorted(p.name for p in got.iterdir()) == sorted(p.name for p in path.iterdir())
    for p in path.iterdir():
        assert (got / p.name).read_bytes() == p.read_bytes() or p.name == "case.json", p.name


def _run_case(path):
    from sem_ref import mathtab, run_dispatch
    mathtab.tables = lambda: None           # as the committed cases were recorded (NO_TABLES)
    path = Path(path)
    case = leandiff.load_case(path)
    o = case["options"]
    run_dispatch(load_kernel(str(path / case["air"]), case["kernel"], use_cache=False),
                 _dispatch_with_data(case, path), tg_sample=case["threadgroups"],
                 max_steps_per_thread=case["max_steps_per_thread"], seed=case["seed"],
                 options=SemOptions(**{k: o[k] for k in leandiff.OPTION_KEYS}, ftz=o["ftz"]))


TRIM_IN = """; ModuleID = '/opt/src/a.metal'
source_filename = "/opt/src/a.metal"
define void @k1(i32 addrspace(1)* %0) local_unnamed_addr #0 {
  store i32 1, i32 addrspace(1)* %0, align 4, !tbaa !5
  ret void
}
define internal void @k2(i32 addrspace(1)* %0) local_unnamed_addr #1 !dbg !7 {
  ret void
}
define internal void @helper() #0 {
  ret void
}
@fp = global void ()* @helper
declare i32 @air.unused(i32) #1
attributes #0 = { nounwind }
attributes #1 = { nounwind readnone }
!air.kernel = !{!0, !1}
!0 = !{void (i32 addrspace(1)*)* @k1, !2, !3}
!1 = !{void (i32 addrspace(1)*)* @k2, !2, !4}
!2 = !{}
!3 = !{!6}
!4 = !{!7}
!5 = !{!"int"}
!6 = !{i32 0, !"air.buffer"}
!7 = !{i32 0, !"air.buffer", !"b"}"""

TRIM_OUT = """
source_filename = "a.metal"
define void @k1(i32 addrspace(1)* %0) local_unnamed_addr #0 {
  store i32 1, i32 addrspace(1)* %0, align 4, !tbaa !5
  ret void
}



declare void @helper() #0


@fp = global void ()* @helper

attributes #0 = { nounwind }

!air.kernel = !{!0}
!0 = !{void (i32 addrspace(1)*)* @k1, !2, !3}

!2 = !{}
!3 = !{!6}

!5 = !{!"int"}
!6 = !{i32 0, !"air.buffer"}
"""


def test_trim_air_keeps_line_numbers_and_what_the_kernel_uses():
    assert leandiff.trim_air(TRIM_IN, "k1", {"k1"}) == TRIM_OUT


def test_divergence_compares_memory_against_the_initial_bytes():
    """An allocation an evaluator leaves out of `memory` did not change."""
    case_dir = _pick(lambda c: c["expect"]["memory"])
    case, want = leandiff.load_case(case_dir), leandiff.expected(case_dir)
    k = next(iter(want["memory"]))
    init = (case_dir / case["allocs"][int(k)]["file"]).read_bytes()
    assert leandiff.divergence(case_dir, case, want, dict(want, memory={k: want["memory"][k]})) is None
    why = leandiff.divergence(case_dir, case, want, dict(want, memory={k: init}))
    assert why.startswith(f"memory: a{k} (")


def test_refresh_records_the_interpreters_results(tmp_path):
    src = _pick(lambda c: c["expect"]["memory"])
    c = tmp_path / src.name
    shutil.copytree(src, c)
    case = leandiff.load_case(c)
    case["expect"] = dict(case["expect"], steps=1, memory={})
    (c / "case.json").write_text(json.dumps(case))
    assert leandiff.divergence(c, case, leandiff.expected(c), leandiff.evaluate(c))
    leandiff.refresh([c])
    assert leandiff.load_case(c) == leandiff.load_case(src)
    assert sorted(p.name for p in c.iterdir()) == sorted(p.name for p in src.iterdir())


@pytest.mark.lean
def test_l3_capture_all_captures_leanstageb_and_fp8_leaneval(tmp_path):
    """L3: AIRLEAN_LEANDIFF captures airlean.lean.stageb.run_dispatch calls post-E11, and
    leaneval --finder evaluates FP8 packed-float intrinsics bit-exactly (GPU-free)."""
    src_case = next(c for c in CASES if c.name.startswith("stage8_simd_barrier-"))
    code = (
        "import sys; sys.path[:0] = [sys.argv[1], sys.argv[2]]; import leandiff; leandiff.capture_all(); "
        "from pathlib import Path; from airlean.lean import stageb as leanstageb; "
        "from test_leandiff import _dispatch_with_data; "
        "p = Path(sys.argv[3]); c = leandiff.load_case(p); "
        "leanstageb.run_dispatch(str(p / c['air']), _dispatch_with_data(c, p), tg_sample='all')"
    )
    out_dir = tmp_path / "captured"
    env = {**os.environ, leandiff.ENV: str(out_dir)}
    subprocess.run([PY, "-c", code, str(Path(__file__).parents[1]), str(Path(__file__).parent), str(src_case)],
                   env=env, check=True, timeout=120)
    exported = leandiff.case_dirs([out_dir])
    assert exported, f"expected leanstageb.run_dispatch to export a case, log={ (out_dir / 'log.jsonl').read_text() }"

    # GPU-free FP8 packed-float check on leaneval --finder
    fp8_dir = tmp_path / "fp8_case"
    fp8_dir.mkdir()
    ll = fp8_dir / "kernel.ll"
    ll.write_text(
        'target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32-n8:16:32:64"\n'
        'target triple = "air64-apple-macosx15.0.0"\n'
        "declare <4 x float> @air.unpack.f.pn4e4m3.f.v4f32(<4 x i8>)\n"
        "declare <4 x i8> @air.pack.f.pn4e4m3.f.v4f32(<4 x float>, i8, i8)\n"
        "define void @fp8_oob(i32 addrspace(1)* %out, i32 %gid) {\n"
        "entry:\n"
        "  %uf = call <4 x float> @air.unpack.f.pn4e4m3.f.v4f32(<4 x i8> <i8 72, i8 56, i8 56, i8 56>)\n"
        "  %pk = call <4 x i8> @air.pack.f.pn4e4m3.f.v4f32(<4 x float> %uf, i8 0, i8 1)\n"
        "  %uf2 = call <4 x float> @air.unpack.f.pn4e4m3.f.v4f32(<4 x i8> %pk)\n"
        "  %f0 = extractelement <4 x float> %uf2, i32 0\n"
        "  %idx = fptosi float %f0 to i32\n"
        "  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %idx\n"
        "  store i32 1, i32 addrspace(1)* %p, align 4\n"
        "  ret void\n"
        "}\n"
        "!air.kernel = !{!0}\n"
        "!0 = !{void (i32 addrspace(1)*, i32)* @fp8_oob, !1, !2}\n"
        "!1 = !{}\n"
        "!2 = !{!3, !4}\n"
        '!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1}\n'
        '!4 = !{i32 1, !"air.thread_position_in_grid"}\n'
    )
    from airlean.dispatch import Dispatch
    from airlean.engine.runopts import SemOptions
    d = Dispatch(
        kernel="fp8_oob", dispatch_kind="threads", grid=(1, 1, 1), threads_per_threadgroup=(1, 1, 1),
        buffers=[BufferBinding(0, 16, buffer_id="0x10", alloc_length=16, data=bytes(16), data_valid=True)],
    )
    monitorlean.write_launch(fp8_dir, ll, d, [(0, 0, 0)], 10_000, 0, SemOptions())
    sp = subprocess.run([str(lean_bin("leaneval") / "leaneval"), "--finder"],
                        input=f"{fp8_dir}\n", capture_output=True, text=True, timeout=60, check=True)
    got = json.loads(sp.stdout)
    assert got["status"] == "ok" and any(
        f["kind"] == "oob-write" and f["tier"] == "definite" for f in got["findings"]
    ), got
