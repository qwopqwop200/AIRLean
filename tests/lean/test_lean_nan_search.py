"""The NaN-birth and shadow-precision searches of the Lean evaluator (`leaneval --births`,
`--precision`; lean/AIRLean/Nan/Run.lean, BirthRun.lean, ShadowRun.lean) against the former
Python searches on the interpreter (tests/nan_search_reference.py), on handwritten AIR and on
the committed leandiff cases (tests/data/leandiff.tar.gz). A run Lean stops at a fault (the
interpreter goes on) or does not take (a fast division without the GPU's reciprocal table) is
not compared."""
from __future__ import annotations

import json
import shutil
from pathlib import Path

import leandiff
import nan_search_reference as ref
import numpy as np
import pytest
from air_ref import air_file
from air_ref.parse import load_kernel, parse_module
from sem_ref import SemOptions
from test_precision import HDR, LOAD, LOOP, MD, STORE
from test_sem_ir import DL

from airlean.dispatch import BufferBinding, Dispatch
from airlean.lean import exe as leanexe
from airlean.lean import monitor as monitorlean
from airlean.lean import nan as nanlean
from airlean.lean import stageb as leanstageb

CASES = leandiff.corpus_dir()
DECLS = """
declare float @air.sqrt.f32(float)
declare float @air.log.f32(float)
declare float @air.exp.f32(float)
declare float @air.fast_exp2.f32(float)
declare float @llvm.fma.f32(float, float, float)
declare float @air.fmin.f32(float, float)
"""


def _norm(v):
    """A value with its float bits (NaN payloads and the sign of zero compared too)."""
    if isinstance(v, float):
        return ["f", nanlean.bits(v)]
    if isinstance(v, (tuple, list)):
        return [_norm(x) for x in v]
    return v if v is None or isinstance(v, bool) else ["i", v]


def _births(bs, lean: bool) -> list:
    val = nanlean.value if lean else (lambda v: v)
    return sorted(json.dumps({**b, "thread": [list(c) for c in b["thread"]],
                               "operands": [_norm(val(v)) for v in b["operands"]],
                               "result": _norm(val(b["result"]))}, sort_keys=True) for b in bs)


def _sites(ss) -> list:
    return [json.dumps(s, sort_keys=True) for s in ss]


# ---------------------------------------------------------------- handwritten AIR

def _launch(body, inp, valid=True):
    x = np.array(inp, np.float32)
    n = len(x)
    m = parse_module(DL + HDR + body + "\n}\n" + DECLS + MD, "t.ll")
    d = Dispatch(kernel="k", dispatch_kind="threads", grid=(n, 1, 1), threads_per_threadgroup=(n, 1, 1),
                 buffers=[BufferBinding(0, 4 * n, data=bytes(4 * n), data_valid=True),
                          BufferBinding(1, x.nbytes, data=x.tobytes(), data_valid=valid)])
    return m, d


INP = (0.3, -1.7, 2.9, 0.0, 1e-39, 3.0e38, -0.0, 7.5)
PRECISION = [
    LOAD + "  %a = fadd float %x, 1.0e8\n  %v = fsub float %a, 1.0e8\n" + STORE,
    LOAD + "  %a = fadd float %x, 0x4630000000000000\n  %v = fsub float %a, 0x4630000000000000\n" + STORE,
    LOAD + "  %a = fdiv float %x, 3.0\n  %b = fmul float %a, 3.0\n  %v = fsub float %b, %x\n" + STORE,
    LOAD + "  %a = call float @air.sqrt.f32(float %x)\n  %b = fmul float %a, %a\n  %v = fsub float %b, %x\n" + STORE,
    LOAD + "  %a = call float @air.exp.f32(float %x)\n  %b = call float @air.log.f32(float %a)\n"
           "  %v = fsub float %b, %x\n" + STORE,
    LOAD + "  %a = call float @llvm.fma.f32(float %x, float %x, float -1.0)\n  %v = fadd float %a, 1.0\n" + STORE,
    LOAD + "  %n = fneg float %x\n  %c = fcmp olt float %x, 1.0\n  %s = select i1 %c, float %x, float %n\n"
           "  %h = fptrunc float %s to half\n  %e = fpext half %h to float\n  %v = fsub float %e, %s\n" + STORE,
    LOAD + "  %w = insertelement <2 x float> undef, float %x, i32 0\n"
           "  %w2 = insertelement <2 x float> %w, float 1.0e7, i32 1\n"
           "  %a = fadd <2 x float> %w2, <float 1.0e7, float 0.125>\n"
           "  %b = fsub <2 x float> %a, <float 1.0e7, float 1.0e7>\n"
           "  %v = extractelement <2 x float> %b, i32 0\n" + STORE,
    LOAD + "  %a = fmul float %x, 0x3810000000000000\n  %b = fmul float %a, 0x3F00000000000000\n"
           "  %v = fmul float %b, 0x47E0000000000000\n" + STORE,                  # through denormals
    LOAD + "  %a = call float @air.fast_exp2.f32(float %x)\n  %v = fsub float %a, 1.0\n" + STORE,
    LOOP.format(t="half", one="0xH3C00", ext="fpext half %acc1 to float"),
    LOOP.format(t="float", one="1.0", ext="fadd float %acc1, 0.0"),
]

BIRTHS = [
    LOAD + "  %v = fdiv float %x, %x\n" + STORE,                                    # 0/0
    LOAD + "  %v = fdiv float 1.0, %x\n" + STORE,                                   # x/0
    LOAD + "  %v = call float @air.sqrt.f32(float %x)\n" + STORE,                   # negative
    LOAD + "  %v = call float @air.log.f32(float %x)\n" + STORE,
    LOAD + "  %a = fmul float %x, %x\n  %v = fadd float %a, %a\n" + STORE,           # overflow
    LOAD + "  %h = fptrunc float %x to half\n  %v = fpext half %h to float\n" + STORE,
    LOAD + "  %i = mul i32 %gid, -40000\n  %h = sitofp i32 %i to half\n  %v = fpext half %h to float\n" + STORE,
    LOAD + "  %i = mul i32 %gid, 40000\n  %h = uitofp i32 %i to half\n  %v = fpext half %h to float\n" + STORE,
    LOAD + "  %w2 = insertelement <2 x float> <float 0.0, float 0.0>, float %x, i32 0\n"
           "  %a = fdiv <2 x float> <float 1.0, float 0.0>, %w2\n"
           "  %v = extractelement <2 x float> %a, i32 1\n" + STORE,
    LOAD + "  %m = call float @air.fmin.f32(float 0.0, float %x)\n  %v = fdiv float %m, %m\n" + STORE,
    LOAD + "  %v = fadd float %x, 1.0\n" + STORE,                                    # none
]


@pytest.mark.parametrize("body", PRECISION)
@pytest.mark.parametrize("inp", [INP, (0.1, 0.2, 0.7, 1.9)])
def test_precision_sites(body, inp):
    m, d = _launch(body, inp)
    sh, notes = ref.shadow_sites(m, d)
    r = nanlean.observe(air_file(m), d, "precision")
    assert r["stopped"] is None and not notes
    assert _sites(r["sites"]) == _sites(ref.site_requests(sh))


@pytest.mark.parametrize("body", BIRTHS)
@pytest.mark.parametrize("valid", [True, False])
def test_births(body, valid):
    m, d = _launch(body, INP, valid)
    want, notes = ref.nan_births(d, m, "all")
    r = nanlean.observe(air_file(m), d, "births", "all")
    assert r["stopped"] is None and not notes
    assert _births(r["births"], True) == _births(want, False)


def test_births_say_what_is_generated():
    m, d = _launch(BIRTHS[0], INP, valid=False)
    bs = nanlean.observe(air_file(m), d, "births", "all")["births"]
    assert bs and not any(b["exact"] for b in bs)
    m, d = _launch(BIRTHS[0], INP)
    assert all(b["exact"] for b in nanlean.observe(air_file(m), d, "births", "all")["births"])


# ---------------------------------------------------------------- committed cases

def _lean_case(path: Path, tmp: Path, mode: str) -> dict:
    """leaneval on a copy of the case with the options of the reference's run
    (`explain_reference.run_hooked`: default options, seed 0)."""
    case = leandiff.load_case(path)
    o = SemOptions()
    case["options"] = {"ftz": case["options"]["ftz"], **{k: getattr(o, k) for k in leandiff.OPTION_KEYS}}
    case["seed"], case["max_steps_per_thread"] = 0, 2_000_000
    dst = tmp / path.name
    shutil.copytree(path, dst)
    (dst / "case.json").write_text(json.dumps(case))
    rcp, math = monitorlean.rcp_file(), leanstageb._math_file(dst / case["air"])
    args = [f"--{mode}"] + (["--rcp", rcp] if rcp else []) + (["--math", math] if math not in (None, ...) else [])
    (line,) = leanexe.run("leaneval", [str(dst)], args=args, timeout=600)
    return json.loads(line)


def _ref_case(path: Path, mode: str):
    case = leandiff.load_case(path)
    if case.get("parser") == "parse_module":
        module = parse_module((path / case["air"]).read_text(), case["air"])
    else:
        module = load_kernel(str(path / case["air"]), case["kernel"], use_cache=False)
    d = leandiff._dispatch(case, path)
    tgs = [tuple(t) for t in case["threadgroups"]]
    with leandiff._observed(leandiff._Obs(leandiff._memory(case, path))):
        if mode == "precision":
            sh, _ = ref.shadow_sites(module, d, tgs=tgs)
            return ref.site_requests(sh)
        return ref.nan_births(d, module, tgs)[0]


@pytest.mark.parametrize("mode", ["births", "precision"])
def test_committed_cases(mode, tmp_path):
    leanexe.require("leaneval", "the test")
    compared, bad = 0, []
    for path in sorted(p for p in CASES.iterdir() if (p / "case.json").exists()):
        r = _lean_case(path, tmp_path, mode)
        if r.get("status") != "ok" or r["stopped"]:
            continue
        want = _ref_case(path, mode)
        if mode == "births":
            same = _births(r["births"], True) == _births(want, False)
        else:
            same = _sites(r["sites"]) == _sites(want)
        compared += 1
        if not same:
            bad.append(path.name)
    assert not bad
    assert compared >= 70, compared
