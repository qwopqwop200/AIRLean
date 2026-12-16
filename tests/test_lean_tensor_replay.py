"""Lean 4 witness replay (`airlean-check`, `lean/AIRLean/Check/Replay.lean`) of Metal 4 tensor
operations (`matmul2d`, `convolution2d`, `tensor-op-scope`, `tensor-op-uniform`): buggy/fixed pairs
end-to-end through `verify.lean_check` and `analyze.run_pipeline`."""
from __future__ import annotations

import copy
import json
from pathlib import Path

import numpy as np
import pytest
from conftest import lean_bin

from air_ref import air_file
from airlean import analyze, leanstageb, verify
from airlean.dispatch import DEFINITE, SUSPECT, BufferBinding, Dispatch, load_jsonl
from test_sem_conv import SRC as CONV_SRC, _case as conv_case, _dispatch as conv_dispatch, _st as conv_st
from test_sem_ir import mod
from test_sem_tensor import EXTRA, _body

pytestmark = pytest.mark.lean


@pytest.fixture(scope="module")
def check_bin() -> Path:
    return lean_bin("airlean-check")


def _write_rec_and_cert(tmp_path: Path, name: str, d: Dispatch, ll: str, f):
    rec = tmp_path / f"{name}.jsonl"
    rec.write_text(d.to_json() + "\n")
    lines = verify.dispatch_lines(rec, {d.key()})
    cert = verify.certificate(f, d, d, ll, rec, lines[d.key()])
    cp = tmp_path / f"{name}.cert.json"
    cp.write_text(json.dumps(cert))
    return rec, cert, cp


def _matmul_dispatch(in_bytes: int = 2048, tpt: int = 32) -> Dispatch:
    a = np.random.default_rng(0).integers(-4, 5, 512).astype(np.float32)
    return Dispatch(
        kernel="k", dispatch_kind="threads", grid=(tpt, 1, 1),
        threads_per_threadgroup=(tpt, 1, 1), pid=1, seq=0,
        buffers=[
            BufferBinding(0, 1024, buffer_id="0xa", alloc_length=1024, data=bytes(1024), data_valid=True),
            BufferBinding(1, in_bytes, buffer_id="0xb", alloc_length=in_bytes,
                          data=a.tobytes()[:in_bytes], data_valid=True),
        ],
    )


def test_matmul2d_oob_verified_and_fixed_clean(check_bin, tmp_path):
    """Short input buffer: `airlean-check` confirms the `oob-read`; tampered offset is refuted;
    full buffer (fixed) produces no finding."""
    ll = str(air_file(mod(_body(), EXTRA)))
    d_bug = _matmul_dispatch(in_bytes=2048 - 64)
    r_bug = leanstageb.run_dispatch(ll, d_bug)
    (f,) = [x for x in r_bug.findings if x.kind == "oob-read"]
    assert f.tier == DEFINITE and f.details["source"] == "tensor-op"
    assert verify.certifiable(f) and verify.replayed(f)

    _, cert, cp = _write_rec_and_cert(tmp_path, "mm_oob", d_bug, ll, f)
    verdict, why = verify.lean_check(cp)
    assert verdict == verify.VERIFIED, why

    bad = copy.deepcopy(cert)
    bad["finding"]["fact"]["offset"] += 4096
    bp = tmp_path / "mm_oob_bad.cert.json"
    bp.write_text(json.dumps(bad))
    verdict_bad, why_bad = verify.lean_check(bp)
    assert verdict_bad != verify.VERIFIED, why_bad

    d_fix = _matmul_dispatch(in_bytes=2048)
    r_fix = leanstageb.run_dispatch(ll, d_fix)
    assert [x for x in r_fix.findings if x.tier != SUSPECT] == []

    # Forged OOB certificate on the fixed (in-bounds) launch is refuted by replay.
    f_forged = copy.deepcopy(f)
    f_forged.details = dict(f.details, offset=2048, size=2048)
    _, _, cp_fix = _write_rec_and_cert(tmp_path, "mm_fix_forged", d_fix, ll, f_forged)
    v_fix, w_fix = verify.lean_check(cp_fix)
    assert v_fix == verify.REFUTED, w_fix


def test_tensor_op_scope_mismatch_verified_and_fixed_clean(check_bin, tmp_path):
    """4-SIMD-group `matmul2d` run in a 2-SG launch: `tensor-op-scope` is verified; matching 4-SG
    launch has no scope finding; tampered `scope_simdgroups == launch_simdgroups` is refuted."""
    body = ("  %s = call i32 @air.get_simdgroup_size.i32()\n  %t = shl i32 %s, 2\n"
            "  call void @__tensorops_impl_matmul2d_op_run_cooperative_dv_f32_dv_f32_f32(i8* null, i32 %t)\n"
            "  ret void")
    extra = ("declare i32 @air.get_simdgroup_size.i32()\n"
             "declare void @__tensorops_impl_matmul2d_op_run_cooperative_dv_f32_dv_f32_f32(i8*, i32)\n")
    ll = str(air_file(mod(body, extra)))

    d_bug = Dispatch(
        kernel="k", dispatch_kind="threadgroups", grid=(1, 1, 1),
        threads_per_threadgroup=(64, 1, 1), pid=1, seq=0,
        buffers=[BufferBinding(i, 4, buffer_id=f"0x{i + 1}", alloc_length=4, data=bytes(4), data_valid=True)
                 for i in (0, 1)],
    )
    r_bug = leanstageb.run_dispatch(ll, d_bug)
    (f,) = [x for x in r_bug.findings if x.details.get("rule") == "tensor-op-scope"]
    assert f.tier == DEFINITE and f.kind == "launch-limit"
    assert verify.certifiable(f) and verify.replayed(f)

    _, cert, cp = _write_rec_and_cert(tmp_path, "scope", d_bug, ll, f)
    verdict, why = verify.lean_check(cp)
    assert verdict == verify.VERIFIED, why

    bad_eq = copy.deepcopy(cert)
    bad_eq["finding"]["fact"]["scope_simdgroups"] = 2
    p_eq = tmp_path / "scope_eq.cert.json"
    p_eq.write_text(json.dumps(bad_eq))
    v_eq, w_eq = verify.lean_check(p_eq)
    assert v_eq == verify.REFUTED, w_eq

    bad_n = copy.deepcopy(cert)
    bad_n["finding"]["fact"]["scope_simdgroups"] = 8
    p_n = tmp_path / "scope_wrong.cert.json"
    p_n.write_text(json.dumps(bad_n))
    v_n, w_n = verify.lean_check(p_n)
    assert v_n == verify.REFUTED, w_n

    d_fix = Dispatch(
        kernel="k", dispatch_kind="threadgroups", grid=(1, 1, 1),
        threads_per_threadgroup=(128, 1, 1), pid=1, seq=0,
        buffers=d_bug.buffers,
    )
    r_fix = leanstageb.run_dispatch(ll, d_fix)
    assert [x for x in r_fix.findings if x.details.get("rule") == "tensor-op-scope"] == []


def test_tensor_op_uniform_verified_and_returned_lane_not_certified(check_bin, tmp_path):
    """Half the scope enters a second `run` site -> `verified`; uniform entry -> clean; half the
    scope returns before `run` -> stays SUSPECT and a crafted DEFINITE certificate is refuted."""
    d = _matmul_dispatch(in_bytes=2048, tpt=32)

    ll_site = str(air_file(mod(_body(split="site"), EXTRA)))
    r_site = leanstageb.run_dispatch(ll_site, d)
    (f_site,) = [x for x in r_site.findings if x.details.get("rule") == "tensor-op-uniform"]
    assert f_site.tier == DEFINITE and f_site.kind == "barrier-divergence"
    assert verify.certifiable(f_site) and verify.replayed(f_site)

    _, _, cp_site = _write_rec_and_cert(tmp_path, "unif_site", d, ll_site, f_site)
    verdict, why = verify.lean_check(cp_site)
    assert verdict == verify.VERIFIED, why

    ll_clean = str(air_file(mod(_body(split=None), EXTRA)))
    r_clean = leanstageb.run_dispatch(ll_clean, d)
    assert [x for x in r_clean.findings if x.tier != SUSPECT] == []

    ll_ret = str(air_file(mod(_body(split="ret"), EXTRA)))
    r_ret = leanstageb.run_dispatch(ll_ret, d)
    (f_ret,) = [x for x in r_ret.findings if x.details.get("rule") == "tensor-op-uniform"]
    assert f_ret.tier == SUSPECT
    assert not verify.certifiable(f_ret) and not verify.replayed(f_ret)

    f_ret_forged = copy.deepcopy(f_ret)
    f_ret_forged.tier = DEFINITE
    _, _, cp_ret = _write_rec_and_cert(tmp_path, "unif_ret", d, ll_ret, f_ret_forged)
    v_ret, w_ret = verify.lean_check(cp_ret)
    assert v_ret == verify.REFUTED, w_ret


def _conv_pipeline_run(tmp_path: Path, name: str, lengths, *, preview: bool):
    nt, arrays = conv_case("f32_acc_b2", "dv", edge=False)
    d = conv_dispatch("f32_acc_b2_dv", arrays, nt, lengths)
    d.library_kind = "source"
    d.source = CONV_SRC
    d.compile_options = {"languageVersionStr": "4.0"}
    d.pid, d.seq = 1, 0
    for i, b in enumerate(d.buffers):
        b.buffer_id = f"0x{i + 1}"
        b.alloc_length = b.length
    rec = tmp_path / f"{name}.jsonl"
    rec.write_text(d.to_json() + "\n")
    opts = analyze.Options(gpu=False, hazard=False, workers=1, preview=preview, witness=True)
    return analyze.run_pipeline(load_jsonl(str(rec)), rec=str(rec), opts=opts)


@pytest.mark.toolchain
@pytest.mark.parametrize("preview", [True, False], ids=["preview-on", "preview-off"])
def test_pipeline_preview_gate_and_lean_verification(check_bin, tmp_path, preview):
    """End-to-end `run_pipeline`: `preview=True` yields `DEFINITE` verified by `airlean-check`;
    `preview=False` stays capped at `SUSPECT` by `gate_preview` while still recording Lean verification."""
    _, arrays = conv_case("f32_acc_b2", "dv", edge=False)
    cut = 4 * conv_st(arrays[0].shape)[2] * 4
    res = _conv_pipeline_run(tmp_path, f"pipe_{preview}", {0: cut}, preview=preview)
    (f,) = [x for x in res.findings if x.kind == "oob-read"]
    assert f.details["source"] == "tensor-op"
    assert str(f.details.get("lean", "")).startswith("verified"), f.details
    if preview:
        assert f.tier == DEFINITE
        assert f.details.get("verdict") == "lean"
    else:
        assert f.tier == SUSPECT
        assert f.details.get("preview") is True
        assert f.details.get("preview_tier") == DEFINITE


@pytest.mark.toolchain
def test_convolution2d_oob_verified_and_fixed_clean(check_bin, tmp_path):
    """Compiled Metal 4 `convolution2d` with short activation buffer: `airlean-check` confirms
    the `oob-read` through `run_pipeline(preview=True)`; full buffer is clean."""
    _, arrays = conv_case("f32_acc_b2", "dv", edge=False)
    cut = 4 * conv_st(arrays[0].shape)[2] * 4

    res_bug = _conv_pipeline_run(tmp_path, "conv_bug", {0: cut}, preview=True)
    (f,) = [x for x in res_bug.findings if x.kind == "oob-read"]
    assert f.tier == DEFINITE and f.details["source"] == "tensor-op"
    assert str(f.details.get("lean", "")).startswith("verified"), f.details

    res_fix = _conv_pipeline_run(tmp_path, "conv_fix", None, preview=True)
    assert [x for x in res_fix.findings if x.tier != SUSPECT] == []


def test_tensor_slice_data_pointer_oob_verified_and_fixed_clean(check_bin, tmp_path):
    """`air.slice_private_tensor_private_tensor` + `air.get_data_pointer_private_tensor`:
    `airlean-check` confirms the OOB read through the sliced pointer, refutes a tampered offset,
    and reports clean on the full-size buffer."""
    from test_lean_tensor import SLICE_EXTRA, _slice_body
    ll = str(air_file(mod(_slice_body(1, 1), SLICE_EXTRA)))
    a = np.arange(16, dtype=np.float32) + 1.5

    def disp(in_bytes: int) -> Dispatch:
        return Dispatch(
            kernel="k", dispatch_kind="threads", grid=(1, 1, 1),
            threads_per_threadgroup=(1, 1, 1), pid=1, seq=0,
            buffers=[
                BufferBinding(0, 16, buffer_id="0xa", alloc_length=16, data=bytes(16), data_valid=True),
                BufferBinding(1, in_bytes, buffer_id="0xb", alloc_length=in_bytes,
                              data=a.tobytes()[:in_bytes], data_valid=True),
            ],
        )

    d_bug = disp(24)
    r_bug = leanstageb.run_dispatch(ll, d_bug)
    (f,) = [x for x in r_bug.findings if x.kind == "oob-read"]
    assert f.tier == DEFINITE and verify.certifiable(f) and verify.replayed(f)

    _, cert, cp = _write_rec_and_cert(tmp_path, "slice_oob", d_bug, ll, f)
    verdict, why = verify.lean_check(cp)
    assert verdict == verify.VERIFIED, why

    bad = copy.deepcopy(cert)
    bad["finding"]["fact"]["offset"] += 64
    bp = tmp_path / "slice_oob_bad.cert.json"
    bp.write_text(json.dumps(bad))
    verdict_bad, why_bad = verify.lean_check(bp)
    assert verdict_bad != verify.VERIFIED, why_bad

    d_fix = disp(64)
    r_fix = leanstageb.run_dispatch(ll, d_fix)
    assert r_fix.findings == []
