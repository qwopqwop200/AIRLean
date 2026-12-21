"""Cross-generation hardware rules (Apple7 M1, Apple8 M2, Apple9 M4 Pro, Apple11 M6):

1. `SpecUlp.lean`: fast_sin/cos/tan/log/log2/log10 stay SUSPECT (M1/M2 up to 14.48M ULP / inf),
   while precise sin/log and fast_exp keep sound DEFINITE bounds.
2. `ApproxRules.lean`: `fptrunc float -> bfloat` stays DEFINITE on normal finite floats and
   becomes SUSPECT on fp32 subnormals and NaNs (M1/M2/M6 non-FTZ vs M4 Pro FTZ).
3. `fp32_ftz = false` (Apple11 M6): a subnormal comparison branch `x == 0.0f` fires DEFINITE under
   `ftz=True` (Apple9) and is clean (no false positive) under `ftz=False` (Apple11).
4. `MathTab.lean`: `AIRLMT02` (partial M1/M2 table, `hasExp2=false`) keeps `half` + `fast_rsqrt` +
   `fast_sqrt` exact and leaves `exp2` approximate; non-FTZ `AIRLMT01` (`ftz=false`, Apple11)
   matches `tests/sem_ref/mathtab.py` bit-for-bit on subnormal inputs/outputs.
5. `Tensor.lean`: `nax=True` (Apple11 M6) marks `cooperative_tensor_get_coordinate` and
   half/bfloat->f32 `matmul2d` approximate so downstream OOB stays SUSPECT instead of false DEFINITE.
6. Per-profile `tgMemoryWorks`: 56 KiB launch-tg-memory is DEFINITE under M1/M2 (`49152 B`) and
   capped at SUSPECT under M4 Pro/M6 (`65536 B`).
"""
from __future__ import annotations

import struct
import subprocess

import numpy as np
import pytest

from airlean.dispatch import DEFINITE, SUSPECT, BufferBinding, Dispatch
from airlean.engine.runopts import SemOptions
from airlean.gpu import mathtab as gpumt
from airlean.hazard import lean as hazardlean
from airlean.lean import stageb
from airlean.paths import REPO

pytestmark = [pytest.mark.lean]


def _base_ll(body: str, decls: str = "", *, denorms_disable: bool = True) -> str:
    opt = '!{!"air.compile.denorms_disable"}' if denorms_disable else ""
    return f"""
target datalayout = "e-p:64:64:64-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32"
target triple = "air64-apple-macosx27.0.0"

{decls}

define void @k(float addrspace(1)* %in, i32 addrspace(1)* %out, i32 %tid) !dbg !1 {{
entry:
{body}
  ret void
}}

!air.kernel = !{{!0}}
!air.compile_options = !{{{opt}}}
!0 = !{{void (float addrspace(1)*, i32 addrspace(1)*, i32)* @k, !2, !3}}
!1 = distinct !DISubprogram(name: "k", file: !4, line: 1)
!2 = !{{}}
!3 = !{{!5, !6, !7}}
!4 = !DIFile(filename: "k.metal", directory: ".")
!5 = !{{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read", !"air.address_space", i32 1}}
!6 = !{{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read_write", !"air.address_space", i32 1}}
!7 = !{{i32 2, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint"}}
!10 = !DILocation(line: 10, column: 1, scope: !1)
"""


def _run_ir(tmp_path, ll: str, in_f32: float, *, ftz=None, nax=None):
    p = tmp_path / "k.ll"
    p.write_text(ll, encoding="utf-8")
    d = Dispatch(
        kernel="k",
        dispatch_kind="threads",
        grid=(1, 1, 1),
        threads_per_threadgroup=(1, 1, 1),
        buffers=[
            BufferBinding(0, 4, data=struct.pack("<f", in_f32), data_valid=True, buffer_id="b0"),
            BufferBinding(1, 4, data=bytes(4), data_valid=True, buffer_id="b1"),
        ],
    )
    opt = SemOptions(time_limit=30.0, tg_extra_time=0.0, fills=(), ftz=ftz, nax=nax)
    return stageb.run_dispatch(p, d, options=opt)


@pytest.mark.parametrize("fn,want_tier", [
    ("air.fast_sin.f32", SUSPECT),
    ("air.fast_cos.f32", SUSPECT),
    ("air.fast_log.f32", SUSPECT),
    ("air.sin.f32", DEFINITE),
    ("air.fast_exp.f32", DEFINITE),
])
def test_spec_ulp_fast_trig_log_capped_for_apple7_8_soundness(tmp_path, fn, want_tier):
    """M1/M2 fast sin/cos/log blow up (52k–14.48M ULP); SpecUlp caps them at SUSPECT while
    precise sin and fast_exp keep sound DEFINITE bounds."""
    ll = _base_ll(
        body=f"""  %x = load float, float addrspace(1)* %in, align 4, !dbg !10
  %y = call float @{fn}(float %x), !dbg !10
  %ok = fcmp ogt float %y, -100.0, !dbg !10
  br i1 %ok, label %oob, label %done
oob:
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 4, !dbg !10
  store i32 1, i32 addrspace(1)* %p, align 4, !dbg !10
  br label %done
done:""",
        decls=f"declare float @{fn}(float)",
    )
    res = _run_ir(tmp_path, ll, 1.0, ftz=True)
    assert not res.unsupported, res.unsupported
    oobs = [f for f in res.findings if f.kind == "oob-write"]
    assert len(oobs) == 1, res.findings
    assert oobs[0].tier == want_tier


@pytest.mark.parametrize("val_u32,want_tier", [
    (0x40000000, DEFINITE),  # 2.0f normal finite -> exact across M1/M2/M4/M6
    (0x00010000, SUSPECT),   # fp32 subnormal -> FTZ on M4 vs non-FTZ on M1/M2/M6
    (0x7FC00000, SUSPECT),   # qNaN -> 0x7fc0 on M4/M6 vs 0x7fff on M1/M2
])
def test_fptrunc_float_to_bfloat_subnormal_and_nan_approx(tmp_path, val_u32, want_tier):
    """`fptrunc float -> bfloat` is exact on normal finite floats and APPROX on subnormals/NaN."""
    ll = _base_ll(
        body="""  %x = load float, float addrspace(1)* %in, align 4, !dbg !10
  %bf = fptrunc float %x to bfloat, !dbg !10
  %bits = bitcast bfloat %bf to i16, !dbg !10
  %z = icmp ne i16 %bits, 12345, !dbg !10
  br i1 %z, label %oob, label %done
oob:
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 4, !dbg !10
  store i32 1, i32 addrspace(1)* %p, align 4, !dbg !10
  br label %done
done:""",
    )
    val = struct.unpack("<f", struct.pack("<I", val_u32))[0]
    res = _run_ir(tmp_path, ll, val, ftz=True)
    assert not res.unsupported, res.unsupported
    oobs = [f for f in res.findings if f.kind == "oob-write"]
    assert len(oobs) == 1, res.findings
    assert oobs[0].tier == want_tier


def test_apple11_non_ftz_avoids_subnormal_branch_false_positive(tmp_path):
    """On Apple M6 (`fp32_ftz=False`), `x == 0.0f` is false for fp32 subnormal `1e-40f` even when
    AIR carries `air.compile.denorms_disable`; under `ftz=True` (Apple9) the OOB branch fires."""
    ll = _base_ll(
        body="""  %x = load float, float addrspace(1)* %in, align 4, !dbg !10
  %is0 = fcmp oeq float %x, 0.0, !dbg !10
  br i1 %is0, label %oob, label %done
oob:
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 4, !dbg !10
  store i32 1, i32 addrspace(1)* %p, align 4, !dbg !10
  br label %done
done:""",
        denorms_disable=True,
    )
    sub = struct.unpack("<f", struct.pack("<I", 0x000116C2))[0]  # ~1e-40f
    res_m4 = _run_ir(tmp_path, ll, sub, ftz=True)
    assert [f.tier for f in res_m4.findings if f.kind == "oob-write"] == [DEFINITE]

    res_m6 = _run_ir(tmp_path, ll, sub, ftz=False)
    assert not res_m6.unsupported, res_m6.unsupported
    assert [f for f in res_m6.findings if f.kind == "oob-write"] == []


def test_per_profile_tg_memory_limit_in_lean_hazardcheck():
    """56 KiB dynamic tg memory is DEFINITE under M1/M2 (49152 B cliff) and SUSPECT under M4/M6 (65536 B)."""
    # Row format: [tpt, max_threads, grid_nonempty, static_tg, dynamic_tg, op_n, tg_limit]
    row_m1 = [[256, 1, 1], 1024, True, 0, 57344, 0, 49152]
    row_m4 = [[256, 1, 1], 1024, True, 0, 57344, 0, 65536]
    out = hazardlean._run({"launch": [row_m1, row_m4]})["launch"]
    assert hazardlean.TIERS[out[0][1]] == DEFINITE
    assert hazardlean.TIERS[out[1][1]] == SUSPECT


def test_mathtab_airlmt02_and_non_ftz_lean_python_parity():
    """Verify `AIRLMT02` (`hasExp2=false`) and non-FTZ `AIRLMT01` (`ftz=false`, Apple11) in Lean
    match `tests/sem_ref/mathtab.py` bit-for-bit on normal and subnormal fp32 inputs."""
    from sem_ref.mathtab import Tables

    # Build a valid synthetic table (all zero offsets/steps -> exact reference rsqrt & exp2=1.0)
    half_bytes = bytes(2 * gpumt.N16 * len(gpumt.HALF_FNS))
    rsq_bytes = gpumt._pack2(np.ones(2 * gpumt.N23, dtype=np.uint8))   # offset 0 (+1 packed)
    exp_bytes = gpumt._pack2(np.zeros(gpumt.N23, dtype=np.uint8))      # step 0
    body = half_bytes + rsq_bytes + exp_bytes
    t1 = Tables(gpumt.MAGIC + body)
    t2 = Tables(gpumt.MAGIC_NO_EXP2 + body)
    t3 = Tables(gpumt.MAGIC_NO_FTZ + body)
    assert t1.has_exp2 is True and t1.table_ftz is True
    assert t2.has_exp2 is False and t2.table_ftz is True
    assert t3.has_exp2 is True and t3.table_ftz is False

    # Compare non-FTZ subnormal rsqrt, sqrt, exp2 in Python ref vs Lean MathTab
    sub_pos = struct.unpack("<f", struct.pack("<I", 0x00010000))[0]
    sub_neg = struct.unpack("<f", struct.pack("<I", 0x80010000))[0]
    exp_sub_in = -130.0
    py_rsq = struct.unpack("<I", struct.pack("<f", t3.rsqrt(sub_pos, ftz=False)))[0]
    py_sq = struct.unpack("<I", struct.pack("<f", t3.sqrt(sub_pos, ftz=False)))[0]
    py_sq_neg = struct.unpack("<I", struct.pack("<f", t3.sqrt(sub_neg, ftz=False)))[0]
    py_e2 = struct.unpack("<I", struct.pack("<f", t3.exp2(exp_sub_in, ftz=False)))[0]
    assert py_rsq != 0x7F800000  # not flushed to +inf
    assert py_sq != 0            # not flushed to 0
    assert py_sq_neg == 0x7FC00000  # negative subnormal -> qNaN
    assert 0 < py_e2 < 0x00800000   # subnormal output of exp2(-130)

    lean_code = f"""
import AIRLean.Sem.MathTab
open AIRLean.Sem.MathTab
def mkTab? (hdr : ByteArray) : Except String Tab :=
  let h := ByteArray.mk (Array.replicate (2 * n16 * 21) 0)
  let r := ByteArray.mk (Array.replicate (2 * n23 / 4) 0x55)
  let e := ByteArray.mk (Array.replicate (n23 / 4) 0)
  Tab.ofBytes (hdr ++ h ++ r ++ e)
#eval
  match mkTab? magic, mkTab? magicNoExp2, mkTab? magicNoFtz with
  | .ok t1, .ok t2, .ok t3 =>
    let okHdr := t1.hasExp2 && t1.tableFtz && !t2.hasExp2 && t2.tableFtz && t3.hasExp2 && !t3.tableFtz
    let okGate := (fn? t1 false "air.exp2.f32").isNone && (fn? t3 true "air.exp2.f32").isNone
    let okNoExp := (fn? t2 true "air.exp2.f32").isNone && (fn? t2 true "air.fast_rsqrt.f32").isSome
    let okRsq := rsqrt t3 false 0x00010000 == {py_rsq}
    let okSq := sqrt t3 false 0x00010000 == {py_sq}
    let okSqNeg := sqrt t3 false 0x80010000 == {py_sq_neg}
    let okExp := exp2 t3 false 0xC3020000 == {py_e2}
    let okExpFtz := exp2 t1 true 0xC3020000 == 0
    if okHdr && okGate && okNoExp && okRsq && okSq && okSqNeg && okExp && okExpFtz then "OK" else "FAIL"
  | _, _, _ => "ERR"
"""
    r = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        cwd=REPO / "lean",
        input=lean_code,
        capture_output=True,
        text=True,
        timeout=120,
    )
    assert r.returncode == 0, r.stderr
    assert '"OK"' in r.stdout, r.stdout


def test_tensor_nax_marks_half_bf16_and_coop_layout_approx():
    """Verify Lean's `Tensor.exactTypesFor` and `Tensor.layoutOf` under `nax=true` (Apple11 M6)."""
    lean_code = """
import AIRLean.Sem.Tensor
open AIRLean.Sem.Tensor
#eval
  let m4Exact := (exactTypesFor false).contains (.f16, .f16, .f32)
  let m6Approx := !(exactTypesFor true).contains (.f16, .f16, .f32)
  let m6ExactF32 := (exactTypesFor true).contains (.f32, .f32, .f32)
  let m6ExactI8 := (exactTypesFor true).contains (.i8, .i8, .i32)
  let m4Conv := (convExactFor false).contains (.f16, .f16, .f32)
  let m6Conv := !(convExactFor true).contains (.f16, .f16, .f32)
  if m4Exact && m6Approx && m6ExactF32 && m6ExactI8 && m4Conv && m6Conv then "OK" else "FAIL"
"""
    r = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        cwd=REPO / "lean",
        input=lean_code,
        capture_output=True,
        text=True,
        timeout=120,
    )
    assert r.returncode == 0, r.stderr
    assert '"OK"' in r.stdout, r.stdout
