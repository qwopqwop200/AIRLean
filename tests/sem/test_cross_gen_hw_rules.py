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


def test_tensor_xcode273_v3_matmul2d_and_nax_store_shadow():
    """Verify Xcode 27.3 `_v3` matmul2d ABI parsing (`runSlots`/`parseRun`)."""
    lean_code = """
import AIRLean.Sem.Tensor
open AIRLean.Sem.Tensor
#eval
  let s1 := runSlots "__tensorops_impl_matmul2d_op_run_cooperative_dv_f16_dv_f32_f32_v3" 18
  let s2 := runSlots "__tensorops_impl_matmul2d_op_run_dv_f32_dv_f32_dv_f32_v3" 21
  let badV3 := runSlots "__tensorops_impl_matmul2d_op_run_cooperative_dv_f16_dv_f32_f32_v3" 17
  let badV2 := runSlots "__tensorops_impl_matmul2d_op_run_cooperative_dv_f16_dv_f32_f32_v2" 18
  let okV2 := runSlots "__tensorops_impl_matmul2d_op_run_cooperative_dv_f16_dv_f32_f32_v2" 17
  if s1.isSome && s2.isSome && badV3.isNone && badV2.isNone && okV2.isSome then "OK" else "FAIL"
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


def test_tensor_xcode273_v3_end_to_end_air_and_ext_flag_guard(tmp_path):
    """End-to-end Lean finder execution on Xcode 27.3 `_v3` matmul2d AIR:
    zeroed `__matmul2d_ext` runs cleanly and detects downstream OOB (`DEFINITE` on both non-NAX
    8x8 and NAX 16x16 for measured `u8×u8→i32`), while any non-zero extension flag byte stops
    conservatively."""
    import numpy as np
    from test_sem_ir import mod

    from airlean.engine.runopts import SemOptions
    from airlean.lean.stageb import run_dispatch

    def _v3_air(ext_byte1: int = 0) -> str:
        pre = "i32 2, i32 16, i32 16, i32 16, i8 0, i8 0, i8 0, i32 0"
        u8, i32 = 8, 0x20000020

        def desc(name: str, base: str, code: int) -> str:
            return f"""
  %{name} = alloca [32 x i8], align 8
  %{name}e = alloca [2 x i32], align 4
  %{name}s = alloca [2 x i32], align 4
  %{name}e0 = getelementptr [2 x i32], [2 x i32]* %{name}e, i64 0, i64 0
  store i32 16, i32* %{name}e0, align 4
  %{name}e1 = getelementptr [2 x i32], [2 x i32]* %{name}e, i64 0, i64 1
  store i32 16, i32* %{name}e1, align 4
  %{name}s0 = getelementptr [2 x i32], [2 x i32]* %{name}s, i64 0, i64 0
  store i32 1, i32* %{name}s0, align 4
  %{name}s1 = getelementptr [2 x i32], [2 x i32]* %{name}s, i64 0, i64 1
  store i32 16, i32* %{name}s1, align 4
  %{name}p = bitcast [32 x i8]* %{name} to i8*
  %{name}ep = bitcast [2 x i32]* %{name}e to i8*
  %{name}sp = bitcast [2 x i32]* %{name}s to i8*
  call void @air.init_strided_private_tensor.i32.global(i8* %{name}p, i16 2, i8 addrspace(1)* {base}, i8* %{name}ep, i8* %{name}sp, i8 {code})"""

        body = """
  %pa = bitcast i32 addrspace(1)* %in to i8 addrspace(1)*
  %pb = getelementptr i8, i8 addrspace(1)* %pa, i64 256
  %pc = getelementptr i8, i8 addrspace(1)* %pa, i64 512""" + \
            desc("a", "%pa", 4) + desc("b", "%pb", 4) + desc("c", "%pc", 7) + f"""
  %md = alloca [5 x i32], align 4
  %md0 = getelementptr [5 x i32], [5 x i32]* %md, i64 0, i64 0
  store i32 16, i32* %md0, align 4
  %md1 = getelementptr [5 x i32], [5 x i32]* %md, i64 0, i64 1
  store i32 16, i32* %md1, align 4
  %md2 = getelementptr [5 x i32], [5 x i32]* %md, i64 0, i64 2
  store i32 16, i32* %md2, align 4
  %md3 = getelementptr [5 x i32], [5 x i32]* %md, i64 0, i64 3
  store i32 0, i32* %md3, align 4
  %md4 = getelementptr [5 x i32], [5 x i32]* %md, i64 0, i64 4
  store i32 0, i32* %md4, align 4
  %mdp = bitcast [5 x i32]* %md to i8*
  %ext = alloca [128 x i8], align 128
  %e1 = getelementptr [128 x i8], [128 x i8]* %ext, i64 0, i64 1
  store i8 {ext_byte1}, i8* %e1, align 1
  %e2 = getelementptr [128 x i8], [128 x i8]* %ext, i64 0, i64 2
  store i8 0, i8* %e2, align 1
  %e3 = getelementptr [128 x i8], [128 x i8]* %ext, i64 0, i64 3
  store i8 0, i8* %e3, align 1
  %e4 = getelementptr [128 x i8], [128 x i8]* %ext, i64 0, i64 4
  store i8 0, i8* %e4, align 1
  %extp = bitcast [128 x i8]* %ext to i8*
  %ct = alloca [8 x i32], align 4
  %ctp = bitcast [8 x i32]* %ct to i8*
  %dsz = call i64 @__tensorops_impl_matmul2d_op_cooperative_tensor_data_size_v3({pre}, i32 {u8}, i32 {u8}, i32 {i32}, i32 32, i8* %extp)
  call void @__tensorops_impl_matmul2d_op_cooperative_tensor_init_v3({pre}, i8* %ctp, i32 {u8}, i32 {u8}, i32 {i32}, i32 32, i8* %extp)
  call void @__tensorops_impl_matmul2d_op_run_cooperative_dv_ui8_dv_ui8_i32_v3(i8* %mdp, i8* %ap, i32 2, i32 0, i32 0, i32 0, i32 -1, i32 -1, i8* %bp, i32 2, i32 0, i32 0, i32 0, i32 -1, i32 -1, i8* %ctp, i32 32, i8* %extp)
  call void @__tensorops_impl_matmul2d_op_cooperative_tensor_store_dv_i32_v3({pre}, i8* %ctp, i8* %cp, i32 2, i32 {u8}, i32 {u8}, i32 {i32}, i32 32, i8* %extp)
  call void @air.wg.barrier(i32 1, i32 1)
  %is0 = icmp eq i32 %gid, 0
  br i1 %is0, label %use, label %done
use:
  %c0p = bitcast i8 addrspace(1)* %pc to i32 addrspace(1)*
  %v0 = load i32, i32 addrspace(1)* %c0p, align 4
  %idx = sext i32 %v0 to i64
  %op = getelementptr i32, i32 addrspace(1)* %out, i64 %idx
  store i32 1, i32 addrspace(1)* %op, align 4
  br label %done
done:
  ret void"""
        extra = """
declare void @air.init_strided_private_tensor.i32.global(i8*, i16, i8 addrspace(1)*, i8*, i8*, i8)
declare i64 @__tensorops_impl_matmul2d_op_cooperative_tensor_data_size_v3(i32, i32, i32, i32, i8, i8, i8, i32, i32, i32, i32, i32, i8*)
declare void @__tensorops_impl_matmul2d_op_cooperative_tensor_init_v3(i32, i32, i32, i32, i8, i8, i8, i32, i8*, i32, i32, i32, i32, i8*)
declare void @__tensorops_impl_matmul2d_op_run_cooperative_dv_ui8_dv_ui8_i32_v3(i8*, i8*, i32, i32, i32, i32, i32, i32, i8*, i32, i32, i32, i32, i32, i32, i8*, i32, i8*)
declare void @__tensorops_impl_matmul2d_op_cooperative_tensor_store_dv_i32_v3(i32, i32, i32, i32, i8, i8, i8, i32, i8*, i8*, i32, i32, i32, i32, i32, i8*)
declare void @air.wg.barrier(i32, i32)
"""
        return mod(body, extra).text

    A = np.ones((16, 16), dtype=np.uint8)
    B = np.ones((16, 16), dtype=np.uint8)
    C = np.zeros((16, 16), dtype=np.int32)
    out = np.zeros(4, dtype=np.uint32)
    in_buf = A.tobytes() + B.tobytes() + C.tobytes()
    d = Dispatch(
        kernel="k",
        dispatch_kind="threads",
        grid=(32, 1, 1),
        threads_per_threadgroup=(32, 1, 1),
        buffers=[
            BufferBinding(0, out.nbytes, data=out.tobytes(), data_valid=True, buffer_id="b0"),
            BufferBinding(1, len(in_buf), data=in_buf, data_valid=True, buffer_id="b1"),
        ],
    )
    ll_ok = tmp_path / "mm_v3_ok.ll"
    ll_ok.write_text(_v3_air(ext_byte1=0))
    r_ok = run_dispatch(ll_ok, d, options=SemOptions(ftz=True, nax=False))
    assert not r_ok.unsupported, r_ok.unsupported
    assert any(f.kind == "oob-write" and f.tier == DEFINITE for f in r_ok.findings), r_ok.findings

    r_nax = run_dispatch(ll_ok, d, options=SemOptions(ftz=True, nax=True))
    assert not r_nax.unsupported, r_nax.unsupported
    assert any(f.kind == "oob-write" and f.tier == DEFINITE for f in r_nax.findings), r_nax.findings

    ll_ext = tmp_path / "mm_v3_ext.ll"
    ll_ext.write_text(_v3_air(ext_byte1=1))
    r_ext = run_dispatch(ll_ext, d, options=SemOptions(ftz=True, nax=False))
    assert r_ext.unsupported and "non-default extension flag" in r_ext.unsupported, r_ext


def test_tensor_nax_16x16_coop_and_conv_layouts_exact():
    """Verify M5 Pro (Apple10) NAX 16x16 `layoutNax` and `convLayoutNax` formulas, dtype gating
    (`f16`/`bf16->f32` = 16x16 NAX, `f32->f32` = 8x8 Apple9, unmeasured = fail-closed), and idle
    SIMD groups (`64x32` over 8 SIMD groups)."""
    lean_code = """
import AIRLean.Sem.Tensor
open AIRLean.Sem.Tensor
#eval
  let okMode :=
    -- All 13 measured matmul2d destination dtype triples on Apple10 NAX:
    naxLayoutMode true 2 .f16 .f16 .f32 == .tile16Nax &&
    naxLayoutMode true 2 .f16 .f16 .f16 == .tile16Nax &&
    naxLayoutMode true 2 .bf16 .bf16 .f32 == .tile16Nax &&
    naxLayoutMode true 2 .bf16 .bf16 .bf16 == .tile16Nax &&
    naxLayoutMode true 2 .f16 .bf16 .f32 == .tile16Nax &&
    naxLayoutMode true 2 .bf16 .f16 .f32 == .tile16Nax &&
    naxLayoutMode true 2 .i8 .i8 .i32 == .tile16Nax &&
    naxLayoutMode true 2 .u8 .u8 .i32 == .tile16Nax &&
    naxLayoutMode true 2 .f32 .f32 .f32 == .tile8 &&
    naxLayoutMode true 2 .f32 .f16 .f32 == .tile8 &&
    naxLayoutMode true 2 .f16 .f32 .f32 == .tile8 &&
    naxLayoutMode true 2 .f32 .bf16 .f32 == .tile8 &&
    naxLayoutMode true 2 .bf16 .f32 .f32 == .tile8 &&
    -- Measured Metal 4.1 FP8/FP4 destination triples and cooperative inputs (op=0, op=1):
    naxLayoutMode true 2 .fp8e4m3 .fp8e4m3 .f32 == .tile16Nax &&
    naxLayoutMode true 2 .fp8e5m2 .fp8e5m2 .f32 == .tile16Nax &&
    naxLayoutMode true 2 .fp4e2m1 .fp4e2m1 .f32 == .tile16Nax &&
    naxLayoutMode true 0 .f16 .f16 .f32 == .tile16Nax &&
    naxLayoutMode true 1 .bf16 .bf16 .f32 == .tile16Nax &&
    naxLayoutMode true 0 .f32 .f32 .f32 == .tile8 &&
    naxLayoutMode true 1 .i8 .i8 .i32 == .tile16Nax &&
    -- Unmeasured mixed packed inputs and packed cooperative inputs stay fail-closed:
    naxLayoutMode true 0 .fp8e4m3 .fp8e4m3 .f32 == .unmeasuredNax &&
    naxLayoutMode true 2 .fp8e4m3 .fp8e5m2 .f32 == .unmeasuredNax &&
    -- All 9 measured convolution2d destination dtype triples on Apple10 NAX:
    convNaxLayoutMode true .f16 .f16 .f32 == .tile16Nax &&
    convNaxLayoutMode true .f16 .f16 .f16 == .tile16Nax &&
    convNaxLayoutMode true .bf16 .bf16 .f32 == .tile16Nax &&
    convNaxLayoutMode true .bf16 .bf16 .bf16 == .tile16Nax &&
    convNaxLayoutMode true .i8 .i8 .i32 == .tile16Nax &&
    convNaxLayoutMode true .u8 .i8 .i32 == .tile16Nax &&
    convNaxLayoutMode true .u8 .u8 .i32 == .tile16Nax &&
    convNaxLayoutMode true .i8 .u8 .i32 == .tile16Nax &&
    convNaxLayoutMode true .f32 .f32 .f32 == .tile8 &&
    convNaxLayoutMode true .fp8e4m3 .fp8e4m3 .f32 == .unmeasuredNax &&
    -- Unverified NAX profiles (e.g. Apple M6 before NAX dump) fail closed to .unmeasuredNax:
    naxLayoutMode true 2 .f16 .f16 .f32 false == .unmeasuredNax &&
    naxLayoutMode true 2 .f32 .f32 .f32 false == .unmeasuredNax &&
    naxNumElemMode true 2 .f16 .f16 false == .unmeasuredNax &&
    convNaxLayoutMode true .f16 .f16 .f32 false == .unmeasuredNax &&
    convNaxLayoutMode true .f32 .f32 .f32 false == .unmeasuredNax
  -- 16x16 1sg lane 0 and lane 1
  let ok16 := match layoutNax 16 16 1 0, layoutNax 16 16 1 1 with
    | some (a0, true), some (a1, true) =>
      a0 == #[some (0,0), some (0,1), some (0,2), some (0,3), some (8,0), some (8,1), some (8,2), some (8,3)] &&
      a1 == #[some (0,4), some (0,5), some (0,6), some (0,7), some (8,4), some (8,5), some (8,6), some (8,7)]
    | _, _ => false
  -- 64x32 8sg: grid (2,4), sg 0 active (16 valid), sg 2 idle (16 none), sg 4 active at rows 16/24/48/56
  let ok64x32 := match layoutNax 64 32 8 0, layoutNax 64 32 8 64, layoutNax 64 32 8 128 with
    | some (a0, true), some (a64, true), some (a128, true) =>
      a0.size == 16 && a0.all Option.isSome && a0[0]! == some (0, 0) && a0[8]! == some (32, 0) &&
      a64.size == 16 && a64.all Option.isNone &&
      a128.size == 16 && a128.all Option.isSome && a128[0]! == some (16, 0) && a128[8]! == some (48, 0)
    | _, _, _ => false
  -- convLayoutNax: 8x5x3x1 1sg (120 valid, 392 invalid), 16x4x4x2 2sg (512 valid, 512 invalid), 32x16x8x1 8sg (4096 valid)
  let countValid (O W H N nsg : Nat) : Nat × Nat := Id.run do
    let mut v := 0
    let mut inv := 0
    for t in [0:nsg * 32] do
      for (_, _, _, _, ok) in (convLayoutNax O W H N nsg t).getD #[] do
        if ok then v := v + 1 else inv := inv + 1
    return (v, inv)
  let okConv :=
    countValid 8 5 3 1 1 == (120, 392) &&
    countValid 16 4 4 2 2 == (512, 512) &&
    countValid 32 16 8 1 8 == (4096, 0)
  if okMode && ok16 && ok64x32 && okConv then "OK" else "FAIL"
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


def test_tensor_nax_f16_coord_oob_buggy_fixed_pair(tmp_path):
    """End-to-end Lean finder buggy/fixed pair under `nax=True` on measured `f16×f16→f32` 16×16
    `matmul2d`: NAX 16×16 `get_coordinate` is exact so a buggy OOB store using the returned
    `(col, row)` coordinates produces `DEFINITE` `oob-write` while the fixed kernel is clean."""
    import numpy as np
    from test_sem_ir import mod

    from airlean.engine.runopts import SemOptions
    from airlean.lean.stageb import run_dispatch

    f16, f32, i32_mpp = 0x10000010, 0x10000020, 0x20000020
    pre = "i32 2, i32 16, i32 16, i32 16, i8 0, i8 0, i8 0, i32 0"

    def _air(oob_bias: int) -> str:
        body = f"""
  %ct = alloca [8 x float], align 4
  %ctp = bitcast [8 x float]* %ct to i8*
  call void @__tensorops_impl_matmul2d_op_cooperative_tensor_init({pre}, i8* %ctp, i32 {f16}, i32 {f16}, i32 {f32}, i32 32)
  %coord = alloca [2 x i32], align 4
  %coordp = bitcast [2 x i32]* %coord to i8*
  call void @__tensorops_impl_matmul2d_op_cooperative_tensor_get_coordinate({pre}, i8* %ctp, i16 4, i8* %coordp, i32 {i32_mpp}, i32 32, i32 {f16}, i32 {f16}, i32 {f32})
  %cp0 = getelementptr [2 x i32], [2 x i32]* %coord, i64 0, i64 0
  %cp1 = getelementptr [2 x i32], [2 x i32]* %coord, i64 0, i64 1
  %col = load i32, i32* %cp0, align 4
  %row = load i32, i32* %cp1, align 4
  %r16 = mul i32 %row, 16
  %lin0 = add i32 %r16, %col
  %lin = add i32 %lin0, {oob_bias}
  %idx = sext i32 %lin to i64
  %op = getelementptr i32, i32 addrspace(1)* %out, i64 %idx
  store i32 7, i32 addrspace(1)* %op, align 4
  ret void"""
        extra = """
declare void @__tensorops_impl_matmul2d_op_cooperative_tensor_init(i32, i32, i32, i32, i8, i8, i8, i32, i8*, i32, i32, i32, i32)
declare void @__tensorops_impl_matmul2d_op_cooperative_tensor_get_coordinate(i32, i32, i32, i32, i8, i8, i8, i32, i8*, i16, i8*, i32, i32, i32, i32, i32)
"""
        return mod(body, extra).text

    out = np.zeros(256, dtype=np.uint32)
    dummy = np.zeros(4, dtype=np.uint32)
    d = Dispatch(
        kernel="k",
        dispatch_kind="threads",
        grid=(32, 1, 1),
        threads_per_threadgroup=(32, 1, 1),
        buffers=[
            BufferBinding(0, out.nbytes, data=out.tobytes(), data_valid=True, buffer_id="b0"),
            BufferBinding(1, dummy.nbytes, data=dummy.tobytes(), data_valid=True, buffer_id="b1"),
        ],
    )
    ll_fixed = tmp_path / "nax_f16_fixed.ll"
    ll_fixed.write_text(_air(oob_bias=0))
    r_fixed = run_dispatch(ll_fixed, d, options=SemOptions(ftz=True, nax=True))
    assert not r_fixed.unsupported, r_fixed.unsupported
    assert r_fixed.findings == [], r_fixed.findings

    # Under NAX 16x16, slot 4 on lane 31 is (row=15, col=12) -> lin0=252; +4 hits 256 (OOB!).
    ll_buggy = tmp_path / "nax_f16_buggy.ll"
    ll_buggy.write_text(_air(oob_bias=4))
    r_buggy = run_dispatch(ll_buggy, d, options=SemOptions(ftz=True, nax=True))
    assert not r_buggy.unsupported, r_buggy.unsupported
    assert any(f.kind == "oob-write" and f.tier == DEFINITE for f in r_buggy.findings), r_buggy.findings


def test_tensor_nax_unverified_m6_profile_fails_closed_to_suspect(tmp_path):
    """Runtime NAX gating via hardware profiles:
    - M5 Pro (`tensor_nax=True, nax_coop_tensor_layout_verified=True`): emits `DEFINITE` `oob-write`.
    - M6 (`tensor_nax=True, nax_coop_tensor_layout_verified=False`): fails closed to `.unmeasuredNax`
      (`APPROX`), capping the finding at `SUSPECT` (0 `DEFINITE`).
    - Explicit `SemOptions(nax=True, nax_coop_verified=False)`: also caps at `SUSPECT`.
    - `verify.certificate()` records matching `nax` / `nax_coop_verified` / `nax_conv2d_verified`
      flags on NAX profiles and omits them on non-NAX profiles."""
    import dataclasses

    import numpy as np
    from test_sem_ir import mod

    from airlean.dispatch import SUSPECT
    from airlean.engine import verify
    from airlean.engine.runopts import SemOptions
    from airlean.lean.stageb import run_dispatch

    f16, f32, i32_mpp = 0x10000010, 0x10000020, 0x20000020
    pre = "i32 2, i32 16, i32 16, i32 16, i8 0, i8 0, i8 0, i32 0"
    body = f"""
  %ct = alloca [8 x float], align 4
  %ctp = bitcast [8 x float]* %ct to i8*
  call void @__tensorops_impl_matmul2d_op_cooperative_tensor_init({pre}, i8* %ctp, i32 {f16}, i32 {f16}, i32 {f32}, i32 32)
  %coord = alloca [2 x i32], align 4
  %coordp = bitcast [2 x i32]* %coord to i8*
  call void @__tensorops_impl_matmul2d_op_cooperative_tensor_get_coordinate({pre}, i8* %ctp, i16 4, i8* %coordp, i32 {i32_mpp}, i32 32, i32 {f16}, i32 {f16}, i32 {f32})
  %cp0 = getelementptr [2 x i32], [2 x i32]* %coord, i64 0, i64 0
  %cp1 = getelementptr [2 x i32], [2 x i32]* %coord, i64 0, i64 1
  %col = load i32, i32* %cp0, align 4
  %row = load i32, i32* %cp1, align 4
  %r16 = mul i32 %row, 16
  %lin0 = add i32 %r16, %col
  %lin = add i32 %lin0, 16
  %idx = sext i32 %lin to i64
  %op = getelementptr i32, i32 addrspace(1)* %out, i64 %idx
  store i32 7, i32 addrspace(1)* %op, align 4
  ret void"""
    extra = """
declare void @__tensorops_impl_matmul2d_op_cooperative_tensor_init(i32, i32, i32, i32, i8, i8, i8, i32, i8*, i32, i32, i32, i32)
declare void @__tensorops_impl_matmul2d_op_cooperative_tensor_get_coordinate(i32, i32, i32, i32, i8, i8, i8, i32, i8*, i16, i8*, i32, i32, i32, i32, i32)
"""
    ll = tmp_path / "nax_profile_gate.ll"
    ll.write_text(mod(body, extra).text)

    out = np.zeros(256, dtype=np.uint32)
    dummy = np.zeros(4, dtype=np.uint32)
    base = Dispatch(
        kernel="k",
        dispatch_kind="threads",
        grid=(32, 1, 1),
        threads_per_threadgroup=(32, 1, 1),
        buffers=[
            BufferBinding(0, out.nbytes, data=out.tobytes(), data_valid=True, buffer_id="b0"),
            BufferBinding(1, dummy.nbytes, data=dummy.tobytes(), data_valid=True, buffer_id="b1"),
        ],
    )
    m5_build = ("Apple10", "27.3", "26C91", "Apple M5 Pro")
    m6_build = ("Apple11", "27.2", "26B123", "Apple M6")
    m4_build = ("Apple9", "27.2", "26B123", "Apple M4 Pro")

    d_m5 = dataclasses.replace(base, extra={"_hw_build": m5_build})
    r_m5 = run_dispatch(ll, d_m5, options=SemOptions(ftz=None, nax=None))
    assert not r_m5.unsupported, r_m5.unsupported
    m5_def = [f for f in r_m5.findings if f.kind == "oob-write" and f.tier == DEFINITE]
    assert m5_def, r_m5.findings

    # On M6 (`tensor_nax=True`, `nax_coop_tensor_layout_verified=False`), coordinates must be
    # approximate so any downstream OOB stays capped at SUSPECT (never DEFINITE).
    d_m6 = dataclasses.replace(base, extra={"_hw_build": m6_build})
    r_m6 = run_dispatch(ll, d_m6, options=SemOptions(ftz=None, nax=None))
    assert not r_m6.unsupported, r_m6.unsupported
    assert not any(f.tier == DEFINITE for f in r_m6.findings), r_m6.findings
    assert any(f.kind == "oob-write" and f.tier == SUSPECT for f in r_m6.findings), r_m6.findings

    # Explicit unverified NAX options also fail closed to SUSPECT.
    r_unver = run_dispatch(
        ll,
        base,
        options=SemOptions(ftz=False, nax=True, nax_coop_verified=False, nax_conv2d_verified=False),
    )
    assert not r_unver.unsupported, r_unver.unsupported
    assert not any(f.tier == DEFINITE for f in r_unver.findings), r_unver.findings
    assert any(f.kind == "oob-write" and f.tier == SUSPECT for f in r_unver.findings), r_unver.findings

    # Witness certificate serialization matches hardware profile NAX flags.
    c_m5 = verify.certificate(m5_def[0], d_m5, None, str(ll), None)
    assert c_m5["nax"] is True
    assert c_m5["nax_coop_verified"] is True
    assert c_m5["nax_conv2d_verified"] is True

    c_m6 = verify.certificate(m5_def[0], d_m6, None, str(ll), None)
    assert c_m6["nax"] is True
    assert c_m6["nax_coop_verified"] is False
    assert c_m6["nax_conv2d_verified"] is False

    d_m4 = dataclasses.replace(base, extra={"_hw_build": m4_build})
    c_m4 = verify.certificate(m5_def[0], d_m4, None, str(ll), None)
    assert "nax" not in c_m4
