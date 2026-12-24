"""Regression tests for Audit 25/26/27 Wave 6-A Lean semantics soundness fixes:
- P0-1 (`Check/PoisonBranch.lean`): strict positive allowlist `isPureExt` and recursive
  `hasPtrTy` / `hasPtr` (rejecting nested pointers in structs/arrays/vectors and all
  side-effecting or unknown external calls), plus `step_pure_ext` / `pureCall_no_ptr`.
- P0-2 (`Sem/Eval.lean`): `Eval.ibinLane` checks division/remainder by zero before
  poison-dividend propagation, so `(poison, 0)` raises `Fault.divByZero` (matching `IntSpec.liftDiv`).
- P0-3 (`Sem/Concrete.lean`): `Concrete.call` wires `memcpyChecked` for `llvm.memcpy` (overlap UB)
  while keeping `memcpy` for `llvm.memmove`.
- P0-15 (`Sem/Mem.lean`): CompCert-style per-byte pointer fragment provenance tags in `Alloc.state`,
  preventing partially overwritten or misaligned pointer loads from forging a `Ptr` into another
  live allocation while preserving intact pointer round-trips and untouched initial host buffers.
- P0-16 (`Sem/GroupEval.lean`): poison compare operand in `cmpxchg`, poison length / poison pointer
  (when `n > 0`) in `llvm.memcpy`/`memmove`/`memset` raise `Fault.poisonUse`, and `llvm.memset`
  with a poison fill byte writes `stPoison` bytes instead of throwing `Fault.unsupported`.
"""
from __future__ import annotations

import json
import subprocess
from pathlib import Path

import numpy as np
import pytest
from air_ref import air_file
from test_sem_ir import mod

from airlean.dispatch import DEFINITE, BufferBinding, Dispatch, Finding
from airlean.engine import verify
from airlean.lean import exe as leanexe
from airlean.lean import stageb as leanstageb
from airlean.paths import REPO

pytestmark = pytest.mark.lean


def _run_lean(snippet: str) -> str:
    lk = leanexe.lake()
    assert lk is not None, "lake not found"
    r = subprocess.run(
        [lk, "env", "lean", "--stdin"],
        input=snippet,
        cwd=REPO / "lean",
        capture_output=True,
        text=True,
        timeout=120,
    )
    assert r.returncode == 0, f"lean check failed:\nSTDOUT:\n{r.stdout}\nSTDERR:\n{r.stderr}"
    return r.stdout


def _two_buf_dispatch(in_bytes: int = 32, out_bytes: int = 32) -> Dispatch:
    in_data = (np.arange(max(1, in_bytes // 4), dtype=np.int32) + 1).tobytes()[:in_bytes]
    out_data = bytes(out_bytes)
    return Dispatch(
        kernel="k",
        dispatch_kind="threads",
        grid=(1, 1, 1),
        threads_per_threadgroup=(1, 1, 1),
        pid=1,
        seq=0,
        buffers=[
            BufferBinding(0, out_bytes, buffer_id="0xa", alloc_length=out_bytes, data=out_data, data_valid=True),
            BufferBinding(1, in_bytes, buffer_id="0xb", alloc_length=in_bytes, data=in_data, data_valid=True),
        ],
    )


def _write_cert(tmp_path: Path, name: str, d: Dispatch, ll: str, f: Finding) -> Path:
    rec = tmp_path / f"{name}.jsonl"
    rec.write_text(d.to_json() + "\n")
    lines = verify.dispatch_lines(rec, {d.key()})
    cert = verify.certificate(f, d, d, ll, rec, lines[d.key()])
    assert cert is not None, f"not certifiable: {f}"
    cp = tmp_path / f"{name}.cert.json"
    cp.write_text(json.dumps(cert))
    return cp


def _line_of(ll_path: str, needle: str) -> int:
    for idx, ln in enumerate(Path(ll_path).read_text().splitlines(), 1):
        if needle in ln:
            return idx
    raise AssertionError(f"line containing {needle!r} not found in {ll_path}")


# ---------------------------------------------------------------------------
# P0-1: PoisonBranch positive allowlist & recursive pointer checks
# ---------------------------------------------------------------------------


def test_p0_1_poison_branch_allowlist_and_recursive_ptr_checks():
    """P0-1: `PoisonBranch.isPureExt` accepts allowlisted pure math/bit/conversion intrinsics
    and rejects side-effecting, memory, out-pointer, and unknown declarations; `hasPtrTy` and
    `hasPtr` recursively detect pointers inside vectors, arrays, and structs."""
    out = _run_lean(
        """
import AIRLean.Check.PoisonBranch
open AIRLean.IR AIRLean.Sem AIRLean.Check.PoisonBranch

#eval do
  -- Fixed / allowed: pure side-effect-free math, bit, conversion, and query intrinsics
  assert! isPureExt "llvm.smax.i32" == true
  assert! isPureExt "llvm.fma.f32" == true
  assert! isPureExt "llvm.sadd.with.overflow.i32" == true
  assert! isPureExt "llvm.uadd.sat.i32" == true
  assert! isPureExt "llvm.vector.reduce.add.v4i32" == true
  assert! isPureExt "air.fast_sin.f32" == true
  assert! isPureExt "air.convert.f.f32.s.i32" == true
  assert! isPureExt "air.get_global_id.i32" == true
  assert! isPureExt "air.simdgroup_matrix_8x8_init_filled.v64f32" == true

  -- Rejected: memory, lifetime, assume, out-ptr math, matrix load/store, indirect calls, unknown
  for bad in [
    "llvm.memcpy.p0i8.p0i8.i64",
    "llvm.memmove.p0i8.p0i8.i64",
    "llvm.memset.p0i8.i64",
    "llvm.lifetime.start.p0i8",
    "llvm.lifetime.end.p0i8",
    "llvm.assume",
    "air.frexp.f32",
    "air.sincos.f32",
    "air.fast_sincos.f32",
    "___metal_frexp_f32",
    "air.simdgroup_matrix_8x8_load.v64f32",
    "air.simdgroup_matrix_8x8_store.v64f32",
    "airlean.indirect_call",
    "airlean.function_table_entry_not_set",
    "custom_side_effect_fn"
  ] do
    assert! isPureExt bad == false

  -- Recursive hasPtrTy rejects nested pointers in vec, arr, struct, and unresolved named types
  assert! hasPtrTy (.int 32) == false
  assert! hasPtrTy (.struct [.int 32, .vec 4 (.float .float)] false) == false
  assert! hasPtrTy (.ptr (.int 8) 1) == true
  assert! hasPtrTy (.vec 2 (.ptr (.int 8) 1)) == true
  assert! hasPtrTy (.arr 4 (.ptr (.int 8) 0)) == true
  assert! hasPtrTy (.struct [.int 32, .arr 2 (.ptr (.int 8) 1)] false) == true
  assert! hasPtrTy (.named "struct.Opaque") == true

  -- Recursive hasPtr detects nested pointers inside aggregates, vectors, and poison/undef types
  assert! hasPtr (.agg #[.int 32 1, .int 32 2]) == false
  assert! hasPtr (.agg #[.int 32 1, .vec #[.ptr 0 ⟨256, 0⟩]]) == true
  assert! hasPtr (.agg #[.int 32 1, .poison (.arr 2 (.ptr (.int 8) 1))]) == true

  -- pureCall combines allowlist + recursive arg & return pointer checks
  assert! pureCall "llvm.smax.i32" #[.int 32 1, .int 32 2] (.int 32) == true
  assert! pureCall "llvm.smax.i32" #[.agg #[.ptr 0 ⟨256, 0⟩]] (.int 32) == false
  assert! pureCall "llvm.smax.i32" #[.int 32 1] (.struct [.ptr (.int 8) 1] false) == false
  assert! pureCall "custom_side_effect_fn" #[.int 32 1] (.int 32) == false
  IO.println "P0-1-PASS"
"""
    )
    assert "P0-1-PASS" in out


# ---------------------------------------------------------------------------
# P0-2: Eval.ibinLane (poison, 0) -> Fault.divByZero
# ---------------------------------------------------------------------------


def test_p0_2_ibin_lane_poison_div_zero_lean():
    """P0-2: `Eval.ibinLane` raises `Fault.divByZero` for `(poison, 0)` on `sdiv`/`udiv`/`srem`/`urem`
    (both scalar `int` and `i128` `wide`), while non-zero divisors (including `-1`) propagate poison."""
    out = _run_lean(
        """
import AIRLean.Sem.Eval
import AIRLean.Sem.Concrete
open AIRLean.IR AIRLean.Sem AIRLean.Sem.Eval

#eval do
  let ops := Concrete.ops {} true
  for op in [BinOp.sdiv, .udiv, .srem, .urem] do
    -- Buggy: poison dividend with zero divisor MUST throw divByZero
    match ibinLane ops op [] (.int 32) (.poison (.int 32)) (.int 32 0) with
    | .error .divByZero => pure ()
    | other => throw <| IO.userError s!"expected divByZero for {repr op}, got {repr other}"
    match ibinLane ops op [] (.int 128) (.poison (.int 128)) (.wide 128 0 0) with
    | .error .divByZero => pure ()
    | other => throw <| IO.userError s!"expected wide divByZero for {repr op}, got {repr other}"
    -- Fixed: poison dividend with non-zero divisor (including -1) propagates poison
    match ibinLane ops op [] (.int 32) (.poison (.int 32)) (.int 32 2) with
    | .ok (.poison (.int 32)) => pure ()
    | other => throw <| IO.userError s!"expected poison for {repr op} / 2, got {repr other}"
    match ibinLane ops op [] (.int 32) (.poison (.int 32)) (.int 32 0xFFFFFFFF) with
    | .ok (.poison (.int 32)) => pure ()
    | other => throw <| IO.userError s!"expected poison for {repr op} / -1, got {repr other}"
  IO.println "P0-2-PASS"
"""
    )
    assert "P0-2-PASS" in out


def test_p0_2_poison_div_zero_replay_buggy_vs_fixed(tmp_path):
    """P0-2 replay pair: `sdiv i32 %poison, 0` is verified as `div-by-zero` by `airlean-check`,
    while `sdiv i32 %poison, 2` is refuted as `div-by-zero`."""
    d = _two_buf_dispatch()

    # Buggy: poison dividend divided by 0
    body_bug = """  %pz = add nsw i32 2147483647, 1
  %q = sdiv i32 %pz, 0
  store i32 %q, i32 addrspace(1)* %out, align 4
  ret void"""
    ll_bug = str(air_file(mod(body_bug)))
    line_bug = _line_of(ll_bug, "sdiv i32 %pz, 0")
    f_bug = Finding(
        kind="div-by-zero",
        tier=DEFINITE,
        kernel="k",
        message="division by zero",
        line=line_bug,
        thread=((0, 0, 0), (0, 0, 0)),
        details={"line": line_bug, "rule": "div-by-zero"},
    )
    cp_bug = _write_cert(tmp_path, "p0_2_bug", d, ll_bug, f_bug)
    verdict_bug, why_bug = verify.lean_check(cp_bug)
    assert verdict_bug == verify.VERIFIED, why_bug

    # Fixed: poison dividend divided by non-zero (unused) -> clean in Stage B and refuted for div-by-zero
    body_fix = """  %pz = add nsw i32 2147483647, 1
  %q = sdiv i32 %pz, 2
  store i32 1, i32 addrspace(1)* %out, align 4
  ret void"""
    ll_fix = str(air_file(mod(body_fix)))
    r_fix = leanstageb.run_dispatch(ll_fix, d)
    assert r_fix.unsupported is None and r_fix.findings == []
    line_fix = _line_of(ll_fix, "sdiv i32 %pz, 2")
    f_fix = Finding(
        kind="div-by-zero",
        tier=DEFINITE,
        kernel="k",
        message="division by zero",
        line=line_fix,
        thread=((0, 0, 0), (0, 0, 0)),
        details={"line": line_fix, "rule": "div-by-zero"},
    )
    cp_fix = _write_cert(tmp_path, "p0_2_fix", d, ll_fix, f_fix)
    verdict_fix, why_fix = verify.lean_check(cp_fix)
    assert verdict_fix == verify.REFUTED, (verdict_fix, why_fix)


# ---------------------------------------------------------------------------
# P0-3: Concrete.call wires memcpyChecked for llvm.memcpy vs llvm.memmove
# ---------------------------------------------------------------------------


def test_p0_3_concrete_call_memcpy_checked_lean():
    """P0-3: `Concrete.call` dispatches `llvm.memcpy` through `memcpyChecked` (overlap UB),
    while `llvm.memmove` and disjoint `llvm.memcpy` succeed cleanly."""
    out = _run_lean(
        """
import AIRLean.Sem.Concrete
open AIRLean.IR AIRLean.Sem

#eval do
  let L : Layout := {}
  let ctx : ThreadCtx := default
  let (m, p) := ({} : Mem).alloc .alloca 0 16 (some ⟨Array.replicate 16 7⟩)
  let p0 : Val := .ptr 0 p
  let p4 : Val := .ptr 0 ⟨p.alloc, 4⟩
  let p8 : Val := .ptr 0 ⟨p.alloc, 8⟩
  -- Buggy: overlapping llvm.memcpy [4..12) <- [0..8)
  match Concrete.call L true ctx "llvm.memcpy.p0i8.p0i8.i64" .void #[p4, p0, .int 64 8, .int 1 0] m with
  | .error (.poisonUse "overlapping llvm.memcpy") => pure ()
  | _ => throw <| IO.userError "expected overlapping llvm.memcpy error"
  -- Fixed 1: overlapping llvm.memmove [4..12) <- [0..8)
  match Concrete.call L true ctx "llvm.memmove.p0i8.p0i8.i64" .void #[p4, p0, .int 64 8, .int 1 0] m with
  | .ok (none, _) => pure ()
  | _ => throw <| IO.userError "expected overlapping llvm.memmove ok"
  -- Fixed 2: disjoint llvm.memcpy [8..16) <- [0..8)
  match Concrete.call L true ctx "llvm.memcpy.p0i8.p0i8.i64" .void #[p8, p0, .int 64 8, .int 1 0] m with
  | .ok (none, _) => pure ()
  | _ => throw <| IO.userError "expected disjoint llvm.memcpy ok"
  IO.println "P0-3-PASS"
"""
    )
    assert "P0-3-PASS" in out


def test_p0_3_private_memcpy_overlap_vs_memmove_stageb(tmp_path):
    """P0-3 buggy/fixed pair: private overlapping `llvm.memcpy` is caught as DEFINITE
    `memcpy-overlap` and verified by `airlean-check`, while `llvm.memmove` and disjoint
    `llvm.memcpy` produce zero findings."""
    d = _two_buf_dispatch(in_bytes=16, out_bytes=16)

    def _mk(intrinsic: str, dst_off: int) -> str:
        body = f"""  %buf = alloca [16 x i8], align 4
  %base = bitcast [16 x i8]* %buf to i8*
  call void @llvm.memset.p0i8.i64(i8* %base, i8 5, i64 16, i1 false)
  %dst = getelementptr inbounds i8, i8* %base, i64 {dst_off}
  call void @{intrinsic}(i8* %dst, i8* %base, i64 8, i1 false)
  ret void"""
        extra = (
            "declare void @llvm.memset.p0i8.i64(i8*, i8, i64, i1)\n"
            f"declare void @{intrinsic}(i8*, i8*, i64, i1)\n"
        )
        return str(air_file(mod(body, extra)))

    ll_bug = _mk("llvm.memcpy.p0i8.p0i8.i64", dst_off=4)
    r_bug = leanstageb.run_dispatch(ll_bug, d)
    assert r_bug.unsupported is None, r_bug.unsupported
    (f,) = [x for x in r_bug.findings if x.kind == "memcpy-overlap"]
    assert f.tier == DEFINITE and f.details["rule"] == "poison-use"
    cp = _write_cert(tmp_path, "p0_3_priv_overlap", d, ll_bug, f)
    verdict, why = verify.lean_check(cp)
    assert verdict == verify.VERIFIED, why

    r_move = leanstageb.run_dispatch(_mk("llvm.memmove.p0i8.p0i8.i64", dst_off=4), d)
    assert r_move.unsupported is None and r_move.findings == []

    r_disj = leanstageb.run_dispatch(_mk("llvm.memcpy.p0i8.p0i8.i64", dst_off=8), d)
    assert r_disj.unsupported is None and r_disj.findings == []


# ---------------------------------------------------------------------------
# P0-15: CompCert-style per-byte pointer fragment provenance in Sem/Mem.lean
# ---------------------------------------------------------------------------


def test_p0_15_pointer_fragment_provenance_lean():
    """P0-15: Stored pointers carry per-byte fragment provenance tags; intact loads, whole-8-byte
    memcpy copies, and untouched initial host buffers succeed, while partially overwritten or
    misaligned pointer loads fail closed without forging a `Ptr`."""
    out = _run_lean(
        """
import AIRLean.Sem.Mem
import AIRLean.Sem.Concrete
open AIRLean.IR AIRLean.Sem

#eval do
  let L : Layout := {}
  let (m, pSlot) := ({} : Mem).alloc .alloca 0 24
  let (m, pTarget1) := m.alloc (.buffer 0) 1 16 (some ⟨Array.replicate 16 1⟩)
  let (m, pTarget2) := m.alloc (.buffer 1) 1 16 (some ⟨Array.replicate 16 2⟩)

  -- Fixed 1: intact store/load round-trip
  let .ok m1 := m.store L (.ptr (.int 32) 1) (.ptr 1 pTarget1) pSlot
    | throw <| IO.userError "store ptr failed"
  match m1.load L (.ptr (.int 32) 1) pSlot with
  | .ok (.ptr 1 q, false) => assert! q == pTarget1
  | other => throw <| IO.userError s!"expected intact ptr, got {repr other}"

  -- Fixed 2: whole 8-byte memcpy preserves pointer fragment provenance
  let pSlot2 : Ptr := ⟨pSlot.alloc, 8⟩
  let .ok mCopy := Concrete.memcpy m1 pSlot2 pSlot 8
    | throw <| IO.userError "memcpy failed"
  match mCopy.load L (.ptr (.int 32) 1) pSlot2 with
  | .ok (.ptr 1 q, false) => assert! q == pTarget1
  | other => throw <| IO.userError s!"expected copied intact ptr, got {repr other}"

  -- Buggy / forged 1: overwriting byte 5 (allocation id byte) fails closed
  let .ok mBad := m1.store L (.int 8) (.int 8 1) ⟨pSlot.alloc, 5⟩
    | throw <| IO.userError "store i8 failed"
  match mBad.load L (.ptr (.int 32) 1) pSlot with
  | .error (.unsupported "partially overwritten pointer") => pure ()
  | other => throw <| IO.userError s!"expected partially overwritten pointer, got {repr other}"

  -- Buggy / forged 2: misaligned load across two adjacent pointers fails closed
  let .ok mTwo := m1.store L (.ptr (.int 32) 1) (.ptr 1 pTarget2) pSlot2
    | throw <| IO.userError "store ptr2 failed"
  match mTwo.load L (.ptr (.int 32) 1) ⟨pSlot.alloc, 4⟩ with
  | .error (.unsupported "partially overwritten pointer") => pure ()
  | other => throw <| IO.userError s!"expected misaligned ptr error, got {repr other}"

  -- Fixed 3: untouched initial host buffer / argument buffer pointer load succeeds
  let some addr1 := pTarget1.toAddr? | throw <| IO.userError "no addr1"
  let (mHost, pArgBuf) := m.alloc (.buffer 2) 1 8 (some (putLE (zeros 8) 0 addr1 8))
  match mHost.load L (.ptr (.int 32) 1) pArgBuf with
  | .ok (.ptr 1 q, false) => assert! q == pTarget1
  | other => throw <| IO.userError s!"expected host argbuf ptr, got {repr other}"
  IO.println "P0-15-PASS"
"""
    )
    assert "P0-15-PASS" in out


def test_p0_15_partial_pointer_overwrite_fails_closed_no_fp(tmp_path):
    """P0-15 Stage B + replay pair: partially overwriting a stored pointer in an `alloca` never
    produces a DEFINITE finding in Stage B and fails closed (`cannot check`, `"partially
    overwritten pointer"`) in `airlean-check` replay, while an intact pointer round-trip succeeds."""
    d = _two_buf_dispatch(in_bytes=16, out_bytes=16)

    # Partial overwrite of stored pointer byte 5 -> zero DEFINITE findings, replay fails closed
    body_partial = """  %slot = alloca i32 addrspace(1)*, align 8
  store i32 addrspace(1)* %out, i32 addrspace(1)** %slot, align 8
  %raw = bitcast i32 addrspace(1)** %slot to i8*
  %hi = getelementptr inbounds i8, i8* %raw, i64 5
  store i8 1, i8* %hi, align 1
  %forged = load i32 addrspace(1)*, i32 addrspace(1)** %slot, align 8
  store i32 99, i32 addrspace(1)* %forged, align 4
  ret void"""
    ll_partial = str(air_file(mod(body_partial)))
    r_partial = leanstageb.run_dispatch(ll_partial, d)
    assert [f for f in r_partial.findings if f.tier == DEFINITE] == []
    line_st = _line_of(ll_partial, "store i32 99")
    f_forged = Finding(
        kind="oob-write",
        tier=DEFINITE,
        kernel="k",
        message="forged oob",
        line=line_st,
        thread=((0, 0, 0), (0, 0, 0)),
        details={
            "line": line_st,
            "rule": "out-of-bounds",
            "offset": 20,
            "bytes": 4,
            "size": 16,
            "alloc": "buffer(0)",
        },
    )
    verdict_p, why_p = verify.lean_check(_write_cert(tmp_path, "p0_15_partial", d, ll_partial, f_forged))
    assert verdict_p == verify.UNCHECKED and "partially overwritten pointer" in why_p, (verdict_p, why_p)

    # Fixed: intact pointer store + whole-8-byte memcpy + load succeeds cleanly
    body_intact = """  %slot1 = alloca i32 addrspace(1)*, align 8
  %slot2 = alloca i32 addrspace(1)*, align 8
  store i32 addrspace(1)* %out, i32 addrspace(1)** %slot1, align 8
  %s1 = bitcast i32 addrspace(1)** %slot1 to i8*
  %s2 = bitcast i32 addrspace(1)** %slot2 to i8*
  call void @llvm.memcpy.p0i8.p0i8.i64(i8* %s2, i8* %s1, i64 8, i1 false)
  %p = load i32 addrspace(1)*, i32 addrspace(1)** %slot2, align 8
  store i32 42, i32 addrspace(1)* %p, align 4
  ret void"""
    r_intact = leanstageb.run_dispatch(str(air_file(mod(body_intact))), d)
    assert r_intact.unsupported is None and r_intact.findings == []


# ---------------------------------------------------------------------------
# P0-16: GroupEval poison cmpxchg & memcpy/memmove/memset semantics
# ---------------------------------------------------------------------------


def test_p0_16_group_eval_poison_cmpxchg_and_mem_intrinsics_lean():
    """P0-16: `GroupEval` throws `Fault.poisonUse` on poison `cmpxchg` compare operands, poison
    `memcpy`/`memmove`/`memset` lengths, and poison pointers when `n > 0`; zero-length copies
    with poison pointers succeed, and `llvm.memset` with a poison fill byte stores `stPoison`."""
    out = _run_lean(
        """
import AIRLean.Sem.GroupEval
import AIRLean.Sem.Concrete
open AIRLean.IR AIRLean.Sem

#eval do
  let L : Layout := {}
  let ops := Concrete.ops L true
  let cd := Concrete.codec L true
  let th : GroupEval.Th Concrete.Priv := default
  let shPtr : Val := .ptr 3 ⟨256, 0⟩

  -- Buggy 1: cmpxchg with poison compare operand -> poisonUse
  match GroupEval.atomicY (M := Mem) ops cd th (.cmpxchg .seq_cst .seq_cst false)
      (.int 32) shPtr #[.poison (.int 32), .int 32 7] 10 with
  | .error (.poisonUse "cmpxchg compare operand") => pure ()
  | _ => throw <| IO.userError "expected cmpxchg poisonUse"

  -- Fixed 1: cmpxchg with defined compare operand -> ok atomic yield
  match GroupEval.atomicY (M := Mem) ops cd th (.cmpxchg .seq_cst .seq_cst false)
      (.int 32) shPtr #[.int 32 0, .int 32 7] 10 with
  | .ok (.atomic ..) => pure ()
  | _ => throw <| IO.userError "expected defined cmpxchg ok"

  -- Buggy 2: llvm.memset with poison length -> poisonUse
  match GroupEval.callY (M := Mem) ops cd th "llvm.memset.p3i8.i64" .void
      #[shPtr, .int 8 0, .poison (.int 64), .int 1 0] 11 with
  | .error (.poisonUse "memory intrinsic length") => pure ()
  | _ => throw <| IO.userError "expected memset length poisonUse"

  -- Buggy 3: llvm.memcpy with n > 0 and poison src pointer -> poisonUse
  match GroupEval.callY (M := Mem) ops cd th "llvm.memcpy.p3i8.p3i8.i64" .void
      #[shPtr, .poison (.ptr (.int 8) 3), .int 64 4, .int 1 0] 12 with
  | .error (.poisonUse "memory intrinsic pointer") => pure ()
  | _ => throw <| IO.userError "expected memcpy ptr poisonUse"

  -- Fixed 2: llvm.memcpy with n = 0 and poison src pointer -> ok (.inr resumed)
  match GroupEval.callY (M := Mem) ops cd th "llvm.memcpy.p3i8.p3i8.i64" .void
      #[shPtr, .poison (.ptr (.int 8) 3), .int 64 0, .int 1 0] 13 with
  | .ok (.inr _) => pure ()
  | _ => throw <| IO.userError "expected n=0 memcpy ok"

  -- Buggy/Fixed 3: llvm.memset with poison fill byte writes stPoison byte states (not unsupported)
  match GroupEval.callY (M := Mem) ops cd th "llvm.memset.p3i8.i64" .void
      #[shPtr, .poison (.int 8), .int 64 4, .int 1 0] 14 with
  | .ok (.inl (.store l bs _ th')) =>
    assert! l.space == 3 && bs.size == 4
    match th'.stage with
    | .stores [(sl, sbs)] _ =>
      assert! sl.space == 7 && sbs.size == 4 && sbs.data.all (· == stPoison)
    | _ => throw <| IO.userError "expected stateLoc stPoison store"
  | _ => throw <| IO.userError "expected memset poison fill store"
  IO.println "P0-16-PASS"
"""
    )
    assert "P0-16-PASS" in out


def test_p0_16_cmpxchg_and_memset_poison_replay_buggy_vs_fixed(tmp_path):
    """P0-16 replay pairs: poison `cmpxchg` compare and poison `llvm.memset` length are verified
    as `poison-use` by `airlean-check`, while defined operands are clean; `llvm.memset` with a
    poison fill byte into threadgroup memory propagates poison to a subsequent branch."""
    d = _two_buf_dispatch(in_bytes=16, out_bytes=16)

    # Buggy: cmpxchg with poison compare operand
    body_cmp_bug = """  %pz = add nsw i32 2147483647, 1
  %r = cmpxchg i32 addrspace(1)* %out, i32 %pz, i32 7 seq_cst seq_cst
  ret void"""
    ll_cmp_bug = str(air_file(mod(body_cmp_bug)))
    line_cmp = _line_of(ll_cmp_bug, "cmpxchg i32")
    f_cmp = Finding(
        kind="poison-use",
        tier=DEFINITE,
        kernel="k",
        message="poison or undef used as cmpxchg compare operand",
        line=line_cmp,
        thread=((0, 0, 0), (0, 0, 0)),
        details={
            "line": line_cmp,
            "use": "cmpxchg compare operand",
            "use_line": line_cmp,
            "rule": "poison-use",
        },
    )
    verdict_cmp, why_cmp = verify.lean_check(_write_cert(tmp_path, "p0_16_cmp_bug", d, ll_cmp_bug, f_cmp))
    assert verdict_cmp == verify.VERIFIED, why_cmp

    # Fixed: cmpxchg with defined compare operand
    body_cmp_fix = """  %r = cmpxchg i32 addrspace(1)* %out, i32 0, i32 7 seq_cst seq_cst
  ret void"""
    r_cmp_fix = leanstageb.run_dispatch(str(air_file(mod(body_cmp_fix))), d)
    assert r_cmp_fix.unsupported is None and r_cmp_fix.findings == []

    # Buggy: llvm.memset with poison fill byte into threadgroup memory, loaded and branched on
    tg_decl = (
        "@tg = internal addrspace(3) global [16 x i8] undef, align 4\n"
        "declare void @llvm.memset.p3i8.i64(i8 addrspace(3)*, i8, i64, i1)\n"
    )
    body_ms_bug = """  %pz8 = add nsw i8 127, 1
  %p = getelementptr inbounds [16 x i8], [16 x i8] addrspace(3)* @tg, i64 0, i64 0
  call void @llvm.memset.p3i8.i64(i8 addrspace(3)* %p, i8 %pz8, i64 4, i1 false)
  %b = load i8, i8 addrspace(3)* %p, align 1
  %c = icmp eq i8 %b, 0
  br i1 %c, label %t, label %e
t:
  store i32 1, i32 addrspace(1)* %out, align 4
  ret void
e:
  store i32 2, i32 addrspace(1)* %out, align 4
  ret void"""
    ll_ms_bug = str(air_file(mod(body_ms_bug, tg_decl)))
    line_br = _line_of(ll_ms_bug, "br i1 %c")
    f_br = Finding(
        kind="poison-use",
        tier=DEFINITE,
        kernel="k",
        message="poison or undef used as branch condition",
        line=line_br,
        thread=((0, 0, 0), (0, 0, 0)),
        details={
            "line": line_br,
            "use": "branch condition",
            "use_line": line_br,
            "rule": "poison-use",
        },
    )
    verdict_br, why_br = verify.lean_check(_write_cert(tmp_path, "p0_16_ms_br", d, ll_ms_bug, f_br))
    assert verdict_br == verify.VERIFIED, why_br

    # Fixed: llvm.memset with defined fill byte into threadgroup memory -> clean
    body_ms_fix = """  %p = getelementptr inbounds [16 x i8], [16 x i8] addrspace(3)* @tg, i64 0, i64 0
  call void @llvm.memset.p3i8.i64(i8 addrspace(3)* %p, i8 0, i64 4, i1 false)
  %b = load i8, i8 addrspace(3)* %p, align 1
  %c = icmp eq i8 %b, 0
  br i1 %c, label %t, label %e
t:
  store i32 1, i32 addrspace(1)* %out, align 4
  ret void
e:
  store i32 2, i32 addrspace(1)* %out, align 4
  ret void"""
    r_ms_fix = leanstageb.run_dispatch(str(air_file(mod(body_ms_fix, tg_decl))), d)
    assert r_ms_fix.unsupported is None and r_ms_fix.findings == []
