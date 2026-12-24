"""Wave 5A (Item 2.9) tests:
- New `Spec.lean` ops: `prod`, `min_over`, `max_over`, `fmax_nan`, `fmin_nan`, `signbit`, `bitcast`
- `SpecBuilder.property`, `SpecBuilder.from_dispatch`, `SpecBuilder.from_reference`
- Isolated subprocess `refcapture.capture_reference` (SymArray + optional torch meta backend)
- Concrete `--samples` `cross_check_reference` pass & mismatch rejection
- End-to-end `airlean prove` on real Metal kernels using `SpecBuilder.from_reference`
"""

from __future__ import annotations

import os
import subprocess
from pathlib import Path

import pytest

from airlean.checks import prove
from airlean.checks.prove import SpecBuilder
from airlean.checks.refcapture import CaptureResult, capture_reference, cross_check_reference
from airlean.dispatch import BufferBinding, BytesBinding, Dispatch
from airlean.errors import UsageError

LEAN_DIR = Path(__file__).resolve().parents[2] / "lean"


def _run_lean_stdin(snippet: str) -> str:
    from conftest import lean_bin

    lean_bin("AIRLean")
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=snippet,
        cwd=LEAN_DIR,
        capture_output=True,
        text=True,
        timeout=300,
    )
    assert proc.returncode == 0, proc.stdout + "\n" + proc.stderr
    return proc.stdout


# ---------------------------------------------------------------------------
# 1. Lean `#eval` tests for new `Spec.lean` ops
# ---------------------------------------------------------------------------


@pytest.mark.lean
def test_wave5_spec_ops_lean_eval() -> None:
    """Verify `prod`, `min_over`, `max_over`, `fmax_nan`, `fmin_nan`, `signbit`, and `bitcast`
    directly in Lean's `AIRLean.Prove.Spec` elaborator against exact expected bit patterns and
    `Sem.Float.minmaxNaN`."""
    snippet = r"""
import AIRLean.Prove.Spec

open AIRLean.Prove AIRLean.Symb AIRLean.IR AIRLean.Sem

def mkEnv (bufs : Array Buf) (vals : Std.HashMap String (Array Nat)) (ftz : Bool := false) : Env :=
  { bufs
    allocOf := fun name =>
      match bufs.findIdx? (·.name == name) with
      | some idx => some (1, idx + 1)
      | none => none
    byte := fun _ loc =>
      match bufs[loc.alloc - 1]? with
      | none => pure (.imm 0)
      | some b =>
        let sz := b.ty.size
        let elemIdx := loc.off / sz
        let byteIdx := loc.off % sz
        let v := (vals.getD b.name #[]).getD elemIdx 0
        pure (.imm ((v >>> (8 * byteIdx)) % 256))
    ftz }

def evalSpecExpr (E : Env) (src : String) : Except String (STy × Nat) := do
  let toks ← tokenize src
  let ex ← runP pExpr toks
  match (elabE E ex).run default with
  | .ok (tv, _) =>
    match tv.a with
    | .imm v => .ok (tv.ty, v)
    | .node _ => .error "expected concrete immediate"
  | .error e => .error e

def expectOk (r : Except String (STy × Nat)) (want : STy × Nat) : Bool :=
  match r with
  | .ok v => v == want
  | .error _ => false

def expectErr (r : Except String (STy × Nat)) : Bool :=
  match r with
  | .error _ => true
  | .ok _ => false

def testIntReductions : IO Unit := do
  let bufs : Array Buf := #[
    { slot := 0, name := "u", ty := .int 32 false, count := 4 },
    { slot := 1, name := "s", ty := .int 32 true, count := 4 },
    { slot := 2, name := "b8", ty := .int 8 false, count := 2 },
    { slot := 3, name := "s64", ty := .int 64 true, count := 2 },
    { slot := 4, name := "f", ty := .flt .float, count := 2 }
  ]
  -- s = [-10, -2, 3, 7] in two's complement u32 bits
  let vals : Std.HashMap String (Array Nat) :=
    (({} : Std.HashMap String (Array Nat))
      |>.insert "u" #[2, 3, 5, 7]
      |>.insert "s" #[2 ^ 32 - 10, 2 ^ 32 - 2, 3, 7]
      |>.insert "b8" #[3, 4]
      |>.insert "s64" #[5, 6]
      |>.insert "f" #[0x3F800000, 0x40000000])
  let E := mkEnv bufs vals
  -- prod non-empty
  assert! (expectOk (evalSpecExpr E "prod(i, 0, 4, u[i])") (.int 32 false, 210))
  assert! (expectOk (evalSpecExpr E "prod(i, 0, 2, b8[i])") (.int 8 false, 12))
  -- prod empty preserves body's integer type with value 1
  assert! (expectOk (evalSpecExpr E "prod(i, 0, 0, b8[i])") (.int 8 false, 1))
  assert! (expectOk (evalSpecExpr E "prod(i, 3, 3, s64[i])") (.int 64 true, 1))
  assert! (expectErr (evalSpecExpr E "prod(i, 0, 2, f[i])"))
  -- min_over / max_over unsigned
  assert! (expectOk (evalSpecExpr E "min_over(i, 0, 4, u[i])") (.int 32 false, 2))
  assert! (expectOk (evalSpecExpr E "max_over(i, 0, 4, u[i])") (.int 32 false, 7))
  -- min_over / max_over signed (must use slt, not ult!)
  assert! (expectOk (evalSpecExpr E "min_over(i, 0, 4, s[i])") (.int 32 true, 2 ^ 32 - 10))
  assert! (expectOk (evalSpecExpr E "max_over(i, 0, 4, s[i])") (.int 32 true, 7))
  -- min_over / max_over reject empty range and non-integers
  assert! (expectErr (evalSpecExpr E "min_over(i, 2, 2, u[i])"))
  assert! (expectErr (evalSpecExpr E "max_over(i, 3, 1, u[i])"))
  assert! (expectErr (evalSpecExpr E "min_over(i, 0, 2, f[i])"))
  IO.println "INT_REDUCTIONS_OK"

def edgesFor : FKind → List UInt64
  | .half =>
    [0x0000, 0x8000, 0x0001, 0x8001, 0x3C00, 0xBC00, 0x4000, 0xC000,
     0x7C00, 0xFC00, 0x7C01, 0x7E00, 0xFE01]
  | .bfloat =>
    [0x0000, 0x8000, 0x0001, 0x8001, 0x3F80, 0xBF80, 0x4000, 0xC000,
     0x7F80, 0xFF80, 0x7F81, 0x7FC0, 0xFF81]
  | .float =>
    [0x00000000, 0x80000000, 0x00000001, 0x80000001, 0x3F800000, 0xBF800000,
     0x40000000, 0xC0000000, 0x7F800000, 0xFF800000, 0x7F800001, 0x7FC00000, 0xFF800001]
  | .double => [0x0, 0x8000000000000000]

def checkFMinMaxNaN (mx : Bool) (k : FKind) (ftz : Bool) : Nat := Id.run do
  let d0 : Dag := { nodes := #[{ op := .var, w := k.bits }, { op := .var, w := k.bits }] }
  let (d1, r) := fminmaxNaNDag d0 mx k ftz (.node 0) (.node 1)
  if !d1.wfB then return 999999
  if !d1.opq.isEmpty then return 888888
  let p : Prog := { nodes := d1.nodes, goal := r }
  let xs := edgesFor k
  let mut bad := 0
  for a in xs do
    for b in xs do
      let tbl := p.vals (fun idx => if idx == 0 then a.toNat else b.toNat)
      let got := (r.val (getA tbl) k.bits).toNat.toUInt64
      let exp := AIRLean.Sem.Float.minmaxNaN mx k ftz a b
      if got != exp then bad := bad + 1
  return bad

def testFloatAndBitOps : IO Unit := do
  for k in [FKind.half, FKind.bfloat, FKind.float] do
    for ftz in [false, true] do
      assert! (checkFMinMaxNaN true k ftz == 0)
      assert! (checkFMinMaxNaN false k ftz == 0)
  let bufs : Array Buf := #[
    { slot := 0, name := "f", ty := .flt .float, count := 6 },
    { slot := 1, name := "bf", ty := .flt .bfloat, count := 2 },
    { slot := 2, name := "h", ty := .flt .half, count := 2 },
    { slot := 3, name := "u32b", ty := .int 32 false, count := 2 },
    { slot := 4, name := "u16b", ty := .int 16 false, count := 2 }
  ]
  -- f = [+0.0, -0.0, +1.0, -1.0, +qNaN, -qNaN]
  let vals : Std.HashMap String (Array Nat) :=
    (({} : Std.HashMap String (Array Nat))
      |>.insert "f" #[0x00000000, 0x80000000, 0x3F800000, 0xBF800000, 0x7FC00000, 0xFFC00000]
      |>.insert "bf" #[0x3F80, 0xBF80]
      |>.insert "h" #[0x3C00, 0xBC00]
      |>.insert "u32b" #[0x3F800000, 0xFFFFFFFF]
      |>.insert "u16b" #[0x3F80, 0x8000])
  let E := mkEnv bufs vals
  -- fmax_nan / fmin_nan via spec expressions
  assert! (expectOk (evalSpecExpr E "fmax_nan(f[0], f[1])") (.flt .float, 0x00000000))
  assert! (expectOk (evalSpecExpr E "fmin_nan(f[0], f[1])") (.flt .float, 0x80000000))
  assert! (expectOk (evalSpecExpr E "fmax_nan(f[2], f[4])") (.flt .float, 0x7FC00000))
  assert! (expectOk (evalSpecExpr E "fmin_nan(f[4], f[3])") (.flt .float, 0x7FC00000))
  -- signbit on f32, bf16, f16 (including -0.0 and -qNaN)
  assert! (expectOk (evalSpecExpr E "signbit(f[0])") (.bool, 0))
  assert! (expectOk (evalSpecExpr E "signbit(f[1])") (.bool, 1))
  assert! (expectOk (evalSpecExpr E "signbit(f[2])") (.bool, 0))
  assert! (expectOk (evalSpecExpr E "signbit(f[3])") (.bool, 1))
  assert! (expectOk (evalSpecExpr E "signbit(f[4])") (.bool, 0))
  assert! (expectOk (evalSpecExpr E "signbit(f[5])") (.bool, 1))
  assert! (expectOk (evalSpecExpr E "signbit(bf[0])") (.bool, 0))
  assert! (expectOk (evalSpecExpr E "signbit(bf[1])") (.bool, 1))
  assert! (expectOk (evalSpecExpr E "signbit(h[1])") (.bool, 1))
  assert! (expectOk (evalSpecExpr E "u8(signbit(f[1]))") (.int 8 false, 1))
  assert! (expectErr (evalSpecExpr E "signbit(u32b[0])"))
  -- bitcast across equal widths
  assert! (expectOk (evalSpecExpr E "bitcast(u32, f[2])") (.int 32 false, 0x3F800000))
  assert! (expectOk (evalSpecExpr E "bitcast(f32, u32b[0])") (.flt .float, 0x3F800000))
  assert! (expectOk (evalSpecExpr E "bitcast(i32, u32b[1])") (.int 32 true, 0xFFFFFFFF))
  assert! (expectOk (evalSpecExpr E "bitcast(bf16, u16b[0])") (.flt .bfloat, 0x3F80))
  assert! (expectOk (evalSpecExpr E "bitcast(u16, bf[1])") (.int 16 false, 0xBF80))
  -- bitcast rejects width mismatch and unknown type cleanly
  assert! (expectErr (evalSpecExpr E "bitcast(u64, f[2])"))
  assert! (expectErr (evalSpecExpr E "bitcast(u16, f[2])"))
  assert! (expectErr (evalSpecExpr E "bitcast(f32, u16b[0])"))
  assert! (expectErr (evalSpecExpr E "bitcast(bogus, f[2])"))
  IO.println "FLOAT_AND_BIT_OPS_OK"

#eval do
  testIntReductions
  testFloatAndBitOps
"""
    out = _run_lean_stdin(snippet)
    assert "INT_REDUCTIONS_OK" in out
    assert "FLOAT_AND_BIT_OPS_OK" in out


# ---------------------------------------------------------------------------
# 2. `SpecBuilder.property` & `SpecBuilder.from_dispatch`
# ---------------------------------------------------------------------------


def test_spec_builder_property() -> None:
    sb = (
        SpecBuilder("gather_idx")
        .grid(16)
        .threadgroup(16)
        .buf("idx", 0, "u32", 16)
        .buf("out", 1, "u32", 16)
        .property("idx", "injective")
        .property("idx", "range 0 1023")
        .ensure("for i in 0..16: out[i] == idx[i]")
    )
    rendered = sb.render()
    assert "property idx injective\n" in rendered
    assert "property idx range 0 1023\n" in rendered

    with pytest.raises(UsageError):
        SpecBuilder("k").property("bad name", "injective")
    with pytest.raises(UsageError):
        SpecBuilder("k").property("idx", "   ")


def test_spec_builder_from_dispatch_threads_and_threadgroups() -> None:
    d_tg = Dispatch(
        kernel="add_u32",
        dispatch_kind="threadgroups",
        grid=(2, 1, 1),
        threads_per_threadgroup=(4, 1, 1),
        threadgroup_memory={"0": 128},
        buffers=[
            BufferBinding(index=0, length=32, buffer_id="b0"),
            BufferBinding(index=1, length=32, buffer_id="b1"),
            BufferBinding(index=2, length=32, buffer_id="b2"),
        ],
        bytes_args=[BytesBinding(index=3, data=(8).to_bytes(4, "little"))],
    )
    sb = SpecBuilder.from_dispatch(
        d_tg,
        name_map={0: "a", 1: "b", 2: "out", 3: "n"},
        dtypes={0: "u32", 1: "u32", 2: "u32", 3: "u32"},
    )
    txt = sb.render()
    assert "kernel add_u32\n" in txt
    assert "grid 8\n" in txt
    assert "threadgroup 4\n" in txt
    assert "buffer 0 a u32[8]\n" in txt
    assert "buffer 1 b u32[8]\n" in txt
    assert "buffer 2 out u32[8]\n" in txt
    assert "buffer 3 n u32[1] = 8\n" in txt
    assert "threadgroup_memory 0 128\n" in txt

    # 2D threads dispatch with default names & u8 fallback
    d_2d = Dispatch(
        kernel="copy_2d",
        dispatch_kind="threads",
        grid=(4, 2, 1),
        threads_per_threadgroup=(2, 2, 1),
        buffers=[BufferBinding(index=0, length=16, buffer_id="b0")],
    )
    sb2 = SpecBuilder.from_dispatch(d_2d)
    txt2 = sb2.render()
    assert "grid 4 2\n" in txt2
    assert "threadgroup 2 2\n" in txt2
    assert "buffer 0 buf0 u8[16]\n" in txt2

    # Non-multiple buffer length fails cleanly
    with pytest.raises(UsageError):
        SpecBuilder.from_dispatch(
            Dispatch(
                kernel="bad_len",
                dispatch_kind="threads",
                grid=(4, 1, 1),
                threads_per_threadgroup=(4, 1, 1),
                buffers=[BufferBinding(index=0, length=6, buffer_id="b0")],
            ),
            dtypes={0: "u32"},
        )


# ---------------------------------------------------------------------------
# 3. Isolated subprocess `capture_reference` & `cross_check_reference`
# ---------------------------------------------------------------------------


@pytest.mark.parametrize(
    "label,fn_src,inputs,expected_substr",
    [
        (
            "add_u32",
            "def ref(a, b): return a + b",
            {"a": (0, "u32", 8), "b": (1, "u32", 8)},
            "for i in 0..8: out[i] == (a[i] + b[i])",
        ),
        (
            "scale_add_f32",
            "def ref(a, b): return a * 2.0 + b",
            {"a": (0, "f32", 8), "b": (1, "f32", 8)},
            "for i in 0..8: out[i] == ((a[i] * 2.0) + b[i])",
        ),
        (
            "relu_i32",
            "def ref(a): return relu(a)",
            {"a": (0, "i32", 8)},
            "max(a[i], 0)",
        ),
        (
            "relu_f32",
            "def ref(a): return relu(a)",
            {"a": (0, "f32", 8)},
            "fmax_nan(a[i], 0.0)",
        ),
        (
            "where_select",
            "def ref(a, b): return where(a > b, a - b, b - a)",
            {"a": (0, "u32", 8), "b": (1, "u32", 8)},
            "((a[i] > b[i]) ? (a[i] - b[i]) : (b[i] - a[i]))",
        ),
        (
            "clip_abs",
            "def ref(a): return clip(abs(a), 0, 5)",
            {"a": (0, "i32", 8)},
            "min(max(",
        ),
        (
            "bitwise_shift",
            "def ref(a, b): return ((a & b) ^ (a | 3)) >> 1",
            {"a": (0, "u32", 8), "b": (1, "u32", 8)},
            "(((a[i] & b[i]) ^ (a[i] | 3)) >> 1)",
        ),
        (
            "slice_stencil",
            "def ref(a): return a[1:5] + a[0:4]",
            {"a": (0, "u32", 6)},
            "for i in 0..4: out[i] == (a[(1 + i)] + a[i])",
        ),
        (
            "broadcast_bias",
            "def ref(a, b): return a + b",
            {"a": (0, "u32", (2, 4)), "b": (1, "u32", (1, 4))},
            "for i0 in 0..2: for i1 in 0..4:",
        ),
        (
            "sum_reduce",
            "def ref(a): return a.sum()",
            {"a": (0, "u32", 8)},
            "out[0] == sum(k0, 0, 8, a[k0])",
        ),
        (
            "prod_reduce",
            "def ref(a): return a.prod()",
            {"a": (0, "u32", 4)},
            "out[0] == prod(k0, 0, 4, a[k0])",
        ),
        (
            "min_reduce",
            "def ref(a): return a.min()",
            {"a": (0, "i32", 8)},
            "out[0] == min_over(k0, 0, 8, a[k0])",
        ),
        (
            "max_reduce",
            "def ref(a): return a.max()",
            {"a": (0, "i32", 8)},
            "out[0] == max_over(k0, 0, 8, a[k0])",
        ),
    ],
)
def test_capture_reference_symarray_ops(label: str, fn_src: str, inputs: dict, expected_substr: str) -> None:
    res = capture_reference(
        fn_src,
        inputs,
        kernel=f"k_{label}",
        grid=8,
        threadgroup=8,
        samples=8,
        seed=1,
    )
    assert isinstance(res, CaptureResult)
    assert res.backend_used == "symarray"
    assert res.samples_checked == 8
    assert expected_substr in res.spec_text, res.spec_text


def test_capture_reference_subprocess_isolation_and_timeout(monkeypatch: pytest.MonkeyPatch) -> None:
    # Secret environment variables in the parent process must be scrubbed in the child.
    monkeypatch.setenv("AIRLEAN_TEST_SECRET_TOKEN", "should_not_leak_wait_non_airlean")
    monkeypatch.setenv("AWS_SECRET_ACCESS_KEY", "super-secret-token")
    src = (
        "import os\n"
        "def ref(a):\n"
        "    assert 'AWS_SECRET_ACCESS_KEY' not in os.environ, 'secret leaked!'\n"
        "    return a + 1\n"
    )
    res = capture_reference(src, {"a": (0, "u32", 4)}, kernel="k_iso", grid=4, threadgroup=4)
    assert "for i in 0..4: out[i] == (a[i] + 1)" in res.spec_text
    assert os.environ.get("AWS_SECRET_ACCESS_KEY") == "super-secret-token"

    # Hanging user code is terminated by the subprocess timeout.
    hang_src = "import time\ndef ref(a):\n    time.sleep(10)\n    return a\n"
    with pytest.raises(TimeoutError):
        capture_reference(hang_src, {"a": (0, "u32", 4)}, kernel="k_hang", grid=4, threadgroup=4, timeout=0.5)


def test_cross_check_reference_pass_and_mismatch_rejection() -> None:
    inputs = {"a": (0, "u32", 8), "b": (1, "u32", 8)}
    fn_src = "def ref(a, b): return (a + b) * 3"

    # Matching spec passes all concrete samples
    checked = cross_check_reference(
        fn_src,
        inputs,
        ["for i in 0..8: out[i] == ((a[i] + b[i]) * 3)"],
        samples=8,
        seed=1,
    )
    assert checked == 8

    # Wrong arithmetic fails closed with ValueError
    with pytest.raises(ValueError, match="cross-check failed"):
        cross_check_reference(
            fn_src,
            inputs,
            ["for i in 0..8: out[i] == ((a[i] - b[i]) * 3)"],
            samples=8,
            seed=1,
        )

    # Wrong constant fails closed with ValueError
    with pytest.raises(ValueError, match="cross-check failed"):
        cross_check_reference(
            fn_src,
            inputs,
            ["for i in 0..8: out[i] == ((a[i] + b[i]) * 2)"],
            samples=8,
            seed=1,
        )


def test_capture_reference_torch_meta_backend() -> None:
    torch = pytest.importorskip("torch")

    class ScaleRelu(torch.nn.Module):
        def forward(self, a, b):
            return torch.relu(a + b * 2.0)

    res = capture_reference(
        ScaleRelu(),
        {"a": (0, "f32", 8), "b": (1, "f32", 8)},
        kernel="scale_relu",
        grid=8,
        threadgroup=8,
        backend="auto",
        samples=8,
        seed=1,
    )
    assert res.backend_used == "torch_meta"
    assert res.samples_checked == 8
    assert "fmax_nan(" in res.spec_text
    assert "buffer 2 out f32[8]" in res.spec_text


# ---------------------------------------------------------------------------
# 4. End-to-end `airlean prove` using `SpecBuilder.from_reference` & new ops
# ---------------------------------------------------------------------------


METAL_WAVE5_KERNELS = """
#include <metal_stdlib>
using namespace metal;

kernel void add_scale_ok(
    device const uint* a [[buffer(0)]],
    device const uint* b [[buffer(1)]],
    device uint* out [[buffer(2)]],
    uint i [[thread_position_in_grid]]) {
  out[i] = (a[i] + b[i]) * 3u;
}

kernel void add_scale_buggy(
    device const uint* a [[buffer(0)]],
    device const uint* b [[buffer(1)]],
    device uint* out [[buffer(2)]],
    uint i [[thread_position_in_grid]]) {
  out[i] = (a[i] + b[i]) * 2u;
}

kernel void relu_i32_ok(
    device const int* a [[buffer(0)]],
    device int* out [[buffer(1)]],
    uint i [[thread_position_in_grid]]) {
  int x = a[i];
  out[i] = x > 0 ? x : 0;
}

kernel void prod_reduce_ok(
    device const uint* a [[buffer(0)]],
    device uint* out [[buffer(1)]],
    uint i [[thread_position_in_grid]]) {
  if (i == 0u) {
    out[0] = a[0] * a[1] * a[2] * a[3];
  }
}

kernel void minmax_reduce_ok(
    device const int* a [[buffer(0)]],
    device int* out_min [[buffer(1)]],
    device int* out_max [[buffer(2)]],
    uint i [[thread_position_in_grid]]) {
  if (i == 0u) {
    int lo = a[0];
    int hi = a[0];
    for (uint k = 1u; k < 4u; ++k) {
      int v = a[k];
      lo = v < lo ? v : lo;
      hi = v > hi ? v : hi;
    }
    out_min[0] = lo;
    out_max[0] = hi;
  }
}

kernel void signbit_bitcast_ok(
    device const float* a [[buffer(0)]],
    device uchar* out_sgn [[buffer(1)]],
    device uint* out_bits [[buffer(2)]],
    uint i [[thread_position_in_grid]]) {
  uint u = as_type<uint>(a[i]);
  out_bits[i] = u;
  out_sgn[i] = uchar((u >> 31u) & 1u);
}
"""


@pytest.mark.lean
@pytest.mark.toolchain
def test_e2e_prove_from_reference_and_new_ops(tmp_path: Path) -> None:
    prove.require()
    src = tmp_path / "wave5.metal"
    src.write_text(METAL_WAVE5_KERNELS)

    # 1. Captured add_scale spec proves ok kernel and refutes buggy kernel
    sb_ok = SpecBuilder.from_reference(
        "def ref(a, b): return (a + b) * 3",
        {"a": (0, "u32", 8), "b": (1, "u32", 8)},
        kernel="add_scale_ok",
        grid=8,
        threadgroup=8,
    )
    r_ok = sb_ok.prove(src)
    assert r_ok["status"] == "proved", r_ok

    sb_bug = SpecBuilder.from_reference(
        "def ref(a, b): return (a + b) * 3",
        {"a": (0, "u32", 8), "b": (1, "u32", 8)},
        kernel="add_scale_buggy",
        grid=8,
        threadgroup=8,
    )
    r_bug = sb_bug.prove(src)
    assert r_bug["status"] == "refuted", r_bug
    assert r_bug["counterexample"]["kind"] == "wrong result"

    # 2. Captured relu_i32 spec proves Metal kernel
    sb_relu = SpecBuilder.from_reference(
        "def ref(a): return relu(a)",
        {"a": (0, "i32", 8)},
        kernel="relu_i32_ok",
        grid=8,
        threadgroup=8,
    )
    r_relu = sb_relu.prove(src)
    assert r_relu["status"] == "proved", r_relu

    # 3. Captured prod reduction spec proves Metal kernel (uses new `prod` op!)
    sb_prod = SpecBuilder.from_reference(
        "def ref(a): return a.prod()",
        {"a": (0, "u32", 4)},
        kernel="prod_reduce_ok",
        grid=4,
        threadgroup=4,
    )
    r_prod = sb_prod.prove(src)
    assert r_prod["status"] == "proved", r_prod

    # 4. Direct `min_over` & `max_over` signed proof
    r_mm = (
        SpecBuilder("minmax_reduce_ok")
        .grid(4)
        .threadgroup(4)
        .buf("a", 0, "i32", 4)
        .buf("out_min", 1, "i32", 1)
        .buf("out_max", 2, "i32", 1)
        .ensure("out_min[0] == min_over(k, 0, 4, a[k])")
        .ensure("out_max[0] == max_over(k, 0, 4, a[k])")
        .prove(src)
    )
    assert r_mm["status"] == "proved", r_mm

    # 5. Direct `signbit` & `bitcast` proof
    r_sb = (
        SpecBuilder("signbit_bitcast_ok")
        .grid(4)
        .threadgroup(4)
        .buf("a", 0, "f32", 4)
        .buf("out_sgn", 1, "u8", 4)
        .buf("out_bits", 2, "u32", 4)
        .ensure("for i in 0..4: out_bits[i] == bitcast(u32, a[i])")
        .ensure("for i in 0..4: out_sgn[i] == u8(signbit(a[i]))")
        .prove(src)
    )
    assert r_sb["status"] == "proved", r_sb
