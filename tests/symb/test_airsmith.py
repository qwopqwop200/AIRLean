"""Random UB-free kernels (tests/airsmith.py): reproducible from a seed; stage B finds
nothing in them; stage D confirms no difference from the GPU, including on the seeds whose
mismatches were triaged (docs/apple-gpu.md 4.11); a planted defect is reported as DEFINITE of
its kind at its line and its twin is clean; reduce() shrinks a program while a predicate holds.
The long runs: scripts/airsmith_run.py."""
import hashlib
import re
from dataclasses import replace

import airsmith
import numpy as np
import pytest
from air_ref import air_file
from air_ref.parse import load_kernel
from diffexec_ref import ref_run

from airlean.air.compile import compile_metal
from airlean.dispatch import BufferBinding, Dispatch
from airlean.gpu import diffexec

# one seed per triaged deviation (docs/apple-gpu.md 4.11): udiv of a constant near 2^32 (30),
# of a folded one (837), fmin tie after folding (284), saturate (827), half of a folded min
# constant (1259), of a min in a phi (103980), of an integer select (104156), popcount of
# all-ones (1272), sqrt of a phi of halfs (1516), 1 / rint(float(h)) (100480), a loop exit on
# an APPROX value (878)
TRIAGED = [30, 837, 284, 827, 1259, 103980, 104156, 1272, 1516, 100480, 878]


def test_same_seed_same_program():
    a, b = airsmith.generate(7), airsmith.generate(7)
    assert a == b and a.src != airsmith.generate(8).src
    assert [x.tobytes() for x in airsmith.inputs(a)] == [x.tobytes() for x in airsmith.inputs(b)]
    assert airsmith.generate(7, ext=True) == airsmith.generate(7, ext=True) != a
    assert airsmith.generate(7, wide=True) == airsmith.generate(7, wide=True) != a
    # the plain programs stay as they were when the TRIAGED seeds were found
    assert hashlib.sha256(airsmith.generate(30).src.encode()).hexdigest()[:16] == "97ce242bba18f9a7"


@pytest.mark.toolchain
@pytest.mark.parametrize("seed, ext, wide", [(0, False, False), (1, False, False), (2, False, False), (3, False, False),
                                             (4180, False, False),          # 4180: llvm.umul.with.overflow
                                             (0, True, False), (1, True, False), (3, True, False),
                                             (267, True, False),            # 267: atomic64-emulation
                                             (0, False, True), (1, False, True), (2, True, True)])
def test_stage_b_finds_nothing(seed, ext, wide, tmp_path):
    r = airsmith.check(airsmith.generate(seed, ext=ext, wide=wide), tmp_path, gpu=False)
    assert (r["unsupported"], r["sem"]) == (None, [])


@pytest.mark.gpu
@pytest.mark.toolchain
@pytest.mark.parametrize("seed, ext, wide", [(s, False, False) for s in [0, 1, 2] + TRIAGED]
                         + [(0, True, False), (1, True, False), (3, True, False), (0, False, True), (1, False, True),
                            (200027, False, True)])    # 200027: madsat with a zero multiplicand (4.15)
def test_interpreter_matches_gpu(seed, ext, wide, tmp_path):
    r = airsmith.check(airsmith.generate(seed, ext=ext, wide=wide), tmp_path)
    assert (r["diff"], r["sem"]) == ("compared", [])
    assert [m for m in r["mismatch"] if m[0] != "suspect"] == []


@pytest.mark.toolchain
@pytest.mark.parametrize("ext", [False, True])
@pytest.mark.parametrize("kind", airsmith.KINDS)
def test_planted_defect_is_definite_at_its_line_and_twin_is_clean(kind, ext, tmp_path):
    """Exactly the planted DEFINITE (kind and source line) on the mutant; nothing of any
    tier on the twin (seed 3: 64 threads per threadgroup, so the race spans two simdgroups)."""
    pl = airsmith.plant(airsmith.generate(3, ext=ext), kind)
    (_, k, line), *more = airsmith.stages(pl.bug, tmp_path, "B")["B"]
    assert k == kind and line in pl.lines
    assert all(x[1] == kind and x[2] in pl.lines for x in more)
    assert airsmith.check(pl.twin, tmp_path, gpu=False)["sem"] == []


def test_race_is_not_planted_within_one_simdgroup():
    assert airsmith.plant(airsmith.generate(2), "race") is None      # 32 threads per threadgroup


@pytest.mark.toolchain
def test_reduce_keeps_the_predicate_and_drops_the_rest(tmp_path):
    pl = airsmith.plant(airsmith.generate(3, statements=6, ext=True), "uninit-read")

    def keep(r):
        return any(f[:2] == ("definite", "uninit-read") for f in r["sem"])
    q = airsmith.reduce(pl.bug, keep, tmp_path, gpu=False)
    assert keep(airsmith.check(q, tmp_path, gpu=False))
    # 45 lines to 21: the planted block, one barrier of the program and the store that shows it
    assert q.src.count("\n") <= 21 and q.src.count("[gid * ") == 1
    assert "if (lid != 0u) tgx[lid]" in q.src


@pytest.mark.gpu
@pytest.mark.toolchain
@pytest.mark.parametrize("kind", ["oob-read", "oob-write"])
def test_planted_oob_is_confirmed_by_gpu_validation(kind, tmp_path):
    pl = airsmith.plant(airsmith.generate(1), kind)
    assert airsmith.stages(pl.bug, tmp_path, "A")["A"] == [("confirmed", kind, 0)]
    assert airsmith.stages(pl.twin, tmp_path, "AD") == {"A": [], "D": []}


# declarations for _states: function constants FU = 0xFFFFFFFF and FN = -NaN with payload 1
# (0xffc00001), a helper that -O0 does not inline
PRE = ("constant uint FU [[function_constant(0)]];\nconstant float FN [[function_constant(1)]];\n"
       "float lim(float x) { return min(2051.0f, x); }\n",
       {"0": {"type": "uint", "value": 0xFFFFFFFF}, "1": {"type": "float", "raw": "AQDA/w==", "value": None}})


def _states(tmp_path, body, x, out_dtype, flags=()):
    """Byte state of each output element of `o[i] = <body>` over input x (2 = APPROX), compiled
    with `flags`, after the declarations PRE."""
    src = (f"#include <metal_stdlib>\nusing namespace metal;\n{PRE[0]}kernel void k(device const "
           f"{'uint' if x.dtype == np.uint32 else 'float'}* in [[buffer(0)]], device {out_dtype}* o "
           f"[[buffer(1)]], uint i [[thread_position_in_grid]]) {{\n  o[i] = {body};\n}}\n")
    ll = compile_metal(text=src, out_dir=tmp_path, extra_flags=flags)
    n = len(x)
    d = Dispatch(kernel="k", dispatch_kind="threads", grid=(n, 1, 1), threads_per_threadgroup=(n, 1, 1),
                 function_constants=PRE[1],
                 buffers=[BufferBinding(index=i, length=4 * n, data=a.tobytes(), data_valid=True, buffer_id=f"b{i}")
                          for i, a in enumerate([x, np.zeros(n, np.uint32)])])
    m = load_kernel(str(ll), "k")
    run = ref_run(m, d, "strict")
    step = 2 if out_dtype == "half" else 4
    got = list(np.frombuffer(run.views[1].state, np.uint8)[::step][:n])
    # stage D's reference run (Lean) is at least as approximate: exact only where the
    # interpreter is
    lean = diffexec.lean_run(air_file(m), d, "strict", tg_sample=list(run.tgs_run))
    assert lean.unsupported is None
    assert all(g == 1 for g, x in zip(got, np.frombuffer(lean.views[1].state, np.uint8)[::step][:n])
               if x == 1), body
    return got


@pytest.mark.toolchain
def test_udiv_of_a_constant_near_2_32_is_approximate(tmp_path):
    x = np.array([3, 5, 1000], np.uint32)
    assert _states(tmp_path, "4294967295u / (in[i] | 1u)", x, "uint") == [2, 2, 2]
    assert _states(tmp_path, "4294967167u % in[i]", x, "uint") == [1, 1, 1]       # 2^32 - 129
    assert _states(tmp_path, "in[0] / in[i]", x, "uint") == [1, 1, 1]
    # 64-bit: the back end narrows a dividend below 2^32 to 32 bits (seed 200502)
    assert _states(tmp_path, "uint(4294967290ul % ulong(in[i]))", x, "uint") == [2, 2, 2]
    assert _states(tmp_path, "uint(4294967167ul / ulong(in[i]))", x, "uint") == [1, 1, 1]
    assert _states(tmp_path, "uint(18446744073709551615ul % ulong(in[i]))", x, "uint") == [1, 1, 1]


@pytest.mark.toolchain
@pytest.mark.parametrize("flags", [(), ("-O0",)], ids=["O2", "O0"])
def test_udiv_of_a_function_constant_near_2_32_is_approximate(flags, tmp_path):
    """The back end folds a function constant like a literal: FU / 3 with FU = 0xFFFFFFFF is
    wrong on the GPU (measured), also at -O0, where a literal reaches the division through a
    private variable."""
    x = np.array([3, 5, 1000], np.uint32)
    assert _states(tmp_path, "FU / (in[i] | 1u)", x, "uint", flags) == [2, 2, 2]
    assert _states(tmp_path, "FU % in[i]", x, "uint", flags) == [2, 2, 2]
    assert _states(tmp_path, "({uint c = 4294967295u; c / in[i];})", x, "uint", flags) == [2, 2, 2]
    assert _states(tmp_path, "in[0] / in[i]", x, "uint", flags) == [1, 1, 1]


@pytest.mark.toolchain
def test_fmin_tie_with_a_folded_operand_is_approximate(tmp_path):
    x = np.array([-0.0, 0.0, -1.0, -1e-45], np.float32)
    # rint(fmax(0, 0.5)) folds to +0 on the GPU: ties with -0 and the denormal are APPROX
    assert _states(tmp_path, "fmin(rint(fmax(0.0f, 0.5f)), in[i])", x, "float") == [2, 1, 1, 2]
    # a literal or a loaded operand does not fold further: the measured tie rule is exact
    assert _states(tmp_path, "fmin(0.0f, in[i])", x, "float") == [1, 1, 1, 1]


@pytest.mark.toolchain
def test_clamp_tie_with_a_constant_or_folded_operand_is_approximate(tmp_path):
    x = np.array([-0.0, 0.0, -1.0, -1e-45], np.float32)
    # a constant x wins the tie with hi on the GPU (+0), the AIR rule gives hi (seeds 202152, 301641)
    assert _states(tmp_path, "clamp(0.0f, -2.5f, in[i])", x, "float") == [2, 1, 1, 2]
    assert _states(tmp_path, "clamp(0.0f, -2.5f, max(in[i], -2.5f))", x, "float") == [2, 1, 1, 2]
    # a loaded x and loaded or constant bounds: the measured rule is exact
    assert _states(tmp_path, "clamp(in[1], -2.5f, in[i])", x, "float") == [1, 1, 1, 1]
    assert _states(tmp_path, "clamp(in[i], -2.5f, in[1])", x, "float") == [1, 1, 1, 1]


@pytest.mark.toolchain
def test_fp32_arithmetic_of_constants_that_underflows_is_approximate(tmp_path):
    x = np.array([1e-30, 1.0], np.float32)
    # the back end folds the product to a denormal it does not flush (seed 202058)
    assert _states(tmp_path, "sqrt(fabs(fmod(1e-30f, 8.5f))) * 1e-30f", x, "float") == [2, 2]
    assert _states(tmp_path, "sqrt(fabs(fmod(1e-30f, 8.5f))) * 1.0f", x, "float") == [1, 1]
    assert _states(tmp_path, "sqrt(in[i]) * 1e-30f", x, "float") == [1, 1]


@pytest.mark.toolchain
def test_saturate_and_popcount_patterns_are_approximate(tmp_path):
    x = np.array([np.nan, 0.0, 0.5, 2.0], np.float32)
    # fmax(fmin(x, 1), 0) is compiled to a saturate: NaN gives +0 on the GPU, 1 in the AIR
    assert _states(tmp_path, "max(min(in[i], 1.0f), 0.0f)", x, "float") == [2, 2, 1, 1]
    assert _states(tmp_path, "max(min(in[i], 2.0f), 1.0f)", x, "float") == [1, 1, 1, 1]
    u = np.array([1, 0, 5], np.uint32)
    # popcount(c ? 0xFFFFFFFF : 0) is 16 on the GPU
    assert _states(tmp_path, "popcount(in[i] > 0u ? 0xFFFFFFFFu : 0u)", u, "uint") == [2, 1, 2]
    assert _states(tmp_path, "popcount(in[i])", u, "uint") == [1, 1, 1]


@pytest.mark.toolchain
def test_half_division_by_a_constant_is_approximate(tmp_path):
    x = np.array([1.0, 5.0, 7.0], np.float32)
    # x / c is x * half(1 / c) on the GPU (seed 300117): APPROX unless c is a power of two
    assert _states(tmp_path, "half(in[i]) / half(3.0h)", x, "half") == [2, 2, 2]
    assert _states(tmp_path, "half(in[i]) / half(4017755750u & 0x7FFFu)", x, "half") == [2, 2, 2]
    assert _states(tmp_path, "half(in[i]) / half(0.25h)", x, "half") == [1, 1, 1]
    assert _states(tmp_path, "half(in[i]) / half(in[2])", x, "half") == [1, 1, 1]


@pytest.mark.toolchain
def test_madsat_with_a_constant_zero_multiplicand_is_approximate(tmp_path):
    u = np.array([0, 3, 7], np.uint32)
    # madsat(0, x, c) and madsat(x, c - c, y) are 0 on the GPU, not c / y
    assert _states(tmp_path, "madsat(0u, in[i], 5u)", u, "uint") == [2, 2, 2]
    assert _states(tmp_path, "madsat(in[i], in[0] - in[0], 5u)", u, "uint") == [2, 2, 2]
    assert _states(tmp_path, "uint(madsat(short(in[i]), short(0), short(5)))", u, "uint") == [2, 2, 2]
    # a zero the back end derives from 0 * x (seed 200215): every computed zero counts
    assert _states(tmp_path, "madsat(65535u, mul24(0u, in[i]), 5u)", u, "uint") == [2, 2, 2]
    # a zero loaded from memory, a non-zero constant and 64-bit madsat are right
    assert _states(tmp_path, "madsat(in[0], in[i], 5u)", u, "uint") == [1, 1, 1]
    assert _states(tmp_path, "madsat(2u, in[i], 5u)", u, "uint") == [1, 1, 1]
    assert _states(tmp_path, "uint(madsat(0ul, ulong(in[i]), 5ul))", u, "uint") == [1, 1, 1]


@pytest.mark.toolchain
def test_half_of_a_selected_large_integer_is_approximate(tmp_path):
    u = np.array([1, 9, 70000], np.uint32)
    # the back end rounds the constant toward zero: 65504, where the AIR gives inf
    assert _states(tmp_path, "half(float(in[i] > 5u ? in[i] : 326006236u))", u, "half") == [2, 2, 2]
    assert _states(tmp_path, "half(float(in[i] > 5u ? in[i] : 1000u))", u, "half") == [1, 1, 1]


@pytest.mark.toolchain
def test_half_of_min_with_an_inexact_constant_at_o0_is_approximate(tmp_path):
    """At -O0 the constant reaches fmin through private variables (min's parameters): the
    back end still rounds it toward zero (docs/apple-gpu.md 4.1)."""
    x = np.array([2040.0, 2051.0, 3000.0], np.float32)
    assert _states(tmp_path, "half(min(2051.0f, in[i]))", x, "half", ("-O0",)) == [2, 2, 2]
    assert _states(tmp_path, "({float c = 2051.0f; float m = max(in[i], c); (half)m;})", x, "half",
                   ("-O0",)) == [2, 2, 2]
    assert _states(tmp_path, "half(lim(in[i]))", x, "half", ("-O0",)) == [2, 2, 2]
    assert _states(tmp_path, "half(min(in[0], in[i]))", x, "half", ("-O0",)) == [1, 1, 1]


@pytest.mark.toolchain
@pytest.mark.parametrize("flags", [(), ("-O0",)], ids=["O2", "O0"])
def test_bits_of_a_folded_nan_are_approximate(flags, tmp_path):
    """fma(FN, 2, x) with FN = 0xffc00001 is folded to FN's bits by the compiler, and is the
    canonical NaN in the interpreter: its bits and sign are APPROX, isnan of it is exact."""
    x = np.array([1.0, 2.0], np.float32)
    assert _states(tmp_path, "as_type<uint>(fma(FN, 2.0f, in[i])) ^ 1u", x, "uint", flags) == [2, 2]
    assert _states(tmp_path, "signbit(fma(FN, 2.0f, in[i])) ? 1u : 0u", x, "uint", flags) == [2, 2]
    assert _states(tmp_path, "copysign(1.0f, fma(FN, 2.0f, in[i]))", x, "float", flags) == [2, 2]
    assert _states(tmp_path, "isnan(fma(FN, 2.0f, in[i])) ? 7u : 9u", x, "uint", flags) == [1, 1]


@pytest.mark.toolchain
def test_value_from_a_loop_with_an_approximate_exit_is_not_exact(tmp_path):
    """The loop count depends on an APPROX urem: the GPU may leave on another iteration, so
    the value the loop defines is not exact even when the interpreter never enters it."""
    u = np.array([3, 5, 9], np.uint32)
    body = "({uint u = in[i]; for (uint it = 0; it < ((max(u, 0xFFFFFFFFu) % (in[i] | 1u)) & 7u); it++) u = 255u; u;})"
    assert 1 not in _states(tmp_path, body, u, "uint")


@pytest.mark.toolchain
def test_identity_with_a_folded_constant_keeps_denormals_approximate(tmp_path):
    """x / c, c * x, x - c with a c the back end folds to 1, -1 or 0 lose the operation, so a
    denormal x is not flushed on the GPU (airsmith seed 3200): APPROX for a denormal x only."""
    x = np.array([1e-40, -1e-45, 1.0, 0.0], np.float32)
    for body in ("in[i] / fabs(floor(1.0f))", "floor(-1.0f) * in[i]", "in[i] - fabs(floor(0.0f))"):
        assert _states(tmp_path, body, x, "float") == [2, 2, 1, 1]
    assert _states(tmp_path, "in[i] / 1.0f", x, "float") == [1, 1, 1, 1]      # folded in the AIR


# --------------------------------------------------------------------------- compiler differentials
# generate(more / exact), the EMI and variant edits, shrink, judge.

def test_more_and_exact_programs_are_reproducible():
    a = airsmith.generate(5, more=True, ext=True)
    assert a == airsmith.generate(5, more=True, ext=True) != airsmith.generate(5, ext=True)
    assert "bfloat b0" in a.src and "[[function_constant(2)]]" in a.src and len(a.shape) == 4
    assert a.n == a.shape[0] * a.shape[1] == a.tg * (a.n // a.tg) and a.tg % 32 == 0
    # exact: no operation fast math may change, no float bits read back, finite inputs
    for s in range(40):
        p = airsmith.generate(s, exact=True, ext=s % 2 == 1)
        assert p.more and not any(x in p.src for x in ("fma(", "sqrt(", " / f", "copysign", "as_type<float>",
                                                       "as_type<uint>(f", "as_type<ushort>", "float(fc0)"))
        _, _, f, h = airsmith.inputs(p)
        assert np.isfinite(f).all() and np.isfinite(h).all() and (f * 4 == np.rint(f * 4)).all()


def test_more_dispatch_binds_outputs_constants_and_guards():
    p = airsmith.generate(5, more=True, ext=True)
    d = airsmith.dispatch(p)
    b = {x.index: x for x in d.buffers}
    assert sorted(b) == list(range(17)) and airsmith.outputs(p) == list(range(4, 15))
    assert np.frombuffer(b[15].data, np.uint32)[:4].tolist() == [0, 0, 0, 0]       # EMI guards
    assert np.frombuffer(b[15].data, np.uint32)[4:7].tolist() == [int(x) for x in p.fc]
    assert d.function_constants["2"] == {"type": "bool", "value": p.fc[2]}
    assert (d.grid, d.threads_per_threadgroup) == ((*p.shape[:2], 1), (*p.shape[2:], 1))
    assert all(x < 2**32 - 128 for x in p.fc[:2])    # a specialised dividend that large is wrong on the GPU


SRC = "\n".join(["kernel void k() {", "  half h0 = hh[gid];",
                 "  if (u0 < u1) {", "    u0 = 1u;", "  } else {", "    u0 = 2u;", "  }",
                 "  for (uint c = 0u; c < 3u; c++) {", "    if (u1 == 0u) break;", "    u1 = fc0 + (fb0 ? 1u : 0u);", "  }",
                 "  ou[gid * 2u + 0u] = u0;", "}", ""])


def test_edits_of_the_master_text():
    p = airsmith.Program(1, SRC, 32, 32, {"u": 3})
    lines = SRC.split("\n")
    assert airsmith._headers(lines) == [2, 4, 7]                     # if, else, for; not the single-line if
    assert [airsmith._block_end(lines, h) for h in (2, 4, 7)] == [4, 6, 10]
    m = airsmith.mark_unreached(p, [1, 0, 1])
    assert m.src.split("\n")[4] == "  } else { // del"
    assert "u0 = 2u" not in airsmith.edit(m.src, "del") and "u0 = 1u" in airsmith.edit(m.src, "del")
    cov = airsmith.edit(m.src, "cov")
    assert [x.strip() for x in cov.split("\n") if "cov[" in x] == [
        f"atomic_store_explicit(&cov[{k}], 1u, memory_order_relaxed);" for k in range(3)]
    fc = airsmith.edit(SRC, "fc")
    assert "u1 = kc[4] + ((kc[6] != 0u) ? 1u : 0u);" in fc and "fc0" not in fc
    e = airsmith.emi(replace(p, vars=dict.fromkeys("uifhblvw", 1) | {"u": 3}, more=True), blocks=2)
    assert e.src.count(airsmith.EMI) == 2 and airsmith.edit(e.src, "") == SRC
    assert re.findall(r"if \(kc\[(\d)\] != 0u\) \{ // emi", e.src) == ["1", "0"]


def test_emi_blocks_use_only_variables_in_scope():
    for s in range(30):
        p = airsmith.generate(s, more=True, ext=s % 2 == 1)
        lines = airsmith.emi(p, blocks=3).src.split("\n")
        for i, x in enumerate(lines):
            if x.endswith(airsmith.EMI):
                body = "\n".join(lines[i:airsmith._block_end(lines, i)])
                cnt = airsmith._declared(lines, i)
                for t, k in re.findall(r"\b([uifhblvw])(\d+)\b(?!s)", body):
                    assert int(k) < cnt[t] or re.search(rf"\b{t}{k} = |{t}{k}s", body), (s, t, k)


def test_reshape_takes_gathers_modulo_the_new_size():
    p = airsmith.generate(3, more=True)
    q = airsmith.reshape(p, (32, 1, 32, 1))
    assert (q.n, q.tg) == (32, 32) and f"% {p.n}u]" not in q.src and "% 32u]" in q.src


def test_shrink_keeps_the_predicate():
    p = airsmith.generate(4, more=True)
    keep = re.search(r"^  u\d = .*;$", airsmith.edit(p.src, "").split("half h0")[1], re.M).group(0)
    q = airsmith.shrink(p, lambda q: keep in q.src)
    first, end = airsmith._body(q.src.split("\n"))
    assert keep in q.src and end - first <= 3


def test_outputs_compare_nans_as_equal_and_fast_math_signed_zeros():
    z = np.array([-0.0, 1.0], np.float32).tobytes()
    assert airsmith._canon(6, z, True) == np.array([0.0, 1.0], np.float32).tobytes()
    assert airsmith._canon(6, z, False) == z and airsmith._canon(4, z, True) == z
    assert airsmith._canon(7, np.array([-0.0], np.float16).tobytes(), True) == bytes(2)
    f = np.array([0x7FC00000, 0xFFC00001, 0x7F800000], np.uint32).tobytes()      # NaN, NaN, inf
    assert np.frombuffer(airsmith._canon(13, f, False), np.uint32).tolist() == [0x7FC00000, 0x7FC00000, 0x7F800000]
    b = np.array([0xFFFF, 0x7F80, 0x7E00], np.uint16).tobytes()                  # bfloat: NaN, inf, 2^125
    assert np.frombuffer(airsmith._canon(10, b, False), np.uint16).tolist() == [0x7FC0, 0x7F80, 0x7E00]
    assert airsmith._canon(4, f, False) == f                                     # uint outputs as they are


def test_known_deviation_verdicts_and_nan_guards():
    h = bytes.fromhex
    assert airsmith._rtz_of(h("ff7b"), h("007c")) and airsmith._rtz_of(h("0180"), h("0280"))   # 65504 for inf
    assert not airsmith._rtz_of(h("007c"), h("ff7b")) and not airsmith._rtz_of(h("0080"), h("0000"))
    hb = airsmith._half_bits_in_bfloat
    assert hb(h("0042"), h("4040"), 10)                        # bfloat(3.0f) holding half bits
    assert hb(h("0000007c"), h("0000f849"), 6)                 # float(bfloat(2030624.0f)): half inf
    assert not hb(h("0100007c"), h("0000f849"), 6) and not hb(h("0042"), h("4040"), 7)
    for seed in range(40):        # a NaN's sign or payload never reaches an output through bits or copysign
        src = airsmith.generate(seed, more=True, ext=True).src
        assert src.count("as_type<ushort>(") == src.count("as_type<ushort>((isnan(")
        assert src.count("copysign(") == len(re.findall(r"copysign\((?:[^()]|\((?:[^()]|\([^()]*\))*\))*, \(isnan", src))


@pytest.mark.toolchain
@pytest.mark.parametrize("seed", [0, 1, 6])
def test_every_variant_compiles_and_stage_b_finds_nothing(seed, tmp_path):
    for p in (airsmith.generate(seed, more=True, ext=seed % 2 == 1), airsmith.generate(seed, exact=True)):
        assert airsmith.check(p, tmp_path, gpu=False)["sem"] == []
        m = airsmith.emi(airsmith.mark_unreached(p, [seed % 2] * 64))
        for v in airsmith.MODES["opt"] + airsmith.MODES["fast"] + airsmith.MODES["emi"]:
            if not v.runtime:
                airsmith.build(m, v, tmp_path)


@pytest.mark.gpu
@pytest.mark.toolchain
@pytest.mark.parametrize("mode", ["opt", "fast", "emi"])
def test_variants_give_the_base_output(mode, tmp_path):
    for seed in (0, 1, 2):
        p = airsmith.generate(seed, more=True, ext=seed % 2 == 1, exact=mode == "fast")
        m, res = airsmith.differ(p, mode, tmp_path)
        assert set(res) >= {v.name for v in airsmith.MODES[mode][1:3]} and set(res.values()) == {0}, res
        if mode == "emi":
            assert m.src.count(airsmith.EMI) == 2


@pytest.mark.gpu
@pytest.mark.toolchain
def test_a_deletion_that_changes_the_result_is_not_a_candidate(tmp_path):
    """judge() calls a wrong edit not-equivalent (the interpreter sees it too), never a
    miscompile: here every executed block is marked unreached."""
    m = airsmith.mark_unreached(airsmith.generate(1, more=True, ext=True), [0] * 64)
    v = airsmith.MODES["emi"][4]
    assert airsmith.run(m, airsmith.BASE, tmp_path) != airsmith.run(m, v, tmp_path)
    assert airsmith.judge(m, v, tmp_path, runs=1)["verdict"] == "not-equivalent"
