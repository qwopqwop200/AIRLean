"""airsmith: random MSL compute kernels without undefined behaviour.

generate(seed) gives a kernel and its launch, the same for the same seed. UB-free by
construction: integer arithmetic in uint (wraps), signed values only through as_type, shift
counts masked, divisors `| 1`, float-to-integer conversions of clamped values (MSL clamp is
fmin(fmax(x, lo), hi): a NaN becomes lo), in-bounds gathers (`% N`), bounded loops, barriers
and SIMD operations only in uniform control flow, threadgroup memory written before the
barrier that precedes its reads and again only after a second barrier. generate(seed,
ext=True) adds communicating statements: threadgroup tree reductions and exchanges in loops
behind barriers, more SIMD and quad operations, and atomics whose final values do not depend
on the order (one operation per location; returned old values are never used).
generate(seed, wide=True) adds integer and float functions (ctz, rotate, extract_bits, addsat,
madhi, fract, fdim, fmod, ...), 8-, 16- and 64-bit integers, bfloat, and vector operations.
generate(seed, more=True) adds more types, operations, control flow and launch shapes (see
generate); signed arithmetic there cannot overflow and loop counters change in a loop's header
or closing line.

Two oracles (check()): stage B reports nothing of any tier, and stage D (diffexec, the same
AIR on the GPU) reports no CONFIRMED mismatch. A SUSPECT one is a difference on a value the
interpreter marks approximate; triage: docs/apple-gpu.md 4.11. reduce() shrinks a program
while a predicate on its check() holds.

A third oracle tests Apple's compilers: differ() builds a program every way of
MODES (optimisation levels, fast math, equivalence modulo inputs) and compares the GPU outputs;
judge() decides whether a difference is a miscompile, and reduce_diff() shrinks one.

plant(p, kind) inserts exactly one defect of a known kind at known source lines and returns
it with its clean twin; stages() runs stages A to D on one program.

    python scripts/airsmith_run.py fuzz --minutes 10 --out DIR    # the long run (GPU)
    python scripts/airsmith_run.py planted --seeds 20             # the planted-defect table
    python scripts/airsmith_run.py diff --mode opt --count 1000 --out DIR   # compiler differentials
"""
from __future__ import annotations

import random
import re
from dataclasses import dataclass, replace

import numpy as np

TYPES = dict(u="uint", i="int", f="float", h="half", b="bfloat", l="ulong", v="uint4", w="float4")
# output buffer index, element type and lanes of each variable type (b, l, v, w: generate(more=True))
OUTS = dict(u=(4, np.uint32, 1), i=(5, np.int32, 1), f=(6, np.float32, 1), h=(7, np.float16, 1),
            b=(10, np.uint16, 1), l=(11, np.uint64, 1), v=(12, np.uint32, 4), w=(13, np.float32, 4))
FLOATS = {6, 7, 10, 13, 14}                                  # float-typed outputs (14: atomic floats)
DIVISORS = (1, 2, 3, 7, 10, 255, 256, 65537, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFE, 0xFFFFFF80)
AOPS = ("add", "sub", "max", "min", "or", "and", "xor")    # atomic_uint operations, 8 slots each
BAR = "threadgroup_barrier(mem_flags::mem_threadgroup);"
# SUSPECT heuristics that legitimately fire on generated code: two 32-bit atomic adds by one
# thread to the low, then the high word of one 8-byte slot look like PyTorch's int64 add
IGNORED = {"atomic64-emulation"}


@dataclass
class Program:
    seed: int
    src: str
    n: int        # threads (a multiple of tg)
    tg: int       # threads per threadgroup (a multiple of 32)
    vars: dict    # type -> variable count
    ext: bool = False   # buffers 8 and 9 (atomics) exist
    more: bool = False  # generate(more=True): buffers 10-16 and function constants exist
    exact: bool = False
    shape: tuple = ()   # more: (grid x, grid y, threadgroup x, threadgroup y)
    fc: tuple = ()      # more: the values of fc0, fc1, fb0


def _nonan(x: str, zero: str) -> str:
    """`x` with a NaN replaced by +0. The sign and payload of a NaN are unspecified in LLVM: the
    GPU returns the canonical positive NaN, while a folded NaN keeps its sign, so a kernel must
    not let them reach an output through as_type or copysign (airsmith diff, opt seed 793)."""
    return f"(isnan(float({x})) ? {zero} : {x})"


class _Gen:
    def __init__(self, seed: int, n: int, ext: bool = False, more: bool = False, exact: bool = False,
                 wide: bool = False):
        self.r, self.n, self.cnt, self.lines = random.Random(seed), n, {"u": 3, "i": 1, "f": 1, "h": 1}, []
        self.ext, self.more, self.exact, self.wide, self.loops = ext, more, exact, wide, []
        if more:
            self.cnt.update(b=1, l=1, v=1, w=1)

    def var(self, t):
        return f"{t}{self.r.randrange(self.cnt[t])}"

    def u(self, d):
        r = self.r
        if d <= 0 or r.random() < 0.2:
            if self.more and r.random() < 0.3:
                return r.choice(self.loops + ["fc0", "fc1", f"{r.choice([0x80000000, 0x7FFFFFFF, 31, 32, 0xFFFF0000])}u"])
            return r.choice([self.var("u"), self.var("u"), f"{r.choice([0, 1, 7, 255, 65535, 0xFFFFFFFF, r.getrandbits(32)])}u"])
        a, b = self.u(d - 1), self.u(d - 1)
        if self.more and r.random() < 0.4:
            c, k = self.var("u"), r.choice(DIVISORS)
            return r.choice([
                f"rotate({a}, {b})", f"reverse_bits({a})", f"ctz({a})", f"extract_bits({a}, {b} & 15u, {c} & 15u)",
                f"insert_bits({a}, {b}, {c} & 15u, {self.var('u')} & 15u)", f"hadd({a}, {b})", f"rhadd({a}, {b})",
                f"addsat({a}, {b})", f"subsat({a}, {b})", f"absdiff({a}, {b})", f"absdiff({self.i(d - 1)}, {self.i(d - 1)})",
                f"clamp({a}, min({b}, {c}), max({b}, {c}))", f"uint(ushort({a}) + ushort({b}))",
                f"uint(as_type<ushort2>({a}).y)", f"as_type<uint>(as_type<uchar4>({a}).wzyx)", f"({a} / {k}u)",
                f"({a} % {k}u)", f"({k}u / ({a} | 1u))", f"select({a}, {b}, {self.cond(d - 1)})",
                f"uint({self.l(d - 1)} >> 32)", f"uint({self.l(d - 1)})", f"{self.v(d - 1)}.{r.choice('xyzw')}",
                *([] if self.exact else [      # the bits of a float show the sign of a zero
                    f"uint(as_type<ushort>({_nonan(self.b(d - 1), 'bfloat(0.0f)')}))",
                    f"uint(as_type<ushort>({_nonan(self.h(d - 1), 'half(0.0f)')}))",
                    f"as_type<uint>({_nonan(self.f(d - 1), '0.0f')})"])])
        return r.choice([
            f"({a} + {b})", f"({a} - {b})", f"({a} * {b})", f"({a} & {b})", f"({a} | {b})", f"({a} ^ {b})",
            f"({a} << ({b} & 31u))", f"({a} >> ({b} & 31u))", f"({a} / ({b} | 1u))", f"({a} % ({b} | 1u))",
            f"min({a}, {b})", f"max({a}, {b})", f"({self.cond(d - 1)} ? {a} : {b})", f"popcount({a})",
            f"clz({a})", f"mulhi({a}, {b})", f"as_type<uint>({self.i(d - 1)})", f"iu[{a} % {self.n}u]",
            f"(isnan({self.f(d - 1)}) ? 0u : uint(clamp({self.f(d - 1)}, 0.0f, 4294967040.0f)))",
            *(self.u_wide(a, b, self.u(d - 1), d) if self.wide else ())])

    def u_wide(self, a, b, c, d):
        """wide: integer functions, 8-, 16- and 64-bit integers, integer vectors. UB-free as
        the rest: 16-bit products are uint products truncated, mul24 operands fit 24 bits,
        extract / insert_bits offset + bits <= 30, signed 64-bit division by a positive value."""
        lu = f"((ulong({a}) << 32) | ulong({b}))"
        return [
            f"ctz({a})", f"reverse_bits({a})", f"rotate({a}, {b} & 31u)", f"extract_bits({a}, {b} & 15u, {c} & 15u)",
            f"insert_bits({a}, {b}, {c} & 15u, ({a} >> 7) & 15u)", f"absdiff({a}, {b})", f"addsat({a}, {b})",
            f"subsat({a}, {b})", f"hadd({a}, {b})", f"rhadd({a}, {b})", f"mul24({a} & 0xFFFFFFu, {b} & 0xFFFFFFu)", f"mad24({a} & 0xFFFFFFu, {b} & 0xFFFFFFu, {c})",
            f"madsat({a}, {b}, {c})", f"madhi({a}, {b}, {c})", f"select({a}, {b}, {self.cond(d - 1)})",
            f"uint(ushort({a} * {b}))", f"uint(ushort({a}) / ushort({b} | 1u))", f"uint(ushort({a}) % ushort({b} | 1u))",
            f"uint(uchar({a}) / uchar({b} | 1u))", f"uint(as_type<short>(ushort({a})) >> ({b} & 15u))",
            f"uint((ulong({a}) * ulong({b})) >> ({c} & 63u))", f"uint({lu} / ulong({c} | 1u))",
            f"uint({lu} % ulong({c} | 1u))", f"uint(as_type<long>({lu}) >> ({c} & 63u))",
            f"uint(as_type<long>({lu}) / (long({c} & 0x7FFFFFFFu) | 1l))", f"uint(clz({lu}) + popcount({lu}))",
            f"as_type<uint>(as_type<uchar4>({a}) + as_type<uchar4>({b}))",
            f"as_type<uint>(as_type<ushort2>({a}) * as_type<ushort2>({b}))",
            f"as_type<uint>(max(as_type<char4>({a}), as_type<char4>({b})))",
            f"as_type<uint>(as_type<short2>({a}) >> as_type<short2>({b} & 0x000F000Fu))",
            f"(uint2({a}, {b}) * uint2({c}, {a})).y", f"(uint4({a}) >> uint4(0u, 8u, 16u, 24u)).z",
            f"(ii[{a} % {self.n}u] < 0 ? {b} : {c})"]


    def i(self, d):
        r = self.r
        if d <= 0 or r.random() < 0.3:
            if self.more and r.random() < 0.2:
                return r.choice(["as_type<int>(0x80000000u)", "-1", "2147483647"])
            return self.var("i")
        a, b = self.i(d - 1), self.i(d - 1)
        if self.more and r.random() < 0.4:      # signed arithmetic that cannot overflow
            c, k, x = self.var("i"), r.choice([2, 3, 7, -3, -7, 1000, 65536]), self.u(d - 1)
            return r.choice([
                f"({a} / ((({b}) & 0x7FFF) | 1))", f"({a} % ((({b}) & 0x7FFF) | 1))", f"({a} / {k})", f"({a} % {k})",
                f"as_type<int>(as_type<uint>({a}) * as_type<uint>({b}))",
                f"as_type<int>(as_type<uint>({a}) + as_type<uint>({b}))", f"as_type<int>(0u - as_type<uint>({a}))",
                f"as_type<int>(as_type<uint>({a}) << ({x} & 31u))", f"int(as_type<short2>({x}).y)",
                f"int(as_type<char4>({x}).z)", f"select({a}, {b}, {self.cond(d - 1)})", f"hadd({a}, {b})",
                f"clamp({a}, min({b}, {c}), max({b}, {c}))", f"mulhi({a}, {b})", f"as_type<int>(uint({self.l(d - 1)}))"])
        return r.choice([
            f"as_type<int>({self.u(d - 1)})", f"({a} >> ({self.u(d - 1)} & 31u))", f"min({a}, {b})",
            f"max({a}, {b})", f"({a} & {b})", f"ii[{self.u(d - 1)} % {self.n}u]",
            f"(isnan({self.f(d - 1)}) ? 0 : int(clamp({self.f(d - 1)}, -2147483648.0f, 2147483520.0f)))"])

    def f(self, d):
        r = self.r
        if self.exact:
            return self.fx(d)
        if d <= 0 or r.random() < 0.2:
            return r.choice([self.var("f"), self.var("f"), f"{r.choice([0.0, 0.5, 1.0, -3.25, 1e30, 1e-30, 65504.0, r.uniform(-9, 9)])!r}f"])
        a, b = self.f(d - 1), self.f(d - 1)
        if self.more and r.random() < 0.3:
            c = self.var("f")
            return r.choice([
                f"float({self.b(d - 1)})", f"{self.w(d - 1)}.{r.choice('xyzw')}", f"trunc({a})", f"ceil({a})",
                f"copysign({a}, {_nonan(b, '0.0f')})", f"select({a}, {b}, {self.cond(d - 1)})", f"clamp({a}, min({b}, {c}), max({b}, {c}))",
                f"as_type<float>({self.u(d - 1)})", f"float({self.l(d - 1)})", "float(fc0)"])
        return r.choice([
            f"({a} + {b})", f"({a} - {b})", f"({a} * {b})", f"({a} / {b})", f"fma({a}, {b}, {self.f(d - 1)})",
            f"min({a}, {b})", f"max({a}, {b})", f"fabs({a})", f"(-({a}))", f"floor({a})", f"rint({a})", f"sqrt(fabs({a}))",
            f"float({self.u(d - 1)})", f"float({self.i(d - 1)})", f"float({self.h(d - 1)})", f"ff[{self.u(d - 1)} % {self.n}u]",
            f"({self.cond(d - 1)} ? {a} : {b})", *(self.f_wide(a, b, d) if self.wide else ())])

    def f_wide(self, a, b, d):
        """wide: rounding and sign functions, fmod, bfloat, 64-bit conversions, vectors."""
        u = self.u(d - 1)
        return [
            f"fract({a})", f"trunc({a})", f"ceil({a})", f"round({a})", f"copysign({a}, {b})", f"fdim({a}, {b})",
            f"step({a}, {b})", f"sign({a})", f"saturate({a})", f"fmod({a}, {b})", f"clamp({a}, -2.5f, max({b}, -2.5f))",
            f"float(bfloat({a}))", f"float(bfloat({a}) * bfloat({b}))", f"float(ulong({u}) * 3000000000ul)",
            f"float(as_type<long>(ulong({u}) << 33))", f"(float2({a}, {b}) * float2({b}, 0.75f)).y",
            f"max(float4({a}), float4({b}, 1.0f, -1.0f, 0.0f)).x", f"select({a}, {b}, {self.cond(d - 1)})",
            f"float(half2({a}, {b}).y)", f"as_type<float>(as_type<uint>({a}) & 0xFFFFF000u)"]


    def h(self, d):
        r = self.r
        if d <= 0 or r.random() < 0.3:
            return self.var("h")
        a, b = self.h(d - 1), self.h(d - 1)
        if self.exact:
            return r.choice([f"half({self.f(d - 1)})", f"min({a}, {b})", f"max({a}, {b})", f"(-({a}))", f"fabs({a})",
                             f"half({self.b(d - 1)})", f"hh[{self.u(d - 1)} % {self.n}u]"])
        if self.more and r.random() < 0.3:
            return r.choice([f"half({self.b(d - 1)})", f"({a} - {b})", f"fabs({a})", f"select({a}, {b}, {self.cond(d - 1)})",
                             f"half({self.w(d - 1)}.{r.choice('xyzw')})"])
        return r.choice([f"half({self.f(d - 1)})", f"({a} + {b})", f"({a} * {b})", f"min({a}, {b})", f"max({a}, {b})",
                         f"hh[{self.u(d - 1)} % {self.n}u]",
                         *([f"fma({a}, {b}, {self.h(d - 1)})", f"({a} / {b})", f"clamp({a}, min({b}, half(2.5)), half(2.5))", f"fabs({a})",
                            f"half({self.u(d - 1)} & 0x7FFFu)", f"half(as_type<short>(ushort({self.u(d - 1)})))",
                            f"(half2({a}, {b}) * half2({b}, {a})).x", f"floor({a})", f"half(bfloat({a}))"]
                           if self.wide else ())])

    def fx(self, d):
        """float, exact profile (generate(exact=True)): only operations whose result fast math
        cannot change for finite operands (up to the sign of a zero)."""
        r = self.r
        if d <= 0 or r.random() < 0.2:
            return r.choice([self.var("f"), self.var("f"), f"{r.choice([0.0, -0.0, 0.5, 1.0, -3.25, 2.0, 100.0])!r}f"])
        a, b = self.f(d - 1), self.f(d - 1)
        return r.choice([
            f"min({a}, {b})", f"max({a}, {b})", f"fabs({a})", f"(-({a}))", f"floor({a})", f"ceil({a})", f"trunc({a})",
            f"rint({a})", f"select({a}, {b}, {self.cond(d - 1)})", f"({self.cond(d - 1)} ? {a} : {b})",
            f"float({self.u(d - 1)} & 0x7FFFu)", f"float({self.i(d - 1)} >> 17)", f"float({self.h(d - 1)})",
            f"float({self.b(d - 1)})", f"{self.w(d - 1)}.{r.choice('xyzw')}", f"ff[{self.u(d - 1)} % {self.n}u]"])

    def b(self, d):
        """bfloat"""
        r = self.r
        if d <= 0 or r.random() < 0.3:
            return self.var("b")
        a, b = self.b(d - 1), self.b(d - 1)
        ops = [f"bfloat({self.f(d - 1)})", f"bfloat(max(float({a}), float({b})))", f"bfloat(min(float({a}), float({b})))", f"(-({a}))", f"select({a}, {b}, {self.cond(d - 1)})"]
        if not self.exact:
            ops += [f"({a} + {b})", f"({a} * {b})", f"bfloat(float({a}) * 0.5f)", f"bfloat({self.h(d - 1)})"]
        return r.choice(ops)

    def l(self, d):  # noqa: E743 - ulong
        r = self.r
        if d <= 0 or r.random() < 0.25:
            return r.choice([self.var("l"), f"ulong({self.u(0)})", f"(ulong({self.u(0)}) << 32 | ulong({self.u(0)}))",
                             "0xFFFFFFFFFFFFFFFFul", "0x8000000000000000ul"])
        a, b, x = self.l(d - 1), self.l(d - 1), self.u(d - 1)
        return r.choice([
            f"({a} + {b})", f"({a} - {b})", f"({a} * {b})", f"({a} & {b})", f"({a} | {b})", f"({a} ^ {b})",
            f"({a} << ({x} & 63u))", f"({a} >> ({x} & 63u))", f"({a} / ({b} | 1ul))", f"({a} % ({b} | 1ul))",
            f"mulhi({a}, {b})", f"min({a}, {b})", f"max({a}, {b})", f"select({a}, {b}, {self.cond(d - 1)})",
            f"ulong(popcount({a}))", f"({a} / {r.choice([3, 10, 0xFFFFFFFF, 0x200000001])}ul)", f"ulong({x})"])

    def v(self, d):
        """uint4"""
        r = self.r
        if d <= 0 or r.random() < 0.25:
            return r.choice([self.var("v"), self.var("v"), f"uint4({self.u(0)}, {self.u(0)}, {self.u(0)}, {self.u(0)})",
                             f"uint4({self.u(0)})"])
        a, b = self.v(d - 1), self.v(d - 1)
        return r.choice([
            f"({a} + {b})", f"({a} - {b})", f"({a} * {b})", f"({a} & {b})", f"({a} ^ {b})", f"({a} << ({b} & 31u))",
            f"({a} >> ({b} & 31u))", f"({a} / ({b} | 1u))", f"min({a}, {b})", f"max({a}, {b})",
            f"select({a}, {b}, {a} < {b})", f"{a}.{''.join(r.choice('xyzw') for _ in range(4))}", f"popcount({a})",
            f"({a} + {self.u(d - 1)})"])

    def w(self, d):
        """float4"""
        r = self.r
        if d <= 0 or r.random() < 0.25:
            return r.choice([self.var("w"), self.var("w"), f"float4({self.f(0)}, {self.f(0)}, {self.f(0)}, {self.f(0)})"])
        a, b = self.w(d - 1), self.w(d - 1)
        ops = [f"min({a}, {b})", f"max({a}, {b})", f"fabs({a})", f"floor({a})", f"(-({a}))",
               f"select({a}, {b}, {a} < {b})", f"{a}.{''.join(r.choice('xyzw') for _ in range(4))}"]
        if not self.exact:
            ops += [f"({a} + {b})", f"({a} - {b})", f"({a} * {b})", f"({a} * {self.f(d - 1)})"]
        return r.choice(ops)

    def cond(self, d):
        if self.more and self.r.random() < 0.2:
            return self.r.choice(["(fb0)", "(!fb0)", f"(all({self.v(d)} < {self.v(d)}))", f"(any({self.w(d)} >= {self.w(d)}))",
                                  f"({self.l(d)} > {self.l(d)})"])
        t = self.r.choice("uif")
        e = getattr(self, t)
        return f"({e(d)} {self.r.choice(['<', '<=', '==', '!='])} {e(d)})"

    def assign(self, ind="  "):
        t = self.r.choice("uuuifhblvw" if self.more else "uuuifh")
        self.lines.append(f"{ind}{t}{self.r.randrange(self.cnt[t])} = {getattr(self, t)(3)};")

    def statement(self):
        r = self.r
        if self.ext and r.random() < 0.35:
            return self.comm()
        if self.more and r.random() < 0.3:
            return self.flow()
        k = r.random()
        if k < 0.1:                                      # threadgroup exchange
            self.lines += [f"  tgu[lid] = {self.u(2)};", f"  {BAR}",
                           f"  u0 = tgu[(lid + {r.randrange(1, 64)}u) % tgn];", f"  {BAR}"]
        elif k < 0.2:                                    # SIMD, in uniform control flow
            t = r.choice("uif")
            self.lines.append(f"  {self.var(t)} = " + r.choice([
                f"simd_shuffle({self.var(t)}, (lane + {r.randrange(32)}u) & 31u);",
                f"simd_shuffle_xor({self.var(t)}, {r.randrange(32)}u);",
                f"simd_max({self.var(t)});"] + ([f"simd_sum({self.var(t)});", f"simd_prefix_exclusive_sum({self.var(t)});"]
                                                if t == "u" else [])))
        elif k < 0.35:
            self.lines.append(f"  if {self.cond(2)} {{")
            self.assign("    ")
            self.lines.append("  } else {")
            self.assign("    ")
            self.lines.append("  }")
        elif k < 0.45:
            self.lines.append(f"  for (uint it = 0; it < ({self.u(2)} & 7u); it++) {{")
            self.assign("    ")
            self.lines.append("  }")
        elif k < 0.6:                                    # a new variable
            t = r.choice("uifhblvw" if self.more else "uifh")
            self.lines.append(f"  {TYPES[t]} {t}{self.cnt[t]} = {getattr(self, t)(3)};")
            self.cnt[t] += 1
        else:
            self.assign()

    def body(self, ind, n=1):
        for _ in range(n):
            self.assign(ind)

    def flow(self):
        """Control flow with data-dependent trip counts (more). A loop's counter is
        updated in its header or closing line, so that removing one line (reduce) cannot
        make it endless; loop counters are readable in the body (self.loops)."""
        r = self.r
        c = f"c{sum(x.startswith('  ') for x in self.lines)}"       # unique per position
        k = r.randrange(6)
        if k == 0:                                   # break and continue
            self.lines.append(f"  for (uint {c} = 0u; {c} < ({self.u(2)} & 15u); {c}++) {{")
            self.loops.append(c)
            self.lines.append(f"    if {self.cond(1)} break;")
            self.body("    ")
            self.lines.append(f"    if {self.cond(1)} continue;")
            self.body("    ")
        elif k == 1:                                 # nested, the inner bound from the outer counter
            self.lines += [f"  for (uint {c} = 0u; {c} < ({self.u(1)} & 3u); {c}++) {{",
                           f"    for (uint {c}j = {c}; {c}j < 4u; {c}j++) {{"]
            self.loops += [c, c + "j"]
            self.body("      ", 2)
            self.lines.append("    }")
            self.loops.pop()
        elif k == 2:                                 # while, counting down
            self.lines += [f"  uint {c} = {self.u(2)} & 15u;", f"  while ({c}-- != 0u) {{"]
            self.loops.append(c)
            self.body("    ", 2)
        elif k == 3:                                 # do-while: 1 to 32 iterations
            self.lines += [f"  uint {c} = {self.u(2)};", "  do {"]
            self.loops.append(c)
            self.body("    ", 2)
            self.loops.pop()
            self.lines.append(f"  }} while (({c} >>= 1u + ({self.u(1)} & 3u)) != 0u);")
            return
        elif k == 4:                                 # switch with a fallthrough
            self.lines.append(f"  switch ({self.u(2)} & 3u) {{")
            for case, brk in (("case 0u:", True), ("case 1u:", False), ("case 2u:", True), ("default:", False)):
                self.lines.append(f"    {case}")
                self.body("      ")
                if brk:
                    self.lines.append("      break;")
            self.lines.append("  }")
            return
        elif self.ext:                               # uniform trip count, barriers inside
            self.lines.append(f"  for (uint {c} = 0u; {c} < (iu[0] & 3u) + 1u; {c}++) {{")
            self.loops.append(c)
            self.lines += [f"    tgu[lid] = {self.u(2)};", f"    {BAR}",
                           f"    {self.var('u')} ^= tgu[(lid * 7u + {c}) % tgn];", f"    {BAR}"]
        else:                                        # a block that shadows a variable
            t = r.choice("uifhblvw")       # (`T t0 = <expr with t0>` would read the new t0)
            self.lines += ["  {", f"    {TYPES[t]} {t}0s = {getattr(self, t)(2)};", f"    {TYPES[t]} {t}0 = {t}0s;"]
            self.body("    ", 2)
            self.lines.append("  }")
            return
        self.loops.pop()
        self.lines.append("  }")

    def comm(self):
        """A communicating statement (ext): only in uniform control flow, every threadgroup
        array written before the barrier that precedes its reads and again only after a
        second barrier, integer SIMD arithmetic only (wraps), floats only through shuffles,
        min / max and fixed-order trees."""
        r = self.r
        k = r.randrange(8 if self.more else 6)
        if k == 6:                                       # ballot (lanes past the simdgroup give 0 bits)
            self.lines.append(f"  {self.var('u')} ^= uint(static_cast<simd_vote::vote_t>(simd_ballot({self.cond(1)})));")
        elif k == 7:                                     # float atomic adds of small integers: exact sums
            self.lines.append(f"  atomic_fetch_add_explicit(&oaf[{self.u(1)} % 8u], float({self.u(2)} & 255u), "
                              "memory_order_relaxed);")
        elif k == 0:                                       # tree reduction in threadgroup memory
            t = r.choice("uf")
            a = "tgu" if t == "u" else "tgf"
            op = r.choice(["+", "^", "max", "min"] if t == "u" else ["max", "min"] if self.exact else ["+", "*", "max", "min"])
            step = f"{a}[lid] {op}= {a}[lid + s];" if len(op) == 1 else f"{a}[lid] = {op}({a}[lid], {a}[lid + s]);"
            self.lines += [f"  {a}[lid] = {getattr(self, t)(2)};", f"  {BAR}",
                           "  for (uint s = tgn / 2u; s > 0u; s >>= 1u) {", f"    if (lid < s) {step}", f"    {BAR}", "  }",
                           f"  {self.var(t)} = {a}[{r.choice(['0u', 'lid', '(lane * 5u) % tgn'])}];", f"  {BAR}"]
        elif k == 1:                                     # exchange in a loop with barriers
            t = r.choice("uf")
            a = "tgu" if t == "u" else "tgf"
            self.lines += [f"  for (uint it = 0; it < {r.randrange(1, 4)}u; it++) {{", f"    {a}[lid] = {getattr(self, t)(2)};",
                           f"    {BAR}", f"    {self.var(t)} = {a}[(lid + {r.randrange(1, 256)}u) % tgn];", f"    {BAR}", "  }"]
        elif k == 2:                                     # SIMD and quad operations
            t = r.choice("uuifh")
            v, d, q = self.var(t), r.randrange(32), r.randrange(4)
            ops = [f"simd_shuffle_up({v}, {d}u)", f"simd_shuffle_down({v}, {d}u)", f"simd_broadcast({v}, {d}u)",
                   f"simd_broadcast_first({v})", f"simd_min({v})", f"quad_shuffle({v}, {q}u)",
                   f"quad_shuffle_xor({v}, {q}u)", f"quad_broadcast({v}, {q}u)", f"quad_shuffle_down({v}, {q}u)"]
            if t in "ui":
                ops += [f"simd_and({v})", f"simd_or({v})", f"simd_xor({v})", f"quad_min({v})", f"quad_max({v})"]
            if t == "u":
                ops += [f"simd_product({v})", f"simd_prefix_inclusive_sum({v})", f"simd_prefix_exclusive_product({v})",
                        f"quad_sum({v})", f"quad_prefix_exclusive_sum({v})"]
            self.lines.append(f"  {self.var(t)} = {r.choice(ops)};")
        elif k == 3:                                     # vote
            self.lines.append(f"  {self.var('u')} = {r.choice(['simd_all', 'simd_any'])}{self.cond(1)} ? {self.u(1)} : {self.u(1)};")
        elif k == 4:                                     # device atomics: one operation per location
            if r.random() < 0.8:
                j = r.randrange(len(AOPS))
                self.lines.append(f"  atomic_fetch_{AOPS[j]}_explicit(&oa[{8 * j}u + {self.u(1)} % 8u], {self.u(2)}, "
                                  "memory_order_relaxed);")
            else:
                j = r.randrange(2)
                self.lines.append(f"  atomic_fetch_{('max', 'min')[j]}_explicit(&oai[{8 * j}u + {self.u(1)} % 8u], "
                                  f"{self.i(2)}, memory_order_relaxed);")
        else:                                            # threadgroup atomics behind barriers
            op = r.choice(AOPS)
            self.lines += [f"  if (lid < 8u) atomic_store_explicit(&tga[lid], {self.u(2)}, memory_order_relaxed);", f"  {BAR}",
                           f"  atomic_fetch_{op}_explicit(&tga[{self.u(1)} % 8u], {self.u(2)}, memory_order_relaxed);",
                           f"  {BAR}", f"  {self.var('u')} = atomic_load_explicit(&tga[{self.u(1)} % 8u], memory_order_relaxed);",
                           f"  {BAR}"]


def generate(seed: int, statements: int = 12, ext: bool = False, more: bool = False, exact: bool = False,
             wide: bool = False) -> Program:
    """The program of `seed`. more: also bfloat, ulong, uint4 and float4 variables, function
    constants, more integer operations and edge constants, data-dependent loops with break and
    continue, while, do-while, switch (_Gen.flow), 2D grids and up to 1024 threads per
    threadgroup; with ext, also ballots and float atomics. exact (implies more): floats only
    through operations whose result fast math cannot change on the finite inputs used then, up
    to the sign of a zero (the fast-math differential). wide: integer and float
    functions, 8-, 16- and 64-bit integer arithmetic and vector operations in expressions."""
    more = more or exact
    r = random.Random(seed)
    tg = r.choice([32, 64, 128, 256])
    n = tg * r.randrange(1, 5)
    shape, fc = (), ()
    if more:
        tg = r.choice([32, 64, 96, 128, 192, 256, 512, 1024])
        ty = r.choice([y for y in (1, 1, 2, 4, 8) if tg % y == 0])
        nb = r.randrange(1, 5) if tg <= 256 else 1
        by = r.choice([1, nb]) if ty > 1 else 1
        shape, n = (tg // ty * (nb // by), ty * by, tg // ty, ty), tg * nb
        # below 2^32 - 128: the back end specialises a function constant into a literal, and a
        # dividend that large gives another quotient on the GPU (measured), which the interpreter
        # does not model there
        fc = tuple(r.choice([0, 1, 3, 31, 32, 0x80000000, 0xFFFFFF7F, r.getrandbits(31)]) for _ in range(2)) + (r.random() < 0.5,)
    g = _Gen(seed * 7 + 1, n, ext, more, exact, wide)
    for _ in range(statements):
        g.statement()
    outs = [f"  o{t}[gid * {c}u + {j}u] = {t}{j};" for t, c in g.cnt.items() for j in range(c)]
    arr = 1024 if more else 256
    head = ["              uint gid [[thread_position_in_grid]], uint lid [[thread_position_in_threadgroup]],",
            "              uint tgn [[threads_per_threadgroup]], uint lane [[thread_index_in_simdgroup]]) {"]
    if more:
        head = ["              device bfloat* ob [[buffer(10)]], device ulong* ol [[buffer(11)]],",
                "              device uint4* ov [[buffer(12)]], device float4* ow [[buffer(13)]],",
                *(["              device atomic_float* oaf [[buffer(14)]],"] if ext else []),
                "              constant uint* kc [[buffer(15)]], device atomic_uint* cov [[buffer(16)]],",
                "              uint2 gp [[thread_position_in_grid]], uint2 gs [[threads_per_grid]],",
                "              uint lid [[thread_index_in_threadgroup]], uint2 tgs [[threads_per_threadgroup]],",
                "              uint lane [[thread_index_in_simdgroup]]) {",
                "  uint gid = gp.y * gs.x + gp.x, tgn = tgs.x * tgs.y;"]
    src = "\n".join([
        "#include <metal_stdlib>", "using namespace metal;",
        *([f"constant uint fc{j} [[function_constant({j})]];" for j in range(2)]
          + ["constant bool fb0 [[function_constant(2)]];"] if more else []),
        "kernel void k(device const uint* iu [[buffer(0)]], device const int* ii [[buffer(1)]],",
        "              device const float* ff [[buffer(2)]], device const half* hh [[buffer(3)]],",
        "              device uint* ou [[buffer(4)]], device int* oi [[buffer(5)]],",
        "              device float* of [[buffer(6)]], device half* oh [[buffer(7)]],",
        *(["              device atomic_uint* oa [[buffer(8)]], device atomic_int* oai [[buffer(9)]],"] if ext else []),
        *head,
        f"  threadgroup uint tgu[{arr}];",
        *([f"  threadgroup float tgf[{arr}];", "  threadgroup atomic_uint tga[8];"] if ext else []),
        "  uint u0 = iu[gid], u1 = lid, u2 = gid * 2654435761u; int i0 = ii[gid]; float f0 = ff[gid];",
        *([f"  bfloat b0 = bfloat(ff[(gid + 1u) % {n}u]); ulong l0 = ulong(iu[gid]) << 32 | ulong(ii[gid]);",
           f"  uint4 v0 = uint4(iu[gid], lid, gid, u2); float4 w0 = float4(ff[gid], float(lid), 0.5f, ff[(gid + 3u) % {n}u]);"]
          if more else []),
        "  half h0 = hh[gid];", *g.lines, *outs, "}", ""])
    return Program(seed, src, n, tg, dict(g.cnt), ext, more, exact, shape, fc)


def inputs(p: Program) -> list:
    """The input arrays of `p` (buffers 0-3): random values with the special ones mixed in
    (exact: finite floats and halfs, multiples of 0.25 up to 500, and -0)."""
    rng = np.random.default_rng(p.seed)
    n = p.n
    u = np.where(rng.random(n) < 0.5, rng.integers(0, 2**32, n), rng.integers(0, 64, n)).astype(np.uint32)
    i = rng.integers(-2**31, 2**31, n).astype(np.int32)
    special = np.array([0.0, -0.0, np.inf, -np.inf, np.nan, 1e-40, -1e-45, 3.4e38, 65504.0, 65520.0, 0.5, -1.5],
                       np.float32)
    f = (rng.standard_normal(n) * 10.0 ** rng.integers(-3, 6, n)).astype(np.float32)
    f = np.where(rng.random(n) < 0.1, rng.choice(special, n), f)
    h = (rng.standard_normal(n) * 100).astype(np.float16)
    h[rng.random(n) < 0.05] = np.float16(np.nan)
    if p.exact:
        f = np.rint(rng.standard_normal(n) * 400).clip(-2000, 2000).astype(np.float32) / 4
        f[rng.random(n) < 0.05] = -0.0
        h = (np.rint(rng.standard_normal(n) * 400).clip(-2000, 2000) / 4).astype(np.float16)
    return [u, i, f, h]


def dispatch(p: Program, source: bool = False):
    """The launch of `p`. With `source`, the MSL rides along (stage A replays need code)."""
    from airlean.dispatch import BufferBinding, Dispatch
    arrays = dict(enumerate(inputs(p)))
    arrays.update({k: np.zeros(p.n * p.vars[t] * lanes, dt) for t, (k, dt, lanes) in OUTS.items() if t in p.vars})
    if p.ext:                                    # atomics start from random values
        rng = np.random.default_rng([p.seed, 1])
        arrays.update({8: rng.integers(0, 2**32, 8 * len(AOPS)).astype(np.uint32),
                       9: rng.integers(-2**31, 2**31, 16).astype(np.int32)})
        if p.more:                               # small integers: the float sums stay exact
            arrays[14] = rng.integers(0, 1000, 8).astype(np.float32)
    fc = {}
    if p.more:                                   # kc: EMI guards (0) and the function constants
        arrays.update({15: np.array([0, 0, 0, 0, *p.fc, 0], np.uint32), 16: np.zeros(64, np.uint32)})
        fc = {str(j): {"type": t, "value": v} for j, (t, v) in enumerate(zip(("uint", "uint", "bool"), p.fc))}
    bufs = [BufferBinding(index=k, length=a.nbytes, data=a.tobytes(), data_valid=True, buffer_id=f"b{k}")
            for k, a in sorted(arrays.items())]
    grid, tptg = ((p.n, 1, 1), (p.tg, 1, 1)) if not p.shape else ((*p.shape[:2], 1), (*p.shape[2:], 1))
    return Dispatch(kernel="k", dispatch_kind="threads", grid=grid, threads_per_threadgroup=tptg, buffers=bufs,
                    function_constants=fc, **(dict(library_kind="source", source=p.src) if source else {}))


def check(p: Program, out_dir, gpu: bool = True, *, use_lean: bool = True) -> dict:
    """Oracle 1 (stage B via Lean `leaneval` by default, every threadgroup: no finding of any
    tier) and, with `gpu`, oracle 2 (stage D: no gpu-interp-mismatch). Returns what each saw."""
    from airlean.air.compile import compile_metal
    ll = compile_metal(text=p.src, out_dir=out_dir)
    d = dispatch(p)
    if use_lean:
        from airlean.lean import stageb as leanstageb
        res = leanstageb.run_dispatch(str(ll), d, tg_sample="all")
    else:
        from air_ref.parse import load_kernel
        from sem_ref import run_dispatch
        res = run_dispatch(load_kernel(str(ll), "k"), d, tg_sample="all")
    out = {"seed": p.seed, "unsupported": res.unsupported,
           "sem": [(f.tier, f.kind, f.line, f.message[:200]) for f in res.findings if f.kind not in IGNORED]}
    if gpu:
        from airlean.gpu import diffexec
        r = diffexec.diff_dispatch(d, diffexec.DiffOptions(shipped_check=False), ll=str(ll))
        out.update(diff=r.status, reason=r.reason,
                   mismatch=[(f.tier, f.message[:300]) for f in r.findings])
    return out


def megakernel_source(programs: list[Program]) -> tuple[str, list[str]]:
    """Combine multiple non-function-constant airsmith `Program`s into one MSL translation unit
    (`k_0`, `k_1`, ...) so a single `metal` + `metal-opt` compile produces AIR for the whole batch."""
    if not programs:
        raise ValueError("programs must be non-empty")
    header = ["#include <metal_stdlib>", "using namespace metal;"]
    bodies: list[str] = []
    names: list[str] = []
    for idx, p in enumerate(programs):
        kname = f"k_{idx}"
        names.append(kname)
        lines = [
            ln for ln in p.src.splitlines()
            if ln.strip() not in ("#include <metal_stdlib>", "using namespace metal;")
        ]
        body = "\n".join(lines).replace("kernel void k(", f"kernel void {kname}(", 1)
        bodies.append(body)
    return "\n".join(header + bodies) + "\n", names


def check_batch_megakernel(programs: list[Program], out_dir) -> list[dict]:
    """Compile `programs` as a single megakernel `.ll` and run each kernel directly through
    Lean `leaneval` (stage B oracle, every threadgroup)."""
    from airlean.air.compile import compile_metal
    from airlean.lean import stageb as leanstageb

    src, names = megakernel_source(programs)
    ll = compile_metal(text=src, out_dir=out_dir)
    results: list[dict] = []
    for p, kname in zip(programs, names):
        d = dispatch(p)
        d.kernel = kname
        res = leanstageb.run_dispatch(str(ll), d, tg_sample="all")
        results.append({
            "seed": p.seed,
            "kernel": kname,
            "unsupported": res.unsupported,
            "sem": [(f.tier, f.kind, f.line, f.message[:200]) for f in res.findings if f.kind not in IGNORED],
        })
    return results


def _body(lines: list) -> tuple:
    """(first, end): the statement lines of a program, between the declarations and the
    output stores."""
    first = next(i for i, x in enumerate(lines) if x.startswith("  half h0")) + 1
    end = next(i for i, x in enumerate(lines) if re.match(r"  o[uifh]\[gid", x) or x == "}")
    return first, end


def _units(lines: list, lo: int, hi: int) -> list:
    """The top-level statements of lines[lo:hi] as (start, end) ranges (a block is one)."""
    out, i = [], lo
    while i < hi:
        j, depth = i, 0
        while True:
            depth += lines[j].count("{") - lines[j].count("}")
            j += 1
            if depth <= 0 or j >= hi:
                break
        out.append((i, j))
        i = j
    return out


def reduce(p: Program, keep, out_dir, gpu: bool = True) -> Program:
    """shrink(p) while `keep(check(p'))` stays true."""
    return shrink(p, lambda q: keep(check(q, out_dir, gpu)))


def shrink(p: Program, test) -> Program:
    """Delta-debug `p`: remove top-level statements in chunks of halving size (ddmin), then
    single lines inside blocks and unused output stores, while `test(p')` stays true. A
    candidate that does not compile (test raises) is dropped. A barrier stays unless its whole
    block goes or it repeats the line before: without it, atomics behind it become
    order-dependent, which stage B does not report. Repeats until nothing more can go."""
    def ok(lines):
        try:
            return test(replace(p, src="\n".join(lines)))
        except Exception:  # noqa: BLE001 - does not compile
            return False

    def units():
        first, end = _body(lines)
        return [u for u in _units(lines, first, end) if BAR not in lines[u[0]]]

    lines = p.src.split("\n")
    changed = True
    while changed:
        changed = False
        us = units()
        size = max(1, len(us) // 2)
        while size >= 1:                         # ddmin over top-level statements
            i = len(us) - size
            while i >= 0:
                gone = {j for a, b in us[i:i + size] for j in range(a, b)}
                trial = [x for j, x in enumerate(lines) if j not in gone]
                if ok(trial):
                    lines, changed = trial, True
                    us = units()
                i -= size
            size //= 2
        i = len(lines) - 2                       # single lines: inside blocks, output stores
        while i >= _body(lines)[0]:
            x = lines[i]
            if x.count("{") == x.count("}") and (BAR not in x or lines[i - 1] == x) and ok(lines[:i] + lines[i + 1:]):
                lines, changed = lines[:i] + lines[i + 1:], True
            i -= 1
    return replace(p, src="\n".join(lines))


# --------------------------------------------------------------------------- planted defects

# kind -> the finding kind that must be reported (stage B, DEFINITE) at the planted lines
KINDS = ("oob-read", "oob-write", "race", "uninit-read", "barrier-divergence", "int-overflow", "div-by-zero")


@dataclass
class Planted:
    kind: str
    bug: Program
    twin: Program        # the same program with the defect fixed
    lines: tuple         # 1-based source lines of the defect in `bug`


def plant(p: Program, kind: str) -> Planted | None:
    """Insert one defect of `kind` just before the output stores of `p`, so that the compiler
    cannot drop it as dead code, on values that do not depend on the program before it (an
    approximate value there would make the finding SUSPECT; oob-write: shift every `ou` store
    by one element). None when
    `p` cannot carry it: a missing barrier between two simdgroups needs threadgroups of 64
    threads or more (within one simdgroup the race is SUSPECT by design, docs/apple-gpu.md
    1.3)."""
    lines = p.src.split("\n")
    half = p.tg // 2
    if kind == "oob-write":
        bug = [re.sub(r"^(  ou\[gid \* \d+u \+ \d+u)\]", r"\1 + 1u]", x) for x in lines]
        return Planted(kind, replace(p, src="\n".join(bug)), p, (max(i for i, x in enumerate(bug) if x != lines[i]) + 1,))
    if kind == "race" and p.tg < 64:
        return None
    x = "(lid + gid)"
    blocks = {      # kind: (lines of the bug, lines of the twin, which bug lines are the defect)
        "oob-read": (["  u0 = iu[gid + 1u];"], [f"  u0 = iu[min(gid + 1u, {p.n - 1}u)];"], (0,)),
        "race": ([f"  tgu[lid] = {x};", f"  u0 = tgu[(lid + {half}u) % tgn];", f"  {BAR}"],
                 [f"  tgu[lid] = {x};", f"  {BAR}", f"  u0 = tgu[(lid + {half}u) % tgn];", f"  {BAR}"], (0, 1)),
        "uninit-read": ([f"  threadgroup uint tgx[{max(256, p.tg)}];", f"  if (lid != 0u) tgx[lid] = {x};", f"  {BAR}",
                         f"  u0 = tgx[(lid + {half}u) % tgn];"],
                        [f"  threadgroup uint tgx[{max(256, p.tg)}];", f"  tgx[lid] = {x};", f"  {BAR}",
                         f"  u0 = tgx[(lid + {half}u) % tgn];"], (1, 3)),
        "barrier-divergence": ([f"  if (lid < {half}u) {{", f"    {BAR}", "  }", f"  {BAR}"], [f"  {BAR}", f"  {BAR}"],
                               (0, 1, 3)),
        # `% (n - 1)`: a power-of-two modulus would become a mask, and the nsw flag with it
        "int-overflow": ([f"  u0 = iu[uint(ii[gid] * 3) % {p.n - 1}u];"], [f"  u0 = iu[uint(ii[gid]) * 3u % {p.n - 1}u];"],
                         (0,)),
        "div-by-zero": (["  u0 = 1000003u / (lid & 7u);"], ["  u0 = 1000003u / ((lid & 7u) | 1u);"], (0,)),
    }
    bug, twin, at = blocks[kind]
    cut = _body(lines)[1]
    return Planted(kind, replace(p, src="\n".join(lines[:cut] + bug + lines[cut:])),
                   replace(p, src="\n".join(lines[:cut] + twin + lines[cut:])), tuple(cut + 1 + k for k in at))


def _source_lines(ll, src, out_dir) -> dict:
    """{AIR line: source line} of `ll`, compiled from `src`."""
    from airlean.air.compile import compile_metal, source_lines
    return source_lines(ll, compile_metal(text=src, out_dir=out_dir, extra_flags=["-gline-tables-only"])) or {}


def stages(p: Program, out_dir, which: str = "ABCD", symb_budget: float = 30) -> dict:
    """{stage: [(tier, kind, source line or 0)]} of the CONFIRMED and DEFINITE findings of
    stages A (GPU validation and repeats), B (interpreter, every threadgroup), C (symbolic,
    all threads) and D (interpreter vs GPU) on `p`, or the string "error: ..." for a stage that
    could not run."""
    from air_ref.parse import load_kernel

    from airlean.air.compile import compile_metal
    ll = compile_metal(text=p.src, out_dir=out_dir)
    src = _source_lines(ll, p.src, out_dir)
    d = dispatch(p, source=True)
    out = {}
    for s in which:
        try:
            if s == "A":
                from airlean.gpu.check import check_dispatches
                fs = [f for r in check_dispatches([d], repeats=3, code_for=lambda _: str(ll), workers=1) for f in r.findings]
            elif s == "B":
                from sem_ref import run_dispatch
                res = run_dispatch(load_kernel(str(ll), "k"), d, tg_sample="all")
                if res.unsupported:
                    raise RuntimeError(f"unsupported: {res.unsupported}")
                fs = res.findings
            elif s == "C":
                from airlean.symb.check import check_all_threads
                fs = check_all_threads(ll, d, budget_s=symb_budget, use_cache=False).findings
            else:
                from airlean.gpu import diffexec
                r = diffexec.diff_dispatch(d, diffexec.DiffOptions(shipped_check=False), ll=str(ll))
                if r.status != "compared":
                    raise RuntimeError(f"{r.status}: {r.reason}")
                fs = r.findings
            out[s] = sorted({(f.tier, f.kind, src.get(f.line, 0)) for f in fs if f.tier in ("confirmed", "definite")})
        except Exception as e:  # noqa: BLE001 - a stage that cannot run is a result too
            out[s] = f"error: {type(e).__name__}: {e}"[:300]
    return out


# --------------------------------------------------------------------------- compiler differentials

@dataclass(frozen=True)
class Variant:
    """One way to build a program for the GPU: compile_metal with `flags` (or fast math), then
    the AIR through the GPU's back end; or, with `runtime`, Metal compiles the source when the
    program runs (MTLCompileOptions.fastMathEnabled = `fast`). `edit` rewrites the source
    first (edit())."""
    name: str
    flags: tuple = ()
    fast: bool = False
    runtime: bool = False
    edit: str = ""


BASE = Variant("base")
# the GPU output of every variant must equal the base's
# bit for bit (fast: up to the sign of a zero; generate(exact=True) programs only)
MODES = {
    "opt": (BASE, Variant("O0", ("-O0",)), Variant("Os", ("-Os",)), Variant("rt", runtime=True)),
    "fast": (BASE, Variant("fast", fast=True), Variant("rt-fast", runtime=True, fast=True)),
    "emi": (BASE, Variant("cov", edit="cov"), Variant("emi", edit="emi"), Variant("fc", edit="fc"),
            Variant("del", edit="del")),
}
EMI, DEL = "// emi", "// del"         # markers: an inserted dead block; a block the base never runs
FC = {"fc0": "kc[4]", "fc1": "kc[5]", "fb0": "(kc[6] != 0u)"}
ESIZE = {4: 4, 5: 4, 6: 4, 7: 2, 8: 4, 9: 4, 10: 2, 11: 8, 12: 4, 13: 4, 14: 4}   # output element bytes


def _block_end(lines: list, h: int) -> int:
    """The line that closes the block opened at the end of line h (`}`, `} else {`, `} while`)."""
    depth = 1
    for j in range(h + 1, len(lines)):
        for ch in lines[j]:
            depth += (ch == "{") - (ch == "}")
            if depth == 0:
                return j
    raise ValueError(f"block at line {h + 1} is not closed")


def _headers(lines: list) -> list:
    """The lines that open a conditional or loop body (if, else, for, while, do), at most 64."""
    first, end = _body(lines)
    return [i for i in range(first, end) if re.match(r"\s*(if|for|while|do|\} else)\b.*\{( //.*)?$", lines[i])][:64]


def edit(src: str, how: str) -> str:
    """The source of a variant. The master text carries EMI blocks and DEL markers; "" (the
    base) drops the EMI blocks, "emi" keeps them, "fc" reads the function constants from kc
    instead, "cov" records in cov[k] that the body of header k ran, "del" empties the bodies
    marked DEL."""
    lines = src.split("\n")
    if how == "emi":
        return src
    i = 0
    while i < len(lines):
        if lines[i].endswith(EMI):
            del lines[i:_block_end(lines, i) + 1]
        else:
            i += 1
    if how == "fc":
        lines = [re.sub(r"\b(fc0|fc1|fb0)\b", lambda m: FC[m.group(1)], x) for x in lines if "[[function_constant(" not in x]
    elif how == "cov":
        for k, h in reversed(list(enumerate(_headers(lines)))):
            lines.insert(h + 1, f"    atomic_store_explicit(&cov[{k}], 1u, memory_order_relaxed);")
    elif how == "del":
        for i in range(len(lines) - 1, -1, -1):
            if lines[i].endswith(DEL):
                del lines[i + 1:_block_end(lines, i)]
    return "\n".join(lines)


def mark_unreached(p: Program, hits) -> Program:
    """`p` with DEL on the headers whose body never ran (hits[k] == 0: the cov buffer)."""
    lines = p.src.split("\n")
    for k, h in enumerate(_headers(lines)):
        if not hits[k]:
            lines[h] += " " + DEL
    return replace(p, src="\n".join(lines))


def _declared(lines: list, upto: int) -> dict:
    """The variable counts in scope at line `upto` (top-level declarations before it)."""
    cnt = {t: 3 if t == "u" else 1 for t in "uifhblvw"}
    for x in lines[:upto]:
        m = re.match(r"  (?:uint|int|float|half|bfloat|ulong|uint4|float4) ([uifhblvw])(\d+) = ", x)
        if m:
            cnt[m.group(1)] = max(cnt[m.group(1)], int(m.group(2)) + 1)
    return cnt


def emi(p: Program, blocks: int = 2) -> Program:
    """Equivalence modulo inputs: `p` with random statements under `if (kc[j] != 0u)` at
    random top-level places. kc is 0 when the program runs and the compiler cannot know it, so
    the GPU output must not change. Needs generate(more=True)."""
    r = random.Random(p.seed * 7 + 3)
    lines = p.src.split("\n")
    first, end = _body(lines)
    at = [a for a, _ in _units(lines, first, end)] + [end]
    places = sorted(r.sample(at, min(blocks, len(at))), reverse=True)
    for j, at in enumerate(places):
        g = _Gen(r.getrandbits(32), p.n, p.ext, True, p.exact)
        g.cnt = {t: c for t, c in _declared(lines, at).items() if t in p.vars}
        for _ in range(r.randrange(1, 4)):
            g.statement()
        t = r.choice("uifh")
        tail = [f"    o{t}[gid * {p.vars[t]}u] = {getattr(g, t)(2)};"] + (["    return;"] if r.random() < 0.3 else [])
        lines[at:at] = [f"  if (kc[{j}] != 0u) {{ {EMI}"] + ["  " + x for x in g.lines] + tail + ["  }"]
    return replace(p, src="\n".join(lines))


def reshape(p: Program, shape: tuple) -> Program:
    """`p` on another grid (gx, gy, tx, ty), its gathers taken modulo the new thread count."""
    n = shape[0] * shape[1]
    return replace(p, src=p.src.replace(f"% {p.n}u]", f"% {n}u]"), n=n, tg=shape[2] * shape[3], shape=shape)


def outputs(p: Program) -> list:
    """The binding indices the GPU output is compared on (not cov, not the inputs)."""
    return [4, 5, 6, 7] + [8, 9] * p.ext + [10, 11, 12, 13] * p.more + [14] * (p.more and p.ext)


# float bindings: (exponent mask, quiet NaN) of their element type (7 half, 10 bfloat)
NANS = {7: (0x7C00, 0x7E00), 10: (0x7F80, 0x7FC0), 6: (0x7F800000, 0x7FC00000)}


def _canon(k: int, b: bytes, fast: bool) -> bytes:
    """Output bytes of binding k: in float bindings every NaN as one quiet NaN (LLVM leaves the
    sign and payload of a computed NaN unspecified) and, when comparing fast math, -0 as +0."""
    if k not in FLOATS:
        return b
    a = np.frombuffer(b, {2: np.uint16, 4: np.uint32}[ESIZE[k]]).copy()
    e, q = NANS.get(k, NANS[6])
    mant = (1 << (8 * ESIZE[k] - 1)) - 1 - e
    a[(a & e == e) & (a & mant != 0)] = q
    if fast:
        a[a == (0x8000 if ESIZE[k] == 2 else 0x80000000)] = 0
    return a.tobytes()


def build(p: Program, v: Variant, out_dir):
    """(dispatch, code for run_on_gpu, the .ll or None) of variant v of the master program p."""
    src = edit(p.src, v.edit)
    d = dispatch(replace(p, src=src))
    if v.edit == "fc" or "[[function_constant(" not in src:
        d.function_constants = {}
    if v.runtime:
        d.source, d.compile_options = src, {"languageVersion": "4.1", "fastMathEnabled": v.fast}   # the offline default
        return d, None, None
    from airlean.air.compile import compile_metal
    ll = compile_metal(text=src, out_dir=out_dir, fast_math=v.fast, extra_flags=list(v.flags))
    return d, str(ll), ll


def run(p: Program, v: Variant, out_dir, built=None) -> dict:
    """{binding: bytes} of the GPU run of variant v (all bindings, cov included). Raises on a
    GPU error or timeout."""
    from airlean.gpu import runner
    d, code, _ = built or build(p, v, out_dir)
    g = runner.run_on_gpu(d, code=code, isolate=False, timeout_s=10)
    if g.status != "ok":
        raise RuntimeError(f"{v.name}: GPU {g.status}: {g.error[:200]}")
    return g.buffers_out


def forget_gpu_state():
    """Drop the GPU runner's cached libraries and pipelines (one set per program otherwise)."""
    from airlean.gpu import runner
    for k in ("libs", "psos"):
        runner._STATE.get(k, {}).clear()   # noqa: SLF001 - no public way; bounded memory in long runs


def differ(p: Program, mode: str, out_dir) -> tuple:
    """Run every variant of `mode` on the GPU. Returns (the master program, {variant name:
    bytes that differ from the base, or the error that building or running it gave}); emi:
    the master has the EMI blocks and DEL markers. Raises when the base itself fails."""
    fast = mode == "fast"
    base = run(p, BASE, out_dir)
    res = {}

    def cmp(q, v):
        try:
            out = run(q, v, out_dir)
        except Exception as e:  # noqa: BLE001 - a variant the compiler rejects or crashes on
            res[v.name] = f"{type(e).__name__}: {e}"[:500]
            return None
        res[v.name] = sum(sum(x != y for x, y in zip(_canon(k, base[k], fast), _canon(k, out[k], fast)))
                          for k in outputs(p))
        return out
    for v in MODES[mode][1:]:
        if v.edit and not p.more:                # EMI needs kc and cov
            continue
        if v.edit == "cov":
            out = cmp(p, v)
            p = emi(mark_unreached(p, np.frombuffer(out[16], np.uint32)) if out else p)
        elif not (v.edit == "del" and DEL not in p.src or v.edit == "fc" and not re.search(r"\b(fc0|fc1|fb0)\b", p.src)):
            cmp(p, v)
    return p, res


CRASH = ("XPC_ERROR", "internal error", "Compiler encountered", "crashed")


def crashes(p: Program, v: Variant, out_dir) -> bool:
    """Whether the GPU compiler crashes (not rejects) or hangs building variant v of `p`. In a
    worker process: after a crash, the next pipeline build in the same process can hang."""
    from airlean.gpu import runner
    try:
        d, code, _ = build(p, v, out_dir)
    except RuntimeError:                # the source does not compile
        return False
    g = runner.run_on_gpu(d, code=code, isolate=True, timeout_s=60)
    return g.status == "timeout" or g.status == "error" and any(c in g.error for c in CRASH)


def _interp(p: Program, v: Variant, out_dir, ftz=None):
    """The interpreter's run of `p` with stage D's approximations (tests/diffexec_ref.py)."""
    from air_ref.parse import load_kernel
    from diffexec_ref import ref_run
    d, _, ll = build(p, v, out_dir)
    return ref_run(load_kernel(str(ll), "k"), d, "strict", tg_sample="all", ftz=ftz)


def _bfloat_of_half_bits(raw: bytes) -> int:
    """bfloat bits of the value whose IEEE half bits are `raw`."""
    f = np.frombuffer(raw, np.float16).astype(np.float32)[0]
    return int(np.frombuffer(f.tobytes(), np.uint32)[0]) + 0x8000 >> 16


def _half_bits_in_bfloat(bad: bytes, exp: bytes, k: int) -> bool:
    """True if element `bad` is `exp` with its bfloat holding IEEE half bits (docs/apple-gpu.md): a
    bfloat output, or a bfloat read back as a float (low 16 bits zero). A value beyond the half
    range becomes the half infinity (emi seed 302: float(bfloat(2030624.0f)) = 0x7c000000)."""
    if k in (6, 13) and bad[:2] == exp[:2] == b"\0\0":
        bad, exp = bad[2:], exp[2:]
    elif k != 10:
        return False
    b, x = int.from_bytes(bad, "little"), int.from_bytes(exp, "little")
    big = b & 0x7FFF == 0x7C00 and b >> 15 == x >> 15 and 0x477F < x & 0x7FFF <= 0x7F80   # |exp| >= 65536
    return big or abs(_bfloat_of_half_bits(bad) - x) <= 1


def _rtz_of(bad: bytes, exp: bytes) -> bool:
    """True if half `bad` is half `exp` (finite or inf) one step toward zero: the back end
    rounds a half conversion of a min / max / select with an inexact constant toward zero
    (docs/apple-gpu.md §4.1, known-RS1; at -O0 the constant reaches it through memory, which the
    interpreter's APPROX label does not follow, opt seed 1295)."""
    b, x = int.from_bytes(bad, "little"), int.from_bytes(exp, "little")
    return b >> 15 == x >> 15 and (x & 0x7FFF) - (b & 0x7FFF) == 1 and x & 0x7FFF <= 0x7C00


def judge(p: Program, v: Variant, out_dir, runs: int = 3) -> dict:
    """Why variant v's GPU output differs from the base's. verdict: "flaky" (a side differs
    between runs, or the difference is gone), "unsupported" (the interpreter cannot run it),
    "ub" (stage B reports something), "not-equivalent" (the interpreter gives the two sources
    different exact results: a generator or edit defect), "approx" (only bytes the interpreter
    marks approximate differ: the known back-end deviations, docs/apple-gpu.md 4.11),
    "interp-disagrees" (both or neither side equal the interpreter's exact value), "ftz" (the
    wrong side equals the interpreter without flushing fp32 denormals: a back end that folds a
    denormal constant does not flush it, docs/apple-gpu.md, folded constants), "known-bf16"
    (bfloat outputs hold IEEE half bits, docs/apple-gpu.md, float to bfloat), "known-RS1" (half outputs one step toward
    zero, `_rtz_of`), or "miscompile" (one side is wrong on
    bytes the interpreter computes exactly; `wrong` names it). NaNs compare equal (_canon)."""
    fast = v.fast
    outs = {}
    for w in (BASE, v):
        built = build(p, w, out_dir)
        rs = [run(p, w, out_dir, built) for _ in range(runs)]
        if any(r != rs[0] for r in rs):
            return {"verdict": "flaky", "side": w.name}
        outs[w.name] = {k: _canon(k, rs[0][k], fast) for k in outputs(p)}
    diff = {k: [i for i, (x, y) in enumerate(zip(outs["base"][k], outs[v.name][k])) if x != y] for k in outputs(p)}
    diff = {k: x for k, x in diff.items() if x}
    if not diff:
        return {"verdict": "flaky", "side": "both"}
    irs = [_interp(p, BASE, out_dir)]
    if not v.runtime and not v.fast:
        irs.append(_interp(p, v, out_dir))
    for ir in irs:
        if ir.unsupported or not ir.full:
            return {"verdict": "unsupported", "why": ir.unsupported or "not every threadgroup ran"}
        if any(f.kind not in IGNORED for f in ir.findings):
            return {"verdict": "ub", "findings": [(f.tier, f.kind, f.line) for f in ir.findings][:5]}
    exp = {k: _canon(k, irs[0].views[k].data, fast) for k in outputs(p)}
    for ir in irs[1:]:
        for k in outputs(p):
            a, sa, b, sb = exp[k], irs[0].views[k].state, _canon(k, ir.views[k].data, fast), ir.views[k].state
            if any(sa[i] == 1 and sb[i] == 1 and a[i] != b[i] for i in range(len(a))):
                return {"verdict": "not-equivalent", "binding": k}
    exact = {k: [i for i in x if all(ir.views[k].state[i] == 1 for ir in irs)] for k, x in diff.items()}
    exact = {k: x for k, x in exact.items() if x}
    if not exact:
        return {"verdict": "approx", "bytes": sum(map(len, diff.values()))}
    wrong = [s for s in ("base", v.name) if any(outs[s][k][i] != exp[k][i] for k, x in exact.items() for i in x)]
    if len(wrong) != 1:
        return {"verdict": "interp-disagrees", "wrong": wrong}
    bad = outs[wrong[0]]
    elems = sorted({(k, i // ESIZE[k]) for k, x in exact.items() for i in x if bad[k][i] != exp[k][i]})

    def val(src, k, e):
        return src[k][e * ESIZE[k]:(e + 1) * ESIZE[k]].hex()
    noftz = _interp(p, v if wrong[0] == v.name and not (v.runtime or v.fast) else BASE, out_dir, ftz=False)
    if all(bad[k][i] == _canon(k, noftz.views[k].data, fast)[i] for k, x in exact.items() for i in x):
        return {"verdict": "ftz", "wrong": wrong[0], "elements": len(elems)}
    if elems and all(_half_bits_in_bfloat(bad[k][ESIZE[k] * e:ESIZE[k] * (e + 1)],
                                          exp[k][ESIZE[k] * e:ESIZE[k] * (e + 1)], k)
                     for k, e in elems):
        return {"verdict": "known-bf16", "wrong": wrong[0], "elements": len(elems)}
    if elems and all(k == 7 and _rtz_of(bad[7][2 * e:2 * e + 2], exp[7][2 * e:2 * e + 2]) for k, e in elems):
        return {"verdict": "known-RS1", "wrong": wrong[0], "elements": len(elems)}
    return {"verdict": "miscompile", "wrong": wrong[0], "elements": len(elems), "bytes": sum(map(len, exact.values())),
            "exact": {k: [(i, exp[k][i]) for i in x] for k, x in exact.items()},
            "examples": [(k, e, val(exp, k, e), val(outs["base"], k, e), val(outs[v.name], k, e)) for k, e in elems[:6]]}


def reduce_diff(p: Program, v: Variant, out_dir, seconds: float = 900) -> Program:
    """Shrink a program whose variant v is judged a miscompile while the same side stays
    wrong, then try smaller grids. Stops trying after `seconds` (the result is still valid)."""
    import time
    want = judge(p, v, out_dir, runs=1).get("wrong")
    end = time.time() + seconds

    def test(q):
        r = time.time() < end and judge(q, v, out_dir, runs=1)
        return bool(r) and r["verdict"] == "miscompile" and r["wrong"] == want
    q = shrink(p, test)
    if q.more:
        for shape in ((32, 1, 32, 1), (64, 1, 64, 1), (q.tg, 1, q.tg, 1)):
            if shape[0] * shape[1] < q.n and test(reshape(q, shape)):
                return reshape(q, shape)
    return q
