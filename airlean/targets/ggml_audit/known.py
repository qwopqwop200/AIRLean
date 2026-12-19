"""Known ggml Metal supports_op bugs: signatures that label an audit finding as a rediscovery.
The table below holds the bugs reported upstream; the others come from
`bugdb/<ID>/ggml_known.py` (`KNOWN = [KnownSig(...)]`, airlean/engine/bugdb.py).

A signature matches on the op, the outcome kind, a regular expression over the abort message /
crash location / logs, and an optional predicate over the case (dtype, layout, sizes). Line
numbers are not part of a signature (they move between versions); assertion texts are.
"""
from __future__ import annotations

import re
from collections.abc import Callable
from dataclasses import dataclass

from airlean.engine import bugdb

from .cases import Case, big_layout, is_noncontig, parse_spec
from .classify import Outcome


@dataclass(frozen=True)
class KnownSig:
    id: str
    op: str
    kinds: tuple
    title: str
    upstream: str = ""
    text_re: str = ""                         # searched in detail + location (+ logs)
    when: Callable[[Case], bool] | None = None
    debug_layer: bool | None = None           # None: either
    pos: int = 0                              # place in KNOWN: the first match labels a finding

    def matches(self, o: Outcome, case: Case | None = None, logs: str = "") -> bool:
        case = case or parse_spec(o.spec)
        if case.op != self.op or o.kind not in self.kinds:
            return False
        if self.debug_layer is not None and o.debug_layer != self.debug_layer:
            return False
        if self.text_re and not re.search(self.text_re, f"{o.location} {o.detail} {logs}"):
            return False
        return self.could_match(case)

    def could_match(self, case: Case) -> bool:
        """The case is one this bug can show on (its op and case predicate)."""
        return case.op == self.op and (self.when is None or self.when(case))


# case predicates for signatures, here and in bugdb/<ID>/ggml_known.py
def noncontig(i: int) -> Callable[[Case], bool]:
    return lambda c: len(c.srcs) > i and c.srcs[i] is not None and is_noncontig(c.srcs[i].layout)


def any_noncontig(c: Case) -> bool:
    return any(s is not None and is_noncontig(s.layout) for s in c.srcs)


_ESIZE = {"f32": 4, "f16": 2, "bf16": 2}


def row_stride_bytes(s) -> int | None:
    """nb1 (bytes between consecutive rows) of a float source in its harness layout
    (harness.cpp make_src); None for the transposed and channels-last layouts (rows are not
    unit-stride)."""
    es = _ESIZE.get(s.type)
    if es is None or s.layout in ("t", "cwhn", "cwhnk"):
        return None
    big = big_layout(s.layout)
    if big is not None:                   # bD_N: dim 1 strided by N if D == 1, else compact rows
        return big[2] if big[0] == "b" and big[1] == 1 else s.ne[0] * es
    if s.layout.startswith("pad"):
        p = int(s.layout[3:]) if len(s.layout) > 3 else 3
        return (s.ne[0] + p) * es
    if s.layout == "p12":                 # dims 1 and 2 swapped: rows of dim 1 are ne0*ne2 apart
        return s.ne[0] * s.ne[2] * es
    return s.ne[0] * es                   # c, off, p23, s2


def rows_misaligned(s, align: int) -> bool:
    """More than one row and a row stride that is not a multiple of `align` bytes."""
    nb1 = row_stride_bytes(s)
    return nb1 is not None and s.ne[1] > 1 and nb1 % align != 0


def _solve_tri_tgmem_over_64k(c: Case) -> bool:
    # 8 simdgroups x PAD(n, 32) floats of threadgroup memory; M4 wraps threadgroup addresses at 64 KiB
    a = c.srcs[0]
    return a is not None and (a.ne[0] + 31) // 32 * 32 * 8 * 4 > 65536


def _solve_tri_tgmem_over_32k(c: Case) -> bool:
    # the Metal API limit is 32 KiB: the validation layer asserts in setThreadgroupMemoryLength
    a = c.srcs[0]
    return a is not None and (a.ne[0] + 31) // 32 * 32 * 8 * 4 > 32768


_PUBLIC = (
    KnownSig("SOLVE_TRI", "SOLVE_TRI", ("wrong",),
             "SOLVE_TRI with n > 2048: 32 * n bytes of threadgroup memory exceed 64 KiB, inf/NaN output",
             "llama.cpp issue #32621 / PR #32622 (open); AIRLean-bugs/ggml-metal-solve-tri-threadgroup-memory-over-64k",
             when=_solve_tri_tgmem_over_64k, pos=14),
    KnownSig("SOLVE_TRI", "SOLVE_TRI", ("crash",),
             "SOLVE_TRI with n > 1024: 32 * n bytes of threadgroup memory exceed the 32 KiB API limit "
             "(the validation layer asserts; M4 itself computes correctly up to 64 KiB)",
             "llama.cpp issue #32621 / PR #32622 (open); AIRLean-bugs/ggml-metal-solve-tri-threadgroup-memory-over-64k",
             debug_layer=True, when=_solve_tri_tgmem_over_32k, pos=15),
    KnownSig("DIAG", "DIAG", ("wrong", "stray-write"),
             "kernel_diag_f32 addresses output rows with the source stride nb01: wrong output, writes past dst",
             "ggml-org/llama.cpp PR #34211 (open)", pos=17),
)

KNOWN = tuple(sorted(_PUBLIC + tuple(bugdb.items("ggml_known", "KNOWN")), key=lambda k: k.pos))


def label(o: Outcome, case: Case | None = None, logs: str = "") -> KnownSig | None:
    for k in KNOWN:
        if k.matches(o, case, logs):
            return k
    return None


KNOWN_IDS = tuple(dict.fromkeys(k.id for k in KNOWN))
