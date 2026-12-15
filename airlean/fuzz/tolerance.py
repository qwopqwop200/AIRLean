"""Tolerance policy and comparators.

Policy (see module docstrings of ops.py for per-op error models):

* Every float comparison is against a float64 reference computed from the *same* (dtype-rounded)
  input values.  A per-element bound B_i is derived from an error model of the operation that
  holds for ANY reasonable implementation (any summation order, any accumulation precision at
  least as wide as the input dtype, precise-mode Metal transcendentals):
      elementwise:   B = k_ulp*ulp(ref) + c_cond*u*|x f'(x)| + c_abs*u*S
      sums/dots:     B = (n+k)*u_acc*sum|terms| + k_ulp*ulp(ref)
      normalisation: see ops.py (variance with condition number etc.)
  plus a flush allowance: float32/bfloat16 subnormals are flushed by Apple GPUs (measured), so
  |err| <= min_normal is always tolerated for those dtypes, and a second reference with flushed
  subnormal inputs is accepted as an alternative.
* ratio = |got-ref| / B.  ratio <= 1 passes.  A mismatch is a *candidate* only if ratio >= MARGIN
  (10) or it is a special-value / index / exact mismatch.
* Special values are compared exactly: NaN vs number, inf vs finite (unless overflow is within
  the bound), sign of inf.  The sign of zero is ignored unless the op guarantees it.
"""
from __future__ import annotations

from dataclasses import asdict, dataclass, field
from typing import Optional

import numpy as np

from . import dtypes as D

MARGIN = 10.0

# mismatch kinds that are hard (no tolerance involved); 'tie' and 'semantics' are soft: semantic
# choices the library may legitimately make (triage.soft)
HARD_KINDS = {"special", "index", "exact", "unwritten", "shape", "dtype", "crash", "invalid"}


@dataclass
class Mismatch:
    kind: str                 # value | special | index | tie | exact | unwritten | shape | dtype | crash | invalid | semantics
    ratio: float = float("inf")
    n_bad: int = 0
    n_total: int = 0
    where: Optional[list] = None   # index of worst element
    got: object = None
    exp: object = None
    bound: Optional[float] = None
    out: int = 0              # which output
    note: str = ""
    sample: list = field(default_factory=list)   # a few (index, got, exp) triples

    def is_candidate(self) -> bool:
        if self.kind in HARD_KINDS:
            return True
        if self.kind == "value":
            return self.ratio >= MARGIN
        return False

    def to_dict(self):
        d = asdict(self)
        for k in ("got", "exp", "bound", "ratio"):
            v = d[k]
            if isinstance(v, (np.generic,)):
                d[k] = v.item()
            if isinstance(d[k], float) and not np.isfinite(d[k]):
                d[k] = repr(d[k])
        d["sample"] = [[list(map(int, s[0])), _py(s[1]), _py(s[2])] + ([_py(s[3])] if len(s) > 3 else [])
                       for s in self.sample]
        return d


def _py(v):
    if isinstance(v, dict):
        return {k: ([_py(t) for t in x] if isinstance(x, list) else _py(x)) for k, x in v.items()}
    if isinstance(v, np.generic):
        v = v.item()
    if isinstance(v, complex):
        return [_py(v.real), _py(v.imag)]
    if isinstance(v, float) and not np.isfinite(v):
        return repr(v)
    return v


def flush_slack(d: str) -> float:
    if d in ("float32", "bfloat16"):
        return D.min_normal(d)
    if d == "float16":
        return D.min_subnormal(d)
    return 0.0


def _bound(bound, shape, d):
    """The bound as a float64 array of `shape`, NaN read as no bound, plus the flush allowance."""
    b = np.broadcast_to(np.asarray(bound, dtype=np.float64), shape)
    return np.where(np.isfinite(b), b, np.inf) + flush_slack(d)


def _ratios(got, ref, bound, d, signed_zero=False):
    """Per-element ratio array; inf marks special mismatch. `bound` from _bound."""
    if np.iscomplexobj(got) or np.iscomplexobj(ref):
        return _complex_ratios(got, ref, bound)
    got = np.asarray(got, dtype=np.float64)
    ref = np.asarray(ref, dtype=np.float64)
    gn, rn = np.isnan(got), np.isnan(ref)
    gi, ri = np.isinf(got), np.isinf(ref)
    special = np.zeros(ref.shape, bool)
    special |= gn != rn
    # reference is a true infinity: must match exactly
    special |= ri & ~(gi & (np.sign(got) == np.sign(ref)))
    # got inf, ref finite: ok only if overflow within the bound
    mf = D.max_finite(d)
    fin = ~rn & ~ri
    gi_ok = gi & fin & (np.sign(got) == np.sign(ref)) & (np.abs(ref) + bound >= mf)
    special |= gi & fin & ~gi_ok
    both = fin & ~gn & ~gi
    with np.errstate(invalid="ignore", over="ignore"):
        err = np.abs(got - ref)
        rr = np.where(both, err / bound, 0.0)
    rr = np.where(np.isnan(rr), np.inf, rr)
    r = np.where(both, rr, 0.0)
    if signed_zero:
        z = both & (ref == 0) & (got == 0) & (np.signbit(got) != np.signbit(ref))
        special |= z
    r[special] = np.inf
    return r, special


def _complex_ratios(got, ref, bound):
    """_ratios of complex values: |got - ref| / bound; a non-finite component on one side only
    is a special mismatch."""
    got = np.asarray(got, np.complex128)
    ref = np.asarray(ref, np.complex128)
    gbad = ~np.isfinite(got.real) | ~np.isfinite(got.imag)
    rbad = ~np.isfinite(ref.real) | ~np.isfinite(ref.imag)
    sp = gbad != rbad
    with np.errstate(invalid="ignore", over="ignore"):
        r = np.where(~gbad & ~rbad, np.abs(got - ref) / bound, 0.0)
    r = np.where(np.isnan(r), np.inf, r)
    r[sp] = np.inf
    return r, sp


def cmp_float(got, ref, bound, d, *, alts=(), signed_zero=False, out=0, note="", loose=None) -> list:
    """Compare float (or complex) outputs. `alts`: list of (ref_alt, bound_alt) accepted
    alternatives. `loose`: boolean mask of elements whose value is order-dependent (e.g.
    intermediate overflow possible in some summation orders); anything is accepted there.
    A mismatch reports, per element, the accepted reference closest to the output and its bound
    (flush allowance included): ratio = |got - exp| / bound."""
    got = np.asarray(got)
    ref = np.asarray(ref)
    if got.shape != ref.shape:
        return [Mismatch("shape", note=f"got shape {got.shape} expected {ref.shape}", out=out)]
    eb = _bound(bound, ref.shape, d)
    r, sp = _ratios(got, ref, eb, d, signed_zero)
    for ra, ba in alts:
        ra = np.broadcast_to(np.asarray(ra), ref.shape)
        b2 = _bound(ba, ref.shape, d)
        r2, sp2 = _ratios(got, ra, b2, d, signed_zero)
        better = r2 < r
        if better.any():
            r, sp = np.where(better, r2, r), np.where(better, sp2, sp)
            ref, eb = np.where(better, ra, ref), np.where(better, b2, eb)
    if loose is not None:
        lm = np.broadcast_to(np.asarray(loose, bool), r.shape)
        r = np.where(lm, 0.0, r)
        sp = sp & ~lm
    return _summ(r, sp, got, ref, eb, out, note)


def _summ(r, sp, got, ref, bound, out, note):
    if r.size == 0:
        return []
    bad = r > 1.0
    nb = int(bad.sum())
    if nb == 0:
        return []
    flat = int(np.argmax(r))
    idx = np.unravel_index(flat, r.shape)
    b = np.broadcast_to(np.asarray(bound, dtype=np.float64), r.shape)
    kind = "special" if bool(sp.any()) else "value"
    if kind == "special":
        sflat = int(np.flatnonzero(sp.reshape(-1))[0])
        idx = np.unravel_index(sflat, r.shape)
    samp = []
    order = np.flatnonzero(bad.reshape(-1))
    # worst element first, then the first few bad ones
    for f in [flat] + [int(v) for v in order[:5] if int(v) != flat]:
        i = np.unravel_index(int(f), r.shape)
        samp.append((i, got[i], ref[i], float(b[i])))
    return [Mismatch(kind, ratio=float(r[idx]), n_bad=nb, n_total=int(r.size), where=[int(v) for v in idx],
                     got=got[idx], exp=ref[idx], bound=float(b[idx]), out=out, note=note, sample=samp)]


def ftz(a, d):
    """Flush subnormals of dtype d to zero (Apple GPUs flush float32/bfloat16 subnormals)."""
    a = np.asarray(a, dtype=np.float64)
    if d in ("float32", "bfloat16"):
        a = np.where(np.abs(a) < D.min_normal(d), 0.0, a)
    return a


def cmp_exact(got, ref, *, out=0, note="", kind="exact", nan_eq=True, signed_zero=False, d=None) -> list:
    """Exact comparison. For float dtypes d in (float32, bfloat16), subnormals compare equal to 0."""
    got = np.asarray(got)
    ref = np.asarray(ref)
    if got.shape != ref.shape:
        return [Mismatch("shape", note=f"got shape {got.shape} expected {ref.shape}", out=out)]
    if got.dtype.kind == "f" or ref.dtype.kind == "f":
        g = ftz(got, d)
        e = ftz(ref, d)
        eq = (g == e) | (np.isnan(g) & np.isnan(e) & nan_eq)
        if signed_zero:
            eq &= ~((g == 0) & (e == 0) & (np.signbit(g) != np.signbit(e)))
    else:
        eq = got.astype(object) == ref.astype(object) if got.dtype != ref.dtype else got == ref
        eq = np.asarray(eq, dtype=bool)
    bad = ~eq
    nb = int(bad.sum())
    if nb == 0:
        return []
    f = int(np.flatnonzero(bad.reshape(-1))[0])
    idx = np.unravel_index(f, bad.shape)
    samp = [(np.unravel_index(int(i), bad.shape), got[np.unravel_index(int(i), bad.shape)],
             ref[np.unravel_index(int(i), bad.shape)]) for i in np.flatnonzero(bad.reshape(-1))[:5]]
    return [Mismatch(kind, n_bad=nb, n_total=int(bad.size), where=[int(v) for v in idx], got=got[idx],
                     exp=ref[idx], out=out, note=note, sample=samp)]


def check_unwritten(got, sent_dtype, ref, out=0) -> list:
    """Elements still holding the prefilled sentinel (floats: NaN with a distinctive payload,
    compared bitwise; ints: a fixed value) where the reference is not that value."""
    from .backends import sentinel_bits_match, sentinel_value
    g = np.asarray(got)
    m = sentinel_bits_match(g, sent_dtype)
    if g.dtype.kind != "f":
        m = m & ~(np.asarray(ref) == sentinel_value(sent_dtype))
    nb = int(m.sum())
    if nb == 0:
        return []
    f = int(np.flatnonzero(m.reshape(-1))[0])
    idx = np.unravel_index(f, m.shape)
    return [Mismatch("unwritten", n_bad=nb, n_total=int(m.size), where=[int(v) for v in idx], got=g[idx],
                     exp=np.asarray(ref)[idx], out=out, note="output element still holds the sentinel prefill")]


def worst(ms: list) -> Optional[Mismatch]:
    if not ms:
        return None
    order = {"crash": 0, "unwritten": 1, "shape": 2, "dtype": 2, "special": 3, "index": 4, "exact": 4,
             "invalid": 4, "value": 5, "tie": 6, "semantics": 7}
    return sorted(ms, key=lambda m: (order.get(m.kind, 9), -m.ratio if m.ratio == m.ratio else 0))[0]


