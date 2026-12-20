"""Satisfiability of the symbolic engine's queries (stage C), without z3.

A query is the path condition (a stack of Booleans, `push`/`pop`) and one more Boolean
(`check`). It is decided one of two ways, both exact:

* **Enumeration.** The rows of input values that satisfy the stack are kept per level (a level
  queried, or pushed with the rows of a query on it): extend() joins them with the values of
  the inputs a level's constraints add and keeps the rows where the constraints hold
  (`bv.columns`, numpy). An input ranges, per row, over the values its conjuncts `v == e`,
  `v <= e`, `v < e` (and their mirrors) allow when e is over inputs already joined, else over
  0 .. var.hi (the thread ids' bounds, 0/1 for a Boolean, a narrowed size's bits): so a size
  that an equation defines, or a thread id below a symbolic threadgroup count, adds one value
  or its range per row instead of a product. While a join evaluates at most ENUM_LIMIT rows
  times nodes this decides every query on the level: the thread ids of a launch with the few
  small inputs beside them, and in size mode the host sizes too, are most queries. A model
  is a row.
* **symbcheck** (`airlean-bin symbcheck`, lean/Cmd/SymbCheck.lean) for the rest: Lean bit-blasts the
  conjunction with `bv_decide`'s bit-blaster, CaDiCaL (shipped with Lean) solves it under a
  conflict limit, an unsatisfiable answer is checked by Lean's verified LRAT checker, and a
  model is evaluated by Lean, and here again (`bv.value`) before it is used.

Work is counted deterministically, in estimated nanoseconds of CPU: ROW_WORK per row and node
evaluated, and per symbcheck query QUERY_WORK plus CLAUSE_WORK per clause of its CNF (symbcheck
reports the size: bit-blasting, CaDiCaL and the LRAT check all grow with it), plus
CONFLICT_WORK per conflict allowed when the limit stopped it; it does not depend on the
machine's load.
"""
from __future__ import annotations

import numpy as np

from airlean.errors import ToolError

from . import bv

ENUM_LIMIT = 1 << 26        # rows times nodes one join may evaluate (inputs' values joined)
ROWS_CAP = 1 << 26          # bytes of rows one join may make, and all levels keep together
CHUNK = 1 << 16             # rows evaluated at a time
CONFLICTS = 50_000          # CaDiCaL's conflict limit per query (a few seconds)
ROW_WORK = 2
QUERY_WORK = 5_000_000      # a symbcheck query: CaDiCaL's start, files
CLAUSE_WORK = 1_000         # per clause of its CNF: bit-blasting, CaDiCaL, the LRAT check
CONFLICT_WORK = 100_000     # an `unknown` answer used every conflict it was allowed

_U = np.uint64


def _clauses(ans):
    """The CNF size symbcheck reports in its answer (0 if none)."""
    i = ans.rfind(" clauses=")
    return int(ans[i + 9:].split()[0]) if i >= 0 else 0


class Rows:
    """Input values: cols maps each var to an array of n values (the smallest unsigned type
    its width fits: _dtype)."""
    __slots__ = ("cols", "n")

    def __init__(self, cols, n):
        self.cols, self.n = cols, n

    def size(self):
        """Bytes."""
        return sum(a.nbytes for a in self.cols.values())


def _dtype(v):
    return np.uint8 if v.w <= 8 else np.uint16 if v.w <= 16 else \
        np.uint32 if v.w <= 32 else _U


def _dom(v):
    return (v.hi if v.hi is not None else bv.mask(v.w)) + 1


def conjuncts(c):
    """The conjuncts of Boolean c (nested `and`s flattened)."""
    out, stack = [], [c]
    while stack:
        t = stack.pop()
        if t.op == "and" and t.w == 1:
            stack.extend(reversed(t.a))
        else:
            out.append(t)
    return out


def _bound(k, v):
    """(kind, e) when conjunct k bounds input v (or its zero extension) by a term e that does
    not read v: kind "eq" (v == e), "hi" (v <= e), "hi<" (v < e), "lo" (e <= v) or "lo<"
    (e < v); else None."""
    neg = k.op == "not"
    if neg:
        k = k.a[0]
    if k.op not in ("eq", "ult", "ule") or (neg and k.op == "eq"):
        return None
    x, y = k.a
    if (x is v or x.op == "zext" and x.a[0] is v) and v not in bv.free_vars(y):
        side, e = "hi", y
    elif (y is v or y.op == "zext" and y.a[0] is v) and v not in bv.free_vars(x):
        side, e = "lo", x
    else:
        return None
    if k.op == "eq":
        return "eq", e
    strict = k.op == "ult"
    if neg:         # not (v < e) is e <= v, not (v <= e) is e < v
        side, strict = ("lo" if side == "hi" else "hi"), not strict
    return side + ("<" if strict else ""), e


def bounds(v, ks, cols, n):
    """(lo, span, ok, used, work): per row, v ranges over lo .. lo + span where ok (no value
    where not), by the conjuncts of ks (used) that bound it by terms cols can evaluate, within
    its domain 0 .. var.hi."""
    lo = np.zeros(n, _U)
    hi = np.full(n, _dom(v) - 1, _U)
    ok = np.ones(n, bool)
    used, es, kinds = [], [], []
    for k in ks:
        b = _bound(k, v)
        if b is not None and bv.free_vars(b[1]) <= cols.keys():
            used.append(k)
            kinds.append(b[0])
            es.append(b[1])
    work = 0
    if es:
        nodes = bv.topo(es)
        work = ROW_WORK * n * len(nodes)
        for kind, b, e in zip(kinds, es, _columns(es, cols, n, nodes)):
            if kind in ("hi", "eq"):
                hi = np.minimum(hi, e)
            if kind in ("lo", "eq"):
                lo = np.maximum(lo, e)
            if kind == "hi<":
                ok &= e != 0
                hi = np.minimum(hi, e - _U(1))
            if kind == "lo<":
                ok &= e != _U(bv.mask(b.w))
                lo = np.maximum(lo, e + _U(1))
    ok &= lo <= hi
    return lo, hi - lo, ok, used, work


def _columns(es, cols, n, nodes):
    """bv.columns of es, CHUNK rows at a time (its temporaries stay small)."""
    if n <= CHUNK:
        return bv.columns(es, cols, n, nodes)
    parts = [bv.columns(es, {v: a[i:i + CHUNK] for v, a in cols.items()}, min(CHUNK, n - i),
                        nodes) for i in range(0, n, CHUNK)]
    return [np.concatenate([p[k] for p in parts]) for k in range(len(es))]


def _filter(cols, n, ks, budget):
    """(cols, n, work) keeping the rows where every conjunct of ks holds; None if that is
    more work than budget."""
    conj = bv.And(*ks)
    nodes = bv.topo([conj])
    work = ROW_WORK * n * len(nodes)
    if work > budget:
        return None
    keep = _columns([conj], cols, n, nodes)[0] != 0
    if keep.all():
        return cols, n, work
    return {v: a[keep] for v, a in cols.items()}, int(np.count_nonzero(keep)), work


def extend(rows, c):
    """(rows of `rows` joined with the inputs c adds, filtered by c, work), or (None, work)
    when that evaluates more than ENUM_LIMIT rows times nodes, makes more than ROWS_CAP bytes
    of rows or c is wider than 64 bits, (None, None) when an input has too many values and no
    upper bound in c.

    Exact: each input c adds ranges, per row, over its values that c's conjuncts allow when
    they compare it (==, <=, <, unsigned) with terms of the inputs already joined (its whole
    domain 0 .. var.hi otherwise); a conjunct is applied as soon as its inputs are joined.
    The input with the fewest values is joined first (ties: by name), but one that lets a
    conjunct be applied goes before, and one that an equation will define once the inputs of
    its other side are joined waits for them."""
    cols, n = dict(rows.cols), rows.n
    todo = conjuncts(c)
    new = sorted(bv.free_vars(c) - cols.keys(), key=lambda v: str(v.p))
    for v in new:
        if _dom(v) >= ENUM_LIMIT and not any(
                (_bound(k, v) or ("",))[0] in ("eq", "hi", "hi<") for k in todo):
            return None, None
    work, budget = 0, ROW_WORK * ENUM_LIMIT
    try:
        while True:
            ready = [k for k in todo if bv.free_vars(k) <= cols.keys()]
            if ready:
                todo = [k for k in todo if not bv.free_vars(k) <= cols.keys()]
                f = _filter(cols, n, ready, budget - work)
                if f is None:
                    return None, work
                cols, n, w = f
                work += w
            if not new:
                return Rows(cols, n), work
            best = None
            for v in new:
                lo, span, ok, used, w = bounds(v, todo, cols, n)
                work += w
                if work > budget:
                    return None, work
                if ok.any() and int(span[ok].max()) >= ENUM_LIMIT:
                    continue
                cnt = np.where(ok, span + _U(1), _U(0)).astype(np.int64)
                # an input an equation will define (v == e, e not joined yet) waits; one
                # that lets a conjunct be applied goes first
                ids = {u.id for u in used}
                rest = [k for k in todo if k.id not in ids]
                later = int(span[ok].max(initial=0)) > 0 and any(
                    (_bound(k, v) or ("",))[0] == "eq" for k in rest)
                known = cols.keys() | {v}
                key = (later, not any(bv.free_vars(k) <= known for k in rest), int(cnt.sum()))
                if best is None or key < best[0]:
                    best = (key, v, lo, cnt, used)
            if best is None:
                return None, work
            (_, _, total), v, lo, cnt, used = best
            ids = {u.id for u in used}
            todo = [k for k in todo if k.id not in ids]
            # the rest is evaluated at least once on these rows; they fit in memory
            row = sum(a.itemsize for a in cols.values()) + np.dtype(_dtype(v)).itemsize
            if (work + ROW_WORK * total * len(bv.topo(todo)) > budget
                    or total * row > ROWS_CAP):
                return None, work
            # row i of the join is source row idx[i] with v = lo + (i - start of its run)
            idx = np.repeat(np.arange(n, dtype=np.int32 if n < 1 << 31 else np.int64), cnt)
            vals = np.arange(total, dtype=_U)
            vals += (lo - (np.cumsum(cnt) - cnt).astype(_U))[idx]     # wraps back into range
            cols = {u: a[idx] for u, a in cols.items()}
            cols[v] = vals.astype(_dtype(v), copy=False)
            del idx, vals
            n = total
            new = [u for u in new if u is not v]
    except bv.TooWide:
        return None, work


class Solver:
    """A stack of Boolean constraints and satisfiability queries on it."""

    def __init__(self, conflicts=CONFLICTS, run=None):
        self.cs = []                    # the constraints, bottom first
        self.rows = [Rows({}, 1)]       # per level (0: no constraint): Rows, None (not
                                        # computed or not kept) or False (cannot enumerate)
        self.tried = {}                 # check()ed term id -> Rows on the top level
        self.kept = 0
        self.conflicts = conflicts
        self.run = run                  # symbcheck: list of queries -> answer lines
        self.work = 0
        self.stats = {"enumerated": 0, "symbcheck": 0}

    def push(self, c):
        r = self.tried.get(c.id)
        self.tried = {}
        self.cs.append(c)
        if r is not None and self.kept + r.size() <= ROWS_CAP:
            self.kept += r.size()
            self.rows.append(r)
        else:
            self.rows.append(None)

    def pop(self, k=1):
        for _ in range(k):
            self.cs.pop()
            r = self.rows.pop()
            if r:
                self.kept -= r.size()
        self.tried = {}

    def _rows(self, i):
        """Rows of level i (None: cannot enumerate), joined from the nearest level below
        with rows in one extend() (it orders the inputs of all those levels together). A
        level that cannot be enumerated stays so for the levels above it, unless an input
        had no bound yet (a size whose bound a later level gives): then a later level tries."""
        r = self.rows[i]
        if r is not None:
            return r or None
        j = i - 1
        while self.rows[j] is None:
            j -= 1
        r = False
        if self.rows[j] is not False:
            r, work = extend(self.rows[j], bv.And(*self.cs[j:i]))
            if work is None:
                return None
            self.work += work
        if r is None or r is False:
            self.rows[i] = False
            return None
        if self.kept + r.size() <= ROWS_CAP:
            self.kept += r.size()
            self.rows[i] = r
        return r

    def check(self, extra=None):
        """('sat', model) / ('unsat', None) / ('unknown', None) for the stack and extra (a
        Boolean or None); a model maps vars to ints (a var it lacks is 0)."""
        rows = self._rows(len(self.rows) - 1)
        if rows is not None:
            r = rows
            if extra is not None:
                r, work = extend(rows, extra)
                self.work += work or 0
                if r is not None and len(self.tried) < 2 and r.size() <= ROWS_CAP >> 4:
                    self.tried[extra.id] = r
            if r is not None:
                self.stats["enumerated"] += 1
                if not r.n:
                    return "unsat", None
                return "sat", {v: int(a[0]) for v, a in r.cols.items()}
        return self.symbcheck(self.cs + ([] if extra is None else [extra]))

    def symbcheck(self, cs):
        self.stats["symbcheck"] += 1
        names = {}
        q = bv.to_query(cs, names)
        ans, = self.run([q], self.conflicts)
        verdict = ans.split()[0]
        self.work += QUERY_WORK + CLAUSE_WORK * _clauses(ans)
        if verdict == "valid":
            return "unsat", None
        if verdict == "invalid":
            m = bv.model(ans, names)
            if bv.value(bv.And(*cs), m) != 1:
                raise ToolError(f"tool bug, please report: symbcheck's model does not satisfy "
                                f"the query: {ans[:300]}")
            return "sat", m
        if verdict == "unknown":
            self.work += CONFLICT_WORK * self.conflicts
            return "unknown", None
        raise ToolError(f"tool bug, please report: symbcheck rejects a query of the symbolic "
                        f"engine: {ans[:300]}")
