"""The interpreter's race search against the Lean-proved access-set check (docs/lean.md,
"Executable access-set check"): a test of the search, used by tests/lean/test_lean.py; AIRLean
does not use it. The race verdicts themselves are Lean's witness replay (airlean-check,
airlean/engine/verify.py).

`checked(run)` logs the accesses one interpreter run records for race detection
(`Machine.rec`) to a table, one line per access, and `accesscheck` (lean/Cmd/AccessCheck.lean:
`AccessSets.safeB`, `crossB`, proved equal to `Safe` and `CrossOK`) reads it. Its summary lists
two kinds of disagreement:
  * a race the interpreter reports (any tier, except those it calls benign) at a word whose
    bytes the Lean check accepts: a wrong race verdict, a false DEFINITE when it is DEFINITE.
    Not for a SUSPECT write/write pair of one threadgroup whose values are the same in a run
    where an atomic returned a value from shared memory (the values may differ in another
    schedule, which the Lean check of this run does not see): counted (`suspect_safe`);
  * a word the Lean check rejects at which the interpreter compared no pair (`_conflict`): a
    missed race, unless the word's record list was full (`max_records_per_word`).
The interpreter is observed from outside: `checked` wraps the Machine methods for one run and
puts them back. Only the first Machine of the run is logged (not the multi-fill re-runs).

Memory: the table streams to a temporary file. A launch logs at most MAX_BYTES byte accesses;
the threadgroups that start after that are not logged, and the races they take part in are
not compared (the summary says so: `partial`). A threadgroup that alone passes
HARD_BYTES stops the log: that launch is not checked.
"""
from __future__ import annotations

import subprocess
import tempfile
import threading
import time
from pathlib import Path

from airlean.dispatch import DEFINITE
from airlean.lean import exe as leanexe

BINARY = leanexe.path("accesscheck")
MAX_BYTES = 1 << 20          # byte accesses logged per launch (accesscheck: ~250 bytes each)
HARD_BYTES = 2 * MAX_BYTES   # past this the launch is not checked
KEPT = 20                    # disagreements kept per launch


class _Log:
    def __init__(self, f):
        self.f, self.m, self.tid = f, None, threading.get_ident()
        self.bytes, self.aborted = 0, False
        self.tgs, self.skipped = set(), set()   # threadgroups logged, not logged
        self.stores, self.names = {}, {}        # id(acc) -> store; store -> (name, sbase)
        self.claims = {}            # ("u", tg, epoch, store, word) | ("d", store, word, tg, tg)
        self.compared = set()       # ("u", tg, epoch, store, word) | ("d", store, word)
        self.capped = set()         # (store, word) whose record list was full

    def store(self, a) -> int:
        """Aliasing views of a device store share one race map: one store id, the first
        view's uid. Threadgroup memory gets a new map at each barrier: its uid."""
        if a.space == 3:
            s = a.uid
        else:
            s = self.stores.setdefault(id(a.acc), a.uid)
        self.names.setdefault(s, (a.name, a.sbase))
        return s

    def access(self, m, a, o, n, write, th, atomic):
        tg = th.tgs.lin
        if self.aborted or tg in self.skipped:
            return
        if tg not in self.tgs:
            if self.bytes >= MAX_BYTES:
                self.skipped.add(tg)
                return
            self.tgs.add(tg)
        self.bytes += n
        if self.bytes > HARD_BYTES:
            self.aborted = True
            return
        s = self.store(a)
        kind = ("a" if write else "l") if atomic else "w" if write else "r"
        val = bytes(a.data[o:o + n]).hex() if kind == "w" else "-"
        self.f.write(f"{tg} {th.tgs.epoch} {a.space} {s} {o} {n} {kind} {val} {th.tidx}\n")
        cap = m.opt.max_records_per_word
        for w in range(o >> 2, ((o + n - 1) >> 2) + 1):
            ent = a.acc.get(w)
            if ent is not None and len(ent) >= cap:
                self.capped.add((s, w))

    def claim(self, key, tier, line, a, w, early=False):
        if key not in self.claims:
            self.claims[key] = (tier, line, a.name, w * 4 - a.sbase, early and tier != DEFINITE)

    def where(self, s, w) -> str:
        name, sbase = self.names.get(s, (f"store {s}", 0))
        return f"{name} offset {w * 4 - sbase}"

    def check(self, path: Path) -> dict:
        """Run accesscheck on the table and compare: the summary."""
        out = {"bytes": self.bytes, "partial": bool(self.skipped), "disagree": [], "count": 0,
               "suspect_safe": 0}
        if self.aborted:
            out["skipped"] = f"a threadgroup made more than {HARD_BYTES} byte accesses"
            return out
        if not self.bytes:
            return out
        t0 = time.time()
        unsafe, dep = set(), set()
        with subprocess.Popen([str(BINARY), str(path)], stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE, text=True) as p:
            for line in p.stdout:
                t = line.split()
                if t[0] == "u":
                    unsafe.add((int(t[1]), int(t[2]), int(t[3]), int(t[4]) >> 2))
                elif t[0] == "d":
                    dep.add((int(t[1]), int(t[2]) >> 2))
            err = p.stderr.read()
        out["seconds"], out["flagged"] = time.time() - t0, len(unsafe) + len(dep)
        if p.returncode:
            out["error"] = f"accesscheck exited {p.returncode}: {err.strip()[-300:]}"
            return out
        bad = []
        for key, (tier, line, name, off, early) in self.claims.items():
            if key[0] == "u":
                if key[1] not in self.tgs or key[1:] in unsafe:
                    continue
                if early:
                    out["suspect_safe"] += 1
                else:
                    bad.append(f"the interpreter reports a {tier} race at line {line} on {name} "
                               f"offset {off} (threadgroup {key[1]}, barrier interval {key[2]}) "
                               f"that AccessSets.Safe accepts")
            elif key[3] in self.tgs and key[4] in self.tgs and key[1:3] not in dep:
                bad.append(f"the interpreter reports a {tier} race at line {line} on {name} "
                           f"offset {off} between threadgroups {key[3]} and {key[4]} that "
                           f"AccessSets.CrossOK accepts")
        for tg, ep, s, w in unsafe:
            if ("u", tg, ep, s, w) not in self.compared and (s, w) not in self.capped:
                bad.append(f"AccessSets.Safe fails on {self.where(s, w)} in threadgroup {tg}, "
                           f"barrier interval {ep}, where the interpreter compared no pair")
        for s, w in dep:
            if ("d", s, w) not in self.compared and (s, w) not in self.capped:
                bad.append(f"AccessSets.CrossOK fails on {self.where(s, w)} across threadgroups, "
                           f"where the interpreter compared no pair")
        out["count"], out["disagree"] = len(bad), sorted(bad)[:KEPT]
        return out


def _wrappers(log: _Log, orig: dict) -> dict:
    from sem_ref.machine import _SAME_AREAD

    def setup(m):
        if log.m is None and threading.get_ident() == log.tid:
            log.m = m
        return orig["setup"](m)

    def rec(m, a, o, n, write, th, line, taint, atomic=False, sh=None):
        if m is log.m and a.acc is not None:
            log.access(m, a, o, n, write, th, atomic)
        return orig["rec"](m, a, o, n, write, th, line, taint, atomic, sh)

    def conflict(m, a, w, r, th, epoch, *rest):
        if m is log.m:
            if r[0].tgs is not th.tgs:
                log.compared.add(("d", log.store(a), w))
            elif r[1] == epoch:
                log.compared.add(("u", th.tgs.lin, epoch, log.store(a), w))
        return orig["_conflict"](m, a, w, r, th, epoch, *rest)

    def race(m, tier, msg, a, w, r, th, write, atomic, line, extra=None, sh=None):
        if m is log.m and not (extra or {}).get("benign"):
            t, u = th.tgs, r[0].tgs
            if t is not u:
                log.claim(("d", log.store(a), w, t.lin, u.lin), tier, line, a, w)
            elif r[1] == t.epoch:       # not the strict_memflags report across a barrier
                log.claim(("u", t.lin, t.epoch, log.store(a), w), tier, line, a, w,
                          write and r[4] and not atomic and not r[5])
        return orig["_race"](m, tier, msg, a, w, r, th, write, atomic, line, extra, sh)

    def flush_ww(m, tgs):
        # the deferred write/write races: one add_finding per pending line of a word, in
        # order; the benign ones (every writer's last value the same) are not claims, and
        # the same last values of a run whose values may depend on the schedule are SUSPECT
        # for a reason the Lean check does not see (counted like the early ones)
        if m is not log.m or not tgs.pending_ww:
            return orig["flush_ww"](m, tgs)
        items = [(a, w, epoch) for a, w, epoch, kws in tgs.pending_ww.values() for _ in kws]
        calls, add = [], m.add_finding
        m.add_finding = lambda *x, **k: (calls.append((x, k)), add(*x, **k))[1]
        try:
            orig["flush_ww"](m, tgs)
        finally:
            del m.add_finding
        for (a, w, epoch), ((_kind, tier, line, msg), k) in zip(items, calls):
            if not k["details"].get("benign"):
                log.claim(("u", tgs.lin, epoch, log.store(a), w), tier, line, a, w,
                          msg.endswith(_SAME_AREAD))

    return {"setup": setup, "rec": rec, "_conflict": conflict, "_race": race,
            "flush_ww": flush_ww}


def checked(run):
    """Call run() (one interpreter analysis of a launch) with the access log on; return its
    result and the Lean check's summary (`_Log.check`)."""
    from sem_ref.machine import Machine
    with tempfile.TemporaryDirectory(prefix="airlean-lean-") as tmp:
        path = Path(tmp) / "table"
        with open(path, "w") as f:
            log = _Log(f)
            orig = {k: getattr(Machine, k) for k in ("setup", "rec", "_conflict", "_race",
                                                     "flush_ww")}
            for k, fn in _wrappers(log, orig).items():
                setattr(Machine, k, fn)
            try:
                res = run()
            finally:
                for k, fn in orig.items():
                    setattr(Machine, k, fn)
        return res, log.check(path)

