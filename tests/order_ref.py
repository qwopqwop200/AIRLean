"""The happens-before relation between operations of one process as Python decided it before
Lean did (`CmdOrder.verdictFast`, hazardcheck `order`, hazard.lean.ordered): the reference the
Lean rules (lean/AIRLean/CmdOrder.lean, HazardRules.lean) cite. Its last user, airlean/perf.py's
dead writes, asks Lean now."""
from __future__ import annotations

import bisect
from collections import defaultdict

from airlean.hazard.trace import Op, Trace


class Order:
    """Happens-before between operations of one process (generous: see the package docstring;
    CmdOrder.lean states the same rules)."""

    def __init__(self, t: Trace):
        self.t = t
        self._succ = None
        self._reach: dict = {}

    def _build(self):
        t = self.t
        succ = defaultdict(set)
        encs = t.encs
        # fences: an update anywhere in E1 (generous: covers all of E1) -> a wait in E2 after it
        # in the call order or in the queue (E1's command buffer enqueued or committed first:
        # the GPU meets the update first even when the wait was encoded earlier)
        def queued(enc):
            return t.queued(encs.get(enc, {}).get("cb"))
        for (wn, wenc, fence) in t.fence_waits:
            for (un, uenc) in t.fence_updates.get(fence, ()):
                if uenc != wenc and (un < wn or None not in (queued(uenc), queued(wenc))
                                     and queued(uenc) < queued(wenc)):
                    succ[uenc].add(wenc)
        # events: encoders of CB1 encoded before signal(ev, v) -> encoders of CB2 encoded after
        # wait(ev, w) with v >= w. Through one node per (event, signalled value), chained from
        # each value to the next lower one, so a long chain of increasing values (MLX: one
        # event per stream) costs linear, not quadratic, edges; ("ev", event, v) is no encoder
        vals = defaultdict(set)
        for (*_, ev, v) in t.signals + t.host_signals:
            vals[ev].add(v)
        for ev, vs in vals.items():
            vs = sorted(vs)
            for lo, hi in zip(vs, vs[1:]):
                succ[("ev", ev, hi)].add(("ev", ev, lo))
            vals[ev] = vs
        for (sn, scb, ev, v) in t.signals:
            for e in t.cbs.get(scb, {}).get("encs", []):
                if e in encs and encs[e]["n"] < sn:
                    succ[e].add(("ev", ev, v))
        for (wn, wcb, ev, w) in t.waits:
            vs = vals.get(ev) or []
            i = bisect.bisect_left(vs, w)
            if i < len(vs):
                succ[("ev", ev, vs[i])].update(
                    e for e in t.cbs.get(wcb, {}).get("encs", []) if e in encs and encs[e]["n"] > wn)
        self._tracked_edges(succ)
        # host: the program knew CB1 had finished (waitUntilCompleted / it read a final status /
        # a shared event CB1 signalled was seen on the CPU). A command buffer that merely had
        # completed (the recorder's own completion handler ran) is "serialised", not ordered:
        # the program may or may not have synchronised with it (SUSPECT, never DEFINITE).
        done_at = {}
        weak_at = {}
        for cb, c in t.cbs.items():
            if c.get("host") is not None:
                done_at[cb] = c["host"]
            if c.get("complete") is not None:
                weak_at[cb] = c["complete"]
        sig_by_ev = defaultdict(list)
        for sg in t.signals:
            sig_by_ev[sg[2]].append(sg)
        for (hn, ev, v) in t.host_events:
            for (sn, scb, _sev, sv) in sig_by_ev.get(ev, ()):
                if sv <= v and sn < hn:
                    done_at[scb] = min(done_at.get(scb, hn), hn)
        # host steps: each commit and each setSignaledValue:, in call order. Step i is ordered
        # after every command buffer the program knew finished before it (done_at: reaches
        # follows that hop to any later step, not only to the later operation's own commit), and
        # before the encoders of the committed command buffer, its encoded signals and the
        # value a setSignaledValue: sets.
        steps = sorted([(c["commit"], "commit", cb) for cb, c in t.cbs.items()
                        if c.get("commit") is not None]
                       + [(n, "signal", (ev, v)) for n, ev, v in t.host_signals])
        sigs_of = defaultdict(list)
        for (_sn, scb, ev, v) in t.signals:
            sigs_of[scb].append(("ev", ev, v))
        for i, (_n, kind, x) in enumerate(steps):
            if kind == "commit":
                succ[("host", i)].update(e for e in t.cbs[x].get("encs", []) if e in encs)
                succ[("host", i)].update(sigs_of.get(x, ()))
            else:
                succ[("host", i)].add(("ev",) + x)
        self._step_n = [n for n, _k, _x in steps]
        self._last_step = self._latest(succ, [(i, ("host", i)) for i in range(len(steps))])
        self._succ = succ
        self._done_at = done_at
        self._weak_at = weak_at

    def _tracked_edges(self, succ):
        """Two encoders of one queue that bind the same tracked MTLBuffer (uid: object identity;
        ggml's overlapping no-copy views are different objects) are ordered as a whole
        (docs/apple-gpu.md 6, `hazards.tracked_pass_edge`). Every binding counts as a write here
        (generous: more edges); hazardcheck tells read-only bindings apart. Across queues: no
        edge. In the order the GPU runs them: queue order (Trace.queued), then call order inside
        a command buffer; a command buffer committed before an earlier-encoded one runs first."""
        t = self.t
        last: dict = {}                         # (queue, uid) -> encoder of the last binding
        for op in sorted(t.ops, key=lambda o: (t.queued(o.cb) or 0, o.n)):
            c = t.cbs.get(op.cb) or {}
            if not c.get("q") or c.get("commit") is None:
                continue
            for uid in op.bufs:
                if t.untracked(uid):
                    continue
                key = (c["q"], uid)
                w = last.get(key)
                if w is not None and w != op.enc:
                    succ[w].add(op.enc)
                last[key] = op.enc

    def reaches(self, a: Op, b: Op):
        """True: a's encoder is ordered before b by fences / events / host synchronisation /
        tracked-resource dependencies, in any chain of them;
        "weak": only through a command buffer the recorder saw complete (not the program)
        before b's was committed, or before a host step that leads to b;
        False: not ordered."""
        if self._succ is None:
            self._build()
        key = (a.enc, b.enc)
        if key in self._reach:
            return self._reach[key]
        t = self.t
        commit_b = t.cbs.get(b.cb, {}).get("commit")
        seen, stack, ok, first, weak = {a.enc}, [a.enc], False, None, None
        while stack and ok is not True:
            x = stack.pop()
            if x == b.enc and x != a.enc:
                ok = True
                break
            cbx = t.encs.get(x, {}).get("cb") if not isinstance(x, tuple) else None
            if cbx is not None and cbx != b.cb:
                dn = self._done_at.get(cbx)
                if dn is not None:
                    if commit_b is not None and dn < commit_b:
                        ok = True
                        break
                    i = bisect.bisect_right(self._step_n, dn)     # first host step after dn
                    first = i if first is None else min(first, i)
                wn = self._weak_at.get(cbx)
                if wn is not None:
                    if commit_b is not None and wn < commit_b:
                        ok = "weak"
                    i = bisect.bisect_right(self._step_n, wn)
                    weak = i if weak is None else min(weak, i)
            for y in self._succ.get(x, ()):
                if y == b.enc:
                    ok = True
                    break
                if y not in seen:
                    seen.add(y)
                    stack.append(y)
        if ok is not True and first is not None and self._after_step(first, b.enc):
            ok = True
        if ok is False and weak is not None and self._after_step(weak, b.enc):
            ok = "weak"
        self._reach[key] = ok
        return ok

    def _after_step(self, first: int, enc) -> bool:
        """Some host step i >= first reaches encoder enc (the steps are in call order, so the
        program, having passed step `first`, also passed every later one)."""
        return self._last_step.get(enc, -1) >= first

    @staticmethod
    def _latest(succ, sources) -> dict:
        """node -> the largest key of a source (key, node) it is reachable from (or is): one
        pass over the graph, sources in decreasing key order."""
        out: dict = {}
        for k, src in sorted(sources, key=lambda x: x[0], reverse=True):
            if src in out:
                continue
            out[src] = k
            stack = [src]
            while stack:
                for y in succ.get(stack.pop(), ()):
                    if y not in out:
                        out[y] = k
                        stack.append(y)
        return out

    def relation(self, a: Op, b: Op) -> str:
        t = self.t
        if a.enc == b.enc:
            return "same-encoder"
        if a.cb == b.cb:
            return "cross-encoder"
        qa = t.cbs.get(a.cb, {}).get("q")
        qb = t.cbs.get(b.cb, {}).get("q")
        if qa and qb and qa == qb:
            return "cross-command-buffer"
        return "cross-queue"

    def ordered(self, a: Op, b: Op, uid: int) -> tuple:
        """(ordered?, relation, why) for a encoded before b, on buffer uid."""
        t = self.t
        rel = self.relation(a, b)
        if rel == "same-encoder":
            enc = t.encs.get(a.enc)
            if enc is None or enc["kind"] != "compute":
                return True, rel, "blit commands of one encoder"
            if not enc["concurrent"]:
                return True, rel, "serial compute encoder"
            for lst, why in ((enc["buf_barriers"], "memory barrier (buffers scope)"),
                             (enc["res_barriers"].get(uid, ()), "memory barrier on the resource")):
                i = bisect.bisect_right(lst, a.n)
                if i < len(lst) and lst[i] < b.n:
                    return True, rel, why
            other = [x for x in enc["barriers"] if a.n < x[0] < b.n]
            if other:
                return False, "concurrent-encoder-partial-barrier", (
                    "the only memory barriers between them in a concurrent encoder cover textures / "
                    "render targets or other resources, not this buffer")
            return False, "concurrent-encoder", "no buffer barrier between them in a concurrent encoder"
        what = "untracked buffer"
        if not t.untracked(uid):
            if rel != "cross-queue":
                return True, rel, "tracked resource"
            rel, what = "cross-queue-tracked", "tracked buffer"
        r = self.reaches(a, b)
        if r is True:
            return True, rel, "fence / event / host synchronisation"
        where = self.relation(a, b).replace("-", " ")
        if r == "weak":
            return False, rel + "-serialized", (
                f"{what}, {where} without fence, event or host sync "
                f"(the earlier command buffer had completed before the later one was committed, "
                f"so this run was serialised by timing)")
        return False, rel, f"{what}, {where} without fence, event or host sync"
