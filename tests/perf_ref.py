"""The interpreter's performance-facts run, the reference of the Lean finder's
(`leaneval` with the case key `access.simd`, lean/AIRLean/Sem/PerfFacts.lean): before the move
to Lean, `airlean perf` ran every threadgroup of a launch in tests/sem_ref with these machines.
`setup_machine` sets a launch up as the Lean case does (`tracked`: the allocations an access-set
run records); `access_machine` records the access sets (also tests/hazard_ref.py's reference of
hazard.access.run_access); `perf_machine` also groups each SIMD group's plain loads and stores
and folds them into per-line counts (`_simd_accesses`); `run_interpreter` runs a launch.
`dead_writes_ref` and `noop_ref` are the dead and no-op write rules `airlean perf` ran in Python
before Lean decided them (hazardcheck `perf_dead`, `perf_noop`, lean/AIRLean/Access/PerfWrites.lean)."""
from __future__ import annotations

from airlean.dispatch import Dispatch

FACT_MAX_ACCESSES = 1 << 18     # lane accesses kept per threadgroup (memory); more: not grouped
SEGMENT = 64                    # bytes (docs/apple-gpu.md 11: device time follows 64-byte segments)
BANKS = 32                      # threadgroup words (every lane on one word mod 32: 4.5x on M4)
_PM: dict = {}
_SETUP: dict = {}


def perf_machine():
    """The access-set machine (hazard.access) that also groups each SIMD group's plain loads and
    stores: per threadgroup, SIMD group, barrier epoch, IR line and direction, every lane's
    accesses in order. When all lanes that made such accesses made the same number, the k-th
    of every lane is one SIMD access (execution is not lock-step, so this is how the lanes of
    one instruction are found again). Counts per (space, line, direction) in `pf_lines`:
    [SIMD accesses, lanes, 64-byte segments, their minimum, same word mod 32, most distinct
    words on one word mod 32, groups not formed, unshared segments (_simd_accesses)]."""
    if "M" in _PM:
        return _PM["M"]

    class PerfMachine(access_machine()):
        pf = None

        def hz_arm(self):
            super().hz_arm()
            self.pf, self.pf_lines, self.pf_dropped = {}, {}, 0

        def rec(self, a, o, n, write, th, line, taint, atomic=False, sh=None):
            pf = self.pf
            if pf is not None and not atomic and (a.space == 1 or a.space == 3):
                g = pf.get(th.tgs.lin)
                if g is None:
                    g = pf[th.tgs.lin] = [0, {}]
                g[0] += 1
                if g[0] <= FACT_MAX_ACCESSES:
                    k = (th.sg, th.tgs.epoch, line, write)
                    lanes = g[1].get(k)
                    if lanes is None:
                        lanes = g[1][k] = {}
                    x = (a.space, a.uid, o + a.abase - a.sbase, n, taint)
                    lst = lanes.get(th.lane)
                    if lst is None:
                        lanes[th.lane] = [x]
                    else:
                        lst.append(x)
            return super().rec(a, o, n, write, th, line, taint, atomic, sh)

        def run_tg(self, tgs, threads, ready=None):
            done = super().run_tg(tgs, threads, ready)
            g = self.pf.pop(tgs.lin, None) if done and self.pf is not None else None
            if g is not None:
                if g[0] > FACT_MAX_ACCESSES:
                    self.pf_dropped += 1
                else:
                    _simd_accesses(g[1], self.pf_lines)
            return done

    _PM["M"] = PerfMachine
    return PerfMachine


def setup_machine():
    """The interpreter's machine under `access_machine` (the tests' reference of the Lean
    access-set run, which sets its launch up itself: lean/AIRLean/Rec/FinderCase.lean; it was
    hazard.access's, then airlean.report.perf's). Bytes outside every snapshot are generated
    *and tainted* (state 2), so their values only steer paths whose accesses are tainted anyway:
    it fills large regions with numpy instead of one Python random call per element (a ggml
    graph buffer of 38 MB took ~30 s per dispatch). Same value kinds as Machine._gen_fill,
    deterministic; the bytes are generated (`Machine.generated`) as there."""
    if "M" in _SETUP:
        return _SETUP["M"]
    from sem_ref import machine as m

    class SetupMachine(m.Machine):
        def _gen_fill(self, data, type_name, elem_size, rng):
            n = len(data)
            if n <= 4096:
                return super()._gen_fill(data, type_name, elem_size, rng)
            self.generated = True
            import numpy as np
            g = np.random.default_rng(rng.getrandbits(32))
            tn = (type_name or "").strip()
            if tn.startswith("float"):
                v = g.uniform(-1.0, 1.0, n // 4).astype("<f4").tobytes()
            elif tn.startswith("half"):
                v = g.uniform(-1.0, 1.0, n // 2).astype("<f2").tobytes()
            elif tn.startswith("bfloat"):
                f = g.uniform(-1.0, 1.0, n // 2).astype("<f4").view("<u4")
                v = (f >> 16).astype("<u2").tobytes()
            elif tn == "bool":
                v = g.integers(0, 2, n, dtype=np.uint8).tobytes()
            else:
                es = elem_size if elem_size in (1, 2, 4, 8) else 4
                v = g.integers(0, 8, n // es, dtype=np.uint64).astype(f"<u{es}").tobytes()
            data[:len(v)] = v

    _SETUP["M"] = SetupMachine
    return SetupMachine


def tracked(M) -> list:
    """The allocations an access-set run records (the device views of the bound MTLBuffers and
    the buffers only useResource lists reach), each once."""
    allocs = [a for a, _b, _w in M.buffer_views.values() if a.space == 1]
    allocs += list(getattr(M, "resource_allocs", {}).values())
    return list({id(a): a for a in allocs}.values())


def access_machine():
    """The interpreter's machine of an access-set run: it records, per device allocation, every
    byte read / written / accessed atomically (`hz`: allocation uid -> (allocation, reads,
    writes, atomics), 1 an exact access, 2 one through an address or on a path that depends on
    unknown data). The inter-dispatch checker's access sets are Lean's (hazard.access.run_access,
    `Finder.Hz`); this machine is the performance facts' and the tests' reference
    (tests/lean/test_hazard_lean.py)."""
    if "A" in _PM:
        return _PM["A"]
    class AccessMachine(setup_machine()):
        def hz_arm(self):
            self.hz = {}
            for a in tracked(self):
                if a.acc is None:
                    a.acc = {}
                a.trk_r = a.trk_w = True
                n = len(a.data)
                self.hz[a.uid] = (a, bytearray(n), bytearray(n), bytearray(n))

        def rec(self, a, o, n, write, th, line, taint, atomic=False, sh=None):
            h = getattr(self, "hz", None)
            if h is not None:
                e = h.get(a.uid)
                if e is not None and 0 <= o:
                    arr = e[3] if atomic else (e[2] if write else e[1])
                    # a tainted access marks 2; an untainted one marks 1 where no 2 is
                    # (n can exceed any table: a memcpy or memset of a whole struct)
                    arr[o:o + n] = b"\x02" * n if taint else arr[o:o + n].replace(b"\x00", b"\x01")
            return super().rec(a, o, n, write, th, line, taint, atomic, sh)

    _PM["A"] = AccessMachine
    return AccessMachine


def _module(d: Dispatch, acc):
    """The parsed AIR of launch d (the reference parser), else None with the reason in acc.error."""
    from air_ref.ast import Unsupported
    from air_ref.parse import load_kernel

    from airlean.engine.pipeline import ll_for_dispatch
    ll, how = ll_for_dispatch(d, None)
    if ll is None:
        acc.error = how
        return None
    try:
        return load_kernel(str(ll), d.kernel)
    except (Unsupported, KeyError, OSError) as e:
        acc.error = f"parse: {e}"
        return None


def run_interpreter(d: Dispatch, cls, time_limit: float, module=None) -> tuple:
    """(the access sets of `d` from a run of every threadgroup in the interpreter with machine
    class `cls`, an access_machine subclass; the machine after the run, None when it did not
    run). As hazard.access.run_access (`module` too); no races."""
    import time

    from air_ref.ast import Unsupported
    from sem_ref import machine as m

    from airlean.engine.runopts import SemOptions
    from airlean.hazard.access import ACCESS_MAX_BYTES, MAX_STEPS, Access, _threadgroups
    acc = Access()
    if "(unsupported)" in (d.origin or "") or d.dispatch_kind not in ("threads", "threadgroups"):
        acc.error = "pipeline not modelled"
        return acc, None
    sizes = {}
    for b in list(d.buffers) + list(d.pointer_targets()):
        sizes[b.buffer_id] = max(sizes.get(b.buffer_id, 0), b.alloc_length or 0, b.offset + b.length)
    if sum(sizes.values()) > ACCESS_MAX_BYTES:
        acc.error = f"buffers too large for an access-set run ({sum(sizes.values()) >> 20} MiB)"
        return acc, None
    mod = module or _module(d, acc)     # hazard.access's former parse of the launch's AIR
    if mod is None:
        return acc, None
    opt = SemOptions(time_limit=time_limit)
    M = cls(mod, d, opt, 0, MAX_STEPS)
    stopped = False
    try:
        M.setup()
        M.hz_arm()
        M.run_static_inits()
        M.t0 = time.time()
        M.run(_threadgroups(d, opt))
    except m.StopDispatch as e:
        acc.error = f"stopped: {e.reason}"
        stopped = True
    except m._NonTerm:              # noqa: SLF001
        stopped = True
    except Unsupported as e:
        acc.error = f"sem: {e}"
        return acc, None
    except Exception as e:  # noqa: BLE001 - analysis must not crash the batch
        acc.error = f"{type(e).__name__}: {e}"
        return acc, None
    if not hasattr(M, "hz"):
        acc.error = acc.error or "setup failed"
        return acc, None
    for _idx, (a, b, wflag) in M.buffer_views.items():
        if b.buffer_id:
            acc.may_write[b.buffer_id] = acc.may_write.get(b.buffer_id, False) or bool(wflag[0])
    for bid in getattr(M, "resource_allocs", {}):
        acc.may_write[bid] = True
    tpg = (list(d.threadgroups_per_grid()) + [1, 1, 1])[:3]
    total = tpg[0] * tpg[1] * tpg[2]
    acc.tgs = (len(set(M.res.threadgroups_run)), total)
    acc.complete = (not stopped and not M.res.unsupported and acc.tgs[0] >= total)
    if M.res.unsupported:
        acc.error = acc.error or str(M.res.unsupported)
    _collect(M, acc)
    return acc, M


def _collect(M, acc) -> None:
    """The masks of run M into acc, in MTLBuffer offsets and ending at the last byte accessed,
    and the final bytes of each buffer it wrote, as far as its writes mask."""
    import numpy as np

    from airlean.hazard.access import _mtl
    stores = {}
    for a, r, w, at in M.hz.values():
        bid = a.store_id if isinstance(a.store_id, str) else None
        if not bid or bid.startswith("#"):  # an MTLBuffer without a recorded id: in no other op
            continue
        shift = a.abase - a.sbase           # store index -> MTLBuffer offset
        stores[bid] = (a, shift)
        for dst, src in ((acc.reads, r), (acc.writes, w), (acc.atomics, at)):
            end = _end(src)
            if not end:
                continue
            cur, prev = _mtl(src, shift, end + shift), dst.get(bid)
            if prev is not None:            # another binding of the MTLBuffer: 2 wins over 1
                if len(prev) > len(cur):
                    prev, cur = cur, prev
                cur[:len(prev)] = np.maximum(cur[:len(prev)], prev)
            dst[bid] = cur
    for bid, w in acc.writes.items():
        a, shift = stores[bid]
        acc.final[bid] = (_mtl(a.data, shift, len(w)), _mtl(a.state, shift, len(w)))


def _end(buf) -> int:
    """Length of bytes-like buf without its trailing zero bytes (searched from the end in 1 MiB
    blocks: np.flatnonzero of a whole 256 MiB mask allocates 2 GiB)."""
    import numpy as np
    v = np.frombuffer(buf, np.uint8)
    hi = len(v)
    while hi:
        lo = max(0, hi - (1 << 20))
        nz = np.flatnonzero(v[lo:hi])
        if len(nz):
            return lo + int(nz[-1]) + 1
        hi = lo
    return 0


def _simd_accesses(groups: dict, lines: dict) -> None:
    """Fold the lane accesses of one finished threadgroup into the per-line counts. A device
    segment is "shared" when another SIMD access of the same SIMD group between the same
    barriers touches it too (the next element of a per-thread vector, the next loop step):
    the cache may serve it, so only unshared segments above the minimum suggest a scattered
    access."""
    from collections import Counter
    seen: dict = {}         # (SIMD group, epoch) -> Counter of (allocation, segment)
    dev = []                # (counts, segments, (SIMD group, epoch)) of each device SIMD access
    for (sg, epoch, line, write), lanes in groups.items():
        lists = list(lanes.values())
        k, space = len(lists[0]), lists[0][0][0]
        c = lines.get((space, line, write))
        if c is None:
            c = lines[(space, line, write)] = [0] * 8
        if any(len(x) != k for x in lists):
            c[6] += 1
            continue
        for i in range(k):
            acc = [x[i] for x in lists]
            if any(x[4] or x[1] != acc[0][1] for x in acc):     # tainted address, other allocation
                c[6] += 1
                continue
            c[0] += 1
            c[1] += len(acc)
            if space == 1:
                iv = sorted((x[2], x[2] + x[3]) for x in acc)
                segs, total, lo0, hi0 = set(), 0, iv[0][0], iv[0][1]
                for lo, hi in iv:
                    segs.update((acc[0][1], g) for g in range(lo // SEGMENT, (hi - 1) // SEGMENT + 1))
                    if lo > hi0:
                        total, lo0 = total + hi0 - lo0, lo
                    hi0 = max(hi0, hi)
                c[2] += len(segs)
                c[3] += -(-(total + hi0 - lo0) // SEGMENT)
                seen.setdefault((sg, epoch), Counter()).update(segs)
                dev.append((c, segs, (sg, epoch)))
            elif all(x[3] <= 4 and x[2] // 4 == (x[2] + x[3] - 1) // 4 for x in acc):
                words = {x[2] // 4 for x in acc}
                if len(words) > 1 and len({w % BANKS for w in words}) == 1:
                    c[4] += 1
                    c[5] = max(c[5], len(words))
    for c, segs, at in dev:
        n = seen[at]
        c[7] += sum(1 for g in segs if n[g] == 1)


def dead_writes_ref(n: int, accs: list, bid: str, ordered) -> list:
    """The dead writes over the access sets `accs` (hazard.access.Access or None, in order) of
    the operations of one command buffer that bind MTLBuffer `bid`; ordered(i, j): operation j
    is ordered after operation i. [(writer, overwriter, dead bytes, written bytes)]."""
    import numpy as np

    from airlean.hazard.access import _vec

    def sets(acc):
        if acc is None or not acc.complete or acc.error:
            return None
        r = np.maximum(_vec(acc.reads.get(bid), n), _vec(acc.atomics.get(bid), n))
        w = _vec(acc.writes.get(bid), n)
        return None if (r == 2).any() else (r > 0, w == 1)

    S = [sets(a) for a in accs]
    out = []
    for i in range(len(accs)):
        if S[i] is None or not S[i][1].any():
            continue
        pend, written = S[i][1].copy(), int(S[i][1].sum())
        for j in range(i + 1, len(accs)):
            if S[j] is None or not ordered(i, j):
                break
            r, w1 = S[j]
            pend &= ~r
            hit = pend & w1
            if hit.any():
                for k in range(j + 1, len(accs)):
                    if not ordered(j, k):
                        if S[k] is None:
                            hit[:] = False
                            break
                        hit &= ~S[k][0]
                        if not hit.any():
                            break
            if hit.any():
                out.append((i, j, int(hit.sum()), written))
                pend &= ~hit
            if not pend.any():
                break
    return out


def noop_ref(acc, inputs: dict) -> int:
    """The no-op write: the bytes a launch stored that already held the value stored (0: not a
    no-op write); inputs: bid -> (data, valid) as the launch saw the buffer (access._input_bytes)."""
    import numpy as np

    from airlean.hazard.access import _vec
    if not acc.complete or acc.error or not acc.writes or any(m.any() for m in acc.atomics.values()):
        return 0
    n_bytes = 0
    for bid, w in acc.writes.items():
        sel = w == 1
        if (w == 2).any():
            return 0
        if not sel.any():
            continue
        data, valid = inputs[bid]
        fd, fs = (_vec(x, len(w)) for x in acc.final[bid])
        if not ((fs[sel] == 1).all() and (_vec(valid, len(w))[sel] == 1).all()
                and np.array_equal(fd[sel], _vec(data, len(w))[sel])):
            return 0
        n_bytes += int(sel.sum())
    return n_bytes
