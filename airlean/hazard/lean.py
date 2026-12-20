"""The Lean decider of the inter-dispatch verdicts (docs/lean.md "Inter-dispatch
rules"): `airlean-bin hazardcheck` (lean/Cmd/HazardCheck.lean) enumerates the
dispatch-race candidate pairs (`pairs`: every pair of operations on one buffer that may
conflict, by the codes Lean gives the bindings from their dispatch lines and AIR
(HazardBind.raceMode), and that the ordering does not settle;
`HazardPairs.pairs`, proved complete), says which host traps may race at all (`host_open`), and
decides the tier of every dispatch-race, launch-limit, gpu-error, host-race and unwritten-read
finding (`HazardRules`, the ordering by `CmdOrder.verdictFast`, proved sound) from the trace and
the observations the checkers attach to the finding (`Finding.obs`: access sets, snapshot
bytes, AIR facts, error codes), and says why a race or host race it leaves SUSPECT is not
DEFINITE (the message's last bracket) and why a candidate pair is not ordered (`Pair.why`):
those texts are Lean's (`HazardWhy.lean`), built from the data its decision read.

Lean is the only decider: the checkers propose candidates with their observations, and the
tiers are Lean's. Without a current executable the run stops (ToolError, exit 4, `airlean
setup --lean`); so does an answer that cannot be read. A finding Lean cannot decide (a trace
it cannot trust) is SUSPECT, with a note."""
from __future__ import annotations

from airlean.lean import exe as leanexe

from ..dispatch import CONFIRMED, DEFINITE, SUSPECT, tier_rank
from ..errors import ToolError
from .bindings import kernel_air, line
from .order import Pair
from .trace import INDIRECT_READ_KINDS, Trace

TIERS = {"none": None, "suspect": SUSPECT, "definite": DEFINITE, "confirmed": CONFIRMED}
QUESTIONS = ("race", "alias_race", "host", "launch", "gpu_error", "unwritten")    # the keys of Finding.obs
PAIR_CAP = 100_000          # pairs hazardcheck returns (it counts the rest)
# pairs it runs the full verdict on (four searches of the graph; the cheap checks settle the
# ordered ones): about 13 ms each on a trace of 20,000 dispatches
PAIR_BUDGET = (500, 20_000)  # (fewest, most); PAIR_WORK / trace size in between
PAIR_WORK = 20_000_000


def lean_trace(t: Trace) -> dict:
    """Trace t as `CmdOrder.Trace` for hazardcheck, for a trace built in memory (tests): its
    `ops` rows also give what Lean reads the binding facts from (HazardBindRead.opsOfRows: the
    kind, `seq`, the bindings and a blit's destination); Lean adds `may_write` and `mlx`."""
    out = {
        "cbs": [[cb, c.get("q") or 0, c.get("commit"), c.get("host"), c.get("complete"),
                 c.get("enqueue"), bool(c.get("mtl4"))] for cb, c in t.cbs.items()],
        "encs": [[e, i["cb"], i["n"], i["kind"] == "compute", i["concurrent"],
                  bool(i.get("mtl4"))] for e, i in t.encs.items()],
        "ops": [[op.n, op.enc, op.cb, list(op.bufs), op.kind == "dispatch", op.seq,
                 [[u, b] for u, b in op.bufs.items()], next(iter(op.writes), None),
                 (1 << 27) if (op.kind == "dispatch" or op.kind in INDIRECT_READ_KINDS) else (1 << 28)]
                for op in t.ops],
        "untracked": [u for u in t.buffers if t.untracked(u)],
        "buf_ranges": [
            [int(u), int(b.get("heap_uid") or 0), int(b.get("heap_type") or 0),
             int(b.get("gpu_addr") or 0), int(b.get("heap_offset") or 0),
             int(b.get("len") or 0), bool(b.get("aliasable")), t.untracked(u)]
            for u, b in sorted(t.buffers.items()) if b.get("heap_uid")
        ],
        "barriers": [([e, n, False, [], True, scope[1], scope[2], scope[3]]
                      if isinstance(scope, tuple) and scope and scope[0] == "mtl4"
                      else ([e, n, bool((scope or 0) & 1), [], False, 0, 0, 0, True]
                            if res is None and bool((scope or 0) & 2)
                            else [e, n, res is None and bool((scope or 0) & 1), sorted(res or ())]))
                     for e, i in t.encs.items() for n, scope, res in i["barriers"]],
        "q_barriers": [list(x) for x in t.q_barriers],
        "fence_updates": [([u[0], u[1], f, u[2]] if len(u) > 2 and u[2] is not None else [u[0], u[1], f])
                          for f, ups in t.fence_updates.items() for u in ups],
        "fence_waits": [([w[0], w[1], w[2], w[3]] if len(w) > 3 and w[3] is not None else [w[0], w[1], w[2]])
                        for w in t.fence_waits],
        "signals": [list(x) for x in t.signals], "waits": [list(x) for x in t.waits],
        "q_signals": [list(x) for x in t.q_signals], "q_waits": [list(x) for x in t.q_waits],
        "host_events": [list(x) for x in t.host_events],
        "host_signals": [list(x) for x in t.host_signals],
        "icb_calls": icb_calls(t),
    }
    texs = sorted(int(u) for u, b in t.buffers.items() if b.get("tex"))
    if texs:
        out["textures"] = texs
    return out


def icb_calls(t: Trace) -> list:
    """[enc, lo, hi] of each indirect command buffer call: the `n` of its first and last
    command (`CmdOrder.IcbCall`), in the order the calls first appear."""
    calls: dict = {}
    for op in sorted(t.ops, key=lambda o: o.n):
        if op.icb_call is not None:
            calls.setdefault((op.icb_call, op.enc), [op.enc, op.n, op.n])[2] = op.n
    return list(calls.values())


def _trace_query(t: Trace, dmap: dict, ctx: dict) -> dict:
    """The trace part of a hazardcheck request (ctx: HazardRules.Ctx's `icb`). A trace read from
    a recording is read again by Lean from its events file (`events`, lean/AIRLean/Rec/Trace.lean),
    with the blits, `mtl4`, `efault` and the indirect commands, and so are the
    recorded parts of the questions (lean/AIRLean/Rec/Observe.lean: a failed command buffer's
    code and domain, a host trap, the bytes before an operation) and the dispatch lines the
    binding facts come from (HazardBindRead.lean); only each kernel's AIR goes from here
    (`kernel_air`). A Trace built in memory (tests) is sent whole, with its dispatch lines."""
    ds = {k: dmap.get(k) for k in {(t.pid, t.epoch, op.seq) for op in t.ops if op.kind == "dispatch"}}
    ka = {"kernel_air": kernel_air(ds)}
    if t.rec is not None:
        return {"events": [t.rec, t.pid, t.epoch], **ka}
    return {"trace": lean_trace(t), "image": [t.pid, t.epoch], **ka,
            "lines": [[*k, line(d)] for k, d in ds.items() if d is not None],
            "ctx": dict(ctx, blits=[op.n for op in t.ops
                                    if op.kind != "dispatch" and op.kind not in INDIRECT_READ_KINDS],
                        mtl4=t.mtl4, efault=bool(t.guard_efaults),
                        opaque=bool(t.opaque_passes or t.ml_dispatches))}


def _run(q: dict) -> dict:
    """hazardcheck's answer to q; ToolError when it is not built and current, fails or answers
    what cannot be read."""
    (ans,) = leanexe.ask_json("hazardcheck", "the inter-dispatch checker", [q])
    if "error" in ans:
        raise ToolError(f"hazardcheck: {ans['error']}")
    return ans


def _with_trace(t: Trace, dmap: dict, q: dict) -> dict:
    """q with trace t and what Lean needs to read its binding facts and the context
    HazardRules.Ctx reads."""
    # Lean reads a recorded trace's indirect commands from its dispatch lines
    icb = [] if t.rec is not None else [
        op.n for op in t.ops if op.kind == "dispatch"
        and " icb(" in (getattr(dmap.get((t.pid, t.epoch, op.seq)), "origin", "") or "")]
    return dict(q, **_trace_query(t, dmap, {"icb": icb}))


def ordered(t: Trace, dmap: dict, rows: list) -> list:
    """For each [n_a, n_b, uid] of rows: does operation n_a happen before n_b on buffer uid
    (`CmdOrder.verdictFast` says ordered; serialized, unordered or undecided: no)? For
    airlean/report/perf.py's dead writes."""
    if not rows:
        return []
    return [a == "o" for a in _run(_with_trace(t, dmap, {"order": rows}))["order"]]


def pairs(t: Trace, dmap: dict, notes: list) -> list:
    """The dispatch-race candidate pairs of trace t (HazardPairs.pairs), as Pairs in Lean's
    order; the binding codes are Lean's (HazardBind.raceMode). A pair Lean could not order within
    its budget, or in a trace it cannot trust, is a candidate too: the race question decides it."""
    ans = _run(_with_trace(t, dmap, {"pairs": {"cap": PAIR_CAP, "budget": _budget(t)}}))["pairs"]
    who = f"process {t.pid}"
    if not ans["trusted"]:
        notes.append((f"Lean could not check the dispatch-race pairing of {who}: its trace "
                      f"repeats an operation, encoder or command buffer id, or orders a tracked "
                      f"buffer's uses inconsistently", False))
    if ans["found"] > len(ans["pairs"]):
        notes.append((f"Lean found {ans['found']} dispatch-race candidate pairs of {who}; only "
                      f"the first {len(ans['pairs'])} were evaluated", False))
    op = {o.n: o for o in t.ops}
    out = []
    for a, b, u, v, rel, why in ans["pairs"]:       # why: HazardWhy.pairWhy
        out.append(Pair(op[a], op[b], u, rel + "-serialized" * (v == "s"), why))
    for a, b, u1, u2, huid, exact, off_a, off_b, span, v, rel, why in ans.get("alias_pairs") or ():
        out.append(Pair(op[a], op[b], u1, rel + "-serialized" * (v == "s"), why,
                        uid2=u2, heap_uid=huid, exact_alias=bool(exact),
                        off_a=off_a, off_b=off_b, span=span))
    return out


def _budget(t: Trace) -> int:
    lo, hi = PAIR_BUDGET
    return max(lo, min(hi, PAIR_WORK // (len(t.ops) + len(t.encs) + len(t.cbs) + 1)))


def host_open(t: Trace, dmap: dict, traps: list) -> list:
    """For each (trap n, op, cb, status, uid, offset[, write]): False when Lean finds no host
    race there whatever the access sets show (the trace orders the two, the command buffer had
    completed, or uid is the fence word of an MLX fence kernel: HazardPairs.hostTierW on
    observations that conflict, a tainted access, which needs no recorded byte)."""
    if not traps:
        return []
    rows = []
    for item in traps:
        n, op, cb, st, uid, off = item[:6]
        write = bool(item[6]) if len(item) > 6 else False
        rows.append([n, op.n, cb, st, write, True, 2, True, True, 1, 1, 0, 1, False, uid, off])
    return [a != "none" for a in _run(_with_trace(t, dmap, {"host": rows}))["host"]]


def conflict(a, b, sent: bool) -> dict:
    """hazardcheck's answer to a `conflict` question (lean/AIRLean/Hazard/HazardConflict.lean): two
    access sets of one buffer as access.write_side wrote them (None: no access set); `sent`: the
    bytes each side saw before it ran are in the files (or there are none)."""
    return _one("conflict", [a, b, sent])


def cap(rows: list) -> list:
    """The tiers after the caps (lean/AIRLean/Hazard/HazardCaps.lean `capTier`) of rows (kind, tier,
    the run read generated bytes, the process's events have a gap)."""
    if not rows:
        return []
    return [TIERS[a] for a in _run({"cap": [[k, t, bool(g), bool(lost)] for k, t, g, lost in rows]})["cap"]]


def confirm(row: list):
    """hazardcheck's answer to a `confirm` row (HazardCaps `raceConfirm`, `launchConfirm`): a
    tier for ["race", tier, ok, stable, differs[, rule]], [tier, skipped] for ["launch", tier, ok,
    unchanged, control changed]."""
    ans = _one("confirm", row)
    return TIERS[ans] if isinstance(ans, str) else (TIERS[ans[0]], ans[1])


def host_obs(side: dict | None, off: int, write: bool) -> dict | None:
    """A host trap's observations of an operation's access set (side, access.write_side) at
    byte `off` (lean/AIRLean/Hazard/HazardConflict.lean `hostObs`); None when it is unknown."""
    return _one("host_obs", [side, off, write])


def unwritten_gap(p: dict, lo: int, hi: int) -> list | None:
    """The runs of [lo, hi) the producer's access set (side `p`, access.write_side) left
    unwritten, or None when they are not known (lean/AIRLean/Hazard/HazardUnwritten.lean `gap`)."""
    return _one("unwritten_gap", [p, lo, hi])


def unwritten_read(row: dict) -> dict:
    """hazardcheck's answer to an `unwritten_read` row (lean/AIRLean/Hazard/HazardUnwritten.lean
    `readRow`)."""
    return _one("unwritten_read", row)


def unwritten_walk(t: Trace, dmap: dict, ops: list, q: list) -> list:
    """Per (producer position, uid) of q: {"filled": an earlier operation of its command buffer
    may write the buffer, "reads": [[position, via]]}, the readers of the buffer after the
    producer up to the first operation that may write it (lean/AIRLean/Hazard/HazardWalk.lean `reads`;
    ops: unwritten.walk_table, whose bindings' facts Lean reads from the lines)."""
    if not q:
        return []
    (ans,) = _run(_with_trace(t, dmap, {"unwritten_walk": [{"ops": ops, "q": q}]}))["unwritten_walk"]
    if isinstance(ans, str) and ans.startswith("!"):
        raise ToolError(f"hazardcheck: {ans[1:]}")
    return ans


def unwritten_outputs(t: Trace, dmap: dict) -> list:
    """[n, uid, buffer id, index, lo, hi, element type] of each output of a committed
    `mx.fast.metal_kernel` launch of trace t, which MLX allocates uninitialised (HazardBind.outputs,
    `outputs_spec`)."""
    return _run(_with_trace(t, dmap, {"unwritten_outputs": True}))["unwritten_outputs"]


def may_write(t: Trace, dmap: dict) -> set:
    """(n, uid) of the bindings of trace t's operations that may write their buffer
    (HazardBind.opMayWrite; a blit its destination)."""
    rows = _run(_with_trace(t, dmap, {"binding_rows": True}))["binding_rows"]
    return {tuple(r) for r in rows["may_write"]}


def _one(key: str, row):
    (ans,) = _run({key: [row]})[key]
    if isinstance(ans, str) and ans.startswith("!"):
        raise ToolError(f"hazardcheck: {ans[1:]}")
    return ans


def unwritten_tier(obs: list):
    """HazardRules.unwrittenTier of an unwritten-read's observations."""
    return TIERS[_run({"unwritten": [obs]})["unwritten"][0]]


def _question(f) -> str:
    return next(k for k in QUESTIONS if k in f.obs)


def decide(t: Trace, dmap: dict, fs: list, notes: list) -> list:
    """fs (findings of trace t) with Lean's tiers: those Lean finds no finding for are dropped,
    and of the findings with one Finding.obs "shape" the strongest is kept. notes: (reason,
    untrusted). For a trace read from a recording, t.lost becomes the gaps Lean finds in its
    events."""
    todo = [f for f in fs if f.obs]
    if not todo:
        return fs
    q: dict = {}
    for f in todo:
        k = _question(f)
        q.setdefault(k, []).append(f.obs[k])
    ans = _run(_with_trace(t, dmap, q) if t.rec is not None or {"race", "alias_race", "host", "gpu_error"} & q.keys()
               else q)
    if "lost" in ans:       # the gaps in the events Lean read (check_recording caps across them)
        t.lost = [tuple(x) for x in ans["lost"]]
    pos: dict = {}
    drop, undecided = set(), []
    for f in todo:
        k = _question(f)
        i = pos[k] = pos.get(k, -1) + 1
        a = ans[k][i]
        why = ans.get(k + "_why", ())[i:i + 1]
        if why and why[0]:          # why an observed conflict is only SUSPECT (HazardCheck)
            f.message += f" ({why[0]})" if k in ("race", "alias_race") else f" [{why[0]}]"
        if k in ("race", "alias_race") and isinstance(a, list):
            _v, f.details["relation"], a = a
        elif k == "launch" and isinstance(a, list):
            a = a[f.obs["part"]]
        if a.startswith("!"):
            tier = SUSPECT
            undecided.append(f"{f.kind}: {a[1:]}")
        else:
            tier = TIERS[a]
            f.details["lean"] = "hazardcheck"      # Lean decided the tier (findings.LEAN)
        if tier is None:
            drop.add(id(f))
        f.tier = tier
        if tier not in (CONFIRMED, DEFINITE):
            f.details.pop("rule", None)
    if undecided:
        notes.append((f"Lean could not decide {len(undecided)} inter-dispatch finding(s) of "
                      f"process {t.pid} ({undecided[0]}); they are SUSPECT", False))
    return _strongest([f for f in fs if id(f) not in drop])


def _strongest(fs: list) -> list:
    """Of the findings with one (kind, Finding.obs "shape"), the strongest (the first of equal
    tiers); a host-race says how many traps it stands for (details.traps)."""
    out, best = [], {}
    for f in fs:
        k = (f.kind, (f.obs or {}).get("shape"))
        if k[1] is None:
            out.append(f)
            continue
        if k not in best:
            best[k] = [f, 0]
            out.append(f)
        b = best[k]
        b[1] += 1
        if tier_rank(f.tier) < tier_rank(b[0].tier):
            out[out.index(b[0])] = f
            b[0] = f
    for f, n in best.values():
        if f.kind == "host-race":
            f.details["traps"] = n
    return out
