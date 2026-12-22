"""Fix verification and nightly bisection with the triage repros.

`hunt verify LIB` runs the repro.py of every BUGS.md section A row of LIB on each build, one at a
time through `airlean dev versions` (exit 1 reproduced, 0 not reproduced, 2 cannot run), and saves
the runs where `airlean dev versions` and `airlean dev facts` read them. A row is suggested as fixed only
when the two newest builds that ran it both say "not reproduced" and an older build reproduced
it. That is a suggestion: the repro does not check that the bug's code path still runs.

A run that timed out, or whose output names a GPU error the machine's state can cause (a GPU
timeout, out of memory, a victim of another process's error), says nothing yet: it is repeated
once the machine is idle, and only that run counts. If the machine does not become idle, the
row stays "not repeated".

`hunt bisect` finds the two adjacent PyTorch nightlies between which a repro's result changes.
The predicate is the repro's exit status, never "the run failed": a build where it cannot run is
skipped. With --repeat K a build counts as reproduced when any of K runs reproduced and as not
reproduced when all K did not. It prints a range of builds and their commits, never a culprit.
"""
from __future__ import annotations

from airlean.dev import versions
from airlean.errors import TOOL, ToolError, UsageError
from airlean.hunt import builds as B
from airlean.hunt import gpu_lock, store, wait_idle

# output text of GPU errors that the machine's state can cause (MTLCommandBufferError Timeout,
# OutOfMemory, InnocentVictim, ImpactingInteractivity and their messages)
ENV_MARKERS = ("errortimeout", "erroroutofmemory", "innocentvictim", "impactinginteractivity",
               "insufficient memory", "gpu timeout", "out of memory")
LIB_LABEL = {"mlx": "MLX", "torch": "PyTorch", "tinygrad": "tinygrad", "ggml": "llama.cpp"}
REPRODUCED, NOT_REPRODUCED = "reproduced", "not reproduced"


def environmental(r: dict) -> bool:
    if r["exit"] is None:
        return True
    text = "\n".join(r["output"]).lower()
    return any(m in text for m in ENV_MARKERS)


def counted_run(repro, venv, timeout: float, idle_timeout: float) -> dict:
    """versions.run, repeated on an idle machine when the first run was environmental; with the
    1-minute load when the counted run started."""
    from airlean.engine import loadwait
    load = loadwait.load1()
    with gpu_lock():
        r = versions.run(repro, venv, timeout)
    r["load"] = load
    if not environmental(r):
        return r
    load = wait_idle(idle_timeout)
    if load is None:
        r["result"] = f"not repeated: the machine never became idle ({r['result']})"
        return r
    with gpu_lock():
        r2 = versions.run(repro, venv, timeout)
    r2.update(load=load, reason=(r2["reason"] + " " if r2["reason"] else "") + f"(repeated on an idle machine; "
              f"first run: {r['result']})")
    return r2


def open_rows(lib: str, ids=None) -> list:
    """[(id, repro path or None)] of the BUGS.md section A rows of `lib` (or of `ids`)."""
    rows = versions.bug_rows()
    label = LIB_LABEL[lib]
    pick = [i for i, r in rows.items() if r["section"] == "A"
            and r["fields"].get("Library (versions checked)", "").startswith(label)]
    if ids:
        bad = [i for i in ids if i not in rows]
        if bad:
            raise UsageError(f"not BUGS.md ids: {', '.join(bad)}")
        pick = list(ids)
    out = []
    for i in pick:
        try:
            out.append((i, versions.find_repro(i, rows)))
        except UsageError:
            out.append((i, None))
    return out


def _builds(lib: str, names) -> list:
    bs = [B.find(n) for n in names] if names else B.builds(lib)
    if names and None in bs:
        raise UsageError(f"unknown build(s): {', '.join(n for n, b in zip(names, bs) if b is None)} "
                         "(`airlean dev hunt list`)")
    if not bs:
        raise ToolError(f"no {lib} build; run `airlean dev hunt fetch {lib} latest`")
    for b in bs:
        if not B.intact(b):
            raise ToolError(f"build {b['id']} changed since it was fetched (its RECORD files differ); delete it")
    return bs


def suggestion(con, subject: str, lib: str) -> str:
    """'fixed?' when the two newest builds with a result did not reproduce and an older one did."""
    order = {r["id"]: B.version_key(r["version"]) for r in con.execute("SELECT id, version FROM builds WHERE lib = ?",
                                                                     (lib,))}
    latest_valid = con.execute(
        "SELECT o.build, o.status FROM observations o JOIN runs r ON o.run = r.id "
        "WHERE r.kind = 'verify' AND o.subject = ? AND o.status IN (?, ?) "
        "AND o.rowid IN ("
        "  SELECT MAX(o2.rowid) FROM observations o2 JOIN runs r2 ON o2.run = r2.id "
        "  WHERE r2.kind = 'verify' AND o2.subject = ? AND o2.status IN (?, ?) "
        "  GROUP BY o2.build"
        ")",
        (subject, REPRODUCED, NOT_REPRODUCED, subject, REPRODUCED, NOT_REPRODUCED),
    ).fetchall()
    seen = [(order[o["build"]], o["build"], o["status"]) for o in latest_valid if o["build"] in order]
    seen.sort()
    if all(s == NOT_REPRODUCED for _, _, s in seen[-2:]) and len(seen) > 2 and REPRODUCED in [s for *_, s in seen]:
        return f"fixed? not reproduced on {seen[-2][1]} and {seen[-1][1]}, reproduced on an older build"
    if seen and seen[-1][2] == NOT_REPRODUCED and REPRODUCED in [s for *_, s in seen]:
        return f"not reproduced on {seen[-1][1]} only: one build is not a fix"
    return ""


def verify(lib: str, build_names=None, ids=None, timeout: float = 1800.0, idle_timeout: float = 3600.0,
           db=None) -> int:
    """Run the repros; print the table (row x build); 0, or 4 when a run broke the exit contract."""
    bs = _builds(lib, build_names)
    rows = open_rows(lib, ids)
    con = store.connect(db)
    for b in bs:
        store.add_build(con, b)
    run = store.start_run(con, "verify", {"lib": lib, "builds": [b["id"] for b in bs], "ids": ids})
    print(f"{'id':6s} " + " ".join(f"{b['id']:24s}" for b in bs), flush=True)
    bad = False
    for i, repro in rows:
        cells, runs = [], []
        for b in bs:
            if repro is None:
                status, r = "no repro.py", None
            else:
                B.touch(b)
                r = counted_run(repro, B.venv(b), timeout, idle_timeout)
                status = r["result"]
                bad |= r["exit"] is not None and r["exit"] not in versions.RESULT
                if not status.startswith("not repeated:") and not environmental(r):
                    runs.append(r)
            store.observe(con, run, b["id"], i, status, r["reason"] if r else "",
                          load=r["load"] if r else None)
            cells.append(f"{status:24s}")
        if runs:
            versions.save(repro, runs)
        hint = suggestion(con, i, lib)
        print(f"{i:6s} " + " ".join(cells) + (f"  {hint}" if hint else ""), flush=True)
    return TOOL if bad else 0


def _result(repro, b: dict, repeat: int, timeout: float, idle_timeout: float) -> tuple:
    """(1 reproduced, 0 not reproduced, None cannot tell, the run results) of a repro on a build."""
    rs = [counted_run(repro, B.venv(b), timeout, idle_timeout) for _ in range(repeat)]
    if any(r["result"] == REPRODUCED for r in rs):
        return 1, rs
    if all(r["result"] == NOT_REPRODUCED for r in rs):
        return 0, rs
    return None, rs


def bisect_git(arg: str, lib: str, good: str, bad: str, *, repo=None, builder=None, repeat: int = 1,
               timeout: float = 1800.0, idle_timeout: float = 3600.0, db=None) -> int:
    """Binary search over git commits from `good` to `bad` in a local checkout (`mlx`, `tinygrad`, `ggml`).

    `builder`, when provided, maps a commit SHA to a build manifest dict (defaults to `B.fetch(lib, commit)`).
    """
    from pathlib import Path
    if repo is None:
        raise UsageError(f"git-commit bisection for {lib} requires --repo PATH (local git checkout)")
    repro = versions.find_repro(arg)
    commits = B.git_commits(Path(repo), good, bad)
    if len(commits) < 2:
        raise UsageError(f"git bisect needs at least 2 commits between {good} and {bad} (got {len(commits)})")
    con = store.connect(db)
    run = store.start_run(con, "bisect", {"repro": str(repro), "lib": lib, "good": commits[0],
                                          "bad": commits[-1], "mode": "git", "repo": str(repo)})
    res, fetched = {}, {}

    def probe(i: int):
        sha = commits[i]
        if builder is not None:
            b = builder(sha)
        else:
            b, _ = B.fetch(lib, sha, keep={x["id"] for x in fetched.values()})
        fetched[i] = b
        store.add_build(con, b)
        res[i], rs = _result(repro, b, repeat, timeout, idle_timeout)
        for r in rs:
            store.observe(con, run, b["id"], arg, r["result"], r["reason"], load=r["load"])
        label = ["not reproduced", "reproduced"][res[i]] if res[i] is not None else "cannot tell"
        print(f"  {sha[:12]:14s} {label}", flush=True)
        return res[i]

    lo, hi = 0, len(commits) - 1
    if probe(lo) is None or probe(hi) is None or res[lo] == res[hi]:
        print(f"no bisection: the endpoints give {res.get(lo)} and {res.get(hi)} (1 reproduced, 0 not, "
              "None cannot tell); they must differ")
        return TOOL
    while hi - lo > 1:
        mid = (lo + hi) // 2
        todo = sorted((i for i in range(lo + 1, hi) if i not in res), key=lambda i: abs(i - mid))
        if not todo:
            break
        r = probe(todo[0])
        if r == res[lo]:
            lo = todo[0]
        elif r == res[hi]:
            hi = todo[0]
    skipped = [commits[i][:12] for i in range(lo + 1, hi)]
    print(f"last commit like {commits[0][:12]}: {commits[lo][:12]} ({fetched[lo]['id']})")
    print(f"first commit like {commits[-1][:12]}: {commits[hi][:12]} ({fetched[hi]['id']})")
    if skipped:
        print(f"between them, commits where the repro cannot tell: {', '.join(skipped)}")
    print("the change is in that range; no single commit is claimed")
    return 0


def bisect(arg: str, lib: str, good: str, bad: str, repeat: int = 1, timeout: float = 1800.0,
           idle_timeout: float = 3600.0, db=None, *, repo=None, builder=None) -> int:
    """Binary search over PyTorch nightlies or git commits (`mlx`/`tinygrad`/`ggml` with `--repo`)."""
    if repo is not None or lib in ("mlx", "tinygrad", "ggml"):
        return bisect_git(arg, lib, good, bad, repo=repo, builder=builder, repeat=repeat,
                          timeout=timeout, idle_timeout=idle_timeout, db=db)
    repro = versions.find_repro(arg)
    vs = B.nightly_versions(lib)
    lo_k, hi_k = B.version_key(good), B.version_key(bad)
    span = [v for v in vs if lo_k <= B.version_key(v) <= hi_k]
    if len(span) < 2 or span[0] != good or span[-1] != bad:
        raise UsageError(f"{good} and {bad} must both be on the nightly index, oldest first "
                         f"({len(vs)} nightlies, {vs[0] if vs else '-'} .. {vs[-1] if vs else '-'})")
    con = store.connect(db)
    run = store.start_run(con, "bisect", {"repro": str(repro), "lib": lib, "good": good, "bad": bad})
    res, fetched = {}, {}

    def probe(i: int):
        b, _ = B.fetch(lib, span[i], keep={x["id"] for x in fetched.values()})
        fetched[i] = b
        store.add_build(con, b)
        res[i], rs = _result(repro, b, repeat, timeout, idle_timeout)
        for r in rs:
            store.observe(con, run, b["id"], arg, r["result"], r["reason"], load=r["load"])
        print(f"  {span[i]:24s} {['not reproduced', 'reproduced'][res[i]] if res[i] is not None else 'cannot tell'}",
              flush=True)
        return res[i]

    lo, hi = 0, len(span) - 1
    if probe(lo) is None or probe(hi) is None or res[lo] == res[hi]:
        print(f"no bisection: the endpoints give {res.get(lo)} and {res.get(hi)} (1 reproduced, 0 not, "
              "None cannot tell); they must differ")
        return TOOL
    while hi - lo > 1:
        mid = (lo + hi) // 2
        todo = sorted((i for i in range(lo + 1, hi) if i not in res), key=lambda i: abs(i - mid))
        if not todo:
            break                       # every build between cannot tell
        r = probe(todo[0])
        if r == res[lo]:
            lo = todo[0]
        elif r == res[hi]:
            hi = todo[0]
    skipped = [span[i] for i in range(lo + 1, hi)]
    print(f"last build like {span[0]}: {span[lo]} (commit {fetched[lo]['commit'] or '?'})")
    print(f"first build like {span[-1]}: {span[hi]} (commit {fetched[hi]['commit'] or '?'})")
    if skipped:
        print(f"between them, builds where the repro cannot tell: {', '.join(skipped)}")
    print("the change is in that range; no single commit is claimed")
    return 0
