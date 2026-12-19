"""The hunt observation database and cross-version fingerprints.

out/results/hunt/hunt.sqlite (stdlib sqlite3), three tables:
  builds        one row per fetched build: id, lib, version, commit, the manifest (JSON)
  runs          one row per hunt job: kind (verify, diff, bisect), start time, the AIRLean commit,
                the macOS build and Metal compiler, the arguments
  observations  what one run saw on one build for one subject (a BUGS.md id, a fuzz case): a status,
                a detail line, a fingerprint, the 1-minute load when it ran

A status change between two builds counts only when the AIRLean commit and the machine of the two
runs are the same; the report shows both.

Fingerprints never use .ll line numbers or file paths, which change between builds of an unchanged
kernel. A fuzz result is (lib, op, dtype, mismatch kind, known-bug id); an analysis
finding is (lib, kind, kernel name without JIT hashes, source line when known). The coarse key
(lib, kind, kernel family) only groups; it never decides that a bug is present or absent.
"""
from __future__ import annotations

import hashlib
import json
import os
import re
import sqlite3
import time
from pathlib import Path

from airlean.paths import results

SCHEMA = """
CREATE TABLE IF NOT EXISTS builds (id TEXT PRIMARY KEY, lib TEXT, version TEXT, git_commit TEXT,
                                   manifest TEXT);
CREATE TABLE IF NOT EXISTS runs (id INTEGER PRIMARY KEY, kind TEXT, started TEXT, airlean TEXT,
                                 macos_build TEXT, metal TEXT, args TEXT);
CREATE TABLE IF NOT EXISTS observations (run INTEGER, build TEXT, subject TEXT, status TEXT,
                                         detail TEXT, fingerprint TEXT, load REAL, at TEXT);
CREATE INDEX IF NOT EXISTS obs_subject ON observations (subject, build);
"""


def path() -> Path:
    return results("hunt", "hunt.sqlite")


def connect(db: Path | None = None) -> sqlite3.Connection:
    db = db or path()
    db.parent.mkdir(parents=True, exist_ok=True)
    con = sqlite3.connect(db, timeout=60)
    con.row_factory = sqlite3.Row
    con.executescript(SCHEMA)
    return con


def add_build(con, b: dict) -> None:
    con.execute("INSERT OR REPLACE INTO builds VALUES (?, ?, ?, ?, ?)",
                (b["id"], b["lib"], b["version"], b.get("commit", ""), json.dumps(b)))
    con.commit()


def start_run(con, kind: str, args: dict) -> int:
    from airlean.cli.formatting import host_environment
    env = host_environment()
    cur = con.execute("INSERT INTO runs (kind, started, airlean, macos_build, metal, args) VALUES (?, ?, ?, ?, ?, ?)",
                      (kind, now(), env.get("airlean_commit"), env.get("macos_build"), env.get("metal_compiler"),
                       json.dumps(args, default=str)))
    con.commit()
    return cur.lastrowid


def observe(con, run: int, build: str, subject: str, status: str, detail: str = "", fingerprint: str = "",
            load: float | None = None) -> None:
    from airlean.engine import loadwait
    load = loadwait.load1() if load is None else load
    con.execute("INSERT INTO observations VALUES (?, ?, ?, ?, ?, ?, ?, ?)",
                (run, build, subject, status, detail, fingerprint, round(load, 2), now()))
    con.commit()


def latest(con, kind: str) -> list:
    """The newest observation per (subject, build) among runs of `kind`, with the run's tool facts."""
    return con.execute(
        "SELECT o.*, r.airlean, r.macos_build, r.metal FROM observations o JOIN runs r ON o.run = r.id "
        "WHERE r.kind = ? AND o.rowid IN (SELECT MAX(o2.rowid) FROM observations o2 JOIN runs r2 "
        "ON o2.run = r2.id WHERE r2.kind = ? GROUP BY o2.subject, o2.build) ORDER BY o.subject, o.build",
        (kind, kind)).fetchall()


def now() -> str:
    return time.strftime("%Y-%m-%dT%H:%M:%S")


# --------------------------------------------------------------------------- fingerprints

_JIT = re.compile(r"(?<=_)[0-9a-f]{8,}(?![0-9a-z])")           # hashes in JIT kernel names
_DTYPE = re.compile(r"(?<![a-z])(?:u?int(?:8|16|32|64)|b?float(?:16|32|64)|half|bool_?|complex64)(?![a-z0-9])")


def _hash(parts) -> str:
    return hashlib.sha256("\x1f".join(str(p) for p in parts).encode()).hexdigest()[:16]


def kernel_name(name: str) -> str:
    """A kernel name without the hashes JIT compilers put in it."""
    return _JIT.sub("#", name or "")


def kernel_family(name: str) -> str:
    """The kernel name without dtypes and sizes: groups the instantiations of one template."""
    return re.sub(r"_+", "_", re.sub(r"\d+", "", _DTYPE.sub("", kernel_name(name)))).strip("_")


def fuzz_fingerprint(lib: str, rec: dict) -> str:
    """A fuzz result: lib, op, dtype, mismatch kind and known-bug id ('' for a clean case)."""
    if not rec.get("kind"):
        return ""
    return _hash(("fuzz", lib, rec.get("op"), rec.get("dtype"), rec["kind"], rec.get("known") or ""))


def finding_fingerprints(lib: str, f: dict) -> tuple:
    """(fine, coarse) keys of an analysis finding (Finding.to_dict()): no .ll line, no path. With
    no source line, two root causes of one kind in one kernel share the fine key; that can keep
    a bug "present", never make it "absent"."""
    src = f.get("src") or ""
    src = os.path.basename(src.split(":")[0]) + (":" + src.split(":")[1] if ":" in src else "") if src else ""
    fine = _hash(("finding", lib, f.get("kind"), kernel_name(f.get("kernel", "")), src))
    coarse = _hash(("family", lib, f.get("kind"), kernel_family(f.get("kernel", ""))))
    return fine, coarse
