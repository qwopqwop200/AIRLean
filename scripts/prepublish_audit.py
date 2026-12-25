#!/usr/bin/env python3
"""Audit a tree before it is published.

    python scripts/prepublish_audit.py [TREE] [--fail-on-leads]

TREE is the exact directory to be squashed into the public commit; without it, the files git
tracks in the current directory's repository, as they are in the working tree. Every text file
is read, every .gz file is read decompressed (recordings), and .whl/.zip/.npz/.tar.* archives
are unpacked and scanned (up to MAX_ARCHIVE_DEPTH / WHL_MAX_BYTES), so the content counts, not
the names alone. It fails (exit 1) on:

  upstream    a path under upstream/ (the private drafts repository's checkout)
  local-path  a machine-local path: /Users/<name>/, /home/<name>/, /private/tmp/,
              /private/var/folders/, or the home directory of whoever runs the audit
  private     the name of a private repository (PRIVATE_REPOS below); the public
              address, qwopqwop200/AIRLean, is allowed
  secret      a token or key: GitHub (ghp_, gho_, github_pat_), OpenAI-style sk-, Hugging Face
              hf_, AWS AKIA, Slack xox?-, a PEM private key block
  email       an e-mail address other than a noreply one or an example.com/.org address

and reports, without failing unless --fail-on-leads is given (every unreported
bug and untriaged lead requires manual review):

  lead        a row of BUGS.md section A whose "Status upstream" names no filed report
              ("reported #N", "fixed on main", "fixed in vX", an advisory id GHSA-..., a Feedback
              id FB...); a row of a table under a heading that says "untriaged", in any Markdown file

Exit status: 0 nothing to fail on, 1 a failure, 2 usage error.

As a pre-push check of the public repository, save as .git/hooks/pre-push (executable):

    #!/bin/sh
    exec python3 scripts/prepublish_audit.py
"""
from __future__ import annotations

import argparse
import gzip
import io
import os
import re
import subprocess
import sys
import tarfile
import zipfile
import zlib
from functools import lru_cache
from pathlib import Path

#: private repositories nothing public may name; the parts keep this file clean
#: (the drafts repository, and the development repository, renamed so the public one takes its name)
PRIVATE_REPOS = ["AIRLean" + "-upstream", "AIRLean" + "-dev"]
FORBIDDEN_TOP_DIRS = frozenset({"upstream", "out", "corpus"})
MAX_BYTES = 32 << 20        # read at most this much of a file (decompressed)
WHL_MAX_BYTES = 256 << 20   # cumulative archive budget for macOS platform wheels
MAX_ARCHIVE_DEPTH = 4
STREAM_CHUNK_BYTES = 4 << 20
STREAM_OVERLAP_BYTES = 4096

SECRET = re.compile(r"\b(?:gh[pousr]_[A-Za-z0-9]{36,}|github_pat_\w{60,}|sk-(?:proj-|ant-)?[A-Za-z0-9_-]{32,}"
                    r"|sk_live_[A-Za-z0-9]{24,}|npm_[A-Za-z0-9]{36}"
                    r"|hf_[A-Za-z0-9]{30,}|(?:AKIA|ASIA)[0-9A-Z]{16}|xox[abposr]-[A-Za-z0-9-]{10,}"
                    r"|pypi-AgEI[A-Za-z0-9_-]{40,}|AIza[0-9A-Za-z_-]{35}|glpat-[A-Za-z0-9_-]{20,})"
                    r"|-----BEGIN (?:[A-Z]+ )?PRIVATE KEY(?: BLOCK)?-----")
# not after "/": a message id in a URL path (lore.kernel.org/x/<id>@host/) is not an address;
# not after a backslash: "\n@pytest.mark.x" in a string literal is a newline and a decorator
EMAIL = re.compile(r"(?<![\w.+/\\-])[\w.+-]{1,64}@[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)*\.[A-Za-z]{2,}\b")
EMAIL_OK = re.compile(r"(?:^|[.@])(?:noreply\.github\.com|example\.(?:com|org))$|^noreply@|^git@github\.com$")
CI_HOMES = ("/Users/runner/",)      # paths of hosted CI runners quoted from library output


@lru_cache(maxsize=4)
def _local_path_re_for(home_str: str) -> re.Pattern:
    home = re.escape(home_str)
    others = (
        r"/Users/(?!Shared(?:/|$|\s)|runner(?:/|$|\s))[\w.-]+(?:/|\b)"
        r"|/home/[\w.-]+/|/private/tmp/|/private/var/folders/|/var/folders/[A-Za-z0-9_.-]+/"
    )
    return re.compile(rf"{home}(?![\w.-])|{others}")


def local_path_re() -> re.Pattern:
    return _local_path_re_for(str(Path.home()))


@lru_cache(maxsize=4)
def _local_path_bytes_re_for(home_str: str) -> re.Pattern[bytes]:
    home = re.escape(home_str.encode("utf-8"))
    others = (
        rb"/Users/(?!Shared(?:/|$|\s)|runner(?:/|$|\s))[\w.-]+(?:/|\b)"
        rb"|/home/[\w.-]+/|/private/tmp/|/private/var/folders/|/var/folders/[A-Za-z0-9_.-]+/"
    )
    return re.compile(rb"%b(?![\w.-])|%b" % (home, others))


def local_path_bytes_re() -> re.Pattern[bytes]:
    return _local_path_bytes_re_for(str(Path.home()))


SECRET_BYTES = re.compile(SECRET.pattern.encode("ascii"))
PRIVATE_STR = re.compile("|".join(PRIVATE_REPOS))
PRIVATE_BYTES = re.compile("|".join(PRIVATE_REPOS).encode("ascii"))
CI_HOMES_BYTES = tuple(h.encode("ascii") for h in CI_HOMES)
_SECRET_FAST_RE = re.compile(
    r"gh[pousr]_|github_pat_|sk-|sk_live_|npm_|hf_|AKIA|ASIA|xox|pypi-AgEI|AIza|glpat-|PRIVATE KEY"
)
_SECRET_FAST_BYTES_RE = re.compile(_SECRET_FAST_RE.pattern.encode("ascii"))
_EMAIL_FAST_RE = re.compile(r"[A-Za-z0-9_.+-]@[A-Za-z0-9-]+\.[A-Za-z]")
_LOCAL_STATIC_HINTS = ("/Users/", "/home/", "/private/tmp/", "/private/var/folders/", "/var/folders/")
_LOCAL_STATIC_HINTS_BYTES = tuple(s.encode("ascii") for s in _LOCAL_STATIC_HINTS)


@lru_cache(maxsize=4)
def _local_hints_for(home_str: str) -> tuple[str, ...]:
    return (home_str, *_LOCAL_STATIC_HINTS)


@lru_cache(maxsize=4)
def _local_hints_bytes_for(home_str: str) -> tuple[bytes, ...]:
    return (home_str.encode("utf-8"), *_LOCAL_STATIC_HINTS_BYTES)


ARCHIVE_SUFFIXES = (".tar.gz", ".tgz", ".tar.bz2", ".tar.xz", ".zip", ".npz", ".whl")


def _read_raw_checked(p: Path) -> tuple[bytes | None, str | None]:
    """Read raw file bytes (.gz decompressed), up to MAX_BYTES, reporting corrupt/truncation."""
    try:
        if p.suffix.lower() == ".gz":
            with gzip.open(p, "rb") as f:
                data = f.read(MAX_BYTES + 1)
        else:
            with open(p, "rb") as f:
                data = f.read(MAX_BYTES + 1)
    except (OSError, EOFError, gzip.BadGzipFile, zlib.error) as exc:
        return None, f"corrupt: {exc}"
    if len(data) > MAX_BYTES:
        return data[:MAX_BYTES], f"truncated: exceeds {MAX_BYTES} bytes"
    return data, None


def read_raw(p: Path) -> bytes | None:
    """Read raw file bytes (.gz decompressed), up to MAX_BYTES."""
    data, err = _read_raw_checked(p)
    if err and data is None:
        return None
    return data


def _is_ci_home_str(hit: str) -> bool:
    return any(hit == h.rstrip("/") or hit.startswith(h) for h in CI_HOMES)


def _is_ci_home_bytes(hit: bytes) -> bool:
    return any(hit == h.rstrip(b"/") or hit.startswith(h) for h in CI_HOMES_BYTES)


def _scan_bytes_range(rel: str, data: bytes, *, max_start: int | None = None) -> list:
    """Scan binary payload bytes for machine-local paths, private repo names, and secrets."""
    home_str = str(Path.home())
    out = []
    if any(h in data for h in _local_hints_bytes_for(home_str)):
        local = _local_path_bytes_re_for(home_str)
        for m in local.finditer(data):
            if max_start is not None and m.start() >= max_start:
                continue
            hit = m.group(0)
            if not _is_ci_home_bytes(hit):
                out.append(("local-path", f"{rel} (binary): {hit.decode('utf-8', 'replace')}"))
    if b"AIRLean-" in data:
        for m in PRIVATE_BYTES.finditer(data):
            if max_start is not None and m.start() >= max_start:
                continue
            out.append(("private", f"{rel} (binary): {m.group(0).decode('utf-8', 'replace')}"))
    if _SECRET_FAST_BYTES_RE.search(data) is not None:
        for m in SECRET_BYTES.finditer(data):
            if max_start is not None and m.start() >= max_start:
                continue
            out.append(("secret", f"{rel} (binary): {m.group(0)[:12].decode('utf-8', 'replace')}..."))
    return out


def scan_bytes(rel: str, data: bytes) -> list:
    """Scan binary payload bytes for machine-local paths, private repo names, and secrets."""
    return _scan_bytes_range(rel, data)


def _scan_stream_chunked(
    rel: str,
    stream,
    *,
    max_bytes: int,
    chunk_size: int | None = None,
    overlap: int | None = None,
) -> tuple[list, int, bool]:
    """Stream-scan a binary member in overlapping chunks up to `max_bytes`.
    Returns `(findings, bytes_read, exceeded_max_bytes)`."""
    cs = STREAM_CHUNK_BYTES if chunk_size is None else chunk_size
    ov = STREAM_OVERLAP_BYTES if overlap is None else overlap
    ov = min(ov, cs // 2) if cs > 1 else 0

    first = stream.read(min(cs, max_bytes) + 1)
    if len(first) > max_bytes:
        return _scan_payload(rel, first[:max_bytes]), max_bytes, True
    if len(first) <= cs:
        return _scan_payload(rel, first), len(first), False

    out: list = []
    chunk = first[:cs]
    pending = first[cs:]
    total_read = len(chunk)
    prev_tail = b""
    exceeded = False

    while True:
        buf = prev_tail + chunk
        remaining = max_bytes - total_read
        if remaining <= 0:
            exceeded = bool(pending or stream.read(1))
            out.extend(_scan_bytes_range(rel, buf))
            break
        want = min(cs, remaining) + 1
        raw_next = pending + stream.read(max(0, want - len(pending)))
        pending = b""
        if not raw_next:
            out.extend(_scan_bytes_range(rel, buf))
            break
        cutoff = max(0, len(buf) - ov)
        out.extend(_scan_bytes_range(rel, buf, max_start=cutoff))
        prev_tail = buf[cutoff:]
        if len(raw_next) > remaining:
            chunk = raw_next[:remaining]
            pending = raw_next[remaining:remaining + 1]
            total_read += len(chunk)
        elif len(raw_next) > cs:
            chunk = raw_next[:cs]
            pending = raw_next[cs:]
            total_read += len(chunk)
        else:
            chunk = raw_next
            total_read += len(chunk)

    return out, total_read, exceeded


def tree_files(root: Path | None) -> list:
    """(relative path, absolute path) of every file of the tree."""
    if root is not None:
        out = []
        for d, dirs, names in os.walk(root):
            dirs[:] = [x for x in dirs if x != ".git"]
            out += [(os.path.relpath(os.path.join(d, n), root), Path(d, n)) for n in names]
        return sorted(out)
    top = subprocess.run(["git", "rev-parse", "--show-toplevel"], capture_output=True, text=True, check=True)
    top = Path(top.stdout.strip())
    names = subprocess.run(["git", "-C", str(top), "ls-files", "-z"], capture_output=True, check=True).stdout
    return [(n, top / n) for n in names.decode().split("\0") if n and (top / n).is_file()]


def read_text(p: Path) -> str | None:
    """The file as text (.gz decompressed); None for a binary file."""
    data = read_raw(p)
    if data is None:
        return None
    if b"\0" in data[:8192]:
        return None
    return data.decode("utf-8", errors="replace")


def scan_text(rel: str, text: str) -> list:
    """(check, "path:line: excerpt") failures in one file's text."""
    home_str = str(Path.home())
    # Bundled upstream Lean 4 third-party license notices carry copyright-holder emails.
    skip_email = rel.endswith(("!airlean/_lean/licenses/Lean-LICENSE", "!airlean/_lean/licenses/Lean-LICENSES"))
    out = []
    if "/" in text and any(h in text for h in _local_hints_for(home_str)):
        local = _local_path_re_for(home_str)
        for m in local.finditer(text):
            if not _is_ci_home_str(m.group(0)):
                ln = text.count("\n", 0, m.start()) + 1
                out.append(("local-path", f"{rel}:{ln}: {m.group(0)}"))
    if "AIRLean-" in text:
        for m in PRIVATE_STR.finditer(text):
            ln = text.count("\n", 0, m.start()) + 1
            out.append(("private", f"{rel}:{ln}: {m.group(0)}"))
    if _SECRET_FAST_RE.search(text) is not None:
        for m in SECRET.finditer(text):
            ln = text.count("\n", 0, m.start()) + 1
            out.append(("secret", f"{rel}:{ln}: {m.group(0)[:12]}..."))
    if "@" in text and not skip_email and _EMAIL_FAST_RE.search(text) is not None:
        for m in EMAIL.finditer(text):
            if not EMAIL_OK.search(m.group(0)):
                ln = text.count("\n", 0, m.start()) + 1
                out.append(("email", f"{rel}:{ln}: {m.group(0)}"))
    return out


def cells(row: str) -> list:
    """The cells of a Markdown table row (`\\|` is a literal bar)."""
    return [c.strip() for c in re.split(r"(?<!\\)\|", row.strip().strip("|"))]


REPORTED = re.compile(r"\breported\b[^|]*?(?:#\d+|https?://)|\bfixed (?:on main|in v\S+)|GHSA-\w{4}-\w{4}-\w{4}|\bFB\d{6,}\b", re.I)


def unreported_bugs(text: str) -> list:
    """Ids of BUGS.md section A rows whose "Status upstream" cell names no filed report."""
    section = text.split("\n## A.", 1)[-1].split("\n## B.", 1)[0] if "\n## A." in text else ""
    out, col = [], None
    for line in section.splitlines():
        if not line.startswith("|"):
            continue
        c = cells(line)
        if col is None:
            col = next((i for i, h in enumerate(c) if h.lower().startswith("status upstream")), None)
            continue
        if col is not None and len(c) > col and re.fullmatch(r"[A-Z]\d+", c[0]) and not REPORTED.search(c[col]):
            out.append(c[0])
    return out


def untriaged_leads(text: str) -> list:
    """First cells of the body rows of tables under a heading that says "untriaged"."""
    out, inside, prev = [], False, ""
    for line in text.splitlines():
        if line.startswith("#"):
            inside = "untriaged" in line.lower()
        elif inside and line.startswith("|") and prev.startswith("|") and not re.fullmatch(r"\|[\s|:-]+", line.strip()):
            out.append(cells(line)[0])      # not the header row, not the separator
        prev = line
    return [x for x in out if x]


def leads(files: list) -> list:
    out = []
    for rel, p in files:
        if rel == "BUGS.md" and (t := read_text(p)):
            ids = unreported_bugs(t)
            if ids:
                out.append(f"BUGS.md section A: {len(ids)} rows with no filed report: {', '.join(ids)}")
        elif rel.endswith(".md") and (t := read_text(p)):
            out += [f"{rel}: untriaged lead: {x[:100]}" for x in untriaged_leads(t)]
    return out


def _tar_mode(low: str) -> str | None:
    if low.endswith((".tar.gz", ".tgz")):
        return "r:gz"
    if low.endswith(".tar.bz2"):
        return "r:bz2"
    if low.endswith(".tar.xz"):
        return "r:xz"
    return None


def _read_archive_checked(
    rel: str,
    *,
    path: Path | None = None,
    blob: bytes | None = None,
    max_bytes: int | None = None,
) -> tuple[list[tuple[str, bytes]], list[tuple[str, str]]]:
    """Return `(entries, errors)` for `.tar.{gz,bz2,xz}`/`.tgz`/`.zip`/`.npz`/`.whl`."""
    out: list[tuple[str, bytes]] = []
    errs: list[tuple[str, str]] = []
    total_budget = MAX_BYTES if max_bytes is None else max_bytes
    budget = total_budget
    low = (path.name if path is not None else rel).lower()
    tmode = _tar_mode(low)
    try:
        if tmode is not None:
            opener = (
                tarfile.open(path, tmode)
                if path is not None
                else tarfile.open(fileobj=io.BytesIO(blob or b""), mode=tmode)
            )
            with opener as tf:
                for m in tf.getmembers():
                    if not m.isfile():
                        continue
                    if budget <= 0:
                        errs.append(("archive", f"{rel}: exceeded cumulative {total_budget}-byte archive budget"))
                        break
                    f = tf.extractfile(m)
                    if f is None:
                        continue
                    cap = min(budget, 4 << 20)
                    data = f.read(cap + 1)
                    if len(data) > cap:
                        errs.append(("archive", f"{rel}!{m.name}: truncated at {cap} bytes"))
                        data = data[:cap]
                    budget -= len(data)
                    out.append((m.name, data))
        elif low.endswith((".zip", ".npz", ".whl")):
            is_whl = low.endswith(".whl")
            if is_whl and max_bytes is None:
                total_budget = WHL_MAX_BYTES
                budget = total_budget
            zsrc = path if path is not None else io.BytesIO(blob or b"")
            with zipfile.ZipFile(zsrc, "r") as zf:
                for info in zf.infolist():
                    if info.is_dir():
                        continue
                    if budget <= 0:
                        errs.append(("archive", f"{rel}: exceeded cumulative {total_budget}-byte archive budget"))
                        break
                    cap = min(budget, (4 << 20) if not is_whl else (64 << 20))
                    with zf.open(info, "r") as f:
                        data = f.read(cap + 1)
                    if len(data) > cap:
                        errs.append(("archive", f"{rel}!{info.filename}: truncated at {cap} bytes"))
                        data = data[:cap]
                    budget -= len(data)
                    out.append((info.filename, data))
    except (OSError, tarfile.TarError, zipfile.BadZipFile, EOFError, zlib.error) as exc:
        errs.append(("archive", f"{rel}: corrupt archive: {exc}"))
    return out, errs


def _audit_archive_member(
    m_rel: str,
    member_name: str,
    data: bytes,
    *,
    depth: int,
    max_depth: int,
    budget_box: list[int],
) -> list[tuple[str, str]]:
    """Audit one extracted archive member, recursing into nested archives and `.gz` blobs."""
    m_low = member_name.lower()
    if m_low.endswith(ARCHIVE_SUFFIXES):
        if depth >= max_depth:
            return [("archive", f"{m_rel}: nested archive exceeds max depth {max_depth}")]
        return _audit_archive(
            m_rel, blob=data, _depth=depth + 1, _max_depth=max_depth, _budget_box=budget_box
        )
    if m_low.endswith(".gz"):
        if depth >= max_depth:
            return [("archive", f"{m_rel}: nested archive exceeds max depth {max_depth}")]
        gz_cap = min(max(budget_box[0], 0), MAX_BYTES)
        if gz_cap <= 0:
            return [("archive", f"{m_rel}: exceeded cumulative archive budget")]
        try:
            with gzip.GzipFile(fileobj=io.BytesIO(data), mode="rb") as gf:
                decomp = gf.read(gz_cap + 1)
        except (OSError, EOFError, gzip.BadGzipFile, zlib.error) as exc:
            return [("archive", f"{m_rel}: corrupt gzip: {exc}")]
        fails: list[tuple[str, str]] = []
        if len(decomp) > gz_cap:
            fails.append(("archive", f"{m_rel}: truncated at {gz_cap} bytes"))
            decomp = decomp[:gz_cap]
        budget_box[0] -= len(decomp)
        fails += _scan_payload(m_rel, decomp)
        return fails
    return _scan_payload(m_rel, data)


def _audit_archive(
    rel: str,
    *,
    path: Path | None = None,
    blob: bytes | None = None,
    _depth: int = 0,
    _max_depth: int = MAX_ARCHIVE_DEPTH,
    _budget_box: list[int] | None = None,
) -> list[tuple[str, str]]:
    """Audit all members of `.tar.{gz,bz2,xz}`/`.tgz`/`.zip`/`.npz`/`.whl`.
    Bundled binaries inside `.whl` (`airlean/_lean/{bin,lib}/`) are scanned in overlapping
    chunks up to `WHL_MAX_BYTES` so large libraries like `libleanshared.dylib` are never
    silently truncated."""
    fails: list[tuple[str, str]] = []
    low = (path.name if path is not None else rel).lower()
    is_whl = low.endswith(".whl")
    total_budget = WHL_MAX_BYTES if is_whl else MAX_BYTES
    budget_box = [total_budget] if _budget_box is None else _budget_box
    tmode = _tar_mode(low)
    if tmode is not None:
        cap_budget = max(budget_box[0], 0)
        entries, aerrs = _read_archive_checked(rel, path=path, blob=blob, max_bytes=cap_budget)
        fails += aerrs
        for member, data in entries:
            budget_box[0] -= len(data)
            fails += _audit_archive_member(
                f"{rel}!{member}", member, data, depth=_depth, max_depth=_max_depth, budget_box=budget_box
            )
        return fails
    if not low.endswith((".zip", ".npz", ".whl")):
        return fails

    zsrc = path if path is not None else io.BytesIO(blob or b"")
    try:
        with zipfile.ZipFile(zsrc, "r") as zf:
            for info in zf.infolist():
                if info.is_dir():
                    continue
                if budget_box[0] <= 0:
                    fails.append(("archive", f"{rel}: exceeded cumulative {total_budget}-byte archive budget"))
                    break
                is_bundled_bin = is_whl and info.filename.startswith(("airlean/_lean/bin/", "airlean/_lean/lib/"))
                if is_bundled_bin:
                    with zf.open(info, "r") as f:
                        m_fails, read_bytes, exceeded = _scan_stream_chunked(
                            f"{rel}!{info.filename}", f, max_bytes=budget_box[0],
                        )
                    fails.extend(m_fails)
                    budget_box[0] -= read_bytes
                    if exceeded:
                        fails.append(("archive", f"{rel}: exceeded cumulative {total_budget}-byte archive budget"))
                        break
                    continue
                cap = min(budget_box[0], (4 << 20) if not is_whl else (64 << 20))
                with zf.open(info, "r") as f:
                    data = f.read(cap + 1)
                if len(data) > cap:
                    fails.append(("archive", f"{rel}!{info.filename}: truncated at {cap} bytes"))
                    data = data[:cap]
                budget_box[0] -= len(data)
                fails += _audit_archive_member(
                    f"{rel}!{info.filename}",
                    info.filename,
                    data,
                    depth=_depth,
                    max_depth=_max_depth,
                    budget_box=budget_box,
                )
    except (OSError, zipfile.BadZipFile, EOFError, zlib.error) as exc:
        fails.append(("archive", f"{rel}: corrupt archive: {exc}"))
    return fails


def read_archive_entries(p: Path) -> list[tuple[str, bytes]]:
    """Return `[(member_name, raw_bytes), ...]` for members inside supported archives."""
    entries, _ = _read_archive_checked(p.name, path=p)
    return entries


def _scan_payload(rel: str, data: bytes) -> list:
    if b"\0" in data[:8192]:
        return scan_bytes(rel, data)
    return scan_text(rel, data.decode("utf-8", errors="replace"))


def audit_git_ref(ref: str) -> tuple[int, list, list]:
    """Audit committed tree contents of git revision `ref` directly from git object storage."""
    top = Path(subprocess.run(["git", "rev-parse", "--show-toplevel"],
                              capture_output=True, text=True, check=True).stdout.strip())
    names_raw = subprocess.run(["git", "-C", str(top), "ls-tree", "-r", "-z", "--name-only", ref],
                               capture_output=True, check=True).stdout
    rels = [n for n in names_raw.decode("utf-8", errors="replace").split("\0") if n]
    me_rel = os.path.relpath(Path(__file__).resolve(), top)
    fails: list = []
    lead_out: list = []
    for rel in rels:
        top_dir = rel.split("/", 1)[0]
        if top_dir in FORBIDDEN_TOP_DIRS:
            fails.append((top_dir, rel))
        if rel == me_rel:
            continue
        raw_blob = subprocess.run(["git", "-C", str(top), "show", f"{ref}:{rel}"],
                                  capture_output=True, check=True).stdout
        low = rel.lower()
        if low.endswith(ARCHIVE_SUFFIXES):
            fails += _audit_archive(rel, blob=raw_blob)
            continue
        if low.endswith(".gz"):
            try:
                with gzip.GzipFile(fileobj=io.BytesIO(raw_blob), mode="rb") as gf:
                    blob = gf.read(MAX_BYTES + 1)
            except (OSError, EOFError, gzip.BadGzipFile, zlib.error) as exc:
                fails.append(("archive", f"{rel}: corrupt gzip: {exc}"))
                continue
        else:
            blob = raw_blob
        if len(blob) > MAX_BYTES:
            fails.append(("archive", f"{rel}: truncated at {MAX_BYTES} bytes"))
            blob = blob[:MAX_BYTES]
        fails += _scan_payload(rel, blob)
        if b"\0" not in blob[:8192]:
            text = blob.decode("utf-8", errors="replace")
            if rel == "BUGS.md":
                ids = unreported_bugs(text)
                if ids:
                    lead_out.append(f"BUGS.md section A: {len(ids)} rows with no filed report: {', '.join(ids)}")
            elif rel.endswith(".md"):
                lead_out += [f"{rel}: untriaged lead: {x[:100]}" for x in untriaged_leads(text)]
    return len(rels), fails, lead_out


def _audit_one(me: Path, item: tuple[str, Path]) -> list:
    rel, p = item
    if p.resolve() == me:
        return []
    low = p.name.lower()
    if low.endswith(ARCHIVE_SUFFIXES):
        return _audit_archive(rel, path=p)
    data, err = _read_raw_checked(p)
    res: list = []
    if err:
        res.append(("archive", f"{rel}: {err}"))
    if data is not None:
        res += _scan_payload(rel, data)
    return res


def audit(files: list) -> list:
    me = Path(__file__).resolve()
    out = []
    for rel, _ in files:
        top = rel.split("/", 1)[0]
        if top in FORBIDDEN_TOP_DIRS:
            out.append((top, rel))
    local_path_re()
    local_path_bytes_re()
    for it in files:
        out.extend(_audit_one(me, it))
    return out


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0],
                                 formatter_class=argparse.RawDescriptionHelpFormatter,
                                 epilog=__doc__.split("\n\n", 2)[2])
    ap.add_argument("tree", nargs="?", type=Path, help="the directory to audit (default: git ls-files)")
    ap.add_argument("--git-ref", default=None,
                    help="audit committed blob contents of a git ref (e.g. HEAD) instead of the working tree")
    ap.add_argument("--fail-on-leads", action="store_true",
                    help="also fail on unreported bugs and untriaged leads")
    a = ap.parse_args(argv)
    if a.git_ref is not None:
        if a.tree is not None:
            ap.error("--git-ref cannot be combined with a TREE directory")
        nfiles, fails, report = audit_git_ref(a.git_ref)
    else:
        if a.tree is not None and not a.tree.is_dir():
            ap.error(f"{a.tree}: not a directory")
        files = tree_files(a.tree)
        nfiles, fails, report = len(files), audit(files), leads(files)
    for check, what in fails:
        print(f"FAIL {check}: {what}")
    for what in report:
        print(f"{'FAIL' if a.fail_on_leads else 'note'} lead: {what}")
    bad = len(fails) + (len(report) if a.fail_on_leads else 0)
    print(f"{nfiles} files: {len(fails)} failures, {len(report)} lead reports"
          + ("" if a.fail_on_leads else " (not failing; --fail-on-leads)"))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
