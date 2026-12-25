#!/usr/bin/env python3
"""Repository audit & Lean architecture linter (run by scripts/preflight.sh).

    python scripts/audit.py [TREE] [--fail-on-leads]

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

  lead        a row of docs/bugs.md section A whose "Status upstream" names no filed report
              ("reported #N", "fixed on main", "fixed in vX", an advisory id GHSA-..., a Feedback
              id FB...); a row of a table under a heading that says "untriaged", in any Markdown file

Exit status: 0 nothing to fail on, 1 a failure, 2 usage error.

As a pre-push check of the public repository, save as .git/hooks/pre-push (executable):

    #!/bin/sh
    exec python3 scripts/audit.py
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
    """Ids of docs/bugs.md section A rows whose "Status upstream" cell names no filed report."""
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
        if rel == "docs/bugs.md" and (t := read_text(p)):
            ids = unreported_bugs(t)
            if ids:
                out.append(f"docs/bugs.md section A: {len(ids)} rows with no filed report: {', '.join(ids)}")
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
            if rel == "docs/bugs.md":
                ids = unreported_bugs(text)
                if ids:
                    lead_out.append(f"docs/bugs.md section A: {len(ids)} rows with no filed report: {', '.join(ids)}")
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


# --- Lean architecture lint (formerly scripts/arch_lint.py) ---

ROOT = Path(__file__).resolve().parent.parent
MAX_PARTIAL_DEFS = 0
_PARTIAL_RE = re.compile(r"\bpartial\s+def\b")

NO_WILDCARD_CLASSIFIERS: tuple[tuple[str, str, str], ...] = (
    ("lean/AIRLean/Verdict/Assumptions.lean", "AssumptionCategory", "AssumptionCategory.toString"),
    ("lean/AIRLean/Verdict/Assumptions.lean", "TriggerState", "TriggerState.toJson"),
    ("lean/AIRLean/Verdict/StopReasons.lean", "StopReason", "StopReason.code"),
    ("lean/AIRLean/Verdict/StopReasons.lean", "CheckStatus", "CheckStatus.toString"),
    ("lean/AIRLean/Verdict/KernelIdentity.lean", "Outcome", "Outcome.name"),
    ("lean/AIRLean/Verdict/Select.lean", "Outcome", "Outcome.str"),
    ("lean/AIRLean/Rec/Cert.lean", "Verdict", "Verdict.text"),
    ("lean/AIRLean/Rec/Cert.lean", "Verdict", "Verdict.exit"),
)
FAIL_CLOSED_DISPATCHERS: tuple[tuple[str, str, str], ...] = (
    ("lean/AIRLean/Verdict/Seal.lean", "allowed", "[]"),
)
_DECL_BOUNDARY = (
    r"(?=^(?:def|private\s+def|protected\s+def|theorem|lemma|structure|inductive|"
    r"abbrev|instance|open|namespace|end|section|mutual)\b|\Z)"
)


_ARCH_JUMP = re.compile(r'/-|--|"')
_ARCH_COMMENT_JUMP = re.compile(r'/-|-/')
_ARCH_STR_END = re.compile(r'[^"\\]+|\\.|"')


def _strip_lean_comments(text: str) -> str:
    out: list[str] = []
    i, n = 0, len(text)
    while i < n:
        m = _ARCH_JUMP.search(text, i)
        if m is None:
            out.append(text[i:])
            break
        if m.start() > i:
            out.append(text[i : m.start()])
        i = m.start()
        tok = m.group(0)
        if tok == "/-":
            depth, start, i = 1, i, i + 2
            while i < n and depth:
                cm = _ARCH_COMMENT_JUMP.search(text, i)
                if cm is None:
                    i = n
                    break
                depth += 1 if cm.group(0) == "/-" else -1
                i = cm.end()
            nl = text.count("\n", start, i)
            if nl:
                out.append("\n" * nl)
        elif tok == "--":
            j = text.find("\n", i)
            i = n if j < 0 else j
        else:  # tok == '"'
            j = i + 1
            while j < n:
                sm = _ARCH_STR_END.match(text, j)
                if sm is None:
                    j += 1
                    continue
                j = sm.end()
                if sm.group(0) == '"':
                    break
            out.append(text[i:j])
            i = j
    return "".join(out)


def _check_partial_def_ratchet(root: Path) -> list[str]:
    count = 0
    for p in sorted((root / "lean" / "AIRLean").rglob("*.lean")):
        raw = p.read_text(encoding="utf-8")
        if "partial" not in raw:
            continue
        count += len(_PARTIAL_RE.findall(_strip_lean_comments(raw)))
    return [f"lean/AIRLean partial def count {count} exceeds {MAX_PARTIAL_DEFS}"] if count > MAX_PARTIAL_DEFS else []


def _lean_inductive_ctors(cleaned: str, name: str) -> list[str] | None:
    m = re.search(rf"^inductive\s+{re.escape(name)}\b.*?\bwhere\b\n(.*?){_DECL_BOUNDARY}", cleaned, re.M | re.S)
    if not m:
        return None
    ctors: list[str] = []
    for line in m.group(1).splitlines():
        s = line.strip()
        if s.startswith("deriving "):
            break
        if cm := re.match(r"^\|\s*([A-Za-z_][A-Za-z0-9_']*)\b", s):
            ctors.append(cm.group(1))
    return ctors


def _lean_def_body(cleaned: str, name: str) -> str | None:
    m = re.search(
        rf"^(?:@\[[^\]]*\]\s+)*(?:private\s+|protected\s+)?def\s+{re.escape(name)}\b.*?{_DECL_BOUNDARY}",
        cleaned,
        re.M | re.S,
    )
    return m.group(0) if m else None


def _lean_match_arms(body: str) -> list[tuple[str, str]]:
    flat = re.sub(r"\s+", " ", body).strip()
    arms: list[tuple[str, str]] = []
    for chunk in re.split(r"(?:^|\s)\|\s+", flat)[1:]:
        lhs, rhs = chunk.split("=>", 1) if "=>" in chunk else (chunk, "")
        arms.append((lhs.strip(), rhs.strip()))
    return arms


def _is_wildcard(pat: str) -> bool:
    return any(f.strip() == "_" for alt in re.split(r"\s+\|\s+", pat) for f in alt.split(","))


def _check_no_wildcard_classifiers(root: Path) -> list[str]:
    errors: list[str] = []
    cache: dict[str, str] = {}

    def load(rel: str) -> str | None:
        if rel not in cache:
            p = root / rel
            if not p.is_file():
                errors.append(f"{rel}: missing file for --no-wildcard check")
                return None
            cache[rel] = _strip_lean_comments(p.read_text(encoding="utf-8"))
        return cache[rel]

    for rel, ind_name, def_name in NO_WILDCARD_CLASSIFIERS:
        if (cleaned := load(rel)) is None:
            continue
        ctors = _lean_inductive_ctors(cleaned, ind_name)
        body = _lean_def_body(cleaned, def_name)
        arms = _lean_match_arms(body) if body else []
        if not ctors or not arms:
            errors.append(f"{rel}: missing inductive `{ind_name}` or classifier `def {def_name}`")
            continue
        for lhs, _ in arms:
            if _is_wildcard(lhs):
                errors.append(f"{rel}: `def {def_name}` has forbidden wildcard arm `| {lhs} => ...`")
        all_lhs = " ".join(lhs for lhs, _ in arms)
        for c in ctors:
            if not re.search(rf"(?:\.|{re.escape(ind_name)}\.){re.escape(c)}\b", all_lhs):
                errors.append(f"{rel}: `def {def_name}` omits explicit arm for `{ind_name}.{c}`")

    for rel, def_name, expected_rhs in FAIL_CLOSED_DISPATCHERS:
        if (cleaned := load(rel)) is None:
            continue
        body = _lean_def_body(cleaned, def_name)
        arms = _lean_match_arms(body) if body else []
        wild = [rhs for lhs, rhs in arms if _is_wildcard(lhs)]
        if not wild or any(r != expected_rhs for r in wild):
            errors.append(f"{rel}: `def {def_name}` must fail closed with `| _ => {expected_rhs}`")
    return errors


def check_all(root: Path = ROOT) -> list[str]:
    return _check_partial_def_ratchet(root) + _check_no_wildcard_classifiers(root)


# --- Lean forbidden-construct scanner (formerly scripts/lean_forbidden.py) ---

try:
    import tomllib
except ImportError:  # Python < 3.11 (e.g. /usr/bin/python3)
    tomllib = None  # type: ignore[assignment]

# word -> why it is forbidden
FORBIDDEN = {
    "sorry": "an unproved goal",
    "sorryAx": "direct sorry axiom",
    "mkSorry": "synthesizes sorry",
    "byAsSorry": "turns failed tactics into sorry",
    "admit": "an unproved goal",
    "admitGoal": "admits a goal",
    "native_decide": "trusts the compiler (Lean.ofReduceBool)",
    "ofReduceBool": "trusts the compiler",
    "ofReduceNat": "trusts the compiler",
    "trustCompiler": "trusts the compiler",
    "axiom": "a new axiom (only propext, Classical.choice and Quot.sound are allowed)",
    "axiomDecl": "adds an axiom declaration",
    "addDecl": "adds a declaration directly to the environment",
    "addAndCompile": "adds and compiles a declaration directly in the environment",
    "bv_decide": "kept out of library theorems; runtime SAT answers go through LRAT checking",
    "csimp": "replaces code at runtime without kernel-level definitional equality",
    "implemented_by": "runs code the kernel never checked in place of the definition",
    "extern": "runs foreign code in place of the definition",
    "unsafe": "unchecked code",
    "skipKernelTC": "skips the kernel's type check",
    "addDeclWithoutChecking": "adds a declaration bypassing the kernel type checker",
    "debug": "a debug option can skip checks",
}
WORD = re.compile(r"[A-Za-z_][A-Za-z0-9_'!?]*")
_INTERP_PREFIX = re.compile(
    r"(?:(?:^|[^A-Za-z0-9_'])(?:[smf]!|println!|reportIssue!|reportDbgIssue!|reportEMatchIssue!"
    r"|throwError|logInfo|logWarning|logError|dbg_trace)"
    r"|(?:^|[^A-Za-z0-9_'])(?:(?:Macro\.)?trace|trace_goal)\s*\[[^\]]*\])\s*$"
)
_INTERP_1ARG_MACROS = frozenset({
    "throwErrorAt",
    "throwNamedError",
    "logInfoAt",
    "logWarningAt",
    "logErrorAt",
    "logNamedError",
    "logNamedWarning",
})
_INTERP_2ARG_MACROS = frozenset({
    "throwNamedErrorAt",
    "logNamedErrorAt",
    "logNamedWarningAt",
})
_FORBIDDEN_WORD_RE = re.compile(
    r"(?<![A-Za-z0-9_'])("
    + "|".join(sorted((re.escape(k) for k in FORBIDDEN), key=len, reverse=True))
    + r"|ofReduce[A-Za-z0-9_'!?]*)(?![A-Za-z0-9_'!?])"
)
# Fast literal pre-filter: `strip()` only blanks comments/strings with spaces/newlines, so any
# match of `_FORBIDDEN_WORD_RE` in stripped code must contain one of these exact substrings.
_FAST_NEEDLES = tuple(sorted((*FORBIDDEN.keys(), "ofReduce"), key=len, reverse=True))
_CODE_JUMP = re.compile(r'/-|--|«|"|\'')
_CODE_JUMP_BRACE = re.compile(r'/-|--|«|"|\'|\{|\}')
_COMMENT_JUMP = re.compile(r'/-|-/')
_PLAIN_STR_END = re.compile(r'[^"\\]+|\\.|"')
_TRAILING_ATOM_RE = re.compile(r"(?:^|(?<=[\s(\[{,;:]))(?:`+[A-Za-z0-9_'.«»!?]+|[A-Za-z0-9_'.«»!?]+)$")
_TRAILING_MACRO_RE = re.compile(r"(?:^|[^A-Za-z0-9_'])([A-Za-z_][A-Za-z0-9_']*)$")


def _forbidden_reason(w: str) -> str | None:
    if w in FORBIDDEN:
        return FORBIDDEN[w]
    if w.startswith("ofReduce"):
        return "trusts the compiler (ofReduce*)"
    return None


def _is_raw_string_start(text: str, i: int) -> int | None:
    """If `text[i:]` starts a Lean raw string `r"..."` or `r#*"..."#*`, return the number of `#`s."""
    if text[i] != "r":
        return None
    if i > 0 and (text[i - 1].isalnum() or text[i - 1] in "_'"):
        return None
    j = i + 1
    n = len(text)
    while j < n and text[j] == "#":
        j += 1
    if j < n and text[j] == '"':
        return j - (i + 1)
    return None


def _char_literal_end(text: str, i: int) -> int | None:
    """If `text[i:]` starts a Lean char literal `'x'` or `'\\...'`, return index past closing `'`."""
    n = len(text)
    if text[i] != "'" or i + 2 >= n:
        return None
    if i > 0 and (text[i - 1].isalnum() or text[i - 1] in "_'"):
        return None
    if text[i + 1] == "\\":
        if i + 3 >= n:
            return None
        nl = text.find("\n", i + 2)
        end = text.find("'", i + 3, nl if nl >= 0 else n)
        return None if end < 0 else end + 1
    if text[i + 1] not in ("\n", "'") and text[i + 2] == "'":
        return i + 3
    return None


def _peel_lean_arg(s: str) -> str | None:
    """Peel one trailing Lean expression argument (parenthesized/bracketed or atomic token) from `s`."""
    s = s.rstrip()
    if not s:
        return None
    if s[-1] in (")", "]"):
        close_ch = s[-1]
        open_ch = "(" if close_ch == ")" else "["
        depth = 0
        for pos in range(len(s) - 1, -1, -1):
            if s[pos] == close_ch:
                depth += 1
            elif s[pos] == open_ch:
                depth -= 1
                if depth == 0:
                    return s[:pos].rstrip()
        return None
    m = _TRAILING_ATOM_RE.search(s)
    if m:
        return s[: m.start()].rstrip()
    return None


def _trailing_macro_name(s: str) -> str | None:
    m = _TRAILING_MACRO_RE.search(s)
    return m.group(1) if m else None


def _preceded_by_interp_prefix(out: list[str]) -> bool:
    """Return True if stripped output before `"` ends with an interpolation prefix (including
    macros taking 1–2 intervening arguments before the interpolated string), ignoring any
    amount of intervening whitespace or blanked comments."""
    idx = len(out) - 1
    while idx >= 0 and not out[idx].strip():
        idx -= 1
    if idx < 0:
        return False

    limit = 4096 if out[idx].rstrip().endswith("]") else 512
    chunks: list[str] = []
    non_ws = 0
    while idx >= 0 and non_ws < limit:
        part = out[idx]
        stripped = part.strip()
        if stripped:
            chunks.append(part)
            non_ws += len(stripped)
        elif chunks and not chunks[-1][:1].isspace():
            chunks.append(" ")
        idx -= 1

    tail = "".join(reversed(chunks)).rstrip()
    if not tail:
        return False
    if _INTERP_PREFIX.search(tail):
        return True
    rem1 = _peel_lean_arg(tail)
    if rem1:
        if _trailing_macro_name(rem1) in _INTERP_1ARG_MACROS:
            return True
        rem2 = _peel_lean_arg(rem1)
        if rem2 and _trailing_macro_name(rem2) in _INTERP_2ARG_MACROS:
            return True
    return False


def _strip_interp_string(text: str, i: int, out: list[str]) -> int:
    """Blank literal text of an interpolated string starting at `text[i] == '"'`,
    preserving Lean code inside `{...}` interpolations."""
    n = len(text)
    out.append(" ")
    j = i + 1
    while j < n:
        ch = text[j]
        if ch == "\\":
            out.append("  " if j + 1 < n and text[j + 1] != "\n" else " \n")
            j += 2
        elif ch == '"':
            out.append(" ")
            j += 1
            break
        elif ch == "{":
            out.append("{")
            j = _strip_code(text, j + 1, out, stop_at_close_brace=True)
        else:
            out.append("\n" if ch == "\n" else " ")
            j += 1
    return j


def _blank_keep_newlines(s: str) -> str:
    if "\n" not in s:
        return " " * len(s)
    return "\n".join(" " * len(part) for part in s.split("\n"))


def _strip_code(text: str, i: int, out: list[str], *, stop_at_close_brace: bool = False) -> int:
    """Scan Lean code from `i`, blanking comments/strings/chars while preserving code.
    When `stop_at_close_brace` is True, stops after consuming the matching `}`."""
    n = len(text)
    brace = 1 if stop_at_close_brace else 0
    jump_re = _CODE_JUMP_BRACE if stop_at_close_brace else _CODE_JUMP
    while i < n:
        m = jump_re.search(text, i)
        if m is None:
            out.append(text[i:])
            return n
        pos = m.start()
        if pos > i:
            out.append(text[i:pos])
        i = pos
        tok = m.group(0)
        if tok == "/-":
            depth = 1
            start = i
            i += 2
            while i < n and depth:
                cm = _COMMENT_JUMP.search(text, i)
                if cm is None:
                    i = n
                    break
                depth += 1 if cm.group(0) == "/-" else -1
                i = cm.end()
            out.append(_blank_keep_newlines(text[start:i]))
        elif tok == "--":
            j = text.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
        elif tok == "«":
            end = text.find("»", i + 1)
            j = n if end < 0 else end + 1
            out.append(text[i:j])
            i = j
        elif tok == '"':
            # Check if preceded immediately by a raw-string opener `r#*` (e.g. `r"`, `r#"`)
            raw_hashes: int | None = None
            k = i - 1
            while k >= 0 and text[k] == "#":
                k -= 1
            if k >= 0 and text[k] == "r" and (k == 0 or not (text[k - 1].isalnum() or text[k - 1] in "_'")):
                raw_hashes = i - 1 - k
            if raw_hashes is not None:
                # Trim the `r#*` already appended to `out[-1]` and blank the full raw string.
                prefix_len = 1 + raw_hashes
                if out and len(out[-1]) >= prefix_len:
                    out[-1] = out[-1][:-prefix_len]
                closing = '"' + ("#" * raw_hashes)
                end = text.find(closing, i + 1)
                j = n if end < 0 else end + len(closing)
                out.append(_blank_keep_newlines(text[k:j]))
                i = j
            else:
                # Find the plain-string extent first; if there is no `{` before the closing `"`,
                # an interpolated string would blank the exact same span, so skip the expensive
                # prefix check completely.
                j = i + 1
                while j < n:
                    sm = _PLAIN_STR_END.match(text, j)
                    if sm is None:
                        j += 1
                        continue
                    j = sm.end()
                    if sm.group(0) == '"':
                        break
                if "{" in text[i:j] and _preceded_by_interp_prefix(out):
                    i = _strip_interp_string(text, i, out)
                else:
                    out.append(_blank_keep_newlines(text[i:j]))
                    i = j
        elif tok == "'":
            if (char_end := _char_literal_end(text, i)) is not None:
                out.append(" " * (char_end - i))
                i = char_end
            else:
                out.append("'")
                i += 1
        elif tok == "{":
            brace += 1
            out.append("{")
            i += 1
        else:  # tok == "}"
            brace -= 1
            out.append("}")
            i += 1
            if brace == 0:
                return i
    return i


def strip(text: str) -> str:
    """Text with comments, doc comments and string/char literals blanked (newlines kept).
    Interpolated `{...}` blocks inside strings are preserved so forbidden tokens inside
    `s!`, `m!`, `f!`, `throwError`, `logInfo`, or `trace[...]` strings are still scanned."""
    out: list[str] = []
    _strip_code(text, 0, out)
    return "".join(out)


def _scan_text(text: str, rel: Path, lineno: int | None = None) -> list[str]:
    if not any(tok in text for tok in _FAST_NEEDLES):
        return []
    bad: list[str] = []
    for m in _FORBIDDEN_WORD_RE.finditer(text):
        w = m.group(1)
        if w == "debug":
            # `debug` only as an option name (`set_option debug.…`, `«debug».…`, `-Ddebug.…`)
            pos = m.end()
            while pos < len(text) and text[pos] == "»":
                pos += 1
            if pos >= len(text) or text[pos] != ".":
                continue
        reason = _forbidden_reason(w)
        if reason is not None:
            ln = lineno if lineno is not None else text.count("\n", 0, m.start()) + 1
            bad.append(f"{rel}:{ln}: `{w}`: {reason}")
    return bad


def _iter_toml_strings(obj, path: tuple[str, ...] = ()):
    """Yield `(text_to_scan, line_hint)` for every string value and dotted key path in a TOML tree."""
    if isinstance(obj, str):
        yield obj, obj
    elif isinstance(obj, dict):
        if not obj and path:
            yield ".".join(path), path[-1]
        for k, v in obj.items():
            if isinstance(k, str):
                sub = (*path, k)
                if isinstance(v, dict) and v:
                    yield from _iter_toml_strings(v, sub)
                else:
                    yield ".".join(sub), k
                    yield from _iter_toml_strings(v, sub)
            else:
                yield from _iter_toml_strings(v, path)
    elif isinstance(obj, list):
        for item in obj:
            yield from _iter_toml_strings(item, ())


def _strip_toml_comments(raw: str) -> str:
    """Strip TOML `#` comments outside quoted strings (including multiline `\"\"\"`/`'''`)."""
    out: list[str] = []
    i = 0
    n = len(raw)
    state: str | None = None
    while i < n:
        ch = raw[i]
        if state is None:
            if raw.startswith('"""', i):
                state = '"""'
                out.append('"""')
                i += 3
            elif raw.startswith("'''", i):
                state = "'''"
                out.append("'''")
                i += 3
            elif ch in ('"', "'"):
                state = ch
                out.append(ch)
                i += 1
            elif ch == "#":
                while i < n and raw[i] != "\n":
                    i += 1
            else:
                out.append(ch)
                i += 1
        elif state == '"':
            if ch == "\\" and i + 1 < n and raw[i + 1] != "\n":
                out.append(raw[i : i + 2])
                i += 2
            else:
                out.append(ch)
                if ch in ('"', "\n"):
                    state = None
                i += 1
        elif state == "'":
            out.append(ch)
            if ch in ("'", "\n"):
                state = None
            i += 1
        elif state == '"""':
            if ch == "\\" and i + 1 < n:
                out.append(raw[i : i + 2])
                i += 2
            elif raw.startswith('"""', i):
                end = i + 3
                while end < n and raw[end] == '"' and end - i < 5:
                    end += 1
                out.append(raw[i:end])
                i = end
                state = None
            else:
                out.append(ch)
                i += 1
        else:  # state == "'''"
            if raw.startswith("'''", i):
                end = i + 3
                while end < n and raw[end] == "'" and end - i < 5:
                    end += 1
                out.append(raw[i:end])
                i = end
                state = None
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def _normalize_lake_arg(text: str) -> str:
    """Strip `-D` CLI option prefix so `-DtrustCompiler=1` and `-Ddebug.foo=true` are scanned."""
    return re.sub(r"(?:^|(?<=[\s\"']))-D(?=[A-Za-z_«])", " ", text)


def _find_toml_lineno(raw_toml: str, value: str, hint: str = "") -> int:
    """Return 1-based line number where `value` (or a suffix/hint of it) appears in `raw_toml`, else 1."""
    lines = raw_toml.splitlines()
    candidates: list[str] = []
    for raw in (value, hint):
        s = raw.strip()
        if s and s not in candidates:
            candidates.append(s)
    if "." in value:
        parts = value.split(".")
        for start in range(1, len(parts)):
            suffix = ".".join(parts[start:]).strip()
            if suffix and suffix not in candidates:
                candidates.append(suffix)
    for needle in candidates:
        for idx, line in enumerate(lines, 1):
            if needle in line:
                return idx
    return 1


def _iter_lean_files(root: Path) -> list[Path]:
    """Return sorted `.lean` files under `root`, pruning `.lake` build trees before descending."""
    out: list[Path] = []
    for dirpath, dirs, names in os.walk(root):
        dirs[:] = [d for d in sorted(dirs) if d != ".lake"]
        for name in sorted(names):
            if name.endswith(".lean"):
                out.append(Path(dirpath, name))
    return out


def scan_forbidden(root: Path) -> list[str]:
    bad: list[str] = []
    for path in _iter_lean_files(root):
        raw = path.read_text(encoding="utf-8")
        # `strip()` only blanks comments/strings with spaces/newlines, so it can never synthesize
        # a forbidden token substring absent from `raw`.
        if not any(tok in raw for tok in _FAST_NEEDLES):
            continue
        code = strip(raw)
        bad.extend(_scan_text(code, path.relative_to(root.parent)))
    lakefile = root / "lakefile.toml"
    if lakefile.is_file():
        rel = lakefile.relative_to(root.parent)
        raw_toml = lakefile.read_text(encoding="utf-8")
        if tomllib is not None:
            try:
                parsed = tomllib.loads(raw_toml)
            except tomllib.TOMLDecodeError as exc:
                bad.append(f"{rel}:1: invalid TOML: {exc}")
            else:
                for s, hint in _iter_toml_strings(parsed):
                    hits = _scan_text(_normalize_lake_arg(s), rel, lineno=_find_toml_lineno(raw_toml, s, hint))
                    bad.extend(hits)
        else:
            bad.extend(_scan_text(_normalize_lake_arg(_strip_toml_comments(raw_toml)), rel))
    return bad


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Audit repository trees/archives, Lean architecture invariants, and Lean forbidden constructs.",
    )
    ap.add_argument("tree", nargs="?", type=Path, help="directory to audit (default: git ls-files + Lean checks)")
    ap.add_argument("--git-ref", default=None,
                    help="audit committed blob contents of a git ref (e.g. HEAD) instead of the working tree")
    ap.add_argument("--fail-on-leads", action="store_true",
                    help="also fail on unreported bugs and untriaged leads")
    ap.add_argument("--arch-only", action="store_true",
                    help="run only the Lean architecture lint (partial def ratchet + closed classifiers)")
    ap.add_argument("--no-wildcard", action="store_true",
                    help="run only the Lean closed-classifier wildcard check")
    ap.add_argument("--forbidden", nargs="?", const="lean", default=None, metavar="LEAN_DIR",
                    help="run only the Lean forbidden-construct scan on LEAN_DIR (default: lean)")
    a = ap.parse_args(argv)

    if a.forbidden is not None:
        lean_root = Path(a.forbidden)
        if not lean_root.is_dir():
            print(f"no Lean directory at {lean_root}", file=sys.stderr)
            return 2
        lfiles = _iter_lean_files(lean_root)
        bad_f = scan_forbidden(lean_root)
        for b in bad_f:
            print(b)
        if bad_f:
            print(f"{len(bad_f)} forbidden use(s) in {lean_root}", file=sys.stderr)
            return 1
        print(f"clean: {len(lfiles)} Lean files")
        return 0

    if a.no_wildcard:
        errs = _check_no_wildcard_classifiers(ROOT)
        if errs:
            for e in errs:
                print(f"audit (--no-wildcard): FAIL: {e}", file=sys.stderr)
            return 1
        print("audit (--no-wildcard): clean")
        return 0

    if a.arch_only:
        errs = check_all(ROOT)
        if errs:
            for e in errs:
                print(f"audit (--arch-only): FAIL: {e}", file=sys.stderr)
            return 1
        print("audit (--arch-only): clean")
        return 0

    if a.git_ref is not None:
        if a.tree is not None:
            ap.error("--git-ref cannot be combined with a TREE directory")
        nfiles, fails, report = audit_git_ref(a.git_ref)
    else:
        if a.tree is not None and not a.tree.is_dir():
            ap.error(f"{a.tree}: not a directory")
        files = tree_files(a.tree)
        nfiles, fails, report = len(files), audit(files), leads(files)

    full_repo = a.tree is None and a.git_ref is None
    arch_errs = check_all(ROOT) if full_repo else []
    forb_errs = scan_forbidden(ROOT / "lean") if (full_repo and (ROOT / "lean").is_dir()) else []
    for check, what in fails:
        print(f"FAIL {check}: {what}")
    for e in arch_errs:
        print(f"FAIL arch: {e}")
    for b in forb_errs:
        print(f"FAIL forbidden: {b}")
    for what in report:
        print(f"{'FAIL' if a.fail_on_leads else 'note'} lead: {what}")
    bad = len(fails) + len(arch_errs) + len(forb_errs) + (len(report) if a.fail_on_leads else 0)
    print(f"{nfiles} files: {len(fails)} audit failures, {len(arch_errs)} arch failures, "
          f"{len(forb_errs)} forbidden failures, {len(report)} lead reports"
          + ("" if a.fail_on_leads else " (not failing; --fail-on-leads)"))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
