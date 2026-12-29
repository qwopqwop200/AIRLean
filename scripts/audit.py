#!/usr/bin/env python3
"""Repository audit & Lean architecture linter (run by scripts/preflight.sh).

    python scripts/audit.py [TREE] [--fail-on-leads]

TREE is the exact directory to be squashed into the public commit; without it, the files git
tracks in the current directory's repository, as they are in the working tree. Every text file
is read, every .gz file is read decompressed (recordings), and .whl/.zip/.npz/.tar.* archives
are unpacked and scanned (up to MAX_ARCHIVE_DEPTH / WHL_MAX_BYTES), so the content counts, not
the names alone. It fails (exit 1) on:

  upstream    a path under upstream/ (the private drafts repository's checkout)
  local-path  a machine-local path: /Users/<name>/, /home/<name>/, macOS private
              temp/var-folders paths, or the home directory of whoever runs the audit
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
import ast
import bz2
import gzip
import io
import json
import lzma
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
MAX_ARCHIVE_MEMBERS = 20_000
STREAM_CHUNK_BYTES = 4 << 20
STREAM_OVERLAP_BYTES = 4096
_PRIV = "/pri" + "vate"
_PRIV_B = _PRIV.encode("ascii")
_ARCHIVE_ERRORS = (
    OSError, tarfile.TarError, zipfile.BadZipFile, zipfile.LargeZipFile, EOFError,
    zlib.error, lzma.LZMAError, RuntimeError, NotImplementedError, ValueError, OverflowError, UnicodeDecodeError,
)

SECRET = re.compile(r"\b(?:gh[pousr]_[A-Za-z0-9]{36,}|github_pat_\w{60,}|sk-(?:proj-|ant-)?[A-Za-z0-9_-]{32,}"
                    r"|sk_live_[A-Za-z0-9]{24,}|npm_[A-Za-z0-9]{36}"
                    r"|hf_[A-Za-z0-9]{30,}|(?:AKIA|ASIA)[0-9A-Z]{16}|xox[abposr]-[A-Za-z0-9-]{10,}"
                    r"|pypi-AgEI[A-Za-z0-9_-]{40,}|AIza[0-9A-Za-z_-]{35}|glpat-[A-Za-z0-9_-]{20,})"
                    r"|-----BEGIN (?:[A-Z]+ )?PRIVATE KEY(?: BLOCK)?-----")
# not after "/": a message id in a URL path (lore.kernel.org/x/<id>@host/) is not an address;
# not after a backslash: "\n@pytest.mark.x" in a string literal is a newline and a decorator
EMAIL = re.compile(r"(?<![\w.+/\\-])[\w.+-]{1,64}@[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)*\.[A-Za-z]{2,}\b")
EMAIL_OK = re.compile(r"(?:^|[.@])(?:noreply\.github\.com|example\.(?:com|org))$|^noreply@|^git@github\.com$", re.I)
CI_HOMES = ("/Users/runner/",)      # paths of hosted CI runners quoted from library output


@lru_cache(maxsize=4)
def _local_path_re_for(home_str: str) -> re.Pattern:
    others = (
        r"/Users/(?!Shared(?![\w.-])|runner(?![\w.-]))[\w.-]+(?:/|\b)"
        rf"|/home/[\w.-]+/|{_PRIV}/tmp/|{_PRIV}/var/folders/|/var/folders/[A-Za-z0-9_.-]+/"
    )
    return re.compile(rf"{re.escape(home_str)}(?![\w.-])|{others}" if home_str.strip("/") else others)


def local_path_re() -> re.Pattern:
    return _local_path_re_for(str(Path.home()))


@lru_cache(maxsize=4)
def _local_path_bytes_re_for(home_str: str) -> re.Pattern[bytes]:
    others = (
        rb"/Users/(?!Shared(?![\w.-])|runner(?![\w.-]))[\w.-]+(?:/|\b)|/home/[\w.-]+/|"
        + _PRIV_B + rb"/tmp/|" + _PRIV_B + rb"/var/folders/|/var/folders/[A-Za-z0-9_.-]+/"
    )
    return re.compile(rb"%b(?![\w.-])|%b" % (re.escape(home_str.encode("utf-8")), others) if home_str.strip("/") else others)


def local_path_bytes_re() -> re.Pattern[bytes]:
    return _local_path_bytes_re_for(str(Path.home()))


SECRET_BYTES = re.compile(SECRET.pattern.encode("ascii"))
PRIVATE_STR = re.compile("|".join(PRIVATE_REPOS), re.IGNORECASE)
PRIVATE_BYTES = re.compile("|".join(PRIVATE_REPOS).encode("ascii"), re.IGNORECASE)
CI_HOMES_BYTES = tuple(h.encode("ascii") for h in CI_HOMES)
_SECRET_FAST_RE = re.compile(
    r"gh[pousr]_|github_pat_|sk-|sk_live_|npm_|hf_|AKIA|ASIA|xox|pypi-AgEI|AIza|glpat-|PRIVATE KEY"
)
_SECRET_FAST_BYTES_RE = re.compile(_SECRET_FAST_RE.pattern.encode("ascii"))
_EMAIL_FAST_RE = re.compile(r"[\w.+-]@[A-Za-z0-9-]+\.")
_LOCAL_STATIC_HINTS = ("/Users/", "/home/", _PRIV + "/tmp/", _PRIV + "/var/folders/", "/var/folders/")
_LOCAL_STATIC_HINTS_BYTES = tuple(s.encode("ascii") for s in _LOCAL_STATIC_HINTS)


@lru_cache(maxsize=4)
def _local_hints_for(home_str: str) -> tuple[str, ...]:
    return (home_str, *_LOCAL_STATIC_HINTS) if home_str.strip("/") else _LOCAL_STATIC_HINTS


@lru_cache(maxsize=4)
def _local_hints_bytes_for(home_str: str) -> tuple[bytes, ...]:
    return (home_str.encode("utf-8"), *_LOCAL_STATIC_HINTS_BYTES) if home_str.strip("/") else _LOCAL_STATIC_HINTS_BYTES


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


def _scan_bytes_range(rel: str, data: bytes, *, min_start: int = 0, max_start: int | None = None) -> list:
    """Scan binary payload bytes for machine-local paths, private repo names, and secrets."""
    home_str = str(Path.home())
    out = []
    if any(h in data for h in _local_hints_bytes_for(home_str)):
        local = _local_path_bytes_re_for(home_str)
        for m in local.finditer(data):
            if m.start() < min_start or (max_start is not None and m.start() >= max_start):
                continue
            hit = m.group(0)
            if not _is_ci_home_bytes(hit):
                out.append(("local-path", f"{rel} (binary): {hit.decode('utf-8', 'replace')}"))
    for m in PRIVATE_BYTES.finditer(data):
        if m.start() < min_start or (max_start is not None and m.start() >= max_start):
            continue
        out.append(("private", f"{rel} (binary): {m.group(0).decode('utf-8', 'replace')}"))
    if _SECRET_FAST_BYTES_RE.search(data) is not None:
        for m in SECRET_BYTES.finditer(data):
            if m.start() < min_start or (max_start is not None and m.start() >= max_start):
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
    min_start = 0
    exceeded = False

    while True:
        buf = prev_tail + chunk
        remaining = max_bytes - total_read
        if remaining <= 0:
            exceeded = bool(pending or stream.read(1))
            out.extend(_scan_bytes_range(rel, buf, min_start=min_start))
            break
        want = min(cs, remaining) + 1
        raw_next = pending + stream.read(max(0, want - len(pending)))
        pending = b""
        if not raw_next:
            out.extend(_scan_bytes_range(rel, buf, min_start=min_start))
            break
        cutoff = max(min_start, len(buf) - ov)
        out.extend(_scan_bytes_range(rel, buf, min_start=min_start, max_start=cutoff))
        keep_from = max(0, cutoff - 1)
        prev_tail = buf[keep_from:]
        min_start = cutoff - keep_from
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
        if rel.endswith(".md") and (t := read_text(p)):
            if rel == "docs/bugs.md":
                ids = unreported_bugs(t)
                if ids:
                    out.append(f"docs/bugs.md section A: {len(ids)} rows with no filed report: {', '.join(ids)}")
            out += [f"{rel}: untriaged lead: {x[:100]}" for x in untriaged_leads(t)]
    return out


class _ArchiveBudgetError(Exception):
    pass


class _BoundedStream:
    """Byte-counting stream wrapper capping total decompressed tar bytes (headers + payloads)."""

    def __init__(self, stream, limit: int) -> None:
        self._stream, self._remaining = stream, max(limit, 0)

    def read(self, size: int = -1) -> bytes:
        if self._remaining <= 0:
            if self._stream.read(1):
                raise _ArchiveBudgetError()
            return b""
        chunk = self._stream.read(self._remaining + 1 if (size is None or size < 0) else min(size, self._remaining + 1))
        if len(chunk) > self._remaining:
            raise _ArchiveBudgetError()
        self._remaining -= len(chunk)
        return chunk


_TAR_OPENERS = {
    "gz": lambda f: gzip.GzipFile(fileobj=f, mode="rb"),
    "bz2": lambda f: bz2.BZ2File(f, mode="rb"),
    "xz": lambda f: lzma.LZMAFile(f, mode="rb"),
}


def _tar_mode(low: str) -> str | None:
    for ext, mode in ((".tar.gz", "gz"), (".tgz", "gz"), (".tar.bz2", "bz2"), (".tar.xz", "xz")):
        if low.endswith(ext):
            return mode
    return None


def _walk_tar_stream(
    rel: str, tcomp: str, *, path: Path | None, blob: bytes | None,
    budget_box: list[int], total_budget: int, errs: list[tuple[str, str]], on_link, on_file,
) -> None:
    if budget_box[0] <= 0:
        errs.append(("archive", f"{rel}: exceeded cumulative {total_budget}-byte archive budget"))
        return
    raw_src = open(path, "rb") if path is not None else io.BytesIO(blob or b"")
    decomp = None
    try:
        decomp = _TAR_OPENERS[tcomp](raw_src)
        bounded = _BoundedStream(decomp, budget_box[0] + min(budget_box[0], 1 << 20) + 65536)
        with tarfile.open(fileobj=bounded, mode="r|") as tf:
            for seen, m in enumerate(tf, 1):
                tf.members.clear()
                if seen > MAX_ARCHIVE_MEMBERS:
                    errs.append(("archive", f"{rel}: exceeded {MAX_ARCHIVE_MEMBERS} archive member limit"))
                    break
                if m.issym() or m.islnk():
                    if m.linkname and on_link(m) is False:
                        break
                    continue
                if not m.isfile():
                    continue
                if budget_box[0] <= 0:
                    errs.append(("archive", f"{rel}: exceeded cumulative {total_budget}-byte archive budget"))
                    break
                f = tf.extractfile(m)
                if f is None:
                    continue
                cap = min(budget_box[0], 4 << 20)
                data = f.read(cap + 1)
                truncated = len(data) > cap
                if truncated:
                    errs.append(("archive", f"{rel}!{m.name}: truncated at {cap} bytes"))
                    data = data[:cap]
                budget_box[0] -= len(data)
                on_file(m.name, data)
                if truncated and m.size > cap + (1 << 20):
                    break
    except _ArchiveBudgetError:
        errs.append(("archive", f"{rel}: exceeded cumulative {total_budget}-byte archive budget"))
    finally:
        if decomp is not None:
            decomp.close()
        raw_src.close()


def _read_archive_checked(
    rel: str, *, path: Path | None = None, blob: bytes | None = None, max_bytes: int | None = None,
) -> tuple[list[tuple[str, bytes]], list[tuple[str, str]]]:
    """Return `(entries, errors)` for `.tar.{gz,bz2,xz}`/`.tgz`/`.zip`/`.npz`/`.whl`."""
    out: list[tuple[str, bytes]] = []
    errs: list[tuple[str, str]] = []
    total_budget = MAX_BYTES if max_bytes is None else max_bytes
    budget_box = [total_budget]
    low = (path.name if path is not None else rel).lower()
    tcomp = _tar_mode(low)
    try:
        if tcomp is not None:
            def _on_link(m: tarfile.TarInfo) -> bool | None:
                if budget_box[0] <= 0:
                    errs.append(("archive", f"{rel}: exceeded cumulative {total_budget}-byte archive budget"))
                    return False
                lb = m.linkname.encode("utf-8", "replace")
                budget_box[0] -= min(budget_box[0], len(lb))
                out.append((m.name, lb))
                return None

            _walk_tar_stream(
                rel, tcomp, path=path, blob=blob, budget_box=budget_box, total_budget=total_budget,
                errs=errs, on_link=_on_link, on_file=lambda n, d: out.append((n, d)),
            )
        elif low.endswith((".zip", ".npz", ".whl")):
            is_whl = low.endswith(".whl")
            if is_whl and max_bytes is None:
                total_budget = budget_box[0] = WHL_MAX_BYTES
            zsrc = path if path is not None else io.BytesIO(blob or b"")
            with zipfile.ZipFile(zsrc, "r") as zf:
                for info in zf.infolist():
                    if info.is_dir() and info.file_size == 0 and info.compress_size == 0:
                        continue
                    if budget_box[0] <= 0:
                        errs.append(("archive", f"{rel}: exceeded cumulative {total_budget}-byte archive budget"))
                        break
                    cap = min(budget_box[0], (4 << 20) if not is_whl else (64 << 20))
                    try:
                        with zf.open(info, "r") as f:
                            data = f.read(cap + 1)
                    except _ARCHIVE_ERRORS as exc:
                        errs.append(("archive", f"{rel}!{info.filename}: corrupt archive member: {exc}"))
                        continue
                    if len(data) > cap:
                        errs.append(("archive", f"{rel}!{info.filename}: truncated at {cap} bytes"))
                        data = data[:cap]
                    budget_box[0] -= len(data)
                    out.append((info.filename, data))
    except _ARCHIVE_ERRORS as exc:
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
    tcomp = _tar_mode(low)
    if tcomp is not None:
        try:
            _walk_tar_stream(
                rel, tcomp, path=path, blob=blob, budget_box=budget_box, total_budget=total_budget, errs=fails,
                on_link=lambda m: fails.extend(scan_text(f"{rel}!{m.name}", m.linkname)),
                on_file=lambda n, d: fails.extend(
                    _audit_archive_member(f"{rel}!{n}", n, d, depth=_depth, max_depth=_max_depth, budget_box=budget_box)
                ),
            )
        except _ARCHIVE_ERRORS as exc:
            fails.append(("archive", f"{rel}: corrupt archive: {exc}"))
        return fails
    if not low.endswith((".zip", ".npz", ".whl")):
        return fails
    if budget_box[0] <= 0:
        fails.append(("archive", f"{rel}: exceeded cumulative {total_budget}-byte archive budget"))
        return fails

    zsrc = path if path is not None else io.BytesIO(blob or b"")
    try:
        with zipfile.ZipFile(zsrc, "r") as zf:
            for info in zf.infolist():
                if info.is_dir() and info.file_size == 0 and info.compress_size == 0:
                    continue
                if budget_box[0] <= 0:
                    fails.append(("archive", f"{rel}: exceeded cumulative {total_budget}-byte archive budget"))
                    break
                is_bundled_bin = (is_whl and info.filename.startswith(("airlean/_lean/bin/", "airlean/_lean/lib/"))
                                  and not info.filename.lower().endswith((*ARCHIVE_SUFFIXES, ".gz")))
                if is_bundled_bin:
                    try:
                        with zf.open(info, "r") as f:
                            m_fails, read_bytes, exceeded = _scan_stream_chunked(
                                f"{rel}!{info.filename}", f, max_bytes=budget_box[0],
                            )
                    except _ARCHIVE_ERRORS as exc:
                        fails.append(("archive", f"{rel}!{info.filename}: corrupt archive member: {exc}"))
                        continue
                    fails.extend(m_fails)
                    budget_box[0] -= read_bytes
                    if exceeded:
                        fails.append(("archive", f"{rel}: exceeded cumulative {total_budget}-byte archive budget"))
                        break
                    continue
                cap = min(budget_box[0], (4 << 20) if not is_whl else (64 << 20))
                try:
                    with zf.open(info, "r") as f:
                        data = f.read(cap + 1)
                except _ARCHIVE_ERRORS as exc:
                    fails.append(("archive", f"{rel}!{info.filename}: corrupt archive member: {exc}"))
                    continue
                if len(data) > cap:
                    fails.append(("archive", f"{rel}!{info.filename}: truncated at {cap} bytes"))
                    data = data[:cap]
                budget_box[0] -= len(data)
                fails += _audit_archive_member(
                    f"{rel}!{info.filename}", info.filename, data,
                    depth=_depth, max_depth=_max_depth, budget_box=budget_box,
                )
    except _ARCHIVE_ERRORS as exc:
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
            if rel.endswith(".md"):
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


def _check_partial_def_ratchet(root: Path) -> list[str]:
    count = sum(
        len(_PARTIAL_RE.findall(strip(raw)))
        for p in sorted((root / "lean" / "AIRLean").rglob("*.lean"))
        if "partial" in (raw := p.read_text(encoding="utf-8"))
    )
    return [f"lean/AIRLean partial def count {count} exceeds {MAX_PARTIAL_DEFS}"] if count > MAX_PARTIAL_DEFS else []


def _lean_inductive_ctors(cleaned: str, name: str) -> list[str] | None:
    m = re.search(rf"^inductive\s+{re.escape(name)}\b.*?\bwhere\b[ \t]*\n?(.*?){_DECL_BOUNDARY}", cleaned, re.M | re.S)
    if not m:
        return None
    ctors: list[str] = []
    for line in m.group(1).splitlines():
        s = line.strip()
        if s.startswith("deriving "):
            break
        if s.startswith("|"):
            ctors.extend(re.findall(r"(?:^|\s)\|(?!\|)\s*([A-Za-z_][A-Za-z0-9_']*)\b", s))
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
    for chunk in re.split(r"(?:^|\s)\|(?!\||>)", flat)[1:]:
        lhs, rhs = chunk.split("=>", 1) if "=>" in chunk else (chunk, "")
        arms.append((lhs.strip(), rhs.strip()))
    return arms


def _is_wildcard(pat: str) -> bool:
    for alt in re.split(r"(?<!\|)\|(?!\|)", pat):
        for f in alt.split(","):
            s = f.strip()
            while len(s) >= 2 and s[0] == "(" and s[-1] == ")":
                s = s[1:-1].strip()
            if s == "_":
                return True
    return False


def _check_no_wildcard_classifiers(root: Path) -> list[str]:
    errors: list[str] = []
    cache: dict[str, str] = {}

    def load(rel: str) -> str | None:
        if rel not in cache:
            p = root / rel
            if not p.is_file():
                errors.append(f"{rel}: missing file for --no-wildcard check")
                return None
            cache[rel] = strip(p.read_text(encoding="utf-8"))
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


# --- Automated trust-boundary, status-honesty, tautology & CLI-wiring guards ---

# Exact allowlist of Lean files permitted to construct `Seal.Record` decider stamps or call
# `Seal.appendRecord`. Value is the set of allowed literal `decider := "..."` names (empty set =
# forwarding seals returned by a decider only, never minting a new `decider :=` literal).
SEAL_DECIDER_ALLOWLIST: dict[str, frozenset[str]] = {
    "lean/AIRLean/Native/Pipeline.lean": frozenset({"airlean-check", "leaneval", "verdictcheck", "hazardcheck"}),
    "lean/AIRLean/Native/FuzzRunner.lean": frozenset({"fuzzcheck"}),
    "lean/AIRLean/Rec/DeciderCert.lean": frozenset({"fuzzcheck", "verdictcheck", "apicheck", "hazardcheck", "overflowcheck"}),
    "lean/AIRLean/Symb/Search.lean": frozenset({"leaneval"}),
    "lean/AIRLean/Verdict/Lint.lean": frozenset({"verdictcheck"}),
    "lean/AIRLean/Verdict/Seal.lean": frozenset(),
    "lean/Cmd/AirCheck.lean": frozenset({"airlean-check"}),
    "lean/Cmd/ApiCheck.lean": frozenset({"apicheck"}),
    "lean/Cmd/FuzzCheck.lean": frozenset({"fuzzcheck"}),
    "lean/Cmd/HazardCheck.lean": frozenset({"hazardcheck"}),
    "lean/Cmd/NativeChecks.lean": frozenset(),
    "lean/Cmd/OverflowCheck.lean": frozenset({"overflowcheck"}),
    "lean/Cmd/SymbCheck.lean": frozenset({"symbcheck"}),
    "lean/Cmd/VerdictCheck.lean": frozenset({"verdictcheck"}),
}

# Exact owning declarations permitted to mint each `decider := "..."` literal inside `Pipeline.lean`.
PIPELINE_DECIDER_OWNERS: dict[str, frozenset[str]] = {
    "airlean-check": frozenset({"verifyStageBFindingsWithAirCheck"}),
    "leaneval": frozenset({"verifyStageCFindingsWithSealsIO"}),
    "verdictcheck": frozenset({
        "lintModuleWithSeals",
        "launchViolationToFindingWithSeal",
        "runStageAReplayIO",
        "runStageDDiffExecIO",
    }),
    "hazardcheck": frozenset({
        "launchViolationToFindingWithSeal",
        "gpuErrorToFindingWithSeal",
        "renderFindingToFindingWithSeal",
        "rtFindingToFindingWithSeal",
        "dispatchRaceToFindingWithSeal",
    }),
}

# Exact allowlist of proved fail-closed status decider definitions permitted to mention `.passed`
# under `lean/AIRLean/Native/` and `lean/Cmd/`.
ALLOWED_PASSED_DEFS: dict[str, frozenset[str]] = {
    "lean/AIRLean/Native/Pipeline.lean": frozenset({
        "decideReplayStageStatus",
        "decideReplayStageStatus_zero_never_passed",
        "decideEvalStageStatus",
        "decideEvalStageStatus_not_ran_never_passed",
        "decideEvalStageStatus_incomplete_never_passed",
        "decideInterDispatchStatus",
        "decideInterDispatchStatus_no_events_never_passed",
        "decideInterDispatchStatus_unverified_never_passed",
    }),
}

# Frozen CLI flags declared in `CliArgs.lean` that are not yet wired into Lean or Python handlers.
# Empty as of v2.0.0 core-only slimming: every declared CLI flag must be wired in runtime code.
LEGACY_UNWIRED_CLI_FLAGS: frozenset[str] = frozenset()

_SEAL_DECIDER_NAMES = (
    "airlean-check",
    "leaneval",
    "verdictcheck",
    "fuzzcheck",
    "symbcheck",
    "overflowcheck",
    "apicheck",
    "hazardcheck",
)
_DECIDER_LITERAL_RE = re.compile(r'(?:\bdecider|«decider»)\s*:=\s*"([^"]+)"')
_DECIDER_FIELD_RE = re.compile(r'(?:\bdecider|«decider»)\s*:=')
_SEAL_RECORD_MK_RE = re.compile(
    r"(?<![A-Za-z0-9_'])"
    r"(?:(?:(?:AIRLean|«AIRLean»)\.)?(?:Verdict|«Verdict»)\.)?"
    r"(?:Seal|«Seal»)\.(?:Record|«Record»)\.(?:mk|«mk»)"
    r"(?![A-Za-z0-9_'])"
)
_SEAL_ANON_CTOR_RE = re.compile(
    r"⟨\s*\"(" + "|".join(re.escape(n) for n in _SEAL_DECIDER_NAMES) + r")\"\s*,"
)
_APPEND_RECORD_RE = re.compile(
    r"(?<![A-Za-z0-9_'])"
    r"(?:(?:(?:AIRLean|«AIRLean»)\.)?(?:Verdict|«Verdict»)\.)?"
    r"(?:Seal|«Seal»)\.(?:appendRecord|«appendRecord»)"
    r"(?![A-Za-z0-9_'])"
)
_UNQUAL_APPEND_RECORD_RE = re.compile(r"(?<![A-Za-z0-9_'.])(?:appendRecord|«appendRecord»)(?![A-Za-z0-9_'])")
_OPEN_SEAL_RE = re.compile(
    r"\bopen\b[^\n]*?(?<![A-Za-z0-9_'])"
    r"(?:(?:(?:AIRLean|«AIRLean»)\.)?(?:Verdict|«Verdict»)\.)?"
    r"(?:Seal|«Seal»)(?![A-Za-z0-9_'.])"
)
_PARSE_EVAL_RE = re.compile(r"\bparseEvalFindings\b")
_SC = r'(?:[ \t]*"\s*\+\+\s*"[ \t]*|[ \t]+)'
_NOT_YET_IMPL_RE = re.compile(r'"[^"]*\bnot' + _SC + r'yet' + _SC + r'implemented\b[^"]*"', re.I)
_DOT_PASSED_RE = re.compile(r"(?:\bCheckStatus|(?<![A-Za-z0-9_']))\.(?:passed\b|«passed»)")
_SCOPE_DECL_RE = re.compile(
    r"(?:^|;)[ \t]*(?:"
    r"(namespace)\s+([A-Za-z0-9_.']+)"
    r"|(section)(?:[ \t]+([A-Za-z0-9_.']+))?(?![A-Za-z0-9_.'])"
    r"|(end)(?:[ \t]+([A-Za-z0-9_.']+))?(?![A-Za-z0-9_.'])"
    r"|(?:@\[[^\]]*\]\s+)*(?:(?:private|protected)\s+)?(?:def|theorem|lemma)\s+([A-Za-z0-9_.']+)"
    r")",
    re.M,
)
_TAUT_DECL_RE = re.compile(
    r"(?:^|\n)((?:(?:private|protected)\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_.']+)[\s\S]*?)"
    r"(?=\n(?:(?:private|protected)\s+)?(?:def|theorem|lemma|structure|inductive|abbrev|instance|"
    r"section|end|namespace)\b|\Z)"
)
_SUBST_RFL_RE = re.compile(r"(?:by\s+)?(?:subst\s+[A-Za-z0-9_']+\s*[;\n]\s*)+rfl$")
_PURE_CONGRARG_RE = re.compile(r"(?:by\s+)?(?:exact\s+)?congrArg\b.*$")
_LITERAL_TRUE_SIG_RE = re.compile(r":\s*True\s*$")


def _strip_lean_comments_only(text: str) -> str:
    """Blank `--` and nested `/- ... -/` Lean comments while preserving string literals and newlines."""
    out: list[str] = []
    i, n = 0, len(text)
    while i < n:
        ch = text[i]
        if ch == '"':
            j = i + 1
            while j < n:
                if text[j] == "\\" and j + 1 < n:
                    j += 2
                elif text[j] == '"':
                    j += 1
                    break
                else:
                    j += 1
            out.append(text[i:j])
            i = j
        elif text.startswith("/-", i):
            depth, start, i = 1, i, min(n, i + 2)
            while i < n and depth:
                if text.startswith("/-", i):
                    depth += 1
                    i += 2
                elif text.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            out.append(_blank_keep_newlines(text[start:i]))
        elif text.startswith("--", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def _module_ns_for_rel(rel: str | None) -> str | None:
    if not rel or not rel.startswith("lean/") or not rel.endswith(".lean"):
        return None
    sub = rel[5:-5].replace("/", ".")
    if sub.startswith(("Cmd.", "CmdTest.")):
        return "AIRLean." + sub
    return sub


def _enclosing_decl_name(code: str, offset: int, rel: str | None = None) -> str:
    scopes: list[tuple[str, str]] = []
    name = "<top-level>"
    file_ns = _module_ns_for_rel(rel)
    for m in _SCOPE_DECL_RE.finditer(code, 0, offset):
        if m.group(1):
            scopes.append(("ns", m.group(2)))
        elif m.group(3):
            scopes.append(("sec", m.group(4) or ""))
        elif m.group(5):
            end_name = m.group(6) or ""
            if not end_name:
                if scopes:
                    scopes.pop()
            else:
                for idx in range(len(scopes) - 1, -1, -1):
                    if scopes[idx][1] == end_name:
                        del scopes[idx:]
                        break
        elif m.group(7):
            decl = m.group(7)
            cur_ns = ".".join(s_name for kind, s_name in scopes if kind == "ns" and s_name)
            if not cur_ns or (file_ns is not None and cur_ns == file_ns):
                name = decl
            elif file_ns is not None and cur_ns.startswith(file_ns + "."):
                name = f"{cur_ns[len(file_ns) + 1:]}.{decl}"
            else:
                name = f"{cur_ns}.{decl}"
    return name


def _check_seal_provenance(root: Path) -> list[str]:
    """Enforce seal provenance: only allowlisted deciders may mint `decider :=` stamps or call
    `Seal.appendRecord`, `gateAndSealFindings` may never forge seals, `airlean-check` stamps in
    `Pipeline.lean` must live in `verifyStageBFindingsWithAirCheck` backed by `replayStageBWitness`,
    and `parseEvalFindings` may never be called outside `Pipeline.lean`."""
    errors: list[str] = []
    lean_root = root / "lean"
    if not lean_root.is_dir():
        return errors
    for path in _iter_lean_files(lean_root):
        rel = path.relative_to(root).as_posix()
        if rel.startswith("lean/CmdTest/"):
            continue
        raw = path.read_text(encoding="utf-8")
        if not any(
            tok in raw
            for tok in ("decider", "«decider»", "appendRecord", "parseEvalFindings", "Record.mk", "«mk»", "«Record»", "⟨")
        ):
            continue
        no_cmt = _strip_lean_comments_only(raw)
        opens_seal = rel != "lean/AIRLean/Verdict/Seal.lean" and _OPEN_SEAL_RE.search(no_cmt) is not None
        if rel != "lean/AIRLean/Native/Pipeline.lean":
            for m in _PARSE_EVAL_RE.finditer(no_cmt):
                ln = no_cmt.count("\n", 0, m.start()) + 1
                errors.append(
                    f"{rel}:{ln}: forbidden call to raw `parseEvalFindings` outside Pipeline.lean "
                    "(must verify via verifyStageBFindingsWithAirCheck + gateAndSealFindings)"
                )
        else:
            if re.search(r"^def\s+parseEvalFindings\b", no_cmt, re.M):
                errors.append(f"{rel}: `parseEvalFindings` must remain `private def`")
            gate_body = _lean_def_body(no_cmt, "gateAndSealFindings")
            if gate_body and (
                _DECIDER_LITERAL_RE.search(gate_body)
                or _DECIDER_FIELD_RE.search(gate_body)
                or _SEAL_RECORD_MK_RE.search(gate_body)
                or _SEAL_ANON_CTOR_RE.search(gate_body)
                or _APPEND_RECORD_RE.search(gate_body)
                or (opens_seal and _UNQUAL_APPEND_RECORD_RE.search(gate_body))
            ):
                errors.append(f"{rel}: `gateAndSealFindings` must never mint or append seals")
            vb_body = _lean_def_body(no_cmt, "verifyStageBFindingsWithAirCheck")
            if not vb_body or "replayStageBWitness" not in vb_body:
                errors.append(f"{rel}: `verifyStageBFindingsWithAirCheck` must call `replayStageBWitness`")
        if rel == "lean/AIRLean/Native/FuzzRunner.lean":
            ff_body = _lean_def_body(no_cmt, "fuzzFrameworkIO")
            if not ff_body or "judgeFuzzCandidate" not in ff_body or "gateAndSealFindings" not in ff_body:
                errors.append(f"{rel}: `fuzzFrameworkIO` must verify via `judgeFuzzCandidate` and `gateAndSealFindings`")

        allowed_deciders = SEAL_DECIDER_ALLOWLIST.get(rel)
        for m in _DECIDER_LITERAL_RE.finditer(no_cmt):
            dec = m.group(1)
            ln = no_cmt.count("\n", 0, m.start()) + 1
            if allowed_deciders is None or dec not in allowed_deciders:
                errors.append(f"{rel}:{ln}: unapproved seal stamp `decider := \"{dec}\"`")
            elif rel == "lean/AIRLean/Native/Pipeline.lean":
                owners = PIPELINE_DECIDER_OWNERS.get(dec)
                decl = _enclosing_decl_name(no_cmt, m.start(), rel=rel)
                if owners is None or decl not in owners:
                    expected = ", ".join(sorted(owners)) if owners else "<none>"
                    errors.append(
                        f"{rel}:{ln}: `decider := \"{dec}\"` only permitted in "
                        f"{expected} (found in `{decl}`)"
                    )
        for m in _DECIDER_FIELD_RE.finditer(no_cmt):
            # Ignore `let decider := ...` local bindings and literal assignments already checked above.
            if re.search(r"\blet\s+$", no_cmt[max(0, m.start() - 12):m.start()]):
                continue
            after = no_cmt[m.end():].lstrip()
            if after.startswith('"'):
                continue
            if rel == "lean/AIRLean/Verdict/Seal.lean":
                continue
            ln = no_cmt.count("\n", 0, m.start()) + 1
            decl = _enclosing_decl_name(no_cmt, m.start(), rel=rel)
            if allowed_deciders is None or rel == "lean/AIRLean/Native/Pipeline.lean":
                errors.append(f"{rel}:{ln}: unapproved non-literal `decider :=` stamp in `{decl}`")
        for m in _SEAL_RECORD_MK_RE.finditer(no_cmt):
            if rel != "lean/AIRLean/Verdict/Seal.lean":
                ln = no_cmt.count("\n", 0, m.start()) + 1
                decl = _enclosing_decl_name(no_cmt, m.start(), rel=rel)
                errors.append(f"{rel}:{ln}: forbidden positional `Seal.Record.mk` constructor in `{decl}`")
        for m in _SEAL_ANON_CTOR_RE.finditer(no_cmt):
            if rel != "lean/AIRLean/Verdict/Seal.lean":
                ln = no_cmt.count("\n", 0, m.start()) + 1
                decl = _enclosing_decl_name(no_cmt, m.start(), rel=rel)
                errors.append(
                    f"{rel}:{ln}: forbidden anonymous seal constructor `⟨\"{m.group(1)}\", ...⟩` in `{decl}`"
                )
        for m in _APPEND_RECORD_RE.finditer(no_cmt):
            if rel not in SEAL_DECIDER_ALLOWLIST:
                ln = no_cmt.count("\n", 0, m.start()) + 1
                errors.append(f"{rel}:{ln}: unapproved `Seal.appendRecord` outside allowlisted deciders")
        if opens_seal and rel not in SEAL_DECIDER_ALLOWLIST:
            qual_spans = {m.span() for m in _APPEND_RECORD_RE.finditer(no_cmt)}
            for m in _UNQUAL_APPEND_RECORD_RE.finditer(no_cmt):
                if any(qs <= m.start() and m.end() <= qe for qs, qe in qual_spans):
                    continue
                ln = no_cmt.count("\n", 0, m.start()) + 1
                errors.append(f"{rel}:{ln}: unapproved unqualified `{m.group(0)}` (opened Seal) outside allowlisted deciders")
    return errors


def _check_pipeline_status_integrity(root: Path) -> list[str]:
    """Reject fake `.passed` status assignments and `not yet implemented` stubs in Native/ & Cmd/."""
    errors: list[str] = []
    for sub in ("lean/AIRLean/Native", "lean/Cmd"):
        sub_dir = root / sub
        if not sub_dir.is_dir():
            continue
        for path in _iter_lean_files(sub_dir):
            rel = path.relative_to(root).as_posix()
            raw = path.read_text(encoding="utf-8")
            no_cmt = _strip_lean_comments_only(raw)
            for m in _NOT_YET_IMPL_RE.finditer(no_cmt):
                ln = no_cmt.count("\n", 0, m.start()) + 1
                errors.append(f"{rel}:{ln}: forbidden CLI stub string `{m.group(0)}`")
            if ".passed" in no_cmt or ".«passed»" in no_cmt:
                allowed_defs = ALLOWED_PASSED_DEFS.get(rel, frozenset())
                cleaned = strip(raw)
                for m in _DOT_PASSED_RE.finditer(cleaned):
                    decl = _enclosing_decl_name(cleaned, m.start(), rel=rel)
                    if decl not in allowed_defs:
                        ln = cleaned.count("\n", 0, m.start()) + 1
                        errors.append(
                            f"{rel}:{ln}: direct `.passed` in `{decl}` forbidden; "
                            "must use proved `decideReplayStageStatus`/`decideEvalStageStatus`/`decideInterDispatchStatus`"
                        )
    fuzz_path = root / "lean/AIRLean/Native/FuzzRunner.lean"
    if fuzz_path.is_file():
        fuzz_txt = fuzz_path.read_text(encoding="utf-8")
        if "'_unsupported'" not in fuzz_txt or '"unsupported"' not in fuzz_txt:
            errors.append(
                "lean/AIRLean/Native/FuzzRunner.lean: framework probe must explicitly report "
                "`unsupported` ops instead of silently returning `clean`"
            )
    return errors


def _check_no_tautology_theorems(root: Path) -> list[str]:
    """Static check rejecting pure `congrArg`, `subst; rfl`, and `: True` tautology theorems."""
    errors: list[str] = []
    lean_root = root / "lean"
    if not lean_root.is_dir():
        return errors
    for path in _iter_lean_files(lean_root):
        raw = path.read_text(encoding="utf-8")
        if "theorem " not in raw and "lemma " not in raw:
            continue
        cleaned = strip(raw)
        rel = path.relative_to(root).as_posix()
        for m in _TAUT_DECL_RE.finditer(cleaned):
            blk, name = m.group(1), m.group(2)
            if ":=" not in blk:
                continue
            sig, proof = blk.split(":=", 1)
            proof_s = re.sub(r"\s+", " ", proof).strip()
            ln = cleaned.count("\n", 0, m.start()) + 1
            if _SUBST_RFL_RE.fullmatch(proof_s):
                errors.append(f"{rel}:{ln}: tautological `subst; rfl` theorem `{name}`")
            elif _PURE_CONGRARG_RE.fullmatch(proof_s) and "funext" not in proof_s and "\n" not in proof.strip():
                errors.append(f"{rel}:{ln}: tautological `congrArg` theorem `{name}`")
            elif _LITERAL_TRUE_SIG_RE.search(sig.strip()):
                errors.append(f"{rel}:{ln}: trivial `: True` theorem `{name}`")
    return errors


_CLI_WIRING_RUNTIME_FILES: tuple[str, ...] = (
    "lean/Cmd/NativeCli.lean",
    "lean/Cmd/NativeChecks.lean",
    "lean/AIRLean/Native/Pipeline.lean",
    "lean/AIRLean/Native/FuzzRunner.lean",
    "lean/AIRLean/Native/MetalHost.lean",
    "lean/Cmd/RecCmd.lean",
    "airlean/__main__.py",
    "airlean/analyze.py",
    "airlean/recorder.py",
)


def _strip_python_comments_and_docstrings(text: str) -> str:
    """Drop `#` comments and standalone module/class/function docstring literals from Python source."""
    import tokenize

    drop_spans: set[tuple[int, int]] = set()
    try:
        tree = ast.parse(text)
    except SyntaxError:
        tree = None
    if tree is not None:
        for node in ast.walk(tree):
            if isinstance(node, (ast.Module, ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef)):
                body = node.body
                if (
                    body
                    and isinstance(body[0], ast.Expr)
                    and isinstance(body[0].value, ast.Constant)
                    and isinstance(body[0].value.value, str)
                ):
                    drop_spans.add((body[0].lineno, body[0].col_offset))
    out: list[str] = []
    try:
        for tok in tokenize.generate_tokens(io.StringIO(text).readline):
            if tok.type == tokenize.COMMENT:
                continue
            if tok.type == tokenize.STRING and tok.start in drop_spans:
                continue
            out.append(tok.string)
    except tokenize.TokenError:
        return "\n".join(ln.split("#", 1)[0] for ln in text.splitlines())
    return " ".join(out)


def _check_cli_flag_wiring(root: Path) -> list[str]:
    """Ensure every `--flag` declared in `CliArgs.lean` is wired in runtime CLI/pipeline files
    (with comments/docstrings stripped) or explicitly tracked in `LEGACY_UNWIRED_CLI_FLAGS`."""
    errors: list[str] = []
    cli_path = root / "lean/AIRLean/Native/CliArgs.lean"
    if not cli_path.is_file():
        return errors
    cli_code = _strip_lean_comments_only(cli_path.read_text(encoding="utf-8"))
    flags = sorted(set(re.findall(r'"--([a-z0-9][a-z0-9-]*)"', cli_code)))
    corpus_parts: list[str] = []
    for rel in _CLI_WIRING_RUNTIME_FILES:
        p = root / rel
        if not p.is_file():
            continue
        raw = p.read_text(encoding="utf-8")
        if rel.endswith(".lean"):
            corpus_parts.append(_strip_lean_comments_only(raw))
        else:
            corpus_parts.append(_strip_python_comments_and_docstrings(raw))
    corpus = "\n".join(corpus_parts)

    unwired: set[str] = set()
    for f in flags:
        u = f.replace("-", "_")
        if not (f'"{f}"' in corpus or f'"{u}"' in corpus or f"--{f}" in corpus or f".{u}" in corpus):
            unwired.add(f)
    for f in sorted(unwired - LEGACY_UNWIRED_CLI_FLAGS):
        errors.append(f"lean/AIRLean/Native/CliArgs.lean: unwired CLI flag `--{f}` (wire it or document in LEGACY_UNWIRED_CLI_FLAGS)")
    for f in sorted(LEGACY_UNWIRED_CLI_FLAGS - unwired):
        errors.append(f"scripts/audit.py: flag `--{f}` is now wired (or removed); drop it from LEGACY_UNWIRED_CLI_FLAGS")
    return errors


# Minimum-count ratchets preventing silent deletion of theorems, headline contracts, tests, or mutants.
# Baseline updated for v2.0.0 core-only slimming and Round-2 fixes.
MIN_AXIOM_AUDIT_THEOREMS = 1427
MIN_HEADLINE_STATEMENTS = 60
MIN_TEST_FUNCTIONS = 80
MIN_LEAN_MUTANTS = 67

# Exact allowlist of `(rel_path, enclosing_decl)` permitted to use `catch _ =>` for non-cleanup
# best-effort probing (single-statement `try IO.FS.removeDirAll/removeFile ... catch _ => pure ()`
# cleanup is allowed; `createDirAll` is NOT exempted).
ALLOWED_CATCH_WILDCARD_DECLS: frozenset[tuple[str, str]] = frozenset({
    ("lean/AIRLean/Native/FuzzRunner.lean", "fuzzMetalKernelIO"),
    ("lean/AIRLean/Native/FuzzRunner.lean", "fuzzFrameworkIO"),
    ("lean/AIRLean/Native/MetalHost.lean", "locateMetalHost"),
    ("lean/AIRLean/Native/Pipeline.lean", "detectMacosBuildIO"),
    ("lean/AIRLean/Native/Pipeline.lean", "readOptionalFile"),
    ("lean/AIRLean/Native/Pipeline.lean", "materializeSrc"),
    ("lean/AIRLean/Native/Pipeline.lean", "buildRecordedReplaySpec"),
    ("lean/Cmd/NativeChecks.lean", "runKernelIO"),
    ("lean/Cmd/NativeChecks.lean", "locateRecorderDylib"),
    ("lean/Cmd/NativeChecks.lean", "readOptText"),
    ("lean/Cmd/NativeCli.lean", "locateMetalHost"),
    ("lean/Cmd/RecCmd.lean", "readOptionalSidecar"),
})

_SWALLOW_VALUE = (
    r"(?:\s*(?:<\|)?\s*(?:\(\s*(?:none|Option\.none|false|\"\"|#\[\s*\]|\[\s*\]|0|Array\.empty|String\.empty|id\s*\(\s*\)|0\s*\+\s*0|\(\s*\))?\s*\)|\"\"|#\[\s*\]|\[\s*\])"
    r"|(?:\s*<\|\s*|\s+)(?:(?:none|Option\.none|false|0|Array\.empty|String\.empty|0\s*\+\s*0)\b|id\s*\(\s*\)))"
)
_CATCH_WILD_RE = re.compile(
    r"\bcatch\s+(?:_\s*(?::\s*[^=\n]+)?|\(\s*_\s*:\s*[^)\n]+\))\s*=>"
    r"|\bcatch\s+(?:[A-Za-z_][A-Za-z0-9_']*\s*(?::\s*[^=\n]+)?|\(\s*[A-Za-z_][A-Za-z0-9_']*\s*:\s*[^)\n]+\))\s*=>\s*"
    r"(?:do\s+)?(?:let\s+_\s*:=\s*[A-Za-z_][A-Za-z0-9_']*\s*[;\n]\s*)?"
    r"(?:pure|return)" + _SWALLOW_VALUE
)
_CLEANUP_RM_SINGLE_RE = re.compile(
    r"\btry\s+IO\.FS\.(?:removeDirAll|removeFile)\s+[^\n;]+?\s+catch\s+_\s*=>\s*pure\s*\(\s*\)"
)
_CLEANUP_RM_TRY_LINE_RE = re.compile(r"^\s*try\s+IO\.FS\.(?:removeDirAll|removeFile)\s+[^\n;]+$")
_CLEANUP_RM_CATCH_LINE_RE = re.compile(r"^\s*catch\s+_\s*=>\s*pure\s*\(\s*\)\s*$")


def _is_cleanup_remove_catch(lines: list[str], ln: int, match_text: str) -> bool:
    """Only exempt genuine `try IO.FS.removeFile/removeDirAll <path> catch _ => pure ()` cleanup
    (single-line or bare two-line form); NEVER exempt `createDirAll` or unrelated catches."""
    line_txt = lines[ln - 1] if ln - 1 < len(lines) else ""
    prev_txt = lines[ln - 2] if ln >= 2 else ""
    if _CLEANUP_RM_SINGLE_RE.search(line_txt) and match_text.startswith("catch _"):
        return True
    if _CLEANUP_RM_TRY_LINE_RE.match(prev_txt) and _CLEANUP_RM_CATCH_LINE_RE.match(line_txt):
        return True
    return False


def _check_no_swallowed_errors(root: Path) -> list[str]:
    """Reject unapproved `catch _ =>` wildcard error swallowing in `lean/AIRLean/Native/` & `lean/Cmd/`."""
    errors: list[str] = []
    for sub in ("lean/AIRLean/Native", "lean/Cmd"):
        sub_dir = root / sub
        if not sub_dir.is_dir():
            continue
        for path in _iter_lean_files(sub_dir):
            rel = path.relative_to(root).as_posix()
            raw = path.read_text(encoding="utf-8")
            if "catch" not in raw:
                continue
            no_cmt = _strip_lean_comments_only(raw)
            lines = no_cmt.splitlines()
            for m in _CATCH_WILD_RE.finditer(no_cmt):
                ln = no_cmt.count("\n", 0, m.start()) + 1
                if _is_cleanup_remove_catch(lines, ln, m.group(0)):
                    continue
                decl = _enclosing_decl_name(no_cmt, m.start(), rel=rel)
                if (rel, decl) not in ALLOWED_CATCH_WILDCARD_DECLS:
                    snippet = " ".join(m.group(0).split())
                    errors.append(
                        f"{rel}:{ln}: unapproved `{snippet}` error swallowing in `{decl}` "
                        "(propagate or handle the error explicitly)"
                    )
    return errors


def _is_pytest_raises_with(node: ast.With, pytest_aliases: set[str] | None = None) -> bool:
    aliases = pytest_aliases if pytest_aliases is not None else {"pytest"}
    for item in node.items:
        ctx = item.context_expr
        if isinstance(ctx, ast.Call) and isinstance(ctx.func, ast.Attribute):
            if isinstance(ctx.func.value, ast.Name) and ctx.func.value.id in aliases and ctx.func.attr == "raises":
                return True
    return False


def _collect_pytest_raises_handlers(func: ast.AST, pytest_aliases: set[str] | None = None) -> set[ast.ExceptHandler]:
    out: set[ast.ExceptHandler] = set()
    for node in ast.walk(func):
        if isinstance(node, ast.With) and _is_pytest_raises_with(node, pytest_aliases):
            for sub in ast.walk(node):
                if isinstance(sub, ast.ExceptHandler):
                    out.add(sub)
    return out


def _eval_const_cmp(op: ast.cmpop, a: object, b: object) -> bool | None:
    try:
        if isinstance(op, ast.Eq):
            return bool(a == b)
        if isinstance(op, ast.NotEq):
            return bool(a != b)
        if isinstance(op, ast.Lt):
            return bool(a < b)  # type: ignore[operator]
        if isinstance(op, ast.LtE):
            return bool(a <= b)  # type: ignore[operator]
        if isinstance(op, ast.Gt):
            return bool(a > b)  # type: ignore[operator]
        if isinstance(op, ast.GtE):
            return bool(a >= b)  # type: ignore[operator]
        if isinstance(op, ast.Is):
            return a is b
        if isinstance(op, ast.IsNot):
            return a is not b
    except TypeError:
        return None
    return None


def _is_const_truthy_assert(expr: ast.AST) -> str | None:
    if isinstance(expr, ast.Constant) and bool(expr.value) is True:
        return f"assert {expr.value!r}"
    if isinstance(expr, ast.UnaryOp) and isinstance(expr.op, ast.Not) and isinstance(expr.operand, ast.Constant):
        if bool(expr.operand.value) is False:
            return f"assert not {expr.operand.value!r}"
    if (
        isinstance(expr, ast.Call)
        and isinstance(expr.func, ast.Name)
        and expr.func.id == "bool"
        and len(expr.args) == 1
        and not expr.keywords
        and _is_const_truthy_assert(expr.args[0]) is not None
    ):
        return f"assert {ast.unparse(expr)}"
    if (
        isinstance(expr, ast.Compare)
        and isinstance(expr.left, ast.Constant)
        and all(isinstance(c, ast.Constant) for c in expr.comparators)
    ):
        vals = [expr.left.value, *(c.value for c in expr.comparators)]  # type: ignore[attr-defined]
        results = [_eval_const_cmp(op, vals[i], vals[i + 1]) for i, op in enumerate(expr.ops)]
        if results and all(r is True for r in results):
            return f"assert {ast.unparse(expr)}"
    if isinstance(expr, ast.BoolOp) and expr.values:
        if isinstance(expr.op, ast.And) and all(_is_const_truthy_assert(v) is not None for v in expr.values):
            return f"assert {ast.unparse(expr)}"
        if isinstance(expr.op, ast.Or) and any(_is_const_truthy_assert(v) is not None for v in expr.values):
            return f"assert {ast.unparse(expr)}"
    return None


def _is_rc_expr(expr: ast.AST) -> bool:
    return (
        (isinstance(expr, ast.Attribute) and expr.attr == "returncode")
        or (isinstance(expr, ast.Name) and expr.id in ("rc", "returncode", "exit_code"))
    )


def _is_noop_except_stmt(stmt: ast.stmt, exc_name: str | None, *, allow_flow_check: bool) -> str | None:
    if isinstance(stmt, ast.Pass):
        return "pass"
    if isinstance(stmt, ast.Expr):
        if isinstance(stmt.value, ast.Constant) and stmt.value.value in (Ellipsis, None):
            return "..." if stmt.value.value is Ellipsis else "None"
        if isinstance(stmt.value, ast.Tuple) and len(stmt.value.elts) == 0:
            return "()"
        if exc_name and isinstance(stmt.value, ast.Name) and stmt.value.id == exc_name:
            return exc_name
    if (
        isinstance(stmt, ast.Assign)
        and all(isinstance(t, ast.Name) and t.id == "_" for t in stmt.targets)
        and exc_name
        and isinstance(stmt.value, ast.Name)
        and stmt.value.id == exc_name
    ):
        return f"_ = {exc_name}"
    if allow_flow_check and isinstance(stmt, ast.Return) and stmt.value is None:
        return "return"
    if allow_flow_check and isinstance(stmt, ast.Continue):
        return "continue"
    return None


def _check_test_integrity(root: Path) -> list[str]:
    """AST-level anti-cheating lint over `tests/*.py`: rejects constant-true assertions
    (`assert True`, `assert not False`, `assert 1 == 1`), multi-statement no-op `except` bodies,
    `except: return/continue` in test functions, `pytest.skip`/`xfail` (incl. `from pytest import`),
    and overly loose `rc`/`returncode in (...)` assertions."""
    errors: list[str] = []
    tests_dir = root / "tests"
    if not tests_dir.is_dir():
        return errors
    for path in sorted(tests_dir.glob("test_*.py")):
        rel = path.relative_to(root).as_posix()
        raw = path.read_text(encoding="utf-8")
        lines = raw.splitlines()
        try:
            tree = ast.parse(raw, filename=rel)
        except SyntaxError as exc:
            errors.append(f"{rel}:{exc.lineno}: syntax error: {exc.msg}")
            continue
        pytest_aliases: set[str] = {"pytest"}
        direct_skip_names: set[str] = set()
        mark_names: set[str] = set()
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    if alias.name == "pytest":
                        pytest_aliases.add(alias.asname or alias.name)
            elif isinstance(node, ast.ImportFrom) and node.module == "pytest":
                for alias in node.names:
                    local_name = alias.asname or alias.name
                    if alias.name in ("skip", "xfail"):
                        direct_skip_names.add(local_name)
                        errors.append(f"{rel}:{node.lineno}: forbidden `from pytest import {alias.name}` in test suite")
                    elif alias.name == "mark":
                        mark_names.add(local_name)
                        errors.append(f"{rel}:{node.lineno}: forbidden `from pytest import mark` in test suite")
        flagged_except: set[ast.ExceptHandler] = set()
        for node in ast.walk(tree):
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)) and node.name.startswith("test_"):
                in_raises = _collect_pytest_raises_handlers(node, pytest_aliases)
                for sub in ast.walk(node):
                    if isinstance(sub, ast.ExceptHandler) and sub not in in_raises and sub not in flagged_except:
                        ln_src = lines[sub.lineno - 1] if sub.lineno - 1 < len(lines) else ""
                        kinds = [
                            _is_noop_except_stmt(s, sub.name, allow_flow_check=True)
                            for s in sub.body
                        ]
                        if kinds and all(k is not None for k in kinds):
                            has_flow = any(k in ("return", "continue") for k in kinds)
                            if has_flow:
                                body_lns = [lines[s.lineno - 1] if s.lineno - 1 < len(lines) else "" for s in sub.body]
                                if "# allow-except-flow" in ln_src or any("# allow-except-flow" in bl for bl in body_lns):
                                    continue
                            flagged_except.add(sub)
                            summary = "; ".join(k for k in kinds if k is not None)
                            if len(kinds) == 1 and kinds[0] in ("return", "continue"):
                                errors.append(
                                    f"{rel}:{sub.lineno}: forbidden silent `except ...: {kinds[0]}` in test function "
                                    f"`{node.name}` (or document `# allow-except-flow`)"
                                )
                            else:
                                errors.append(
                                    f"{rel}:{sub.lineno}: forbidden silent `except ...: {summary}` in test function "
                                    f"`{node.name}`"
                                )
            if isinstance(node, ast.Assert):
                if (const_desc := _is_const_truthy_assert(node.test)) is not None:
                    errors.append(f"{rel}:{node.lineno}: trivial constant truthy `{const_desc}`")
                if isinstance(node.test, ast.Compare) and len(node.test.ops) == 1 and isinstance(node.test.ops[0], ast.In):
                    left = node.test.left
                    right = node.test.comparators[0]
                    if _is_rc_expr(left):
                        ln_src = lines[node.lineno - 1] if node.lineno - 1 < len(lines) else ""
                        if isinstance(right, (ast.Tuple, ast.List, ast.Set)) and len(right.elts) >= 2:
                            if "# allow-loose-rc" not in ln_src:
                                errors.append(
                                    f"{rel}:{node.lineno}: loose `returncode in (...)` assertion; "
                                    "assert the exact expected exit code (or document `# allow-loose-rc`)"
                                )
                        elif isinstance(right, ast.Call) and isinstance(right.func, ast.Name) and right.func.id == "range":
                            is_singleton = (
                                (len(right.args) == 1 and isinstance(right.args[0], ast.Constant) and right.args[0].value == 1)
                                or (
                                    len(right.args) == 2
                                    and isinstance(right.args[0], ast.Constant)
                                    and isinstance(right.args[1], ast.Constant)
                                    and isinstance(right.args[0].value, int)
                                    and isinstance(right.args[1].value, int)
                                    and right.args[1].value - right.args[0].value == 1
                                )
                            )
                            if not is_singleton and "# allow-loose-rc" not in ln_src:
                                errors.append(
                                    f"{rel}:{node.lineno}: loose `returncode in range(...)` assertion; "
                                    "assert the exact expected exit code (or document `# allow-loose-rc`)"
                                )
                elif (
                    isinstance(node.test, ast.Compare)
                    and len(node.test.ops) >= 2
                    and all(isinstance(op, (ast.Lt, ast.LtE, ast.Gt, ast.GtE)) for op in node.test.ops)
                    and any(_is_rc_expr(x) for x in [node.test.left, *node.test.comparators])
                ):
                    ln_src = lines[node.lineno - 1] if node.lineno - 1 < len(lines) else ""
                    if "# allow-loose-rc" not in ln_src:
                        errors.append(
                            f"{rel}:{node.lineno}: loose chained `returncode` comparison `{ast.unparse(node.test)}`; "
                            "assert the exact expected exit code (or document `# allow-loose-rc`)"
                        )
            elif isinstance(node, ast.ExceptHandler) and node not in flagged_except:
                kinds = [_is_noop_except_stmt(s, node.name, allow_flow_check=False) for s in node.body]
                if kinds and all(k is not None for k in kinds):
                    flagged_except.add(node)
                    summary = "; ".join(k for k in kinds if k is not None)
                    errors.append(f"{rel}:{node.lineno}: forbidden silent `except ...: {summary}` in test")
            elif isinstance(node, ast.Call):
                fn = node.func
                if isinstance(fn, ast.Attribute) and fn.attr in ("skip", "xfail"):
                    if isinstance(fn.value, ast.Name) and fn.value.id in pytest_aliases:
                        errors.append(f"{rel}:{node.lineno}: forbidden `{fn.value.id}.{fn.attr}(...)` in test suite")
                elif isinstance(fn, ast.Name) and fn.id in direct_skip_names:
                    errors.append(f"{rel}:{node.lineno}: forbidden `{fn.id}(...)` in test suite")
            elif isinstance(node, ast.Attribute) and node.attr in ("skip", "skipif", "xfail"):
                if isinstance(node.value, ast.Attribute) and node.value.attr == "mark":
                    errors.append(f"{rel}:{node.lineno}: forbidden `@pytest.mark.{node.attr}` in test suite")
                elif isinstance(node.value, ast.Name) and node.value.id in mark_names:
                    errors.append(f"{rel}:{node.lineno}: forbidden `@{node.value.id}.{node.attr}` in test suite")
    return errors


def _check_ratchets(root: Path) -> list[str]:
    """Enforce downward-impossible minimum counts on audited theorems, headline statements, tests, and mutants."""
    errors: list[str] = []
    aa_path = root / "lean/AxiomAudit.lean"
    if aa_path.is_file():
        aa_txt = strip(aa_path.read_text(encoding="utf-8"))
        m = re.search(r"#audit_axioms\b([\s\S]*)", aa_txt)
        thms = re.findall(r"^\s+([A-Z][A-Za-z0-9_.']+)", m.group(1), re.M) if m else []
        if len(thms) < MIN_AXIOM_AUDIT_THEOREMS:
            errors.append(
                f"lean/AxiomAudit.lean: audited theorem count {len(thms)} dropped below ratchet {MIN_AXIOM_AUDIT_THEOREMS}"
            )
    sa_path = root / "lean/StatementsAudit.lean"
    if sa_path.is_file():
        sa_txt = strip(sa_path.read_text(encoding="utf-8"))
        m = re.search(r"#audit_statements\b([\s\S]*)", sa_txt)
        stmts = re.findall(r"^\s+([A-Z][A-Za-z0-9_.']+)", m.group(1), re.M) if m else []
        if len(stmts) < MIN_HEADLINE_STATEMENTS:
            errors.append(
                f"lean/StatementsAudit.lean: headline statement count {len(stmts)} dropped below ratchet {MIN_HEADLINE_STATEMENTS}"
            )
    ta_path = root / "tests/test_airlean.py"
    if ta_path.is_file():
        tree = ast.parse(ta_path.read_text(encoding="utf-8"), filename="tests/test_airlean.py")
        ntests = sum(1 for n in tree.body if isinstance(n, ast.FunctionDef) and n.name.startswith("test_"))
        if ntests < MIN_TEST_FUNCTIONS:
            errors.append(
                f"tests/test_airlean.py: test function count {ntests} dropped below ratchet {MIN_TEST_FUNCTIONS}"
            )
    lv_path = root / "scripts/lean_verify.py"
    if lv_path.is_file():
        nmuts = len(re.findall(r"\bMutant\(", lv_path.read_text(encoding="utf-8")))
        if nmuts < MIN_LEAN_MUTANTS:
            errors.append(
                f"scripts/lean_verify.py: Lean mutant count {nmuts} dropped below ratchet {MIN_LEAN_MUTANTS}"
            )
    return errors


def verify_statements_toml(root: Path = ROOT) -> tuple[list[str], str]:
    """Run `AIRLEAN_DUMP_STATEMENT_CONTRACTS=1 lake env lean StatementsAudit.lean` and cross-check
    every elaborated headline theorem contract and policy list against `docs/audit/statements.toml`."""
    toml_path = root / "docs" / "audit" / "statements.toml"
    if not toml_path.is_file():
        return [f"missing {toml_path}"], ""
    if tomllib is None:
        return ["tomllib unavailable (requires Python 3.11+)"], ""
    env = dict(os.environ, AIRLEAN_DUMP_STATEMENT_CONTRACTS="1")
    elan_bin = str(Path(env["ELAN_HOME"]).expanduser() / "bin" if env.get("ELAN_HOME") else Path.home() / ".elan" / "bin")
    env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}:/opt/homebrew/bin:/usr/local/bin"
    proc = subprocess.run(
        ["lake", "env", "lean", "StatementsAudit.lean"],
        cwd=root / "lean",
        env=env,
        capture_output=True,
        text=True,
        timeout=300,
    )
    if proc.returncode != 0:
        return [f"StatementsAudit.lean failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}"], ""
    dumped: dict[str, dict] = {}
    policy: dict | None = None
    summary_line = ""
    for ln in (proc.stdout + "\n" + proc.stderr).splitlines():
        if ln.startswith("STATEMENT_POLICY_JSON: "):
            policy = json.loads(ln.split(": ", 1)[1])
        elif ln.startswith("STATEMENT_CONTRACT_JSON: "):
            obj = json.loads(ln.split(": ", 1)[1])
            dumped[obj["name"]] = obj
        elif "statements audit:" in ln:
            summary_line = ln.strip()
    errs: list[str] = []
    toml_data = tomllib.loads(toml_path.read_text(encoding="utf-8"))
    toml_policy = toml_data.get("policy", {})
    if policy is None:
        errs.append("StatementsAudit.lean did not emit STATEMENT_POLICY_JSON")
    else:
        if policy.get("checker_internal_heads") != toml_policy.get("checker_internal_heads"):
            errs.append("checker_internal_heads mismatch between StatementsAudit.lean and docs/audit/statements.toml")
        if policy.get("passthrough_allowed") != toml_policy.get("passthrough_allowed", []):
            errs.append("passthrough_allowed mismatch between StatementsAudit.lean and docs/audit/statements.toml")
    toml_thms = {t["name"]: t for t in toml_data.get("theorem", [])}
    for name in sorted(set(dumped) - set(toml_thms)):
        errs.append(f"headline theorem `{name}` in StatementsAudit.lean missing from docs/audit/statements.toml")
    for name in sorted(set(toml_thms) - set(dumped)):
        errs.append(f"theorem `{name}` in docs/audit/statements.toml missing from StatementsAudit.lean")
    for name in sorted(set(dumped) & set(toml_thms)):
        d_hyps = [b for b in dumped[name]["binders"] if b["prop"]]
        t_hyps = toml_thms[name].get("hypothesis", [])
        if len(d_hyps) != len(t_hyps):
            errs.append(f"{name}: Prop hypothesis count dumped={len(d_hyps)} vs statements.toml={len(t_hyps)}")
            continue
        for dh, th in zip(d_hyps, t_hyps):
            if dh["name"] != th["name"] or dh["type"] != th["type"]:
                errs.append(
                    f"{name}: hypothesis mismatch dumped=({dh['name']}, {dh['type']}) "
                    f"vs statements.toml=({th['name']}, {th['type']})"
                )
            if th.get("category") == "certificate-check" and not dh.get("bool_check"):
                errs.append(f"{name}.{dh['name']}: category `certificate-check` requires bool_check == true")
    return errs, f"{len(dumped)} headline contracts matched docs/audit/statements.toml ({summary_line})"


# Paper-grounded Markdown prose & structure quality rules:
# - Excess LLM vocabulary (Kobak et al., Science Advances 2025; Liang et al., Nature Human Behaviour)
# - Rhetorical pivots & stock clichés (Antislop, arXiv:2510.15061)
# - Structural "SlopShape" & opener/list monotony (arXiv:2609.15369, arXiv:2509.19163, arXiv:2609.33905)
# - Stylometric punctuation hygiene (Deslopper, arXiv:2612.41139)
_DOC_EXCESS_VOCAB_RE = re.compile(
    r"\b(delve|tapestry|realm|lifeblood|beacon|ever-evolving|groundbreaking|transformative|"
    r"revolutionary|seamless|seamlessly|leverage|leveraging|utilize|utilizing|showcase|showcasing|"
    r"comprehensive|crucial|pivotal|paramount|meticulous|meticulously|intricate|"
    r"underscore|underscores|underscoring|foster|fosters|fostering|bolster|bolsters|bolstering|"
    r"garner|garners|garnering|boast|boasts|boasting|encompass|encompasses|encompassing|"
    r"streamline|streamlines|streamlining|facilitate|facilitates|facilitating|"
    r"moreover|furthermore|additionally|notably|importantly|testament|landscape|paradigm|"
    r"synergy|holistic|nuanced|multifaceted|commendable|noteworthy)\b",
    re.I,
)
_DOC_PIVOT_RE = re.compile(
    r"(?:"
    r"\bnot\s+(?:just|merely|only)\b[^.\n]{1,90}\bbut\b"
    r"|\bmore\s+than\s+just\b"
    r"|\b(?:at\s+its\s+core|in\s+essence|simply\s+put|put\s+simply|the\s+bottom\s+line|let's\s+dive\s+in)\b"
    r"|\b(?:it\s+is\s+(?:worth|important)\s+(?:noting|to\s+note)|it\s+should\s+be\s+noted|"
    r"needless\s+to\s+say|it\s+goes\s+without\s+saying)\b"
    r"|\bplays\s+a\s+(?:crucial|vital|key|pivotal|central)\s+role\b"
    r"|\b(?:serves|stands|acts)\s+as\s+a\b"
    r")",
    re.I,
)
_DOC_SIGNPOST_RE = re.compile(
    r"\b(?:this\s+(?:document|section|guide|page)\s+(?:explains|describes|covers|details|lists)|"
    r"the\s+following\s+(?:table|list)\s+shows|the\s+(?:table|list)\s+below|"
    r"as\s+(?:mentioned|noted|shown)\s+(?:above|earlier|below)|in\s+this\s+section,\s+we)\b",
    re.I,
)
_DOC_ING_TAIL_RE = re.compile(
    r",\s+(?:ensuring|providing|allowing|enabling|highlighting|demonstrating|reflecting|offering|delivering)\b",
    re.I,
)
_DOC_BOLD_LEAD_BULLET_RE = re.compile(r"^\s*[-*]\s+\*\*(?!`)[^*]+(?:[.:]\*\*\s+|\*\*\s*[:.\-])")
_DOC_EMOJI_RE = re.compile(r"[\U0001F300-\U0001FAFF\u2600-\u27BF]")


def _check_docs_prose_quality(root: Path) -> list[str]:
    """Enforce paper-grounded prose & structure quality across committed Markdown docs outside
    code blocks/inline code: blocks excess LLM vocabulary, rhetorical-pivot clichés, meta-signposting,
    participial padding tails, 3+ bold-lead bullet runs, 3+ repeated sentence openers, prose semicolons,
    em-dashes, curly quotes, decorative emojis, and `+ ` list markers."""
    errors: list[str] = []
    md_files: list[Path] = []
    for name in ("README.md", "AGENTS.md", ".github/CONTRIBUTING.md", ".github/SECURITY.md"):
        p = root / name
        if p.is_file():
            md_files.append(p)
    docs_dir = root / "docs"
    if docs_dir.is_dir():
        md_files.extend(sorted(docs_dir.rglob("*.md")))
    for path in md_files:
        rel = path.relative_to(root).as_posix()
        in_fence = False
        bold_run = 0
        bold_run_start = 0
        prose_sents: list[tuple[int, str]] = []
        for lineno, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            stripped = line.strip()
            if stripped.startswith("```"):
                in_fence = not in_fence
                bold_run = 0
                continue
            if in_fence:
                continue
            if re.match(r"^\s*\+\s+", line):
                errors.append(f"{rel}:{lineno}: use `- ` instead of `+ ` for unordered list items")
            if _DOC_BOLD_LEAD_BULLET_RE.match(line):
                if bold_run == 0:
                    bold_run_start = lineno
                bold_run += 1
                if bold_run == 3:
                    errors.append(
                        f"{rel}:{bold_run_start}: 3+ consecutive bold-lead bullets (`- **Label.**`); "
                        "use a table or plain prose/list"
                    )
            elif re.match(r"^\s*[-*]\s+", line) or not stripped or stripped.startswith(("#", "|", ">", "```")):
                bold_run = 0
            plain = re.sub(r"`[^`]*`", " ", line)
            plain = re.sub(r"\[([^\]]+)\]\([^)]+\)", r"\1", plain)
            plain_no_ent = re.sub(r"&[A-Za-z0-9#]+;", " ", plain)
            if "\u2014" in plain:
                errors.append(f"{rel}:{lineno}: em-dash `—` in prose; use plain ASCII punctuation")
            if any(ch in plain for ch in "\u2018\u2019\u201c\u201d"):
                errors.append(f"{rel}:{lineno}: curly quotation mark in prose; use straight ASCII quotes")
            if ";" in plain_no_ent:
                errors.append(f"{rel}:{lineno}: prose semicolon `;`; split into two sentences or use a comma")
            if m_emoji := _DOC_EMOJI_RE.search(plain):
                errors.append(f"{rel}:{lineno}: decorative emoji `{m_emoji.group(0)}` in prose")
            if m_vocab := _DOC_EXCESS_VOCAB_RE.search(plain):
                errors.append(f"{rel}:{lineno}: AI-slop phrase `{m_vocab.group(0)}` in prose")
            if m_pivot := _DOC_PIVOT_RE.search(plain):
                errors.append(f"{rel}:{lineno}: rhetorical-pivot cliché `{m_pivot.group(0)}` in prose")
            if m_sign := _DOC_SIGNPOST_RE.search(plain):
                errors.append(f"{rel}:{lineno}: self-announcing signposting `{m_sign.group(0)}` in prose")
            if m_ing := _DOC_ING_TAIL_RE.search(plain):
                errors.append(f"{rel}:{lineno}: participial padding tail `{m_ing.group(0).strip()}` in prose")
            if stripped and not stripped.startswith(("#", "|", ">", "![", "<")):
                plain_code = re.sub(r"`[^`]*`", " CODE ", line)
                plain_code = re.sub(r"\[([^\]]+)\]\([^)]+\)", r"\1", plain_code)
                for sent in re.split(r"(?<=[.!?])\s+", plain_code.strip()):
                    words = [w.lower().strip("*-•\"'()[]") for w in sent.split()]
                    words = [w for w in words if w]
                    if len(words) >= 4:
                        prose_sents.append((lineno, " ".join(words[:2])))
        # Flag 3+ consecutive prose sentences starting with the exact same non-code 2-word opener
        run_len = 1
        for i in range(1, len(prose_sents)):
            prev_ln, prev_op = prose_sents[i - 1]
            cur_ln, cur_op = prose_sents[i]
            if cur_op == prev_op and "code" not in cur_op.split() and cur_ln - prev_ln <= 4:
                run_len += 1
                if run_len == 3:
                    errors.append(
                        f"{rel}:{cur_ln}: 3+ consecutive sentences repeat opener `{cur_op}`; vary sentence openings"
                    )
            else:
                run_len = 1
    return errors


def check_all(root: Path = ROOT) -> list[str]:
    return (
        _check_partial_def_ratchet(root)
        + _check_no_wildcard_classifiers(root)
        + _check_seal_provenance(root)
        + _check_pipeline_status_integrity(root)
        + _check_no_tautology_theorems(root)
        + _check_cli_flag_wiring(root)
        + _check_no_swallowed_errors(root)
        + _check_test_integrity(root)
        + _check_ratchets(root)
        + _check_docs_prose_quality(root)
    )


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


def _is_raw_string_prefix_before(text: str, quote_pos: int) -> int | None:
    """If `text[:quote_pos]` ends with a Lean raw-string prefix `r#*`, return `#` count."""
    k = quote_pos - 1
    while k >= 0 and text[k] == "#":
        k -= 1
    if k < 0 or text[k] != "r":
        return None
    if k > 0:
        p = k - 1
        if text[p].isalnum() or text[p] in "_'.`":
            return None
        if text[p] in "!?":
            while p >= 0 and text[p] in "!?":
                p -= 1
            if p >= 0 and (text[p].isalnum() or text[p] in "_'"):
                return None
    return quote_pos - 1 - k


def _is_raw_string_start(text: str, i: int) -> int | None:
    """If `text[i:]` starts a Lean raw string `r"..."` or `r#*"..."#*`, return the number of `#`s."""
    if text[i] != "r":
        return None
    j, n = i + 1, len(text)
    while j < n and text[j] == "#":
        j += 1
    return _is_raw_string_prefix_before(text, j) if j < n and text[j] == '"' else None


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


_DELIM_PAIRS = {")": "(", "]": "[", "}": "{", "\u27e9": "\u27e8"}


def _peel_lean_arg(s: str) -> str | None:
    """Peel one trailing Lean `term:max` argument (atoms, `.field`, postfix `!`/`?`, balanced groups)."""
    s = s.rstrip()
    pos, peeled = len(s), False
    while pos > 0:
        ch = s[pos - 1]
        if ch in "!?":
            pos -= 1
        elif ch in _DELIM_PAIRS:
            open_ch, depth = _DELIM_PAIRS[ch], 0
            for idx in range(pos - 1, -1, -1):
                depth += (s[idx] == ch) - (s[idx] == open_ch)
                if depth == 0:
                    pos = idx
                    break
            else:
                return None
        elif (m := _TRAILING_ATOM_RE.search(s[:pos])) is not None:
            pos, peeled = m.start(), True
            break
        else:
            seg_end = pos
            while pos > 0 and (s[pos - 1].isalnum() or s[pos - 1] in "_'.«»`#"):
                pos -= 1
            if pos == seg_end:
                break
        peeled = True
        if pos > 0 and s[pos - 1].isspace():
            break
    return s[:pos].rstrip() if peeled else None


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

    limit = 4096 if out[idx].rstrip().endswith(("]", ")", "}", "\u27e9", "!", "?")) else 512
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
            i = min(n, i + 3)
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
            raw_hashes = _is_raw_string_prefix_before(text, i)
            if raw_hashes is not None:
                k = i - 1 - raw_hashes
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


def _scan_text(text: str, rel: Path, lineno: int | None = None, *, toml_raw: bool = False) -> list[str]:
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
            if toml_raw:
                while pos < len(text) and text[pos] in " \t\"'":
                    pos += 1
                if pos >= len(text) or text[pos] not in ".]=":
                    continue
            elif pos >= len(text) or text[pos] != ".":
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
            bad.extend(_scan_text(_normalize_lake_arg(_strip_toml_comments(raw_toml)), rel, toml_raw=True))
    return bad


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Audit repository trees/archives, Lean architecture invariants, and Lean forbidden constructs.",
    )
    ap.add_argument("tree", nargs="?", type=Path, help="directory to audit (default: git ls-files + Lean checks)")
    ap.add_argument("--fail-on-leads", action="store_true",
                    help="also fail on unreported bugs and untriaged leads")
    mode_group = ap.add_mutually_exclusive_group()
    mode_group.add_argument("--git-ref", default=None,
                            help="audit committed blob contents of a git ref (e.g. HEAD) instead of the working tree")
    mode_group.add_argument("--arch-only", action="store_true",
                            help="run only the Lean architecture lint (partial def ratchet + closed classifiers)")
    mode_group.add_argument("--no-wildcard", action="store_true",
                            help="run only the Lean closed-classifier wildcard check")
    mode_group.add_argument("--forbidden", nargs="?", const=str(ROOT / "lean"), default=None, metavar="LEAN_DIR",
                            help="run only the Lean forbidden-construct scan on LEAN_DIR (default: lean)")
    mode_group.add_argument("--statements-toml", action="store_true",
                            help="run StatementsAudit.lean and cross-check all contracts against docs/audit/statements.toml")
    a = ap.parse_args(argv)

    if a.forbidden is not None or a.no_wildcard or a.arch_only or a.statements_toml:
        if a.tree is not None or a.fail_on_leads:
            bad_opt = "TREE" if a.tree is not None else "--fail-on-leads"
            ap.error(f"{bad_opt} cannot be combined with --forbidden, --no-wildcard, --arch-only, or --statements-toml")

    if a.statements_toml:
        errs, summary = verify_statements_toml(ROOT)
        if errs:
            for e in errs:
                print(f"audit (--statements-toml): FAIL: {e}", file=sys.stderr)
            return 1
        print(f"audit (--statements-toml): PASS: {summary}")
        return 0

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
        try:
            nfiles, fails, report = audit_git_ref(a.git_ref)
        except subprocess.CalledProcessError as exc:
            detail = (exc.stderr or b"").decode("utf-8", "replace").strip() if isinstance(exc.stderr, bytes) else (exc.stderr or "").strip()
            print(f"audit: invalid --git-ref {a.git_ref!r}: {detail or exc}", file=sys.stderr)
            return 2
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
