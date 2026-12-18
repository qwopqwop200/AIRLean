#!/usr/bin/env python3
"""Audit a tree before it is published.

    python scripts/prepublish_audit.py [TREE] [--fail-on-leads]

TREE is the exact directory to be squashed into the public commit; without it, the files git
tracks in the current directory's repository, as they are in the working tree. Every text file
is read, and every .gz file is read decompressed (recordings), so the content counts, not the
names alone. It fails (exit 1) on:

  upstream    a path under upstream/ (the private drafts repository's checkout)
  local-path  a machine-local path: /Users/<name>/, /home/<name>/, /private/tmp/,
              /private/var/folders/, or the home directory of whoever runs the audit
  private     the name of a private repository (PRIVATE_REPOS below); the public
              address, qwopqwop200/AIRLean, is allowed
  secret      a token or key: GitHub (ghp_, gho_, github_pat_), OpenAI-style sk-, Hugging Face
              hf_, AWS AKIA, Slack xox?-, a PEM private key block
  email       an e-mail address other than a noreply one or an example.com/.org address

and reports, without failing unless --fail-on-leads is given (every unreported
bug and untriaged lead is the owner's call):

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
import os
import re
import subprocess
import sys
import tarfile
import zipfile
from pathlib import Path

#: private repositories nothing public may name; the parts keep this file clean
#: (the drafts repository, and the development repository, renamed so the public one takes its name)
PRIVATE_REPOS = ["AIRLean" + "-upstream", "AIRLean" + "-dev"]
FORBIDDEN_TOP_DIRS = frozenset({"upstream", "out", "corpus"})
MAX_BYTES = 32 << 20        # read at most this much of a file (decompressed)

SECRET = re.compile(r"\b(?:gh[pousr]_[A-Za-z0-9]{36,}|github_pat_\w{60,}|sk-(?:proj-)?[A-Za-z0-9_-]{32,}"
                    r"|hf_[A-Za-z0-9]{30,}|AKIA[0-9A-Z]{16}|xox[abposr]-[A-Za-z0-9-]{10,}"
                    r"|pypi-AgEI[A-Za-z0-9_-]{40,}|AIza[0-9A-Za-z_-]{35}|glpat-[A-Za-z0-9_-]{20,})"
                    r"|-----BEGIN (?:[A-Z]+ )?PRIVATE KEY-----")
# not after "/": a message id in a URL path (lore.kernel.org/x/<id>@host/) is not an address;
# not after a backslash: "\n@pytest.mark.x" in a string literal is a newline and a decorator
EMAIL = re.compile(r"(?<![\w.+/\\-])[\w.+-]{1,64}@[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)*\.[A-Za-z]{2,}\b")
EMAIL_OK = re.compile(r"(?:^|[.@])(?:noreply\.github\.com|example\.(?:com|org))$|^noreply@|^git@github\.com$")
CI_HOMES = ("/Users/runner/",)      # paths of hosted CI runners quoted from library output


def local_path_re() -> re.Pattern:
    home = re.escape(str(Path.home()))
    others = (
        r"/Users/(?!Shared(?:/|$|\s)|runner(?:/|$|\s))[\w.-]+(?:/|\b)"
        r"|/home/[\w.-]+/|/private/tmp/|/private/var/folders/|/var/folders/[A-Za-z0-9_.-]+/"
    )
    return re.compile(rf"{home}(?![\w.-])|{others}")


def local_path_bytes_re() -> re.Pattern[bytes]:
    home = re.escape(str(Path.home()).encode("utf-8"))
    others = (
        rb"/Users/(?!Shared(?:/|$|\s)|runner(?:/|$|\s))[\w.-]+(?:/|\b)"
        rb"|/home/[\w.-]+/|/private/tmp/|/private/var/folders/|/var/folders/[A-Za-z0-9_.-]+/"
    )
    return re.compile(rb"%b(?![\w.-])|%b" % (home, others))


SECRET_BYTES = re.compile(SECRET.pattern.encode("ascii"))
PRIVATE_BYTES = re.compile("|".join(PRIVATE_REPOS).encode("ascii"))
CI_HOMES_BYTES = tuple(h.encode("ascii") for h in CI_HOMES)


def read_raw(p: Path) -> bytes | None:
    """Read raw file bytes (.gz decompressed), up to MAX_BYTES."""
    try:
        if p.suffix == ".gz":
            with gzip.open(p, "rb") as f:
                return f.read(MAX_BYTES)
        with open(p, "rb") as f:
            return f.read(MAX_BYTES)
    except (OSError, EOFError, gzip.BadGzipFile):
        return None


def scan_bytes(rel: str, data: bytes) -> list:
    """Scan binary payload bytes for machine-local paths, private repo names, and secrets."""
    local = local_path_bytes_re()
    out = []
    for m in local.finditer(data):
        hit = m.group(0)
        if not any(hit.startswith(h) for h in CI_HOMES_BYTES):
            out.append(("local-path", f"{rel} (binary): {hit.decode('utf-8', 'replace')}"))
    for m in PRIVATE_BYTES.finditer(data):
        out.append(("private", f"{rel} (binary): {m.group(0).decode('utf-8', 'replace')}"))
    for m in SECRET_BYTES.finditer(data):
        out.append(("secret", f"{rel} (binary): {m.group(0)[:12].decode('utf-8', 'replace')}..."))
    return out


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
    try:
        if p.suffix == ".gz":
            with gzip.open(p, "rb") as f:
                data = f.read(MAX_BYTES)
        else:
            with open(p, "rb") as f:
                data = f.read(MAX_BYTES)
    except (OSError, EOFError, gzip.BadGzipFile):
        return None
    if b"\0" in data[:8192]:
        return None
    return data.decode("utf-8", errors="replace")


def scan_text(rel: str, text: str) -> list:
    """(check, "path:line: excerpt") failures in one file's text."""
    local, private = local_path_re(), re.compile("|".join(PRIVATE_REPOS))
    out = []
    for n, line in enumerate(text.splitlines(), 1):
        where = f"{rel}:{n}"
        for m in local.finditer(line):
            if not m.group(0).startswith(CI_HOMES):
                out.append(("local-path", f"{where}: {m.group(0)}"))
        out += [("private", f"{where}: {m.group(0)}") for m in private.finditer(line)]
        out += [("secret", f"{where}: {m.group(0)[:12]}...") for m in SECRET.finditer(line)]
        if "@" in line:
            out += [("email", f"{where}: {m.group(0)}") for m in EMAIL.finditer(line) if not EMAIL_OK.search(m.group(0))]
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


def read_archive_entries(p: Path) -> list[tuple[str, bytes]]:
    """Return `[(member_name, raw_bytes), ...]` for members inside `.tar.gz`/`.tgz`/`.zip`/`.npz`."""
    out: list[tuple[str, bytes]] = []
    budget = MAX_BYTES
    low = p.name.lower()
    try:
        if low.endswith((".tar.gz", ".tgz")):
            with tarfile.open(p, "r:gz") as tf:
                for m in tf.getmembers():
                    if not m.isfile() or budget <= 0:
                        continue
                    f = tf.extractfile(m)
                    if f is None:
                        continue
                    data = f.read(min(budget, 4 << 20))
                    budget -= len(data)
                    out.append((m.name, data))
        elif low.endswith((".zip", ".npz")):
            with zipfile.ZipFile(p, "r") as zf:
                for info in zf.infolist():
                    if info.is_dir() or budget <= 0:
                        continue
                    with zf.open(info, "r") as f:
                        data = f.read(min(budget, 4 << 20))
                    budget -= len(data)
                    out.append((info.filename, data))
    except (OSError, tarfile.TarError, zipfile.BadZipFile, EOFError):
        return []
    return out


def read_archive_texts(p: Path) -> list[tuple[str, str]]:
    """Return `[(member_name, text), ...]` for text members inside `.tar.gz`/`.tgz`/`.zip`/`.npz`."""
    return [
        (name, data.decode("utf-8", errors="replace"))
        for name, data in read_archive_entries(p)
        if b"\0" not in data[:8192]
    ]


def _scan_payload(rel: str, data: bytes) -> list:
    if b"\0" in data[:8192]:
        return scan_bytes(rel, data)
    return scan_text(rel, data.decode("utf-8", errors="replace"))


def audit_git_ref(ref: str) -> tuple[int, list, list]:
    """Audit committed tree contents of git revision `ref` directly from git object storage."""
    import io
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
        blob = subprocess.run(["git", "-C", str(top), "show", f"{ref}:{rel}"],
                              capture_output=True, check=True).stdout[:MAX_BYTES]
        low = rel.lower()
        if low.endswith(".gz") and not low.endswith(".tar.gz"):
            try:
                blob = gzip.decompress(blob)[:MAX_BYTES]
            except (OSError, EOFError, gzip.BadGzipFile):
                continue
        if low.endswith((".zip", ".npz")):
            try:
                with zipfile.ZipFile(io.BytesIO(blob), "r") as zf:
                    for info in zf.infolist():
                        if info.is_dir():
                            continue
                        fails += _scan_payload(f"{rel}!{info.filename}", zf.read(info)[:4 << 20])
            except (OSError, zipfile.BadZipFile, EOFError):
                pass
            continue
        if low.endswith((".tar.gz", ".tgz")):
            try:
                with tarfile.open(fileobj=io.BytesIO(blob), mode="r:gz") as tf:
                    for m in tf.getmembers():
                        if not m.isfile():
                            continue
                        f = tf.extractfile(m)
                        if f is not None:
                            fails += _scan_payload(f"{rel}!{m.name}", f.read(4 << 20))
            except (OSError, tarfile.TarError, EOFError):
                pass
            continue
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


def audit(files: list) -> list:
    me = Path(__file__).resolve()
    out = []
    for rel, _ in files:
        top = rel.split("/", 1)[0]
        if top in FORBIDDEN_TOP_DIRS:
            out.append((top, rel))
    for rel, p in files:
        if p.resolve() == me:
            continue
        low = p.name.lower()
        if low.endswith((".tar.gz", ".tgz", ".zip", ".npz")):
            for member, data in read_archive_entries(p):
                out += _scan_payload(f"{rel}!{member}", data)
            continue
        data = read_raw(p)
        if data is not None:
            out += _scan_payload(rel, data)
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
