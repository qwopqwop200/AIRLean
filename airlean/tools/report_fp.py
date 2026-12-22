"""`airlean report-fp REC.jsonl (--seq N | --fingerprint ID)`: assemble an attachable false-positive
report folder (or single compressed archive with `--archive`) combining a redacted `airlean export`
bundle, a path-free environment summary (as in `selftest --share`), a draft `suppress.toml`
snippet, and a pre-filled issue template (`ISSUE.md`)."""
from __future__ import annotations

import json
import re
import tarfile
import tempfile
import zipfile
from pathlib import Path

from airlean.engine.findings import REPO_URL

from ..errors import UsageError
from ..paths import results


def environment_summary() -> str:
    """Path-free, user-free environment summary in the format of `selftest --share`."""
    from airlean import __version__
    from airlean.tools import doctor

    from . import selftest
    m = selftest._wheel_manifest()
    try:
        family = doctor.device()[1] or "not Apple"
    except RuntimeError:
        family = "none (no Metal device)"
    tc = doctor.toolchain()
    tc_s = tc.detail if tc.status == doctor.OK else "missing"
    return "\n".join([
        "```",
        f"airlean: {__version__} ({m.get('airlean', 'unknown')})",
        f"chip: {m.get('gpu', 'unknown')}, GPU family {family}",
        f"macOS: {m.get('macos', 'unknown')}",
        f"Metal toolchain: {tc_s}",
        f"interpreter: {m.get('venv:wheel', 'unknown')}",
        "```",
    ])


def suppression_snippet(launch: dict, fingerprint: str | None = None) -> str:
    """Draft `.airlean-suppress.toml` snippet for temporarily suppressing this finding."""
    kernel = str(launch.get("kernel", "unknown"))
    expect = launch.get("expect") or []
    kind = str(expect[0][1]) if expect and len(expect[0]) >= 2 else ""
    lines = ["# Temporary suppression snippet (add to .airlean-suppress.toml until fixed):", "[[suppress]]"]
    if fingerprint:
        lines.append(f"fingerprint = {json.dumps(fingerprint)}")
    elif kind:
        lines.append(f"kind = {json.dumps(kind)}")
        lines.append(f"kernel = {json.dumps('^' + re.escape(kernel) + '$')}")
    else:
        lines.append('# Add `fingerprint = "..."` or `kind = "..."` (kernel alone is not a valid rule)')
        lines.append('kind = "TODO"')
        lines.append(f"kernel = {json.dumps('^' + re.escape(kernel) + '$')}")
    lines.append('reason = "TODO: false positive reported upstream"')
    return "\n".join(lines) + "\n"


def issue_markdown(launch: dict, env_block: str, bundle_rel: str,
                   suppress_toml: str = "") -> str:
    """Pre-filled Markdown matching `.github/ISSUE_TEMPLATE/false_positive.yml`."""
    from .. import __version__
    kernel = launch.get("kernel", "unknown")
    env = launch.get("environment") or {}
    lib = env.get("library") or "unknown"
    expect = launch.get("expect") or []
    seen_lines = [f"- `{c}` `{k}` ({w})" if w else f"- `{c}` `{k}`" for c, k, w in expect]
    if not seen_lines:
        seen_lines = ["- (paste the printed finding from `airlean check` / `airlean analyze`)"]
    bufs = launch.get("buffers") or []
    kept = [b["name"] for b in bufs if b.get("file")]
    redacted = [b["name"] for b in bufs if not b.get("file")]
    out = [
        f"# False positive in `{kernel}`",
        "",
        f"Report URL: {REPO_URL}/issues/new?template=false_positive.yml",
        "",
        "## AIRLean version",
        f"`{__version__}`",
        "",
        "## Finding",
        *seen_lines,
        "",
        "## Library and version",
        f"`{lib}`",
        "",
        "## Why it is not a bug",
        "TODO: explain why the finding is a false positive (e.g. kernel source showing the access",
        "is in bounds, or why the reported race/UB cannot occur).",
        "",
        "## Environment",
        env_block,
        "",
        "## Redacted repro bundle",
        f"Attached folder: `{bundle_rel}` (`python3 run.py` exits 1 when reproduced, 0 when not).",
        f"- Buffers kept (minimal bytes needed for the symptoms): {', '.join(kept) or 'none'}",
        f"- Buffers zeroed/redacted: {', '.join(redacted) or 'none'}",
        "",
        "Review `bundle/buffers/` before sharing to confirm no private data remains.",
    ]
    if suppress_toml:
        out += [
            "",
            "## Temporary suppression snippet (`suppress.toml`)",
            "```toml",
            suppress_toml.rstrip(),
            "```",
        ]
    out.append("")
    return "\n".join(out)


def pack_archive(src_dir: Path, archive_path: Path) -> Path:
    """Pack `src_dir` into a single reproducible `.tar.gz` or `.zip` archive with relative paths."""
    import os
    archive_path.parent.mkdir(parents=True, exist_ok=True)
    root_name = src_dir.resolve().name or "fp-report"
    files = sorted(p for p in src_dir.rglob("*") if p.is_file() and not p.is_symlink())
    tmp_fd, tmp_name = tempfile.mkstemp(
        dir=str(archive_path.parent), prefix=f".{archive_path.name}.", suffix=".tmp"
    )
    os.close(tmp_fd)
    tmp_path = Path(tmp_name)
    try:
        if archive_path.suffix.lower() == ".zip":
            with zipfile.ZipFile(tmp_path, "w", compression=zipfile.ZIP_DEFLATED) as zf:
                for p in files:
                    rel = f"{root_name}/{p.relative_to(src_dir).as_posix()}"
                    zi = zipfile.ZipInfo(rel, date_time=(2026, 1, 1, 0, 0, 0))
                    zi.compress_type = zipfile.ZIP_DEFLATED
                    zf.writestr(zi, p.read_bytes())
        else:
            with tarfile.open(tmp_path, "w:gz", compresslevel=6) as tf:
                for p in files:
                    rel = f"{root_name}/{p.relative_to(src_dir).as_posix()}"
                    info = tf.gettarinfo(str(p), arcname=rel)
                    info.uid = 0
                    info.gid = 0
                    info.uname = ""
                    info.gname = ""
                    info.mtime = 0
                    with p.open("rb") as fh:
                        tf.addfile(info, fh)
        os.replace(tmp_path, archive_path)
    except BaseException:
        tmp_path.unlink(missing_ok=True)
        raise
    return archive_path


def _default_out(rec, seq: int, pid: int | None) -> Path:
    from airlean.record.reader import read_without_snapshots
    from airlean.report.export import launch
    ds, _ = read_without_snapshots(rec)
    d = launch(ds, seq, pid)
    safe = re.sub(r"[^\w.-]", "_", d.kernel)[:50] or "kernel"
    return results("fp-reports", f"{safe}-{seq}")


def run(rec, seq: int | None, *, fingerprint: str | None = None, pid: int | None = None,
        out: str | None = None, air: str | None = None, minimise: bool = True,
        archive: str | bool | None = None) -> Path:
    """Write `<out>/bundle`, `<out>/environment.txt`, `<out>/suppress.toml`, and `<out>/ISSUE.md`;
    with `archive`, also pack them into a single attachable `.tar.gz` or `.zip` file. Return
    `<out>` (or the archive path when `archive` is given)."""
    import shutil

    from airlean.report.explain import resolve_fingerprint_finding
    from airlean.report.export import export
    from airlean.report.output import finding_fingerprint

    from ..cli.formatting import shown_path
    full_fp = fingerprint
    if fingerprint:
        if seq is not None:
            raise UsageError("give either --seq or --fingerprint, not both")
        hit, seq, hit_pid = resolve_fingerprint_finding(rec, fingerprint, pid=pid, allow_gpu=True)
        if hit_pid is not None:
            pid = hit_pid
        if seq is None:
            raise UsageError(f"finding {fingerprint} ({hit.kind}) has no dispatch sequence number")
        full_fp = finding_fingerprint(hit)
    elif seq is None:
        raise UsageError("give --seq N or --fingerprint ID")

    dest = Path(out) if out else _default_out(rec, seq, pid)
    if dest.exists() or dest.is_symlink():
        if not dest.is_dir():
            raise UsageError(f"{dest} exists and is not a directory")
        if any(dest.iterdir()):
            raise UsageError(f"{dest} exists and is not empty")
    existed = dest.exists()
    bundle_dir = dest / "bundle"
    dest.mkdir(parents=True, exist_ok=True)
    try:
        export(rec, seq, str(bundle_dir), pid=pid, air=air, minimise=minimise)
        launch_path = bundle_dir / "launch.json"
        launch_doc = json.loads(launch_path.read_text()) if launch_path.is_file() else {}
        env_block = environment_summary()
        sup_text = suppression_snippet(launch_doc, fingerprint=full_fp)
        (dest / "environment.txt").write_text(env_block + "\n")
        (dest / "suppress.toml").write_text(sup_text)
        (dest / "ISSUE.md").write_text(issue_markdown(launch_doc, env_block, "bundle/", sup_text))
        print(f"false-positive report bundle: {shown_path(dest)}")
        if archive:
            if archive is True:
                dest_res = dest.resolve()
                arch_path = dest_res.parent / f"{dest_res.name or 'fp-report'}.tar.gz"
            else:
                arch_path = Path(archive)
            pack_archive(dest, arch_path)
            print(f"  archive: {shown_path(arch_path)}")
            print(f"  1. Review {shown_path(dest / 'bundle/buffers')} to confirm no private data remains")
            print(f"  2. Fill in 'Why it is not a bug' in {shown_path(dest / 'ISSUE.md')}")
            print(f"  3. Open {REPO_URL}/issues/new?template=false_positive.yml and attach {shown_path(arch_path)}")
            return arch_path
    except BaseException:
        if not existed:
            shutil.rmtree(dest, ignore_errors=True)
        raise
    print(f"  1. Review {shown_path(dest / 'bundle/buffers')} to confirm no private data remains")
    print(f"  2. Fill in 'Why it is not a bug' in {shown_path(dest / 'ISSUE.md')}")
    print(f"  3. Open {REPO_URL}/issues/new?template=false_positive.yml and attach the bundle")
    return dest
