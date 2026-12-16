"""`airlean report-fp REC.jsonl (--seq N | --fingerprint ID)`: assemble an attachable false-positive
report folder combining a redacted `airlean export` bundle, a path-free environment summary
(as in `selftest --share`), and a pre-filled issue template (`ISSUE.md`)."""
from __future__ import annotations

import json
import re
from pathlib import Path
from typing import Optional

from ..errors import UsageError
from ..findings import REPO_URL
from ..paths import results


def environment_summary() -> str:
    """Path-free, user-free environment summary in the format of `selftest --share`."""
    from .. import __version__, doctor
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


def issue_markdown(launch: dict, env_block: str, bundle_rel: str) -> str:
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
    return "\n".join([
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
        "",
    ])


def _default_out(rec, seq: int, pid: Optional[int]) -> Path:
    from ..export import launch
    from ..recording import read_without_snapshots
    ds, _ = read_without_snapshots(rec)
    d = launch(ds, seq, pid)
    safe = re.sub(r"[^\w.-]", "_", d.kernel)[:50] or "kernel"
    return results("fp-reports", f"{safe}-{seq}")


def run(rec, seq: Optional[int], *, fingerprint: Optional[str] = None, pid: Optional[int] = None,
        out: Optional[str] = None, air: Optional[str] = None, minimise: bool = True) -> Path:
    """Write `<out>/bundle`, `<out>/environment.txt`, and `<out>/ISSUE.md`; return `<out>`."""
    from ..cli import shown_path
    from ..explain import resolve_fingerprint
    from ..export import export
    if fingerprint:
        if seq is not None:
            raise UsageError("give either --seq or --fingerprint, not both")
        seq, pid = resolve_fingerprint(rec, fingerprint, pid=pid, allow_gpu=True)
    elif seq is None:
        raise UsageError("give --seq N or --fingerprint ID")

    dest = Path(out) if out else _default_out(rec, seq, pid)
    if dest.exists() and any(dest.iterdir()):
        raise UsageError(f"{dest} exists and is not empty")
    bundle_dir = dest / "bundle"
    dest.mkdir(parents=True, exist_ok=True)
    export(rec, seq, str(bundle_dir), pid=pid, air=air, minimise=minimise)
    launch_path = bundle_dir / "launch.json"
    launch_doc = json.loads(launch_path.read_text()) if launch_path.is_file() else {}
    env_block = environment_summary()
    (dest / "environment.txt").write_text(env_block + "\n")
    (dest / "ISSUE.md").write_text(issue_markdown(launch_doc, env_block, "bundle/"))
    print(f"false-positive report bundle: {shown_path(dest)}")
    print(f"  1. Review {shown_path(dest / 'bundle/buffers')} to confirm no private data remains")
    print(f"  2. Fill in 'Why it is not a bug' in {shown_path(dest / 'ISSUE.md')}")
    print(f"  3. Open {REPO_URL}/issues/new?template=false_positive.yml and attach the bundle")
    return dest
