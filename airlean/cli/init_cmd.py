"""Project scaffolding for `airlean init` backed by compiled Lean `utilcmd`."""
from __future__ import annotations

from dataclasses import make_dataclass
from pathlib import Path

from airlean.errors import OK, UsageError
from airlean.lean import corecmd

_SKIP_DIRS = frozenset({
    ".git", ".hg", ".svn", ".venv", "venv", "env", "node_modules",
    "build", ".build", "out", "__pycache__", ".lake", "DerivedData", ".pytest_cache",
})
ProjectInfo = make_dataclass(
    "ProjectInfo",
    [("kind", str), ("frameworks", tuple[str, ...]), ("metal_files", tuple[str, ...]),
     ("suggested_command", str), ("next_command", str), ("label", str)],
    frozen=True,
)

def _collect_files(root: Path, max_depth: int = 2, metal_limit: int = 5) -> list[str]:
    files, metals = [], []
    def _walk(cur: Path, depth: int) -> None:
        try:
            entries = sorted(cur.iterdir(), key=lambda p: p.name)
        except OSError:
            return
        subdirs = []
        for e in entries:
            if e.is_symlink():
                continue
            if depth == 0 and (e.is_file() or e.suffix in (".xcodeproj", ".xcworkspace")):
                files.append(e.name)
            if e.is_dir() and depth < max_depth and e.name not in _SKIP_DIRS and not e.name.startswith("."):
                subdirs.append(e)
            elif e.is_file() and e.suffix == ".metal" and len(metals) < metal_limit:
                rel = e.relative_to(root).as_posix()
                metals.append(rel)
                if depth > 0:
                    files.append(rel)
        for sub in subdirs:
            if len(metals) < metal_limit:
                _walk(sub, depth + 1)
    _walk(root, 0)
    return files

def detect_project(root: Path) -> ProjectInfo:
    deps = [(root / n).read_text(encoding="utf-8", errors="replace")
            for n in ("pyproject.toml", "requirements.txt", "requirements-dev.txt", "setup.py") if (root / n).is_file()]
    has_pytest = (root / "pytest.ini").is_file() or (
        (root / "tests").is_dir() and any((root / "tests").glob("test_*.py"))
    )
    a = corecmd.ask("utilcmd", "init_detect", files=_collect_files(root), dependencies=deps, has_pytest=has_pytest)
    return ProjectInfo(a["kind"], tuple(a["frameworks"]), tuple(a["metal_files"]),
                       a["suggested_command"], a["next_command"], a["label"])

def _info_payload(i: ProjectInfo) -> dict[str, object]:
    return {"project_type": "generic", "kind": i.kind, "label": i.label, "suggested_command": i.suggested_command,
            "next_command": i.next_command, "metal_files": list(i.metal_files)}

def render_config(info: ProjectInfo) -> str:
    return str(corecmd.ask("utilcmd", "init_toml", **_info_payload(info))["toml"])

def render_workflow(info: ProjectInfo) -> str:
    return str(corecmd.ask("utilcmd", "init_ci", **_info_payload(info))["yaml"])

def cmd_init(args) -> int:
    raw_dir = getattr(args, "dir", ".") or "."
    root = Path(raw_dir).expanduser().resolve()
    if not root.is_dir():
        raise UsageError(f"--dir {raw_dir}: not a directory")
    want_ci, force = bool(getattr(args, "ci", False)), bool(getattr(args, "force", False))
    cfg, wf = root / ".airlean.toml", root / ".github" / "workflows" / "airlean.yml"
    targets = [cfg] + ([wf] if want_ci else [])
    if not force and (existing := [p.relative_to(root).as_posix() for p in targets if p.exists()]):
        raise UsageError(f"refusing to overwrite existing file(s): {', '.join(existing)} (pass --force to overwrite)")
    info = detect_project(root)
    cfg.write_text(render_config(info), encoding="utf-8")
    created = [cfg]
    if want_ci:
        wf.parent.mkdir(parents=True, exist_ok=True)
        wf.write_text(render_workflow(info), encoding="utf-8")
        created.append(wf)
    print(f"detected project: {info.label}")
    for p in created:
        print(f"created {p.relative_to(root).as_posix()}")
    print(f"next: {info.next_command}")
    return OK
