"""Project scaffolding for `airlean init` (`.airlean.toml` and optional GitHub Actions CI)."""
from __future__ import annotations

import re
import tomllib
from dataclasses import dataclass
from pathlib import Path

from airlean.errors import OK, UsageError

_SKIP_DIRS = frozenset({
    ".git", ".hg", ".svn", ".venv", "venv", "env", "node_modules",
    "build", ".build", "out", "__pycache__", ".lake", "DerivedData", ".pytest_cache",
})
_MLX_RE = re.compile(r"(?<![A-Za-z0-9_])mlx(?:-[A-Za-z0-9_]+)?(?![A-Za-z0-9_])", re.I)
_TORCH_RE = re.compile(r"(?<![A-Za-z0-9_])(?:py)?torch(?![A-Za-z0-9_])", re.I)
_PYTEST_RE = re.compile(r"(?<![A-Za-z0-9_])pytest(?![A-Za-z0-9_])", re.I)
_PREFERRED_PY_ENTRIES = ("train.py", "main.py", "run.py", "app.py")


@dataclass(frozen=True)
class ProjectInfo:
    kind: str                       # "python", "swift", "cmake", "metal", "generic"
    frameworks: tuple[str, ...]
    metal_files: tuple[str, ...]
    suggested_command: str
    next_command: str
    label: str


def _find_metal_files(root: Path, *, max_depth: int = 2, limit: int = 5) -> tuple[str, ...]:
    found: list[str] = []

    def _walk(cur: Path, depth: int) -> None:
        if len(found) >= limit:
            return
        try:
            entries = sorted(cur.iterdir(), key=lambda p: p.name)
        except OSError:
            return
        subdirs: list[Path] = []
        for entry in entries:
            if entry.is_symlink():
                continue
            if entry.is_dir():
                if depth < max_depth and entry.name not in _SKIP_DIRS and not entry.name.startswith("."):
                    subdirs.append(entry)
            elif entry.is_file() and entry.suffix == ".metal":
                found.append(entry.relative_to(root).as_posix())
                if len(found) >= limit:
                    return
        for sub in subdirs:
            _walk(sub, depth + 1)
            if len(found) >= limit:
                return

    _walk(root, 0)
    return tuple(found)


def _read_text_safe(path: Path) -> str:
    try:
        return path.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return ""


def _detect_python_frameworks(root: Path) -> tuple[str, ...]:
    chunks: list[str] = []
    has_pytest_ini = (root / "pytest.ini").is_file()

    pyproject = root / "pyproject.toml"
    if pyproject.is_file():
        raw = _read_text_safe(pyproject)
        chunks.append(raw)
        try:
            data = tomllib.loads(raw)
        except tomllib.TOMLDecodeError:
            data = {}
        if isinstance(data, dict):
            tool = data.get("tool")
            if isinstance(tool, dict) and "pytest" in tool:
                has_pytest_ini = True

    for name in ("requirements.txt", "requirements-dev.txt", "setup.py"):
        p = root / name
        if p.is_file():
            chunks.append(_read_text_safe(p))

    combined = "\n".join(chunks)
    frameworks: list[str] = []
    if _MLX_RE.search(combined):
        frameworks.append("mlx")
    if _TORCH_RE.search(combined):
        frameworks.append("pytorch")
    has_tests_dir = (root / "tests").is_dir() and any((root / "tests").glob("test_*.py"))
    if has_pytest_ini or has_tests_dir or _PYTEST_RE.search(combined):
        frameworks.append("pytest")
    return tuple(frameworks)


def detect_project(root: Path) -> ProjectInfo:
    """Inspect `root` and infer the project type, frameworks, and suggested commands."""
    metal_files = _find_metal_files(root)
    try:
        top_entries = sorted(root.iterdir(), key=lambda p: p.name)
    except OSError:
        top_entries = []

    py_manifests = {"pyproject.toml", "requirements.txt", "setup.py", "pytest.ini"}
    has_py_manifest = any(p.is_file() and p.name in py_manifests for p in top_entries)
    root_py_files = [p.name for p in top_entries if p.is_file() and p.suffix == ".py"]
    has_package_swift = (root / "Package.swift").is_file()
    has_xcode = any(p.suffix in (".xcodeproj", ".xcworkspace") for p in top_entries)
    has_cmake = (root / "CMakeLists.txt").is_file()

    if has_py_manifest:
        kind = "python"
    elif has_package_swift or has_xcode:
        kind = "swift"
    elif has_cmake:
        kind = "cmake"
    elif root_py_files:
        kind = "python"
    elif metal_files:
        kind = "metal"
    else:
        kind = "generic"

    frameworks = _detect_python_frameworks(root) if kind == "python" else ()

    if kind == "python":
        label = f"Python ({', '.join(frameworks)})" if frameworks else "Python"
        if "pytest" in frameworks:
            suggested_cmd = "pytest"
            next_cmd = "airlean check -- pytest"
        elif root_py_files:
            entry = next((n for n in _PREFERRED_PY_ENTRIES if n in root_py_files), root_py_files[0])
            suggested_cmd = f"python {entry}"
            next_cmd = f"airlean check {entry}"
        else:
            suggested_cmd = "pytest"
            next_cmd = "airlean check -- pytest"
    elif kind == "swift":
        label = "Swift / Xcode"
        if has_package_swift:
            suggested_cmd = ".build/debug/<YourTarget>"
            next_cmd = "swift build && airlean check -- .build/debug/<YourTarget>"
        else:
            suggested_cmd = "./build/Build/Products/Debug/<YourApp>"
            next_cmd = (
                "xcodebuild build-for-testing -derivedDataPath build && "
                "airlean check -- ./build/Build/Products/Debug/<YourApp>"
            )
    elif kind == "cmake":
        label = "CMake / C++"
        suggested_cmd = "./build/test"
        next_cmd = "airlean check -- ./build/test"
    elif kind == "metal":
        label = "Metal shaders"
        suggested_cmd = "./run_kernels"
        next_cmd = f"airlean kernel {metal_files[0]} --list-kernels"
    else:
        label = "Generic"
        suggested_cmd = "./run_tests"
        next_cmd = "airlean doctor"

    return ProjectInfo(
        kind=kind,
        frameworks=frameworks,
        metal_files=metal_files,
        suggested_command=suggested_cmd,
        next_command=next_cmd,
        label=label,
    )


def render_config(info: ProjectInfo) -> str:
    """Render a minimal, valid `.airlean.toml` using only keys accepted by `airlean.engine.config`."""
    lines = [
        "# AIRLean configuration (generated by `airlean init`; docs/usage.md#configuration).",
        f"# Detected project: {info.label}",
        'fail-on = "confirmed,definite"',
    ]

    if info.kind in ("python", "generic"):
        lines.extend([
            "",
            "[check]",
            "# quick = true",
            "# timeout = 300",
        ])

    if info.kind in ("swift", "cmake", "metal") or info.metal_files:
        lines.extend([
            "",
            "[kernel]",
            'threadgroups = "all"',
        ])
        if info.kind == "metal" or info.metal_files:
            lines.append("watch-interval = 0.5")

    return "\n".join(lines) + "\n"


def render_workflow(info: ProjectInfo) -> str:
    """Render `.github/workflows/airlean.yml` matching `action.yml` inputs."""
    build_hint = ""
    if info.kind == "cmake":
        build_hint = (
            "      # Build your CMake target before running AIRLean, e.g.:\n"
            "      # - run: cmake -B build && cmake --build build\n\n"
        )
    elif info.kind == "swift":
        if info.suggested_command.startswith(".build/"):
            build_hint = (
                "      # Build your Swift target first (avoid SIP-protected `/usr/bin/swift`; see docs/xcode.md):\n"
                "      # - run: swift build\n\n"
            )
        else:
            build_hint = (
                "      # Build your Xcode product first (avoid SIP-protected `/usr/bin/xcodebuild`;"
                " see docs/xcode.md):\n"
                "      # - run: xcodebuild build-for-testing -derivedDataPath build"
                " CODE_SIGN_IDENTITY='-' ENABLE_HARDENED_RUNTIME=NO\n\n"
            )
    elif info.kind == "metal":
        build_hint = (
            "      # Replace `command` with the test harness that dispatches your Metal shaders.\n\n"
        )
    elif info.kind == "python":
        build_hint = (
            "      # Install your project dependencies before running AIRLean.\n\n"
        )

    return (
        "name: AIRLean Metal GPU Check\n"
        "\n"
        "on:\n"
        "  push:\n"
        "    branches: [main]\n"
        "  pull_request:\n"
        "\n"
        "permissions:\n"
        "  contents: read\n"
        "  security-events: write\n"
        "\n"
        "jobs:\n"
        "  airlean:\n"
        "    runs-on: macos-26\n"
        "    steps:\n"
        "      - uses: actions/checkout@v7\n"
        "\n"
        f"{build_hint}"
        "      - name: Run AIRLean\n"
        "        uses: qwopqwop200/AIRLean@v1\n"
        "        with:\n"
        f'          command: "{info.suggested_command}"\n'
        '          fail-on: "confirmed,definite"\n'
        '          upload-sarif: "true"\n'
        '          python-version: "3.12"\n'
    )


def cmd_init(args) -> int:
    """`airlean init [--ci] [--force] [--dir DIR]`."""
    raw_dir = getattr(args, "dir", ".") or "."
    root = Path(raw_dir).expanduser().resolve()
    if not root.is_dir():
        raise UsageError(f"--dir {raw_dir}: not a directory")

    want_ci = bool(getattr(args, "ci", False))
    force = bool(getattr(args, "force", False))

    config_path = root / ".airlean.toml"
    workflow_path = root / ".github" / "workflows" / "airlean.yml"
    targets = [config_path] + ([workflow_path] if want_ci else [])

    if not force:
        existing = [p.relative_to(root).as_posix() for p in targets if p.exists()]
        if existing:
            raise UsageError(
                f"refusing to overwrite existing file(s): {', '.join(existing)} (pass --force to overwrite)"
            )

    info = detect_project(root)
    config_path.write_text(render_config(info), encoding="utf-8")
    created = [config_path]

    if want_ci:
        workflow_path.parent.mkdir(parents=True, exist_ok=True)
        workflow_path.write_text(render_workflow(info), encoding="utf-8")
        created.append(workflow_path)

    print(f"detected project: {info.label}")
    for path in created:
        print(f"created {path.relative_to(root).as_posix()}")
    print(f"next: {info.next_command}")
    return OK
