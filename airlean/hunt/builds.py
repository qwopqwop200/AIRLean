"""Immutable library builds for hunting (`airlean hunt fetch`).

Each build is one venv under out/venvs/hunt/<id>, id = <lib>-<version>[-<git commit>]. It is
installed into a temporary folder, described by manifest.json, then renamed into place, and
never installed into again: a second fetch of the same build returns the existing one. The
manifest pins the installed bytes: the sha256 of every installed distribution's RECORD (which
lists the sha256 of each file of the wheel) and of every .metallib, plus the machine (macOS
build, Metal compiler) and the AIRLean commit. `intact` re-checks the RECORD hashes before use.

Disk: uv installs with a private cache (out/venvs/hunt/.uv-cache), emptied after each install.
The hunt folder is kept under $AIRLEAN_HUNT_GB (default 10) GiB by deleting the least recently
used builds; a build used in the last 15 minutes, or named in `keep`, is never deleted. A fetch
that cannot fit deletes its own build and fails.

Channels: PyPI releases (MLX, PyTorch), PyTorch nightlies (download.pytorch.org), MLX source
builds of a git commit. MLX nightlies exist only as GitHub Actions artifacts and llama.cpp is not
a Python package; neither is fetched here (docs/usage.md lists what is left).
"""
from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time
import urllib.request
from pathlib import Path

from airlean.errors import ToolError, UsageError
from airlean.paths import VENVS

ROOT = VENVS / "hunt"
BUDGET_ENV = "AIRLEAN_HUNT_GB"
BUDGET_GB = 10.0
FREE_FLOOR = 5 * 2 ** 30        # bytes of free disk a fetch needs before it starts
RECENT = 900                    # seconds: a build used this recently is not evicted
MODULES = {"mlx": "mlx.core", "torch": "torch"}
PYPI = "https://pypi.org/pypi/{}/json"
TORCH_NIGHTLY = "https://download.pytorch.org/whl/nightly/cpu"
TORCH_NIGHTLY_FILES = "https://download.pytorch.org/whl/nightly/torch/"
MLX_GIT = "https://github.com/ml-explore/mlx"
_HEX = re.compile(r"[0-9a-f]{7,40}")
_LOCAL_COMMIT = re.compile(r"\+g?([0-9a-f]{7,40})\b")

# run in the new venv: the library's version, its git commit when the build knows it, the
# sha256 of every .metallib in its package
PROBE = r"""
import hashlib, importlib, importlib.metadata as md, json, pathlib, sys
lib = sys.argv[1]
mod = importlib.import_module({"mlx": "mlx.core", "torch": "torch"}[lib])
pkg = pathlib.Path(list(importlib.import_module(lib).__path__)[0])   # mlx is a namespace package
def sha(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()
commit = getattr(getattr(mod, "version", None), "git_version", "") if lib == "torch" else ""
print(json.dumps({"version": md.version(lib), "commit": commit or "", "python": sys.version.split()[0],
                  "metallibs": {str(p.relative_to(pkg)): sha(p) for p in sorted(pkg.rglob("*.metallib"))}}))
"""


def budget() -> float:
    """The budget in bytes: $AIRLEAN_HUNT_GB GiB (default 10)."""
    v = os.environ.get(BUDGET_ENV) or BUDGET_GB
    try:
        return float(v) * 2 ** 30
    except ValueError:
        raise UsageError(f"{BUDGET_ENV}={v!r} is not a number of GiB") from None


def _get(url: str) -> str:
    with urllib.request.urlopen(url, timeout=60) as r:       # read-only index queries
        return r.read().decode()


# sort key of a version: release numbers (padded to 4), then a .devN build before its release
def version_key(v: str) -> tuple:
    rel, dev, n = v.split("+")[0].partition(".dev")
    nums = [int(x) for x in re.findall(r"\d+", rel)]
    return (*nums, *[0] * (4 - len(nums)), *((0, int(n or 0)) if dev else (1,)))


def latest_release(lib: str) -> str:
    return json.loads(_get(PYPI.format(lib)))["info"]["version"]


def nightly_versions(lib: str, python: str = "") -> list:
    """PyTorch nightly versions with a macOS arm64 wheel for this Python (cp312 ...), oldest first."""
    if lib != "torch":
        raise ToolError(f"{lib}: no nightly wheel index (MLX nightlies are GitHub Actions artifacts); "
                        "fetch a git commit instead")
    tag = python or f"cp{sys.version_info.major}{sys.version_info.minor}"
    found = re.findall(rf"torch-(\d+\.\d+\.\d+\.dev\d{{8}})-{tag}-\w+-macosx_\d+_\d+_arm64\.whl",
                       _get(TORCH_NIGHTLY_FILES))
    return sorted(set(found), key=version_key)


def resolve(lib: str, spec: str) -> tuple:
    """(channel, value): ('release', '0.32.5'), ('nightly', '2.17.0.dev20261209') or ('commit', sha)."""
    if lib not in MODULES:
        raise UsageError(f"hunt: unknown library {lib!r} (known: {', '.join(MODULES)})")
    if spec == "latest":
        return "release", latest_release(lib)
    if spec == "nightly":
        vs = nightly_versions(lib)
        if not vs:
            raise ToolError(f"{lib}: the nightly index lists no wheel for this Python")
        return "nightly", vs[-1]
    if ".dev" in spec:
        return "nightly", spec
    if _HEX.fullmatch(spec) and not spec.isdigit():
        return "commit", spec
    if not re.fullmatch(r"\d+(\.\d+)*", spec):
        raise UsageError(f"hunt fetch: {spec!r} is not a version, 'latest', 'nightly' or a git commit")
    return "release", spec


def requirements(lib: str, channel: str, value: str) -> list:
    """`uv pip install` arguments for a build (numpy: the repros and the fuzz worker need it)."""
    if channel == "release":
        return [f"{lib}=={value}", "numpy"]
    if channel == "nightly":
        return ["--pre", "--index-url", TORCH_NIGHTLY, "--extra-index-url", "https://pypi.org/simple",
                "--index-strategy", "unsafe-best-match", f"torch=={value}", "numpy"]
    if lib != "mlx":
        raise ToolError(f"{lib}: no source builds (a PyTorch build takes hours)")
    return [f"mlx @ git+{MLX_GIT}@{value}", "numpy"]


# --------------------------------------------------------------------------- the builds on disk

def site_packages(venv: Path) -> Path | None:
    return next(iter(sorted(venv.glob("lib/python*/site-packages"))), None)


def records(venv: Path) -> dict:
    """{dist-info folder name: sha256 of its RECORD} of every installed distribution."""
    sp = site_packages(venv)
    out = {}
    for d in sorted(sp.glob("*.dist-info")) if sp else ():
        try:
            out[d.name] = hashlib.sha256((d / "RECORD").read_bytes()).hexdigest()
        except OSError:
            out[d.name] = ""
    return out


def builds(lib: str | None = None) -> list:
    """Manifests of the complete builds, oldest library version first."""
    out = []
    for m in sorted(ROOT.glob("*/manifest.json")) if ROOT.is_dir() else ():
        try:
            b = json.loads(m.read_text())
        except (OSError, ValueError):
            continue
        if lib is None or b.get("lib") == lib:
            out.append(b)
    return sorted(out, key=lambda b: (b["lib"], version_key(b["version"]), b["created"]))


def find(arg: str) -> dict | None:
    """The build named `arg` (its id), or None."""
    return next((b for b in builds() if b["id"] == arg), None)


def venv(b: dict) -> Path:
    return ROOT / b["id"]


def intact(b: dict) -> bool:
    """The build's installed distributions are still the ones of its manifest."""
    return records(venv(b)) == b["records"]


def touch(b: dict) -> None:
    (venv(b) / ".last_used").touch()


def last_used(b: dict) -> float:
    for f in (".last_used", "manifest.json"):
        try:
            return (venv(b) / f).stat().st_mtime
        except OSError:
            pass
    return 0.0


def disk_usage(path: Path) -> int:
    """Bytes allocated under `path` (a file cloned from the uv cache counts in full)."""
    total = 0
    for d, _, names in os.walk(path):
        for n in names:
            try:
                total += os.lstat(os.path.join(d, n)).st_blocks * 512
            except OSError:
                pass
    return total


def enforce_budget(keep=()) -> list:
    """Delete least recently used builds until the hunt folder fits budget(); the ids deleted.
    ToolError when it still does not fit."""
    cap, now = budget(), time.time()
    total = disk_usage(ROOT)
    removed = []
    for b in sorted(builds(), key=last_used):
        if total <= cap:
            break
        if b["id"] in keep or now - last_used(b) < RECENT:
            continue
        size = disk_usage(venv(b))
        shutil.rmtree(venv(b), ignore_errors=True)
        total -= size
        removed.append(b["id"])
    if total > cap:
        raise ToolError(f"hunt builds use {total / 2 ** 30:.1f} GiB, over the budget of {cap / 2 ** 30:.1f} GiB "
                        f"(${BUDGET_ENV}), and nothing more can be evicted")
    return removed


def _clean_partials() -> None:
    """Remove the temporary folders of fetches whose process is gone."""
    for p in ROOT.glob(".partial-*"):
        try:
            os.kill(int(p.name.rsplit("-", 1)[1]), 0)
            continue                     # that fetch is still running
        except (ValueError, ProcessLookupError):
            pass
        except PermissionError:
            continue
        shutil.rmtree(p, ignore_errors=True)


def _existing(lib: str, channel: str, value: str) -> dict | None:
    for b in builds(lib):
        if (b["commit"].startswith(value) if channel == "commit" else b["version"] == value) and intact(b):
            return b
    return None


def _run(argv: list, env: dict, what: str, timeout: float = 3600) -> str:
    try:
        p = subprocess.run(argv, env=env, capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        raise ToolError(f"{what}: timed out after {timeout:g} s") from None
    if p.returncode != 0:
        raise ToolError(f"{what} failed (exit {p.returncode}): {(p.stderr or p.stdout)[-800:]}")
    return p.stdout


def fetch(lib: str, spec: str, python: str | None = None, keep=()) -> tuple:
    """(manifest, new): the build of `lib` named by `spec` (a version, 'latest', 'nightly' or a
    git commit), installed unless it exists already. The budget never evicts the ids in `keep`."""
    channel, value = resolve(lib, spec)
    old = _existing(lib, channel, value)
    if old:
        touch(old)
        return old, False
    uv = shutil.which("uv")
    if not uv:
        raise ToolError("hunt fetch needs uv (https://docs.astral.sh/uv/)")
    ROOT.mkdir(parents=True, exist_ok=True)
    _clean_partials()
    if shutil.disk_usage(ROOT).free < FREE_FLOOR:
        raise ToolError(f"less than {FREE_FLOOR / 2 ** 30:.0f} GiB free on the disk of {ROOT}")
    env = {k: v for k, v in os.environ.items() if k not in ("VIRTUAL_ENV", "PYTHONPATH")}
    env["UV_CACHE_DIR"] = str(ROOT / ".uv-cache")
    tmp = ROOT / f".partial-{os.getpid()}"
    shutil.rmtree(tmp, ignore_errors=True)
    try:
        _run([uv, "venv", "--quiet", "--python", python or sys.executable, str(tmp)], env, "uv venv")
        _run([uv, "pip", "install", "--quiet", "--python", str(tmp / "bin" / "python"),
              *requirements(lib, channel, value)], env, f"installing {lib} {value}")
        probe = json.loads(_run([str(tmp / "bin" / "python"), "-c", PROBE, lib], env,
                                f"probing {lib} {value}", 600).strip().splitlines()[-1])
    except BaseException:
        shutil.rmtree(tmp, ignore_errors=True)
        raise
    finally:
        subprocess.run([uv, "cache", "clean", "--quiet"], env=env, capture_output=True)
    commit = value if channel == "commit" else probe["commit"]
    if not commit:
        m = _LOCAL_COMMIT.search(probe["version"])
        commit = m.group(1) if m else ""
    bid = f"{lib}-{probe['version'].split('+')[0]}" + (f"-{commit[:12]}" if commit else "")
    from airlean.cli import host_environment
    hostenv = host_environment()
    manifest = {"id": bid, "lib": lib, "version": probe["version"], "commit": commit, "channel": channel,
                "requested": spec, "python": probe["python"], "metallibs": probe["metallibs"],
                "records": records(tmp), "macos_build": hostenv.get("macos_build"),
                "metal_compiler": hostenv.get("metal_compiler"), "airlean_commit": hostenv.get("airlean_commit"),
                "created": time.strftime("%Y-%m-%dT%H:%M:%S")}
    (tmp / "manifest.json").write_text(json.dumps(manifest, indent=1))
    final = ROOT / bid
    try:
        tmp.rename(final)               # atomic: a build folder with a manifest is complete
    except OSError:                     # the same build exists (another fetch, or changed since)
        shutil.rmtree(tmp, ignore_errors=True)
        b = find(bid)
        if b is None or not intact(b):
            raise ToolError(f"{final} exists but is not the intact build of its manifest; delete it")
        touch(b)
        return b, False
    touch(manifest)
    try:
        enforce_budget(keep={bid, *keep})
    except ToolError:
        shutil.rmtree(final, ignore_errors=True)
        raise
    return manifest, True
