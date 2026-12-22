"""Immutable library builds for hunting (`airlean dev hunt fetch`).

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
MODULES = {"mlx": "mlx.core", "torch": "torch", "tinygrad": "tinygrad"}
NATIVE_LIBS = {"ggml": "https://github.com/ggml-org/llama.cpp"}
PYPI = "https://pypi.org/pypi/{}/json"
TORCH_NIGHTLY = "https://download.pytorch.org/whl/nightly/cpu"
TORCH_NIGHTLY_FILES = "https://download.pytorch.org/whl/nightly/torch/"
MLX_GIT = "https://github.com/ml-explore/mlx"
TINYGRAD_GIT = "https://github.com/tinygrad/tinygrad"
GGML_GIT = "https://github.com/ggml-org/llama.cpp"
GIT_REPOS = {"mlx": MLX_GIT, "tinygrad": TINYGRAD_GIT, "ggml": GGML_GIT}
_HEX = re.compile(r"[0-9a-f]{7,40}")
_LOCAL_COMMIT = re.compile(r"\+g?([0-9a-f]{7,40})\b")
_GGML_TAG = re.compile(r"b\d+")

# run in the new venv: the library's version, its git commit when the build knows it, the
# sha256 of every .metallib in its package
PROBE = r"""
import hashlib, importlib, importlib.metadata as md, json, pathlib, sys
lib = sys.argv[1]
mod = importlib.import_module({"mlx": "mlx.core", "torch": "torch", "tinygrad": "tinygrad"}[lib])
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
    if _GGML_TAG.fullmatch(rel):
        nums = [int(rel[1:])]
    elif _HEX.fullmatch(rel) and not rel.isdigit():
        nums = []
    else:
        nums = [int(x) for x in re.findall(r"\d+", rel)]
    dev_m = re.match(r"\d+", n) if dev else None
    dev_n = int(dev_m.group(0)) if dev_m else 0
    return (*nums, *[0] * (4 - len(nums)), *((0, dev_n) if dev else (1,)))


def build_key(b: dict) -> tuple:
    """Ordering key for builds of one library: version order, then creation timestamp."""
    return (version_key(b["version"]), b.get("created", ""))


def latest_ggml() -> tuple[str, str]:
    """Resolve upstream llama.cpp 'latest' to the newest b<N> release tag, or HEAD commit SHA."""
    git = shutil.which("git")
    if not git:
        raise ToolError("hunt fetch ggml needs git")
    env = os.environ.copy()
    out = _run([git, "ls-remote", "--tags", "--refs", GGML_GIT, "b*"], env,
               "querying latest llama.cpp tag", timeout=120)
    tags = []
    for line in out.splitlines():
        parts = line.split()
        if len(parts) >= 2 and parts[1].startswith("refs/tags/"):
            tag = parts[1][len("refs/tags/"):]
            if _GGML_TAG.fullmatch(tag):
                tags.append(tag)
    if tags:
        return "release", max(tags, key=lambda t: int(t[1:]))
    head = _run([git, "ls-remote", GGML_GIT, "HEAD"], env,
                "querying llama.cpp HEAD", timeout=120)
    for line in head.splitlines():
        parts = line.split()
        if parts and _HEX.fullmatch(parts[0]):
            return "commit", parts[0]
    raise ToolError(f"could not resolve latest llama.cpp ref from {GGML_GIT}")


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
    """(channel, value): ('release', '0.32.5'), ('nightly', '2.17.0.dev20261209'), ('commit', sha),
    or ('local', path) for prebuilt local native directories (ggml)."""
    known = (*MODULES, *NATIVE_LIBS)
    if lib not in known:
        raise UsageError(f"hunt: unknown library {lib!r} (known: {', '.join(known)})")
    if lib in NATIVE_LIBS:
        if spec == "latest":
            return "release", "latest"
        p = Path(spec)
        if p.exists():
            return "local", str(p.resolve())
        if _GGML_TAG.fullmatch(spec):
            return "release", spec
        if _HEX.fullmatch(spec) and not spec.isdigit():
            return "commit", spec
        raise UsageError(f"hunt fetch {lib}: {spec!r} is not a tag (e.g. b13115), 'latest', a git commit, or a local path")
    if spec == "latest":
        return "release", latest_release(lib)
    if spec == "nightly":
        vs = nightly_versions(lib)
        if not vs:
            raise ToolError(f"{lib}: the nightly index lists no wheel for this Python")
        return "nightly", vs[-1]
    if ".dev" in spec:
        if lib != "torch":
            raise UsageError(f"{lib}: nightly .dev specs are only supported for torch")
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
        if lib != "torch":
            raise ToolError(f"{lib}: no nightly wheel index (only torch supports nightly wheels)")
        return ["--pre", "--index-url", TORCH_NIGHTLY, "--extra-index-url", "https://pypi.org/simple",
                "--index-strategy", "unsafe-best-match", f"torch=={value}", "numpy"]
    if lib not in ("mlx", "tinygrad"):
        raise ToolError(f"{lib}: no source builds (a PyTorch build takes hours)")
    return [f"{lib} @ git+{GIT_REPOS[lib]}@{value}", "numpy"]


def git_commits(repo: Path, good: str, bad: str) -> list[str]:
    """Ordered list of commits (oldest first, inclusive) along first-parent history from `good` to `bad`."""
    r = Path(repo)
    if not r.exists():
        raise UsageError(f"git repo not found: {r}")

    def rev(ref: str) -> str:
        p = subprocess.run(["git", "-C", str(r), "rev-parse", "--verify", f"{ref}^{{commit}}"],
                           capture_output=True, text=True)
        if p.returncode != 0:
            raise UsageError(f"git ref {ref!r} not found in {r}")
        return p.stdout.strip()

    g_sha, b_sha = rev(good), rev(bad)
    if g_sha == b_sha:
        return [g_sha]
    p = subprocess.run(["git", "-C", str(r), "rev-list", "--reverse", "--first-parent", f"{g_sha}..{b_sha}"],
                       capture_output=True, text=True)
    if p.returncode != 0:
        raise ToolError(f"git rev-list failed in {r}: {p.stderr.strip()}")
    rest = [ln.strip() for ln in p.stdout.splitlines() if ln.strip()]
    if not rest:
        raise UsageError(f"{good} ({g_sha[:12]}) is not an ancestor of {bad} ({b_sha[:12]}) in {r}")
    return [g_sha, *rest]


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def native_records(build_dir: Path) -> dict[str, str]:
    """{filename: sha256} for executables/metallibs under a native build's `bin/` directory."""
    bdir = build_dir / "bin"
    out: dict[str, str] = {}
    if not bdir.is_dir():
        return out
    for p in sorted(bdir.iterdir()):
        if p.is_file():
            try:
                out[p.name] = _sha256_file(p)
            except OSError:
                out[p.name] = ""
    return out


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
    return sorted(out, key=lambda b: (b["lib"], *build_key(b)))


def find(arg: str) -> dict | None:
    """The build named `arg` (its id), or None."""
    return next((b for b in builds() if b["id"] == arg), None)


def venv(b: dict) -> Path:
    return ROOT / b["id"]


def intact(b: dict) -> bool:
    """The build's installed distributions (or native binaries) are still the ones of its manifest."""
    if b.get("kind") == "native":
        return native_records(venv(b)) == b["records"]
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


def fetch_ggml(spec: str, keep=()) -> tuple:
    """Register a local llama.cpp build directory or build a git tag/commit into an immutable
    native hunt build under ROOT/ggml-<version>[-<commit>]."""
    channel, value = resolve("ggml", spec)
    if channel == "release" and value == "latest":
        channel, value = latest_ggml()
    old = _existing("ggml", channel, value) if channel != "local" else None
    if old:
        touch(old)
        return old, False
    ROOT.mkdir(parents=True, exist_ok=True)
    _clean_partials()
    if shutil.disk_usage(ROOT).free < FREE_FLOOR:
        raise ToolError(f"less than {FREE_FLOOR / 2 ** 30:.0f} GiB free on the disk of {ROOT}")

    tmp = ROOT / f".partial-{os.getpid()}"
    shutil.rmtree(tmp, ignore_errors=True)
    (tmp / "bin").mkdir(parents=True)
    commit = ""
    version = value
    try:
        if channel == "local":
            src_dir = Path(value)
            bin_src = src_dir / "build" / "bin" if (src_dir / "build" / "bin").is_dir() else src_dir
            copied = 0
            for name in ("llama-completion", "test-backend-ops", "default.metallib", "ggml-metal.metal"):
                cand = bin_src / name
                if cand.is_file():
                    shutil.copy2(cand, tmp / "bin" / name)
                    copied += 1
            for libp in sorted(bin_src.glob("lib*.dylib")):
                shutil.copy2(libp, tmp / "bin" / libp.name)
            if copied == 0:
                raise ToolError(f"ggml local build {bin_src} contains neither llama-completion nor test-backend-ops")
            if (src_dir / ".git").exists():
                p = subprocess.run(["git", "-C", str(src_dir), "rev-parse", "HEAD"], capture_output=True, text=True)
                if p.returncode == 0:
                    commit = p.stdout.strip()
            version = src_dir.name
        else:
            git = shutil.which("git")
            cmake = shutil.which("cmake")
            if not git or not cmake:
                raise ToolError("hunt fetch ggml needs git and cmake")
            src = tmp / "_src"
            bld = tmp / "_build"
            clone_args = [git, "clone", "--depth", "1"]
            if value != "latest" and channel == "release":
                clone_args += ["--branch", value]
            clone_args += [GGML_GIT, str(src)]
            env = os.environ.copy()
            _run(clone_args, env, f"cloning llama.cpp {value}")
            if channel == "commit":
                _run([git, "-C", str(src), "fetch", "--depth", "1", "origin", value], env, f"fetching {value}")
                _run([git, "-C", str(src), "checkout", value], env, f"checking out {value}")
            commit = _run([git, "-C", str(src), "rev-parse", "HEAD"], env, "reading ggml commit").strip()
            if channel == "commit":
                version = commit[:12]
            gen = ["-G", "Ninja"] if shutil.which("ninja") else []
            _run([cmake, "-S", str(src), "-B", str(bld), *gen, "-DCMAKE_BUILD_TYPE=Release",
                  "-DGGML_METAL=ON", "-DLLAMA_BUILD_TESTS=ON", "-DLLAMA_OPENSSL=OFF",
                  "-DLLAMA_BUILD_SERVER=OFF"], env, "configuring llama.cpp")
            _run([cmake, "--build", str(bld), "--target", "test-backend-ops", "llama-completion", "-j"],
                 env, "building llama.cpp")
            bin_out = bld / "bin"
            for p in sorted(bin_out.iterdir()):
                if p.is_file():
                    shutil.copy2(p, tmp / "bin" / p.name)
            shutil.rmtree(src, ignore_errors=True)
            shutil.rmtree(bld, ignore_errors=True)
    except BaseException:
        shutil.rmtree(tmp, ignore_errors=True)
        raise

    clean_ver = re.sub(r"[^A-Za-z0-9._-]+", "_", version)
    bid = f"ggml-{clean_ver}" + (f"-{commit[:12]}" if commit and commit[:12] not in clean_ver else "")
    from airlean.cli.formatting import host_environment
    hostenv = host_environment()
    recs = native_records(tmp)
    metallibs = {k: v for k, v in recs.items() if k.endswith(".metallib")}
    manifest = {"id": bid, "lib": "ggml", "kind": "native", "version": clean_ver, "commit": commit,
                "channel": channel, "requested": spec, "python": "", "metallibs": metallibs,
                "records": recs, "macos_build": hostenv.get("macos_build"),
                "metal_compiler": hostenv.get("metal_compiler"), "airlean_commit": hostenv.get("airlean_commit"),
                "created": time.strftime("%Y-%m-%dT%H:%M:%S")}
    (tmp / "manifest.json").write_text(json.dumps(manifest, indent=1))
    final = ROOT / bid
    try:
        tmp.rename(final)
    except OSError:
        shutil.rmtree(tmp, ignore_errors=True)
        b = find(bid)
        if b is None or not intact(b):
            raise ToolError(f"{final} exists but is not the intact build of its manifest; delete it") from None
        touch(b)
        return b, False
    touch(manifest)
    try:
        enforce_budget(keep={bid, *keep})
    except ToolError:
        shutil.rmtree(final, ignore_errors=True)
        raise
    return manifest, True


def fetch(lib: str, spec: str, python: str | None = None, keep=()) -> tuple:
    """(manifest, new): the build of `lib` named by `spec` (a version, 'latest', 'nightly', a
    git commit, or a local build path for ggml), installed unless it exists already."""
    if lib == "ggml":
        return fetch_ggml(spec, keep=keep)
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
    from airlean.cli.formatting import host_environment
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
            raise ToolError(f"{final} exists but is not the intact build of its manifest; delete it") from None
        touch(b)
        return b, False
    touch(manifest)
    try:
        enforce_budget(keep={bid, *keep})
    except ToolError:
        shutil.rmtree(final, ignore_errors=True)
        raise
    return manifest, True
