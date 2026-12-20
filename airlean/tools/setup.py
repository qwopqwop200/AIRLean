"""`airlean setup`: build what AIRLean needs and check the environment.

  * builds the recorder dylib (out/cache/record/libmtlrec-<hash>.dylib) from airlean/record/interpose.m
  * checks the Metal toolchain (`xcrun metal`), a Metal device, and that the Python interpreter
    can be injected (not SIP-protected / hardened runtime). Without the toolchain it asks
    whether to run `xcodebuild -downloadComponent MetalToolchain` (never without a yes typed at
    a terminal)
  * --mlx-air VERSION|head: fetch MLX's kernel sources (blobless sparse clone in corpus/mlx; only
    mlx/backend/metal/kernels and python/tests) and compile every kernel to textual AIR in
    out/cache/air/mlx-<version>/ll, with the flags MLX's own CMake uses
  * --lean: `lake build` in lean/ (Lean core only, no Mathlib): the proofs and every executable
    AIRLean runs (airlean.lean.exe.EXES: the Lean deciders, `airlean-check` of `airlean verify`)
"""
from __future__ import annotations

import concurrent.futures as cf
import shutil
import subprocess
import sys
from pathlib import Path

from airlean.errors import OK, TOOL
from airlean.paths import CHECKOUT, REPO, corpus, mlx_air_root

MLX_URL = "https://github.com/ml-explore/mlx"
MLX_SPARSE = ["mlx/backend/metal/kernels", "python/tests"]
KERNELS = "mlx/backend/metal/kernels"
# mlx/backend/metal/kernels/CMakeLists.txt
MLX_FLAGS = ["-x", "metal", "-Wall", "-Wextra", "-fno-fast-math", "-Wno-c++17-extensions",
             "-Wno-c++20-extensions", "-Wmetal-addr-spaces"]


class Checklist:
    def __init__(self):
        self.rows = []

    def add(self, ok, what, detail=""):
        mark = {True: "ok  ", False: "FAIL", None: "skip"}[ok]
        self.rows.append((ok, what, detail))
        print(f"[{mark}] {what}" + (f": {detail}" if detail else ""), flush=True)

    def failed(self):
        return [r for r in self.rows if r[0] is False]


def _run(cmd, **kw):
    return subprocess.run(cmd, capture_output=True, text=True, **kw)


# --------------------------------------------------------------------------- checks

DOWNLOAD_TOOLCHAIN = ["xcodebuild", "-downloadComponent", "MetalToolchain"]


def offer_toolchain_download() -> bool:
    """Ask whether to run DOWNLOAD_TOOLCHAIN and run it on a yes. Only at a terminal and with
    Xcode's xcodebuild present; True when it ran and succeeded."""
    cmd = " ".join(DOWNLOAD_TOOLCHAIN)
    if not shutil.which("xcodebuild") or not sys.stdin.isatty():
        return False
    answer = input(f"The Metal toolchain is missing. Download it now with `{cmd}`? [y/N] ")
    if answer.strip().lower() not in ("y", "yes"):
        return False
    return subprocess.run(DOWNLOAD_TOOLCHAIN).returncode == 0


def check_toolchain(cl: Checklist, offer: bool = True) -> bool:
    try:
        r = _run(["xcrun", "-sdk", "macosx", "metal", "--version"], timeout=120)
    except (FileNotFoundError, subprocess.TimeoutExpired) as e:
        cl.add(False, "Metal toolchain (xcrun metal)", f"{e}; install Xcode")
        return False
    if r.returncode != 0:
        if offer and offer_toolchain_download():
            return check_toolchain(cl, offer=False)
        cl.add(False, "Metal toolchain (xcrun metal)",
               ((r.stderr or r.stdout).strip().splitlines() or [f"exit {r.returncode}"])[-1][:200] +
               f" -- install Xcode, then `{' '.join(DOWNLOAD_TOOLCHAIN)}` if needed")
        return False
    lines = (r.stdout.strip() or r.stderr.strip()).splitlines()
    cl.add(True, "Metal toolchain (xcrun metal)", lines[0].strip() if lines else "")
    return True


def check_device(cl: Checklist) -> bool:
    try:
        import Metal
        dev = Metal.MTLCreateSystemDefaultDevice()
    except Exception as e:  # noqa: BLE001
        cl.add(False, "Metal device", f"pyobjc Metal unavailable: {e}")
        return False
    if dev is None:
        cl.add(False, "Metal device", "MTLCreateSystemDefaultDevice() returned nil")
        return False
    cl.add(True, "Metal device", str(dev.name()))
    return True


def check_math_tables(cl: Checklist) -> None:
    """Measure the GPU's math tables (airlean/gpu/mathtab.py) into the cache; a GPU they were not
    checked on keeps the approximate math functions (not a failure)."""
    from airlean.gpu import mathtab
    from airlean.tools.doctor import device
    try:
        name = device()[0]
    except RuntimeError as e:
        cl.add(None, "math tables", str(e)[:200])
        return
    if name not in mathtab.KNOWN:
        cl.add(None, "math tables", f"not measured on {name}: math functions stay approximate")
        return
    try:
        cl.add(True, "math tables", str(mathtab.measured_file()))
    except RuntimeError as e:
        cl.add(False, "math tables", str(e)[:300])


def check_recorder(cl: Checklist, force: bool = False) -> bool:
    from airlean.record.recorder import RecorderError, ensure_built
    try:
        p = ensure_built(force=force)
    except (RecorderError, OSError) as e:
        cl.add(False, "recorder dylib", str(e).strip()[:400])
        return False
    cl.add(True, "recorder dylib", str(p))
    return True


def check_python(cl: Checklist, py: str) -> bool:
    from airlean.record.recorder import RecorderError, check_interposable
    try:
        real = check_interposable(py)
    except RecorderError as e:
        cl.add(False, f"interpreter can be recorded ({py})", str(e)[:300])
        return False
    cl.add(True, f"interpreter can be recorded ({py})", real)
    return True


def check_libraries(cl: Checklist, python: str) -> None:
    for lib, mod in (("mlx", "mlx.core"), ("torch", "torch")):
        try:
            r = _run([python, "-c", f"import {mod} as m; print(m.__version__)"], timeout=30)
        except subprocess.TimeoutExpired:
            cl.add(None, f"{lib} importable", "timed out (optional)")
            continue
        if r.returncode == 0:
            cl.add(True, f"{lib} importable", r.stdout.strip())
        else:
            cl.add(None, f"{lib} importable", "not installed (optional)")


# --------------------------------------------------------------------------- MLX AIR

def ensure_mlx_checkout(root: Path) -> Path:
    """Blobless sparse clone of MLX (kernels + python tests) at `root`, reused if present."""
    if not (root / ".git").exists():
        root.parent.mkdir(parents=True, exist_ok=True)
        existed = root.exists()
        try:
            r = _run(
                ["git", "clone", "--filter=blob:none", "--sparse", "--no-checkout", MLX_URL, str(root)],
                timeout=300,
            )
            if r.returncode != 0:
                raise RuntimeError(f"git clone {MLX_URL} failed:\n{r.stderr}")
            r = _run(["git", "-C", str(root), "sparse-checkout", "set", *MLX_SPARSE], timeout=120)
            if r.returncode != 0:
                raise RuntimeError(f"git sparse-checkout failed:\n{r.stderr}")
        except BaseException:
            if not existed:
                shutil.rmtree(root, ignore_errors=True)
            raise
    return root


def _git(root: Path, *args, check=True, timeout: float = 120):
    r = _run(["git", "-C", str(root), *args], timeout=timeout)
    if check and r.returncode != 0:
        raise RuntimeError(f"git {' '.join(args)} failed:\n{r.stderr}")
    return r.stdout.strip()


def resolve_ref(root: Path, version: str) -> str:
    if version in ("head", "main", "HEAD"):
        _git(root, "fetch", "--quiet", "origin", "main")
        return _git(root, "rev-parse", "FETCH_HEAD")
    tag = version if version.startswith("v") else f"v{version}"
    if _git(root, "rev-parse", "-q", "--verify", f"refs/tags/{tag}", check=False) == "":
        _git(root, "fetch", "--quiet", "origin", "tag", tag, "--no-tags")
    return _git(root, "rev-parse", f"refs/tags/{tag}^{{commit}}")


def compile_kernels(src_root: Path, out: Path, jobs: int = 8) -> tuple[int, int]:
    """Compile every .metal under <src_root>/mlx/backend/metal/kernels to <out>/ll/*.ll
    (logs in <out>/log). Returns (ok, failed)."""
    (out / "ll").mkdir(parents=True, exist_ok=True)
    (out / "log").mkdir(parents=True, exist_ok=True)
    srcs = sorted(str(p.relative_to(src_root)) for p in (src_root / KERNELS).rglob("*.metal"))
    (out / "sources.txt").write_text("\n".join(srcs) + "\n")

    def one(src):
        name = src[len(KERNELS) + 1:-len(".metal")].replace("/", "__")
        cmd = ["xcrun", "-sdk", "macosx", "metal", *MLX_FLAGS, "-S", "-emit-llvm", "-c", src,
               f"-I{src_root}", "-o", str(out / "ll" / f"{name}.ll")]
        try:
            r = subprocess.run(cmd, cwd=str(src_root), capture_output=True, text=True, timeout=120)
        except subprocess.TimeoutExpired:
            (out / "log" / f"{name}.err").write_text("timed out after 120s\n")
            return name, False
        (out / "log" / f"{name}.err").write_text(r.stderr)
        return name, r.returncode == 0

    status = []
    with cf.ThreadPoolExecutor(max(1, jobs)) as ex:
        for name, ok in ex.map(one, srcs):
            status.append(f"{'ok' if ok else 'FAIL'} {name}")
    (out / "status.txt").write_text("\n".join(sorted(status)) + "\n")
    n_ok = sum(1 for s in status if s.startswith("ok "))
    return n_ok, len(status) - n_ok


def build_mlx_air(version: str, *, checkout: Path | None = None, jobs: int = 8,
                  force: bool = False) -> Path:
    """Fetch MLX kernel sources at `version` ('0.32.4', 'head', ...) and compile them to
    out/cache/air/mlx-<version>/ll. The checkout is returned to its previous commit afterwards."""
    version = "head" if version in ("main", "HEAD") else version.lstrip("v")
    out = mlx_air_root(version)
    if (out / "ll").is_dir() and any((out / "ll").glob("*.ll")) and not force:
        print(f"MLX AIR for {version} already at {out / 'll'} (use --force to rebuild)")
        return out / "ll"
    root = ensure_mlx_checkout(checkout or corpus("mlx"))
    prev = _git(root, "rev-parse", "HEAD", check=False) or None
    ref = resolve_ref(root, version)
    try:
        if prev != ref:
            _git(root, "checkout", "--quiet", "--detach", ref)
        if out.exists():
            shutil.rmtree(out)
        out.mkdir(parents=True)
        print(f"compiling MLX {version} ({ref[:10]}) kernels -> {out / 'll'} ...", flush=True)
        n_ok, n_fail = compile_kernels(root, out, jobs)
        (out / "COMMIT").write_text(ref + "\n")
        print(f"  {n_ok} compiled, {n_fail} failed (see {out / 'log'})")
        if n_ok == 0:
            raise RuntimeError("no MLX kernel compiled")
    finally:
        if prev and prev != ref:
            _git(root, "checkout", "--quiet", "--detach", prev, check=False)
    return out / "ll"


# --------------------------------------------------------------------------- Lean

def build_lean(cl: Checklist) -> bool:
    from airlean.lean import exe as leanexe
    if not CHECKOUT:            # the macOS arm64 wheel carries them; sdist/unsupported platforms do not
        if not leanexe.BIN.is_dir():
            cl.add(
                False,
                "Lean executables",
                "installed without bundled Lean executables (sdist or unsupported platform); "
                "install the macOS 15+ Apple silicon wheel (`pip install --only-binary airlean airlean`) "
                "or clone the source checkout and run `airlean setup --lean`",
            )
            return False
        bad = [why for name in leanexe.EXES if (why := leanexe.stale(name))]
        cl.add(not bad, "Lean executables", "; ".join(bad) or f"{len(leanexe.EXES)} in the installed wheel, current")
        return not bad
    if leanexe.lake() is None:
        cl.add(False, "Lean proofs (lean/)", "`lake` not found; install elan: https://github.com/leanprover/elan")
        return False
    r = leanexe.build()
    if r.returncode != 0:
        cl.add(False, "Lean proofs (lean/)", f"`lake build` failed (exit {r.returncode})")
        return False
    bad = [why for name in leanexe.EXES if (why := leanexe.stale(name))]
    if bad:
        cl.add(False, "Lean proofs (lean/)", "; ".join(bad))
        return False
    cl.add(True, "Lean proofs (lean/)", f"lake build succeeded: the proofs and {len(leanexe.EXES)} executables")
    return True


def run(*, mlx_air=(), lean: bool = False, python=None, rebuild: bool = False, jobs: int = 8,
        force: bool = False) -> int:
    cl = Checklist()
    print(f"AIRLean setup (repo {REPO})")
    have_tc = check_toolchain(cl)
    if check_device(cl) and have_tc:
        check_math_tables(cl)
    check_recorder(cl, force=rebuild)
    for py in [sys.executable, *(python or [])]:
        if check_python(cl, py):
            check_libraries(cl, py)
    for v in mlx_air:
        if not have_tc:
            cl.add(False, f"MLX AIR {v}", "needs the Metal toolchain")
            continue
        try:
            d = build_mlx_air(v, jobs=jobs, force=force)
            cl.add(True, f"MLX AIR {v}", str(d))
        except Exception as e:  # noqa: BLE001
            cl.add(False, f"MLX AIR {v}", str(e).strip()[:400])
    if lean:
        build_lean(cl)
    bad = cl.failed()
    print()
    print("setup complete" if not bad else f"{len(bad)} check(s) failed -- see FAIL lines above")
    return TOOL if bad else OK
