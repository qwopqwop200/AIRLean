#!/usr/bin/env python3
"""Build AIRLean's macOS arm64 wheel, which carries the Lean executables
(.github/workflows/release.yml).

    python scripts/build_wheel.py [OUT]         (default dist/)

1. `lake build` of every executable AIRLean runs (airlean.leanexe.EXES; needs elan);
2. a copy of the committed files (git ls-files) with airlean/_lean/: the executables in bin/,
   linked again from lake's objects (NAME.rsp) against the toolchain's libleanshared.dylib in
   lib/ instead of Lean's static libraries, and the Lean sources they were built from in src/.
   Statically linked, each executable holds Lean's runtime and library (about 100 MB); linked
   once, the wheel is about 50 MB. bin/NAME.airlean holds the hash of the sources and the sizes
   of the executable and the library, which an installed AIRLean checks (leanexe.stale);
3. `uv build --wheel` of that copy, tagged py3-none-macosx_14_0_arm64.

The checkout is not changed. Exit 0, or 1 with what failed.
"""
from __future__ import annotations

import platform
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO))

from airlean import leanexe  # noqa: E402
from airlean.errors import ToolError  # noqa: E402

PLATFORM = "macosx_14_0_arm64"
# Lean's static libraries in lake's link (`lean --print-ldflags`), all in libleanshared.dylib
STATIC = {"-lleancpp", "-lInit", "-lStd", "-lLean", "-lleanrt", "-lLake", "-lgmp", "-luv", "-lssl",
          "-lcrypto"}


def lake_link(name: str) -> tuple[Path, list]:
    """(the Lean toolchain, the arguments) of lake's link of executable `name` (NAME.rsp)."""
    args = [a.strip('"') for a in (leanexe.BIN / f"{name}.rsp").read_text().split()]
    return Path(args[args.index("--sysroot") + 1]), args


def relink(name: str, out: Path) -> None:
    """Link executable `name` again from the objects and flags of lake's link, with
    libleanshared.dylib, found at run time in ../lib, instead of Lean's static libraries."""
    toolchain, args = lake_link(name)
    args = [a for a in args if a not in STATIC] + ["-lleanshared", "-Wl,-rpath,@executable_path/../lib"]
    r = subprocess.run([str(toolchain / "bin" / "clang"), "-o", str(out), *args], capture_output=True,
                       text=True)
    if r.returncode:
        raise ToolError(f"linking {name} against {leanexe.SHARED} failed: {r.stderr[-1000:]}")


def bundle(dest: Path) -> None:
    """dest/bin: every executable of EXES, relinked, with its NAME.airlean; dest/lib: the
    library they are linked against; dest/src: the Lean sources. ToolError unless each
    executable is built from the current sources."""
    bad = [why for name in leanexe.EXES if (why := leanexe.stale(name))]
    if bad:
        raise ToolError("; ".join(bad))
    for p in leanexe._sources(leanexe.LEAN):
        q = dest / "src" / p.relative_to(leanexe.LEAN)
        q.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(p, q)
    (dest / "lib").mkdir(parents=True, exist_ok=True)
    toolchain, _ = lake_link(next(iter(leanexe.EXES)))
    shutil.copyfile(toolchain / "lib" / "lean" / leanexe.SHARED, dest / "lib" / leanexe.SHARED)
    (dest / "bin").mkdir(parents=True, exist_ok=True)
    for name in leanexe.EXES:
        exe = dest / "bin" / name
        relink(name, exe)
        (dest / "bin" / f"{name}.airlean").write_text(leanexe.bundle_stamp(exe))


def main(argv: list) -> int:
    out = Path(argv[0] if argv else REPO / "dist").resolve()
    if (sys.platform, platform.machine()) != ("darwin", "arm64"):
        print("build_wheel: the Lean executables are built for macOS arm64 only", file=sys.stderr)
        return 1
    r = leanexe.build(tuple(leanexe.EXES))
    if r.returncode:
        print(f"build_wheel: lake build failed (exit {r.returncode})", file=sys.stderr)
        return 1
    files = subprocess.run(["git", "-C", str(REPO), "ls-files"], capture_output=True, text=True,
                           check=True).stdout.splitlines()
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp) / "src"
        for f in files:
            if (REPO / f).is_file():
                (src / f).parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(REPO / f, src / f)
        try:
            bundle(src / "airlean" / "_lean")
        except ToolError as e:
            print(f"build_wheel: {e}", file=sys.stderr)
            return 1
        r = subprocess.run(["uv", "build", "--wheel", "-o", str(out),
                            f"-C--build-option=--plat-name={PLATFORM}", str(src)])
    return 1 if r.returncode else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
