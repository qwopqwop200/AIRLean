#!/usr/bin/env python3
"""Build AIRLean's macOS arm64 wheel, which carries the Lean executables
(.github/workflows/release.yml).

    python scripts/build_wheel.py [OUT]         (default dist/)

1. `lake build` of every executable AIRLean runs (airlean.leanexe.EXES; needs elan);
2. a copy of the committed files (git ls-files) with airlean/_lean/: the executables in bin/,
   linked again from lake's objects (NAME.rsp) against the toolchain's libleanshared.dylib in
   lib/ instead of Lean's static libraries, and the Lean sources they were built from in src/.
   Statically linked, each executable holds Lean's runtime and library (about 100 MB); linked
   once, the wheel is about 50 MB. bin/NAME.airlean holds the SHA-256 of the sources, the
   executable and libleanshared.dylib, which an installed AIRLean checks (leanexe.stale);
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


def _cadical_source(toolchain: Path) -> Path:
    """Locate the arm64 `cadical` binary from Lean's toolchain (or `leanexe.cadical()`)."""
    cand = toolchain / "bin" / "cadical"
    if cand.is_file():
        return cand
    found = leanexe.cadical()
    if found and Path(found).is_file():
        return Path(found)
    raise ToolError("cadical binary not found in Lean toolchain or PATH; cannot build platform wheel")


def bundle(dest: Path, names: tuple[str, ...] | None = None) -> None:
    """dest/bin: every executable of `names` (default EXES), relinked, with its NAME.airlean,
    plus the bundled MIT-licensed `cadical` binary and its SHA-256 stamp (`cadical.airlean`);
    dest/lib: the library they are linked against; dest/src: the Lean sources. ToolError unless
    each executable is built from the current sources."""
    targets = tuple(names) if names is not None else tuple(leanexe.EXES)
    bad = [why for name in targets if (why := leanexe.stale(name))]
    if bad:
        raise ToolError("; ".join(bad))
    for p in leanexe._sources(leanexe.LEAN):
        q = dest / "src" / p.relative_to(leanexe.LEAN)
        q.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(p, q)
    (dest / "lib").mkdir(parents=True, exist_ok=True)
    toolchain, _ = lake_link(targets[0])
    shutil.copyfile(toolchain / "lib" / "lean" / leanexe.SHARED, dest / "lib" / leanexe.SHARED)
    (dest / "bin").mkdir(parents=True, exist_ok=True)
    for name in targets:
        exe = dest / "bin" / name
        relink(name, exe)
        (dest / "bin" / f"{name}.airlean").write_text(leanexe.bundle_stamp(exe))
    cad_src = _cadical_source(toolchain)
    cad_dst = dest / "bin" / "cadical"
    shutil.copyfile(cad_src, cad_dst)
    cad_dst.chmod(0o755)
    (dest / "bin" / "cadical.airlean").write_text(leanexe.file_sha256(cad_dst) + "\n")


def verify_reproducible(names: tuple[str, ...] | None = None) -> dict[str, str]:
    """Bundle `names` (default EXES) twice in separate directories and verify that every
    executable, bundled cadical, libleanshared.dylib and .airlean stamp has identical SHA-256."""
    targets = tuple(names) if names is not None else tuple(leanexe.EXES)
    with tempfile.TemporaryDirectory() as tmp:
        d1, d2 = Path(tmp) / "build1", Path(tmp) / "build2"
        bundle(d1, targets)
        bundle(d2, targets)
        hashes: dict[str, str] = {}
        rels = (
            [f"lib/{leanexe.SHARED}", "bin/cadical", "bin/cadical.airlean"]
            + [f"bin/{n}" for n in targets]
            + [f"bin/{n}.airlean" for n in targets]
        )
        diffs = []
        for rel in rels:
            h1 = leanexe.file_sha256(d1 / rel)
            h2 = leanexe.file_sha256(d2 / rel)
            hashes[rel] = h1
            if not h1 or h1 != h2:
                diffs.append(f"{rel}: {h1[:16]} != {h2[:16]}")
        if diffs:
            raise ToolError("reproducibility check failed: " + "; ".join(diffs))
        return hashes


def main(argv: list) -> int:
    verify = "--verify-reproducible" in argv
    pos = [a for a in argv if a != "--verify-reproducible"]
    out = Path(pos[0] if pos else REPO / "dist").resolve()
    if (sys.platform, platform.machine()) != ("darwin", "arm64"):
        print("build_wheel: the Lean executables are built for macOS arm64 only", file=sys.stderr)
        return 1
    r = leanexe.build(tuple(leanexe.EXES))
    if r.returncode:
        print(f"build_wheel: lake build failed (exit {r.returncode})", file=sys.stderr)
        return 1
    if verify:
        try:
            hashes = verify_reproducible()
        except ToolError as e:
            print(f"build_wheel: {e}", file=sys.stderr)
            return 1
        print(f"build_wheel: reproducible ({len(hashes)} files verified)")
        if not pos:
            return 0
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
