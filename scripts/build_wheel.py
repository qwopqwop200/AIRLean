#!/usr/bin/env python3
"""Build AIRLean's macOS arm64 wheel, which carries the Lean executables
(.github/workflows/release.yml).

    python scripts/build_wheel.py [OUT]         (default dist/)

1. `lake build` of `airlean-bin` (multicall binary with 12 subcommand shims in airlean.lean.exe.EXES; needs elan);
2. a copy of the committed files (git ls-files) with airlean/_lean/: the executables in bin/,
   linked again from lake's objects (NAME.rsp) against the toolchain's libleanshared.dylib in
   lib/ instead of Lean's static libraries, and the Lean sources they were built from in src/.
   Statically linked, each executable holds Lean's runtime and library (about 100 MB); linked
   once, the wheel is under 100 MB (~70 MB). bin/NAME.airlean holds the SHA-256 of the sources, the
   executable and libleanshared.dylib, which an installed AIRLean checks (leanexe.stale);
3. `uv build --wheel` of that copy, tagged py3-none-macosx_15_0_arm64.

The checkout is not changed. Exit 0, or 1 with what failed.
"""
from __future__ import annotations

import base64
import datetime
import hashlib
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
import zipfile
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO))

from airlean.errors import ToolError  # noqa: E402
from airlean.lean import exe as leanexe  # noqa: E402

PLATFORM = "macosx_15_0_arm64"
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
    hosts: list[str] = []
    for name in targets:
        h = leanexe.host_bin(name)
        if h not in hosts:
            hosts.append(h)
    for p in leanexe._sources(leanexe.LEAN):
        q = dest / "src" / p.relative_to(leanexe.LEAN)
        q.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(p, q)
    (dest / "lib").mkdir(parents=True, exist_ok=True)
    toolchain, _ = lake_link(hosts[0])
    shutil.copyfile(toolchain / "lib" / "lean" / leanexe.SHARED, dest / "lib" / leanexe.SHARED)
    (dest / "bin").mkdir(parents=True, exist_ok=True)
    for host in hosts:
        exe = dest / "bin" / host
        relink(host, exe)
        (dest / "bin" / f"{host}.airlean").write_text(leanexe.bundle_stamp(exe))
    leanexe.ensure_shims(dest / "bin", targets)
    cad_src = _cadical_source(toolchain)
    cad_dst = dest / "bin" / "cadical"
    shutil.copyfile(cad_src, cad_dst)
    cad_dst.chmod(0o755)
    (dest / "bin" / "cadical.airlean").write_text(leanexe.file_sha256(cad_dst) + "\n")
    # Bundle third-party license notices for the shipped Lean runtime (Apache-2.0 / LGPL-3.0 GMP /
    # MIT libuv) and CaDiCaL (MIT) inside the macOS arm64 platform wheel.
    lic_dst = dest / "licenses"
    lic_dst.mkdir(parents=True, exist_ok=True)
    real_toolchain = (toolchain / "bin" / "lean").is_file()
    for src_name, dst_name in (("LICENSE", "Lean-LICENSE"), ("LICENSES", "Lean-LICENSES")):
        cand = toolchain / src_name
        if cand.is_file():
            shutil.copyfile(cand, lic_dst / dst_name)
        elif real_toolchain:
            raise ToolError(f"missing Lean toolchain license file: {cand}")
    notice = REPO / "NOTICE"
    if not notice.is_file():
        raise ToolError(f"missing third-party NOTICE file: {notice}")
    shutil.copyfile(notice, lic_dst / "NOTICE")


def verify_reproducible(names: tuple[str, ...] | None = None) -> dict[str, str]:
    """Bundle `names` (default EXES) twice in separate directories and verify that every
    executable, bundled cadical, libleanshared.dylib and .airlean stamp has identical SHA-256."""
    targets = tuple(names) if names is not None else tuple(leanexe.EXES)
    with tempfile.TemporaryDirectory() as tmp:
        d1, d2 = Path(tmp) / "build1", Path(tmp) / "build2"
        bundle(d1, targets)
        bundle(d2, targets)
        hashes: dict[str, str] = {}
        hosts = list(dict.fromkeys(leanexe.host_bin(n) for n in targets))
        shims = [n for n in targets if leanexe.host_bin(n) != n]
        rels = (
            [f"lib/{leanexe.SHARED}", "bin/cadical", "bin/cadical.airlean"]
            + [f"bin/{h}" for h in hosts]
            + [f"bin/{h}.airlean" for h in hosts]
            + [f"bin/{s}" for s in shims]
            + [str(p.relative_to(d1)) for p in sorted((d1 / "licenses").glob("*"))]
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


def resolve_source_date_epoch(repo: Path = REPO) -> int:
    """Resolve `SOURCE_DATE_EPOCH` from env or the HEAD git commit timestamp (deterministic)."""
    raw = os.environ.get("SOURCE_DATE_EPOCH", "").strip()
    if raw.isdigit():
        return int(raw)
    try:
        out = subprocess.run(
            ["git", "-C", str(repo), "log", "-1", "--format=%ct"],
            capture_output=True, text=True, check=True,
        ).stdout.strip()
        if out.isdigit():
            return int(out)
    except (OSError, subprocess.SubprocessError):
        pass
    return 1735689600  # 2025-01-01T00:00:00Z fallback


REPO_URL = "https://github.com/qwopqwop200/AIRLean"
RAW_URL = "https://raw.githubusercontent.com/qwopqwop200/AIRLean"


def rewrite_readme_for_pypi(text: str, ref: str) -> str:
    """Rewrite relative Markdown/HTML links and image srcs in README.md to absolute GitHub URLs
    so PyPI's project page renders every link and image without breaking local repo links."""
    def _is_rel(url: str) -> bool:
        return bool(url) and not url.startswith(("http://", "https://", "mailto:", "#"))

    def _abs_link(url: str) -> str:
        return f"{REPO_URL}/blob/{ref}/{url.removeprefix('./')}" if _is_rel(url) else url

    def _abs_raw(url: str) -> str:
        return f"{RAW_URL}/{ref}/{url.removeprefix('./')}" if _is_rel(url) else url

    # Markdown links/images: ![alt](url) or [text](url)
    def _md_sub(m: re.Match) -> str:
        bang, label, url = m.group(1), m.group(2), m.group(3)
        fn = _abs_raw if bang else _abs_link
        return f"{bang}[{label}]({fn(url)})"

    out = re.sub(r"(!?)\[([^\]]*)\]\(([^)\s]+)\)", _md_sub, text)
    out = re.sub(r'src="([^"]+)"', lambda m: f'src="{_abs_raw(m.group(1))}"', out)
    out = re.sub(r'href="([^"]+)"', lambda m: f'href="{_abs_link(m.group(1))}"', out)
    return out


def canonicalize_wheel(wheel_path: Path, source_date_epoch: int) -> Path:
    """Rewrite `wheel_path` with sorted entries, deterministic DOS timestamp from
    `SOURCE_DATE_EPOCH`, normalized UNIX permissions, and fresh RECORD digests so repeated
    builds from the same commit are byte-identical."""
    dt = datetime.datetime.fromtimestamp(max(source_date_epoch, 315532800), tz=datetime.UTC)
    dos_time = (dt.year, dt.month, dt.day, dt.hour, dt.minute, dt.second - (dt.second % 2))
    tmp_out = wheel_path.with_suffix(".whl.repro.tmp")
    with zipfile.ZipFile(wheel_path, "r") as zin:
        record_name = next((n for n in zin.namelist() if n.endswith(".dist-info/RECORD")), None)
        entries = []
        for info in sorted(zin.infolist(), key=lambda i: i.filename):
            if info.filename == record_name or info.is_dir():
                continue
            data = zin.read(info.filename)
            mode = (info.external_attr >> 16) & 0o777
            is_exec = (
                bool(mode & 0o111)
                or ("/_lean/bin/" in info.filename and not info.filename.endswith(".airlean"))
                or info.filename.endswith(".sh")
            )
            entries.append((info.filename, data, 0o100755 if is_exec else 0o100644))
    record_rows = []
    with zipfile.ZipFile(tmp_out, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as zout:
        for fname, data, attr in entries:
            zi = zipfile.ZipInfo(fname, date_time=dos_time)
            zi.compress_type = zipfile.ZIP_DEFLATED
            zi.create_system = 3  # UNIX
            zi.external_attr = attr << 16
            zout.writestr(zi, data)
            digest = base64.urlsafe_b64encode(hashlib.sha256(data).digest()).rstrip(b"=").decode("ascii")
            record_rows.append(f"{fname},sha256={digest},{len(data)}")
        if record_name:
            record_rows.append(f"{record_name},,")
            rec_data = ("\n".join(record_rows) + "\n").encode("utf-8")
            zi = zipfile.ZipInfo(record_name, date_time=dos_time)
            zi.compress_type = zipfile.ZIP_DEFLATED
            zi.create_system = 3
            zi.external_attr = 0o100644 << 16
            zout.writestr(zi, rec_data)
    os.replace(tmp_out, wheel_path)
    return wheel_path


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
    epoch = resolve_source_date_epoch(REPO)
    files = subprocess.run(["git", "-C", str(REPO), "ls-files"], capture_output=True, text=True,
                           check=True).stdout.splitlines()
    out.mkdir(parents=True, exist_ok=True)
    before = set(out.glob("*.whl"))
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp) / "src"
        for f in files:
            if (REPO / f).is_file():
                (src / f).parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(REPO / f, src / f)
                os.utime(src / f, (epoch, epoch))
        if (src / "README.md").is_file() and (src / "pyproject.toml").is_file():
            ver = tomllib.loads((src / "pyproject.toml").read_text(encoding="utf-8"))["project"]["version"]
            rewritten = rewrite_readme_for_pypi((src / "README.md").read_text(encoding="utf-8"), f"v{ver}")
            (src / "README.md").write_text(rewritten, encoding="utf-8")
            os.utime(src / "README.md", (epoch, epoch))
        try:
            bundle(src / "airlean" / "_lean")
        except ToolError as e:
            print(f"build_wheel: {e}", file=sys.stderr)
            return 1
        for p in (src / "airlean" / "_lean").rglob("*"):
            if p.is_file():
                os.utime(p, (epoch, epoch))
        env = {**os.environ, "SOURCE_DATE_EPOCH": str(epoch)}
        r = subprocess.run(["uv", "build", "--wheel", "-o", str(out),
                            f"-C--build-option=--plat-name={PLATFORM}", str(src)], env=env)
    if r.returncode:
        return 1
    for whl in sorted(set(out.glob("*.whl")) - before or set(out.glob("*.whl"))):
        canonicalize_wheel(whl, epoch)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
