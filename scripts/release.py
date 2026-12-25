#!/usr/bin/env python3
"""Release helper for AIRLean: reproducible macOS arm64 wheel (`wheel`) and CycloneDX 1.5 SBOM (`sbom`).

Build AIRLean's macOS arm64 wheel, which carries the Lean executables
(.github/workflows/release.yml).

    python scripts/release.py wheel [OUT]         (default dist/)

1. `lake build` of `airlean-bin` (multicall binary with 22 subcommand shims in
   `airlean.lean.EXES`; needs elan);
2. a copy of the committed files (git ls-files) with airlean/_lean/: `airlean-bin` (plus its
   22 POSIX subcommand shims and `cadical`) in bin/, linked again from lake's objects
   (`airlean-bin.rsp`) against the toolchain's `libleanshared.dylib` in lib/ instead of Lean's
   static libraries, and the Lean sources they were built from in src/. Statically linked, the
   executable holds Lean's runtime and library (over 100 MB); relinked and stripped,
   `airlean-bin` is ~31.3 MB. `bin/airlean-bin.airlean` holds the SHA-256 of the sources, the
   executable and `libleanshared.dylib` (alongside `bin/cadical.airlean`), which an installed
   AIRLean checks (`leanexe.stale`);
3. `uv build --wheel` of that copy, tagged py3-none-macosx_15_0_arm64.

The checkout is not changed. Exit 0, or 1 with what failed.
"""
from __future__ import annotations

import argparse
import base64
import datetime
import hashlib
import json
import os
import platform
import re
import shlex
import shutil
import struct
import subprocess
import sys
import tempfile
import tomllib
import uuid
import zipfile
from collections.abc import Iterable
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO))

from airlean import lean as leanexe  # noqa: E402
from airlean.errors import ToolError  # noqa: E402

PLATFORM = "macosx_15_0_arm64"
# Lean's static libraries in lake's link (`lean --print-ldflags`), all in libleanshared.dylib
STATIC = {"-lleancpp", "-lInit", "-lStd", "-lLean", "-lleanrt", "-lLake", "-lgmp", "-luv", "-lssl",
          "-lcrypto"}


def lake_link(name: str) -> tuple[Path, list]:
    """(the Lean toolchain, the arguments) of lake's link of executable `name` (NAME.rsp)."""
    rsp = leanexe.BIN / f"{name}.rsp"
    args = shlex.split(rsp.read_text(encoding="utf-8"))
    try:
        idx = args.index("--sysroot")
    except ValueError as e:
        raise ToolError(f"{rsp} is missing --sysroot") from e
    if idx + 1 >= len(args):
        raise ToolError(f"{rsp} has --sysroot without a value")
    return Path(args[idx + 1]), args


def relink(name: str, out: Path) -> None:
    """Link executable `name` again from the objects and flags of lake's link, with
    libleanshared.dylib, found at run time in ../lib, instead of Lean's static libraries."""
    toolchain, args = lake_link(name)
    extra = ["-lleanshared", "-Wl,-rpath,@executable_path/../lib", "-Wl,-dead_strip", "-Wl,-x"]
    if not any(a.startswith("-mmacosx-version-min=") for a in args):
        extra.append("-mmacosx-version-min=15.0")
    args = [a for a in args if a not in STATIC] + extra
    r = subprocess.run([str(toolchain / "bin" / "clang"), "-o", str(out), *args], capture_output=True,
                       text=True)
    if r.returncode:
        raise ToolError(f"linking {name} against {leanexe.SHARED} failed: {r.stderr[-1000:]}")
    if (toolchain / "bin" / "lean").is_file() and platform.system() == "Darwin":
        st = subprocess.run(["strip", "-x", str(out)], capture_output=True, text=True)
        if st.returncode:
            raise ToolError(f"stripping {name} failed: {st.stderr[-1000:]}")


def _verify_arm64_macho(path: Path) -> None:
    """Verify `path` is a Mach-O 64-bit arm64 executable (or universal binary containing arm64)."""
    file_size = path.stat().st_size
    with open(path, "rb") as f:
        hdr = f.read(8)
        if len(hdr) < 8:
            raise ToolError(f"bundled binary {path} is truncated (not Mach-O)")
        magic, cputype = struct.unpack("<II", hdr)
        if magic == 0xFEEDFACF:  # MH_MAGIC_64 little-endian
            if cputype != 0x0100000C:  # CPU_TYPE_ARM64
                raise ToolError(f"bundled binary {path} is not arm64 Mach-O (cputype={cputype:#x})")
            return
        be_magic, nfat_arch = struct.unpack(">II", hdr)
        if be_magic in (0xCAFEBABE, 0xCAFEBABF):  # FAT_MAGIC / FAT_MAGIC_64
            if nfat_arch == 0 or nfat_arch > 32:
                raise ToolError(
                    f"bundled binary {path} has invalid Mach-O fat header (nfat_arch={nfat_arch})"
                )
            entry_fmt = ">IIQQII" if be_magic == 0xCAFEBABF else ">IIIII"
            entry_size = struct.calcsize(entry_fmt)
            table = f.read(nfat_arch * entry_size)
            if len(table) < nfat_arch * entry_size:
                raise ToolError(f"bundled binary {path} has truncated Mach-O fat header")
            header_end = 8 + nfat_arch * entry_size
            cputypes: list[int] = []
            for idx in range(nfat_arch):
                arch_cpu, _sub, offset, size, *_ = struct.unpack_from(entry_fmt, table, idx * entry_size)
                cputypes.append(arch_cpu)
                if arch_cpu == 0x0100000C:  # CPU_TYPE_ARM64
                    if offset < header_end or size < 8 or offset + size > file_size:
                        raise ToolError(
                            f"bundled binary {path} has invalid arm64 fat slice "
                            f"(offset={offset}, size={size}, file_size={file_size})"
                        )
                    f.seek(offset)
                    slice_hdr = f.read(8)
                    if len(slice_hdr) < 8:
                        raise ToolError(f"bundled binary {path} has truncated arm64 fat slice")
                    s_magic, s_cpu = struct.unpack("<II", slice_hdr)
                    if s_magic == 0xFEEDFACF and s_cpu == 0x0100000C:
                        return
                    raise ToolError(
                        f"bundled binary {path} arm64 fat slice is not arm64 Mach-O "
                        f"(magic={s_magic:#x}, cputype={s_cpu:#x})"
                    )
            found = ", ".join(f"{c:#x}" for c in cputypes)
            raise ToolError(
                f"bundled binary {path} is a universal binary without an arm64 slice (cputypes=[{found}])"
            )
    raise ToolError(f"bundled binary {path} is not a Mach-O executable (magic={magic:#x})")


def _cadical_source(toolchain: Path, *, real_toolchain: bool = False) -> Path:
    """Locate the arm64 `cadical` binary from Lean's toolchain (or `leanexe.cadical()` in tests)."""
    cand = toolchain / "bin" / "cadical"
    if cand.is_file():
        if real_toolchain:
            _verify_arm64_macho(cand)
        return cand
    if real_toolchain:
        raise ToolError(f"cadical binary missing from Lean toolchain: {cand}")
    found = leanexe.cadical()
    if found and Path(found).is_file():
        return Path(found)
    raise ToolError("cadical binary not found in Lean toolchain or PATH; cannot build platform wheel")


def bundle(dest: Path, names: tuple[str, ...] | None = None) -> None:
    """dest/bin: relinked host binary (`airlean-bin`) with its `airlean-bin.airlean` stamp,
    POSIX subcommand shims for `names` (default EXES), plus the bundled MIT-licensed `cadical`
    binary and its SHA-256 stamp (`cadical.airlean`); dest/lib: `libleanshared.dylib`; dest/src:
    the Lean sources. ToolError unless each executable is built from the current sources."""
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
        stamp = leanexe.bundle_stamp(exe)
        if not stamp:
            raise ToolError(f"failed to compute bundle stamp for {exe}")
        (dest / "bin" / f"{host}.airlean").write_text(stamp)
    leanexe.ensure_shims(dest / "bin", targets)
    real_toolchain = (toolchain / "bin" / "lean").is_file()
    cad_src = _cadical_source(toolchain, real_toolchain=real_toolchain)
    cad_dst = dest / "bin" / "cadical"
    shutil.copyfile(cad_src, cad_dst)
    cad_dst.chmod(0o755)
    cad_sha = leanexe.file_sha256(cad_dst)
    if not cad_sha:
        raise ToolError(f"failed to compute SHA-256 for {cad_dst}")
    (dest / "bin" / "cadical.airlean").write_text(cad_sha + "\n")
    # Bundle third-party license notices for the shipped Lean runtime (Apache-2.0 / LGPL-3.0 GMP /
    # MIT libuv) and CaDiCaL (MIT) inside the macOS arm64 platform wheel.
    lic_dst = dest / "licenses"
    lic_dst.mkdir(parents=True, exist_ok=True)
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
        lic_rels = sorted({
            str(p.relative_to(d))
            for d in (d1, d2)
            for p in (d / "licenses").glob("*")
            if p.is_file()
        })
        rels = (
            [f"lib/{leanexe.SHARED}", "bin/cadical", "bin/cadical.airlean"]
            + [f"bin/{h}" for h in hosts]
            + [f"bin/{h}.airlean" for h in hosts]
            + [f"bin/{s}" for s in shims]
            + lic_rels
        )
        diffs = []
        for rel in rels:
            h1 = leanexe.file_sha256(d1 / rel)
            h2 = leanexe.file_sha256(d2 / rel)
            hashes[rel] = h1
            if not h1 or h1 != h2:
                diffs.append(f"{rel}: {h1[:16]} != {h2[:16]}")
        src_rels = sorted({
            str(p.relative_to(d))
            for d in (d1, d2)
            for p in (d / "src").rglob("*")
            if p.is_file()
        })
        for rel in src_rels:
            h1 = leanexe.file_sha256(d1 / rel)
            h2 = leanexe.file_sha256(d2 / rel)
            if not h1 or h1 != h2:
                diffs.append(f"{rel}: {h1[:16]} != {h2[:16]}")
        if diffs:
            raise ToolError("reproducibility check failed: " + "; ".join(diffs))
        return hashes


def resolve_source_date_epoch(repo: Path = REPO) -> int:
    """Resolve `SOURCE_DATE_EPOCH` from env or the HEAD git commit timestamp (deterministic)."""
    raw = os.environ.get("SOURCE_DATE_EPOCH", "").strip()
    if raw.isascii() and raw.isdigit():
        return int(raw)
    try:
        out = subprocess.run(
            ["git", "-C", str(repo), "log", "-1", "--format=%ct"],
            capture_output=True, text=True, check=True,
        ).stdout.strip()
        if out.isascii() and out.isdigit():
            return int(out)
    except (OSError, subprocess.SubprocessError):
        pass
    return 1735689600  # 2025-01-01T00:00:00Z fallback


REPO_URL = "https://github.com/qwopqwop200/AIRLean"
RAW_URL = "https://raw.githubusercontent.com/qwopqwop200/AIRLean"


def _mermaid_to_text(lines: list[str]) -> list[str]:
    """Convert a simple Mermaid diagram block to a plain-text block for PyPI rendering."""
    nodes: dict[str, str] = {}
    edges: list[tuple[str, str]] = []
    for raw in lines:
        s = raw.strip()
        if not s or s.startswith(("flowchart ", "graph ")):
            continue
        for nid, label in re.findall(r'([A-Za-z0-9_]+)\["([^"]+)"\]', s):
            nodes[nid] = label
        m = re.match(r"([A-Za-z0-9_]+)(?:\[[^\]]*\])?\s*-->\s*([A-Za-z0-9_]+)", s)
        if m:
            edges.append((m.group(1), m.group(2)))
    if not edges:
        return ["```text", *lines, "```"]
    rendered = ["```text"]
    for src, dst in edges:
        rendered.append(f"{nodes.get(src, src)} --> {nodes.get(dst, dst)}")
    rendered.append("```")
    return rendered


def rewrite_readme_for_pypi(text: str, ref: str) -> str:
    """Rewrite relative Markdown/HTML links and image srcs in README.md to absolute GitHub URLs
    so PyPI's project page renders every link and image without breaking local repo links.
    Skips fenced code blocks and converts Mermaid diagrams to plain-text blocks for PyPI."""
    def _is_rel(url: str) -> bool:
        return bool(url) and not url.startswith(("http://", "https://", "mailto:", "#"))

    def _abs_link(url: str) -> str:
        return f"{REPO_URL}/blob/{ref}/{url.removeprefix('./')}" if _is_rel(url) else url

    def _abs_raw(url: str) -> str:
        return f"{RAW_URL}/{ref}/{url.removeprefix('./')}" if _is_rel(url) else url

    def _md_sub(m: re.Match) -> str:
        bang, label, url = m.group(1), m.group(2), m.group(3)
        fn = _abs_raw if bang else _abs_link
        return f"{bang}[{label}]({fn(url)})"

    def _rewrite_line(line: str) -> str:
        line = re.sub(r"(!?)\[([^\]]*)\]\(([^)\s]+)\)", _md_sub, line)
        line = re.sub(r'src="([^"]+)"', lambda m: f'src="{_abs_raw(m.group(1))}"', line)
        line = re.sub(r'href="([^"]+)"', lambda m: f'href="{_abs_link(m.group(1))}"', line)
        return line

    out_lines: list[str] = []
    in_fence: str | None = None
    mermaid_buf: list[str] | None = None
    pypi_img_active = False
    for line in text.splitlines():
        stripped = line.lstrip()
        if in_fence is None:
            if pypi_img_active:
                if stripped.strip() == "<!-- /pypi-img -->":
                    pypi_img_active = False
                continue
            pm = re.match(r"^<!--\s*pypi-img:\s*(.+?)\s*\|\s*(\S+?)(?:\s*\|\s*(\d+))?\s*-->$", stripped.strip())
            if pm:
                alt, img_path, width = pm.group(1), pm.group(2), pm.group(3)
                w_attr = f' width="{width}"' if width else ""
                out_lines.append('<p align="center">')
                out_lines.append(f'  <img alt="{alt}" src="{_abs_raw(img_path)}"{w_attr}>')
                out_lines.append("</p>")
                pypi_img_active = True
                continue
            m = re.match(r"^(`{3,}|~{3,})(.*)$", stripped)
            if m:
                in_fence = m.group(1)
                if m.group(2).strip().lower() == "mermaid":
                    mermaid_buf = []
                else:
                    out_lines.append(line)
            else:
                out_lines.append(_rewrite_line(line))
        else:
            if stripped.startswith(in_fence[0] * len(in_fence)) and stripped.strip(in_fence[0]).strip() == "":
                if mermaid_buf is not None:
                    out_lines.extend(_mermaid_to_text(mermaid_buf))
                    mermaid_buf = None
                else:
                    out_lines.append(line)
                in_fence = None
            elif mermaid_buf is not None:
                mermaid_buf.append(line)
            else:
                out_lines.append(line)
    if mermaid_buf is not None:
        out_lines.extend(_mermaid_to_text(mermaid_buf))
    return "\n".join(out_lines) + ("\n" if text.endswith("\n") else "")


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


def _resolve_readme_ref(repo: Path, ver: str, explicit_ref: str | None = None) -> str:
    """Pick the git ref used for PyPI README absolute links (v{ver} if tagged, else HEAD SHA)."""
    if explicit_ref:
        return explicit_ref
    tag = f"v{ver}"
    r = subprocess.run(["git", "-C", str(repo), "rev-parse", "-q", "--verify", f"refs/tags/{tag}"],
                       capture_output=True, text=True)
    if r.returncode == 0:
        return tag
    r2 = subprocess.run(["git", "-C", str(repo), "rev-parse", "HEAD"], capture_output=True, text=True)
    if r2.returncode == 0 and r2.stdout.strip():
        return r2.stdout.strip()
    return tag


def main_wheel(argv: list) -> int:
    verify = False
    allow_dirty = False
    readme_ref: str | None = None
    pos: list[str] = []
    i = 0
    while i < len(argv):
        a = argv[i]
        if a == "--verify-reproducible":
            verify = True
        elif a == "--allow-dirty":
            allow_dirty = True
        elif a == "--readme-ref":
            if i + 1 >= len(argv):
                print("build_wheel: --readme-ref requires a value", file=sys.stderr)
                return 2
            readme_ref = argv[i + 1]
            i += 1
        elif a.startswith("--readme-ref="):
            readme_ref = a.split("=", 1)[1]
        else:
            pos.append(a)
        i += 1
    out = Path(pos[0] if pos else REPO / "dist").resolve()
    if (sys.platform, platform.machine()) != ("darwin", "arm64"):
        print("build_wheel: the Lean executables are built for macOS arm64 only", file=sys.stderr)
        return 1
    if not allow_dirty:
        dirty = subprocess.run(
            ["git", "-C", str(REPO), "status", "--porcelain", "--untracked-files=no"],
            capture_output=True, text=True, check=True,
        ).stdout.strip()
        if dirty:
            print(
                "build_wheel: tracked working-tree changes present (commit first or pass --allow-dirty):\n"
                + dirty,
                file=sys.stderr,
            )
            return 1
        untracked_raw = subprocess.run(
            ["git", "-C", str(REPO), "ls-files", "--others", "--exclude-standard", "-z", "lean"],
            capture_output=True, check=True,
        ).stdout
        untracked_lean = []
        for rel in untracked_raw.decode("utf-8", errors="replace").split("\0"):
            if not rel:
                continue
            rel_parts = Path(rel).relative_to("lean").parts
            if any(part.startswith(".") for part in rel_parts):
                continue
            if rel.endswith(".lean") or (len(rel_parts) == 1 and rel_parts[0] in leanexe.LAKE_FILES):
                untracked_lean.append(rel)
        if untracked_lean:
            print(
                "build_wheel: untracked Lean/lake files under lean/ (commit/remove them or pass --allow-dirty):\n"
                + "\n".join(sorted(untracked_lean)),
                file=sys.stderr,
            )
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
    raw_files = subprocess.run(["git", "-C", str(REPO), "ls-files", "-z"], capture_output=True,
                               check=True).stdout
    files = [f for f in raw_files.decode("utf-8").split("\0") if f]
    out.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp) / "src"
        wheel_out = Path(tmp) / "wheel_out"
        wheel_out.mkdir(parents=True, exist_ok=True)
        for f in files:
            if (REPO / f).is_file():
                (src / f).parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(REPO / f, src / f)
                os.utime(src / f, (epoch, epoch))
        if (src / "README.md").is_file() and (src / "pyproject.toml").is_file():
            ver = tomllib.loads((src / "pyproject.toml").read_text(encoding="utf-8"))["project"]["version"]
            ref = _resolve_readme_ref(REPO, ver, readme_ref)
            rewritten = rewrite_readme_for_pypi((src / "README.md").read_text(encoding="utf-8"), ref)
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
        r = subprocess.run(["uv", "build", "--wheel", "-o", str(wheel_out),
                            f"-C--build-option=--plat-name={PLATFORM}", str(src)], env=env)
        if r.returncode:
            return 1
        for whl in sorted(wheel_out.glob("*.whl")):
            canonicalize_wheel(whl, epoch)
            shutil.move(str(whl), str(out / whl.name))
    return 0


# --- CycloneDX 1.5 SBOM & SHA-256 checksums (formerly scripts/generate_sbom.py) ---

def _sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def _extract_hashes(pkg: dict) -> list[dict]:
    """Return sorted unique SHA-256 digests recorded for a uv.lock package entry."""
    digests: set[str] = set()
    sdist = pkg.get("sdist")
    if isinstance(sdist, dict) and isinstance(sdist.get("hash"), str):
        h = sdist["hash"]
        if h.startswith("sha256:"):
            digests.add(h.split(":", 1)[1])
    for wheel in pkg.get("wheels", ()) or ():
        if isinstance(wheel, dict) and isinstance(wheel.get("hash"), str):
            h = wheel["hash"]
            if h.startswith("sha256:"):
                digests.add(h.split(":", 1)[1])
    return [{"alg": "SHA-256", "content": d} for d in sorted(digests)]


def build_sbom(repo: Path = REPO, artifacts: Iterable[Path] = ()) -> dict:
    """Build a deterministic CycloneDX 1.5 JSON document for the repository."""
    pyproject = tomllib.loads((repo / "pyproject.toml").read_text(encoding="utf-8"))
    project = pyproject["project"]
    name = project["name"]
    version = project["version"]
    license_id = project.get("license")

    lock_path = repo / "uv.lock"
    lock = tomllib.loads(lock_path.read_text(encoding="utf-8")) if lock_path.is_file() else {}
    packages = lock.get("package", [])

    # Walk transitive runtime dependencies from uv.lock so any transitive runtime packages
    # (currently none; core pyproject.toml has zero third-party runtime deps) get scope="required".
    pkg_by_name: dict[str, list[dict]] = {}
    for pkg in packages:
        pname = str(pkg.get("name", ""))
        if pname:
            pkg_by_name.setdefault(pname, []).append(pkg)
    root_pkg = next((p for p in packages if p.get("name") == name), {})
    runtime_required: set[str] = set()
    queue = [d["name"] for d in root_pkg.get("dependencies", []) if isinstance(d, dict) and d.get("name")]
    while queue:
        cur = queue.pop()
        if cur in runtime_required or cur == name:
            continue
        runtime_required.add(cur)
        for p in pkg_by_name.get(cur, ()):
            for dep in p.get("dependencies", ()) or ():
                if isinstance(dep, dict) and dep.get("name") and dep["name"] not in runtime_required:
                    queue.append(dep["name"])

    components: list[dict] = []
    bom_ref_by_name: dict[str, list[str]] = {}
    seen: set[tuple[str, str]] = set()
    for pkg in sorted(packages, key=lambda p: (str(p.get("name", "")), str(p.get("version", "")))):
        pname = str(pkg.get("name", ""))
        pver = str(pkg.get("version", ""))
        if not pname or pname == name:
            continue
        key = (pname, pver)
        if key in seen:
            continue
        seen.add(key)
        bref = f"pkg:pypi/{pname}@{pver}"
        bom_ref_by_name.setdefault(pname, []).append(bref)
        comp: dict = {
            "type": "library",
            "bom-ref": bref,
            "name": pname,
            "version": pver,
            "purl": bref,
            "scope": "required" if pname in runtime_required else "optional",
        }
        hashes = _extract_hashes(pkg)
        if hashes:
            comp["hashes"] = hashes
        components.append(comp)

    toolchain_path = repo / "lean" / "lean-toolchain"
    lean_ver = version
    if toolchain_path.is_file():
        tc = toolchain_path.read_text(encoding="utf-8").strip()
        lean_ver = tc.rsplit(":", 1)[-1].lstrip("v") or tc
        components.append({
            "type": "application",
            "bom-ref": f"lean-toolchain:{tc}",
            "name": "lean4",
            "version": tc,
            "scope": "required",
            "licenses": [
                {"license": {"id": "Apache-2.0"}},
                {"license": {"id": "LGPL-3.0-or-later"}},
                {"license": {"id": "MIT"}},
            ],
            "description": "Lean 4 toolchain used to build bundled verdict and evaluator executables",
        })

    recorder_src = repo / "airlean" / "interpose.m"
    recorder_build = repo / "airlean" / "recorder.py"
    if recorder_src.is_file():
        h = hashlib.sha256()
        h.update(recorder_src.read_bytes())
        if recorder_build.is_file():
            h.update(recorder_build.read_bytes())
        components.append({
            "type": "library",
            "bom-ref": "native:libmtlrec.dylib",
            "name": "libmtlrec.dylib",
            "version": version,
            "scope": "required",
            "description": (
                "AIRLean Metal compute recorder interposer "
                "(source-built on first use from airlean/interpose.m)"
            ),
            "hashes": [{"alg": "SHA-256", "content": h.hexdigest()}],
        })

    art_list = [a for a in sorted((Path(a) for a in artifacts), key=lambda p: p.name) if a.is_file()]
    multi_wheel = sum(1 for a in art_list if a.suffix == ".whl" and zipfile.is_zipfile(a)) > 1
    for art in art_list:
        components.append({
            "type": "file",
            "bom-ref": f"artifact:{art.name}",
            "name": art.name,
            "version": version,
            "hashes": [{"alg": "SHA-256", "content": _sha256(art)}],
        })
        if art.suffix == ".whl" and zipfile.is_zipfile(art):
            with zipfile.ZipFile(art, "r") as zf:
                for info in sorted(zf.infolist(), key=lambda i: i.filename):
                    if info.is_dir():
                        continue
                    member = info.filename
                    if member.startswith("airlean/_lean/bin/") and not member.endswith(".airlean"):
                        bname = Path(member).name
                        raw_member = zf.read(member)
                        digest = hashlib.sha256(raw_member).hexdigest()
                        is_shim = raw_member.startswith(b"#!/bin/sh\n")
                        if bname == "cadical":
                            desc = (
                                "Bundled CaDiCaL SAT solver from Lean toolchain "
                                "(proofs verified by Lean LRAT checker)"
                            )
                        elif is_shim:
                            desc = f"POSIX wrapper shim invoking bundled Lean 4 multicall binary ({bname})"
                        else:
                            desc = f"Bundled Lean 4 multicall executable ({bname})"
                        entry: dict = {
                            "type": "application",
                            "bom-ref": f"bundled-bin:{art.name}:{bname}" if multi_wheel else f"bundled-bin:{bname}",
                            "name": bname,
                            "version": f"lean-{lean_ver}" if bname == "cadical" else version,
                            "scope": "required",
                            "description": desc,
                            "hashes": [{"alg": "SHA-256", "content": digest}],
                        }
                        if bname == "cadical":
                            entry["licenses"] = [{"license": {"id": "MIT"}}]
                        components.append(entry)
                    elif member == "airlean/_lean/lib/libleanshared.dylib":
                        digest = hashlib.sha256(zf.read(member)).hexdigest()
                        components.append({
                            "type": "library",
                            "bom-ref": (
                                f"bundled-lib:{art.name}:libleanshared.dylib"
                                if multi_wheel
                                else "bundled-lib:libleanshared.dylib"
                            ),
                            "name": "libleanshared.dylib",
                            "version": lean_ver,
                            "scope": "required",
                            "licenses": [
                                {"license": {"id": "Apache-2.0"}},
                                {"license": {"id": "LGPL-3.0-or-later"}},
                                {"license": {"id": "MIT"}},
                            ],
                            "description": (
                                "Bundled Lean 4 shared runtime library "
                                "(Lean Apache-2.0, GMP LGPL-3.0-or-later, libuv MIT)"
                            ),
                            "hashes": [{"alg": "SHA-256", "content": digest}],
                        })

    main_ref = f"pkg:pypi/{name}@{version}"
    main_component: dict = {
        "type": "application",
        "bom-ref": main_ref,
        "name": name,
        "version": version,
        "purl": main_ref,
    }
    if isinstance(license_id, str):
        main_component["licenses"] = [{"license": {"id": license_id}}]

    dep_graph: list[dict] = []
    root_deps = sorted({
        ref
        for d in root_pkg.get("dependencies", ()) or ()
        if isinstance(d, dict) and d.get("name")
        for ref in bom_ref_by_name.get(str(d["name"]), ())
    })
    dep_graph.append({"ref": main_ref, "dependsOn": root_deps})
    seen_dep_refs: set[str] = {main_ref}
    for pkg in sorted(packages, key=lambda p: (str(p.get("name", "")), str(p.get("version", "")))):
        pname = str(pkg.get("name", ""))
        pver = str(pkg.get("version", ""))
        if not pname or pname == name:
            continue
        pref = f"pkg:pypi/{pname}@{pver}"
        if pref in seen_dep_refs:
            continue
        seen_dep_refs.add(pref)
        child_refs = sorted({
            ref
            for d in pkg.get("dependencies", ()) or ()
            if isinstance(d, dict) and d.get("name")
            for ref in bom_ref_by_name.get(str(d["name"]), ())
        })
        dep_graph.append({"ref": pref, "dependsOn": child_refs})

    body: dict = {
        "bomFormat": "CycloneDX",
        "specVersion": "1.5",
        "version": 1,
        "metadata": {
            "component": main_component,
            "tools": {
                "components": [
                    {"type": "application", "name": "scripts/release.py", "version": version},
                ]
            },
        },
        "components": components,
        "dependencies": dep_graph,
    }
    digest_str = hashlib.sha256(
        json.dumps(body, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    serial_number = f"urn:uuid:{uuid.uuid5(uuid.NAMESPACE_URL, digest_str)}"

    return {
        "bomFormat": body["bomFormat"],
        "specVersion": body["specVersion"],
        "serialNumber": serial_number,
        "version": body["version"],
        "metadata": body["metadata"],
        "components": body["components"],
        "dependencies": body["dependencies"],
    }


def write_checksums(files: Iterable[Path], out: Path) -> str:
    """Write GNU/BSD-compatible SHA256SUMS (`<hex>  <basename>`) sorted by filename."""
    rows = []
    for p in sorted((Path(f) for f in files), key=lambda x: x.name):
        if p.is_file():
            rows.append(f"{_sha256(p)}  {p.name}")
    text = ("\n".join(rows) + "\n") if rows else ""
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(text, encoding="utf-8")
    return text


def main_sbom(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Generate CycloneDX 1.5 SBOM and SHA-256 checksums for AIRLean")
    ap.add_argument("-o", "--output", type=Path, required=True, help="Output CycloneDX JSON path")
    ap.add_argument(
        "--artifacts-dir",
        type=Path,
        action="append",
        default=None,
        help=(
            "Optional directory of built release artifacts (.whl, .tar.gz, .rb, .vsix) to record in SBOM "
            "(may be passed multiple times)"
        ),
    )
    ap.add_argument(
        "--checksums",
        type=Path,
        default=None,
        help="Optional SHA256SUMS.txt path covering --artifacts-dir files and the generated SBOM",
    )
    args = ap.parse_args(argv)

    exclude = {args.output.resolve()}
    if args.checksums is not None:
        exclude.add(args.checksums.resolve())
    arts: list[Path] = []
    seen_resolved = set(exclude)
    for art_dir in args.artifacts_dir or ():
        if not art_dir.is_dir():
            print(f"error: artifacts directory not found: {art_dir}", file=sys.stderr)
            return 2
        for p in sorted(art_dir.iterdir(), key=lambda x: x.name):
            if not p.is_file() or p.name.startswith("."):
                continue
            resolved = p.resolve()
            if resolved in seen_resolved:
                continue
            seen_resolved.add(resolved)
            arts.append(p)
    arts.sort(key=lambda p: p.name)

    sbom = build_sbom(REPO, artifacts=arts)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(sbom, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    if args.checksums is not None:
        write_checksums([*arts, args.output], args.checksums)
    return 0


def main(argv: list[str] | None = None) -> int:
    args = sys.argv[1:] if argv is None else argv
    if not args or args[0] in ("-h", "--help"):
        print("usage: release.py {wheel|sbom} [args...]", file=sys.stderr)
        return 0 if args else 2
    cmd, rest = args[0], args[1:]
    if cmd == "wheel":
        return main_wheel(rest)
    if cmd == "sbom":
        return main_sbom(rest)
    print(f"release.py: unknown subcommand {cmd!r} (expected 'wheel' or 'sbom')", file=sys.stderr)
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
