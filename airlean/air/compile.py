"""Wrappers around Apple's Metal toolchain (xcrun -sdk macosx ...).

Public API
----------
compile_metal(path=None, *, text=None, include_dirs=(), defines=None, std=None,
              fast_math=False, extra_flags=(), out_dir=None) -> Path
    MSL (a .metal file, or source text) -> textual AIR (.ll), cached by content hash under
    out/cache/compile/.
source_lines(plain, debug) -> dict | None
    AIR line -> source line, from the same compile with `-gline-tables-only`; None when the two
    compiles differ in more than debug metadata.
compile_ll_to_metallib(ll_path, out_path, *, verify_load=True, functions=None) -> Path
    textual AIR -> .air (`metal-as`, fallback `metal -c`) -> .metallib (`metallib`), then
    checks that Metal can load the library and instantiate every kernel (PyObjC).  This lets
    the exact IR we analyse run on the GPU.  Checked: `metal-opt -S` of the metal-as output
    is identical to the input .ll (softmax.ll, 2,324 lines); `metal -c` differs only in
    use-list order ('; preds' comments); a kernel assembled this way ran on the GPU with
    correct results.
verify_air(ll_path, level="full") -> (ok, message)
    Apple's AIR verifier: `metal-opt -air-verify --air-verification-level=full x.ll`.
list_metallib_functions(metallib_path) -> dict[name, MetallibFunction]
ll_from_metallib(metallib_path, function_name, out_dir=None) -> Path
    Textual AIR of one function of an existing .metallib.
toolchain_version() -> str

metallib -> textual IR (investigated 2026-12-09, Metal toolchain 32023.922)
------------------------------------------------------------------------
* `metal-objdump --metallib -d lib.metallib` prints the LLVM IR of *every* function module;
  `--disassemble-symbols=` is ignored with --metallib, so on mlx.metallib (214 MB, 18,817
  functions) it writes ~900 MB of text in ~10 s.  `metallib --function-name=` cannot read
  a .metallib as input ("Unexpected bitcode file").
* What works (and what ll_from_metallib does): parse the MTLB container directly.  Header:
  'MTLB', ..., u64 file size @0x10, function list (offset,size) @0x18, public metadata
  @0x28, private metadata @0x38, bitcode section (offset,size) @0x48.  Function list:
  u32 count, then per function u32 entry size (counted from the size field) followed by
  tagged fields `TAG u16 len data` up to 'ENDT'; NAME = C string, TYPE (u8; 2 = kernel),
  MDSZ = u64 bitcode size, OFFT = 3 x u64 (public md, private md, bitcode offset relative
  to the respective section).  The function's module is the wrapped LLVM bitcode
  (0x0B17C0DE wrapper) at bitcode_section + OFFT[2], MDSZ bytes.  `metal-opt -S x.bc`
  turns it into textual IR (~0.04 s per function, table read ~0.03 s for mlx.metallib);
  llvmlite's LLVM-14 `parse_bitcode` also reads these modules and is used as a fallback.
  Each function module is self-contained (callees linked in) and carries its own
  !air.kernel metadata, so Lean's AIR parser (lean/AIRLean/IR/Parse.lean) can be applied directly.
"""
from __future__ import annotations

import functools
import hashlib
import os
import re
import shutil
import struct
import subprocess
import tempfile
from collections.abc import Sequence
from dataclasses import dataclass
from pathlib import Path

from airlean.engine import sandbox

__all__ = ["CompileError", "compile_metal", "std_supported", "supported_stds", "available_sdks",
           "source_lines", "without_line_markers", "compile_ll_to_metallib", "verify_air",
           "verify_ll_roundtrip", "ll_from_metallib", "list_metallib_functions", "toolchain_version",
           "MetallibFunction", "load_metallib_functions"]


class CompileError(RuntimeError):
    """A toolchain command failed. `.cmd`, `.stderr`, `.returncode` are attached."""

    def __init__(self, msg: str, cmd: Sequence[str] = (), stderr: str = "", returncode: int = 0):
        super().__init__(msg + (f"\n--- stderr ---\n{stderr.strip()}" if stderr else ""))
        self.cmd, self.stderr, self.returncode = list(cmd), stderr, returncode


def _repo_out() -> Path:
    env = os.environ.get("AIRLEAN_OUT")   # re-read: tests point it at a temp dir
    if env:
        return Path(env)
    from airlean.paths import OUT
    return OUT


def _toolchain_root(exe: Path) -> Path:
    """Walk up to the enclosing `*.xctoolchain` directory (handles both `.../usr/bin/metal` and
    `.../usr/metal/current/bin/metal`), falling back to `exe.parents[2]`."""
    for p in exe.parents:
        if p.suffix == ".xctoolchain":
            return p
    return exe.parents[2]


def _run(tool: str, args: Sequence[str], *, check: bool = True, timeout: float = 600,
         reads: Sequence[Path] = (), writes: Sequence[Path] = (), sdk: str = "macosx"):
    """Run `xcrun -sdk <sdk> tool args`. With --untrusted (airlean.engine.sandbox) the tool runs in a
    sandbox that may read only the folders `reads` and `writes` (besides the toolchain) and write
    `writes`, in the first of `writes`, with an empty environment (the user's variables, tokens
    included, must not reach the tool or its messages) and at most sandbox.TIMEOUT seconds."""
    cmd = ["xcrun", "-sdk", sdk, tool, *map(str, args)]
    run = dict(capture_output=True, text=True, timeout=timeout)
    if sandbox.untrusted():
        exe, sdk_path = _resolved(tool, sdk)
        cmd = [sandbox.SANDBOX_EXEC, "-p", sandbox.profile(_toolchain_root(exe), [sdk_path, *reads], writes),
               str(exe), *map(str, args)]
        home = str(writes[0]) if writes else "/"     # the tools crash on a cwd they cannot stat
        run.update(env={"SDKROOT": str(sdk_path), "TMPDIR": home, "PATH": "/usr/bin:/bin"}, cwd=home,
                   timeout=min(timeout, sandbox.TIMEOUT),
                   preexec_fn=sandbox.rlimit_preexec(cpu_seconds=sandbox.TIMEOUT,
                                                     fsize_bytes=sandbox.UNTRUSTED_FSIZE_LIMIT))
    try:
        r = subprocess.run(cmd, **run)
    except FileNotFoundError as e:
        raise CompileError(f"cannot run xcrun ({e}); is Xcode / the Metal toolchain installed?",
                           cmd) from e
    except subprocess.TimeoutExpired as e:
        raise CompileError(f"{tool} timed out after {run['timeout']}s", cmd) from e
    if check and r.returncode != 0:
        shown = cmd[3:] if "env" in run else cmd     # without the sandbox profile
        raise CompileError(f"{tool} failed (exit {r.returncode}): {' '.join(shown)}", cmd,
                           r.stderr or r.stdout, r.returncode)
    return r


_RESOLVED: dict = {}


def _resolved(tool: str, sdk: str = "macosx") -> tuple:
    """(path of `tool`, SDK path), found by xcrun outside the sandbox (xcrun itself needs more
    than the sandbox allows). A missing tool raises the error `xcrun tool` would give, so
    pipeline.missing_tool still names it."""
    key = (tool, sdk)
    if key not in _RESOLVED:
        found = []
        for args in (["-f", tool], ["--show-sdk-path"]):
            cmd = ["xcrun", "-sdk", sdk, *args]
            try:
                r = subprocess.run(cmd, capture_output=True, text=True)
            except FileNotFoundError as e:
                raise CompileError(f"cannot run xcrun ({e})", cmd) from e
            if r.returncode != 0:
                raise CompileError(f"xcrun cannot find {tool}", ["xcrun", "-sdk", sdk, tool],
                                   r.stderr, r.returncode)
            found.append(Path(r.stdout.strip()).resolve())
        _RESOLVED[key] = tuple(found)
    return _RESOLVED[key]


_VERSION: str | None = None


def toolchain_version() -> str:
    global _VERSION
    if _VERSION is None:
        r = _run("metal", ["--version"])
        lines = (r.stdout or r.stderr).splitlines()
        _VERSION = lines[0].strip() if lines else "unknown"
    return _VERSION


# --------------------------------------------------------------------------- MSL -> .ll

_STD_OK: dict[tuple[str, str], bool] = {}
_VALID_STD = re.compile(r"^(?:macos-|ios-)?metal\d+\.\d+$")
_CANDIDATE_STDS = ("metal3.0", "metal3.1", "metal3.2", "metal4.0", "metal4.1")
_CANDIDATE_SDKS = ("macosx", "iphoneos", "appletvos", "xros")


def available_sdks(candidates: Sequence[str] = _CANDIDATE_SDKS) -> list[str]:
    """Return Apple device SDKs installed for `xcrun -sdk <sdk> metal` (excludes simulators)."""
    out = []
    for sdk in candidates:
        if "simulator" in sdk.lower():
            continue
        try:
            r = subprocess.run(["xcrun", "-sdk", sdk, "--show-sdk-path"],
                               capture_output=True, text=True, timeout=30)
            if r.returncode == 0 and r.stdout.strip():
                out.append(sdk)
        except (OSError, subprocess.TimeoutExpired):
            continue
    return out


def std_supported(std: str, *, sdk: str = "macosx") -> bool:
    """Whether the installed Metal compiler accepts `-std=<std>` for `sdk`."""
    flag = _std_flag(std)
    name = flag[len("-std="):]
    if not _VALID_STD.fullmatch(name):
        return False
    key = (name, sdk)
    if key not in _STD_OK:
        try:
            r = subprocess.run(["xcrun", "-sdk", sdk, "metal", "-x", "metal",
                                "-fsyntax-only", flag, "/dev/null"],
                               capture_output=True, text=True, timeout=60)
            _STD_OK[key] = r.returncode == 0
        except (OSError, subprocess.TimeoutExpired):
            _STD_OK[key] = False
    return _STD_OK[key]


def supported_stds(*, sdk: str = "macosx",
                   candidates: Sequence[str] = _CANDIDATE_STDS) -> list[str]:
    """Return the MSL standards from `candidates` accepted by the local Metal toolchain."""
    return [s for s in candidates if std_supported(s, sdk=sdk)]


def _std_flag(std: str) -> str:
    s = std.strip()
    if s.startswith("-std="):
        return s
    if re.fullmatch(r"\d+(\.\d+)?", s):
        s = "metal" + s
    return "-std=" + s


def compile_metal(path: str | Path | None = None, *, text: str | None = None,
                  include_dirs: Sequence[str | Path] = (),
                  defines=None, std: str | None = None,
                  fast_math: bool = False, extra_flags: Sequence[str] = (),
                  out_dir: str | Path | None = None,
                  sdk: str = "macosx") -> Path:
    """Compile MSL to textual AIR (LLVM IR) and return the .ll path.

    `defines` is a dict {NAME: value-or-None} or an iterable of "NAME[=value]" strings.
    `std` is e.g. "metal3.1" / "3.1" / "-std=metal4.1".
    Give exactly one of `path` (a .metal file) and `text` (MSL source text). Text is never
    read as a file name, whatever it contains: recorded source is untrusted.
    Text sources are written to the cache directory, so relative #includes must be reachable
    through `include_dirs`.  Outputs are cached by a hash of the source text, the absolute
    source path (for file sources), all flags and the toolchain version (transitive #include
    contents are NOT part of the key).
    """
    if (path is None) == (text is None):
        raise TypeError("compile_metal: give exactly one of path and text=")
    src_path: Path | None = None
    if path is not None:
        src_path = Path(path).resolve()
        text = src_path.read_text()
    flags = ["-x", "metal", "-S", "-emit-llvm", "-c"]
    flags.append("-ffast-math" if fast_math else "-fno-fast-math")
    if std:
        flags.append(_std_flag(std))
    for d in include_dirs:
        flags.append(f"-I{Path(d).resolve()}")
    if isinstance(defines, dict):
        for k, v in sorted(defines.items()):
            val = int(v) if isinstance(v, bool) else v
            flags.append(f"-D{k}" if val is None else f"-D{k}={val}")
    else:
        flags.extend(f"-D{d}" for d in (defines or ()))
    flags.extend(extra_flags)
    h = hashlib.sha256()
    for part in (toolchain_version(), sdk, str(src_path or ""), text, "\0".join(flags)):
        h.update(part.encode())
        h.update(b"\0\0")
    key = h.hexdigest()[:24]
    cache = _repo_out() / "cache" / "compile"
    dst_dir = Path(out_dir) if out_dir is not None else cache
    dst_dir.mkdir(parents=True, exist_ok=True)
    stem = (src_path.stem if src_path else "src") + "_" + key
    out = dst_dir / f"{stem}.ll"
    if out.exists() and out.stat().st_size > 0:
        return out
    cached = cache / f"{stem}.ll"
    if cached.exists() and cached.stat().st_size > 0 and cached != out:
        tmp_c = out.with_suffix(f".tmp{os.getpid()}.ll")
        try:
            shutil.copyfile(cached, tmp_c)
            os.replace(tmp_c, out)
        finally:
            if tmp_c.exists():
                tmp_c.unlink()
        return out
    if sandbox.untrusted():
        _compile_untrusted(flags, text, include_dirs, stem, out, sdk=sdk)
        return out
    if src_path is None:
        src_file = dst_dir / f"{stem}.metal"       # next to its output: out_dir keeps out/ clean
        fd, tmp_src_s = tempfile.mkstemp(prefix=f".{stem}.", suffix=".metal.tmp", dir=dst_dir)
        tmp_src = Path(tmp_src_s)
        try:
            with os.fdopen(fd, "w", encoding="utf-8") as f:
                f.write(text)
            os.replace(tmp_src, src_file)
        except BaseException:
            tmp_src.unlink(missing_ok=True)
            raise
    else:
        src_file = src_path
    tmp = out.with_suffix(f".tmp{os.getpid()}.ll")
    try:
        _run("metal", [*flags, str(src_file), "-o", str(tmp)], sdk=sdk)
        os.replace(tmp, out)
    finally:
        if tmp.exists():
            tmp.unlink()
    return out


_HAS_METAL_STDLIB = re.compile(r'(?m)^[ \t]*#[ \t]*include[ \t]*[<"]metal_stdlib[>"]')


def compile_runtime_metal(text: str, *, std: str | None = None,
                          fast_math: bool = False, defines=None,
                          extra_flags: Sequence[str] = (),
                          out_dir: str | Path | None = None,
                          sdk: str = "macosx") -> Path:
    """Compile MSL captured from `MTLDevice newLibraryWithSource:` to textual AIR.

    Apple's runtime Metal compiler implicitly pre-includes `<metal_stdlib>`, whereas the CLI
    `xcrun metal` compiler does not. When compilation fails on a source that omits
    `#include <metal_stdlib>`, retry with `-include metal_stdlib` (preserving line numbers).
    """
    try:
        return compile_metal(text=text, std=std, fast_math=fast_math, defines=defines,
                             extra_flags=extra_flags, out_dir=out_dir, sdk=sdk)
    except CompileError as first_err:
        if (first_err.returncode != 1
                or _HAS_METAL_STDLIB.search(text)
                or "metal_stdlib" in extra_flags):
            raise
        try:
            return compile_metal(text=text, std=std, fast_math=fast_math, defines=defines,
                                 extra_flags=[*extra_flags, "-include", "metal_stdlib"],
                                 out_dir=out_dir, sdk=sdk)
        except CompileError:
            raise first_err from first_err.__cause__


def _compile_untrusted(flags: list, text: str, include_dirs, stem: str, out: Path,
                       *, sdk: str = "macosx") -> None:
    """compile_metal's compile with --untrusted: the source goes to a new input folder and the
    output to a new output folder, both in the run's scratch folder; clang's module cache is
    the run's own, so one recording's compile cannot change what another's reads."""
    size = len(text.encode())
    if size > sandbox.MAX_SOURCE:
        raise CompileError(f"source of {size} bytes, above the --untrusted cap of {sandbox.MAX_SOURCE}")
    mods = sandbox.scratch() / "modules"
    mods.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=sandbox.scratch()) as td:
        src, dst = Path(td) / "in", Path(td) / "out"
        src.mkdir()
        dst.mkdir()
        (src / f"{stem}.metal").write_text(text)
        _run("metal", [*flags, f"-fmodules-cache-path={mods}", str(src / f"{stem}.metal"), "-o",
                       str(dst / "out.ll")], reads=[src, *include_dirs], writes=[dst, mods], sdk=sdk)
        fd, tmp_s = tempfile.mkstemp(prefix=f".{out.stem}.", suffix=".ll.tmp", dir=out.parent)
        tmp = Path(tmp_s)
        try:
            with os.fdopen(fd, "wb") as dst_f, open(dst / "out.ll", "rb") as src_f:
                shutil.copyfileobj(src_f, dst_f)
            os.replace(tmp, out)
        except BaseException:
            tmp.unlink(missing_ok=True)
            raise


_DBG = re.compile(r",? !dbg !(\d+)")
_MD = re.compile(r"^!(\d+) = (.*)$", re.M)


def _code(lines: list) -> list:
    """The lines of a .ll before its metadata, debug attachments and metadata numbers taken
    out, without the two lines naming the source file."""
    end = next((i for i, x in enumerate(lines) if x.startswith("!")), len(lines))
    return [re.sub(r"!\d+", "!", _DBG.sub("", x)) for x in lines[2:end]]


def without_line_markers(text: str) -> str:
    """`text` with its `#line` directives blanked (the line count stays): compiled with
    `-gline-tables-only`, every location is then a line of `text` itself (MLX's JIT sources
    name each header they paste in with `#line`). Only `__LINE__` and `__FILE__` see the
    difference, and source_lines refuses a compile whose code changed."""
    return re.sub(r"(?m)^[ \t]*#[ \t]*(?:line[ \t]+)?\d+\b.*$", "", text)


def source_lines(plain: str | Path, debug: str | Path) -> dict | None:
    """{AIR line of `plain`: line of the compiled source}, read from `debug`, the same compile
    with `-gline-tables-only`: the innermost location in the compiled file itself (code inlined
    from a header is placed at its call). Line tables do not change the code, so the two have
    the same instructions on the same lines; when they differ in anything but debug metadata,
    the lines of `plain` have no exact source line: None."""
    a, b = Path(plain).read_text(), Path(debug).read_text()
    lb = b.splitlines()
    if _code(a.splitlines()) != _code(lb):
        return None
    md = dict(_MD.findall(b))
    top = re.search(r'^source_filename = "(.*)"$', b, re.M)
    top_file = top and os.path.basename(top.group(1))

    def in_top(scope: str) -> bool:
        for _ in range(64):
            t = md.get(scope, "")
            m = re.search(r"\bfile: !(\d+)", t)
            if m:
                name = re.search(r'filename: "([^"]*)"', md.get(m.group(1), ""))
                return bool(name) and os.path.basename(name.group(1)) == top_file
            m = re.search(r"\bscope: !(\d+)", t)
            if not m:
                return False
            scope = m.group(1)
        return False

    out = {}
    for no, x in enumerate(lb, 1):
        m = _DBG.search(x)
        ref = m and m.group(1)
        for _ in range(64):
            loc = re.match(r"(?:distinct )?!DILocation\(line: (\d+)(?:, column: \d+)?, scope: !(\d+)"
                           r"(?:, inlinedAt: !(\d+))?", md.get(ref, "")) if ref else None
            if not loc:
                break
            if in_top(loc.group(2)):
                if int(loc.group(1)) > 0:
                    out[no] = int(loc.group(1))
                break
            ref = loc.group(3)
    return out


# --------------------------------------------------------------------------- .ll -> .metallib

def _kernel_names_in_ll(text: str) -> list:
    names = []
    m = re.search(r"^!air\.kernel = !\{(.*)\}$", text, re.M)
    if not m:
        return names
    for ref in re.findall(r"!(\d+)", m.group(1)):
        mm = re.search(rf"^!{ref} = !\{{[^@]*@(\"[^\"]*\"|[-A-Za-z$._0-9]+)", text, re.M)
        if mm:
            names.append(mm.group(1).strip('"'))
    return names


def load_metallib_functions(metallib_path: str | Path, names: Sequence[str]) -> dict:
    """Load a .metallib with Metal (PyObjC) and instantiate the named functions.
    Returns {name: MTLFunction}; raises CompileError if anything fails."""
    try:
        import Metal  # type: ignore[import-not-found]
        from Foundation import NSURL  # type: ignore[import-not-found]
    except ImportError as e:  # pragma: no cover
        raise CompileError(f"PyObjC Metal bindings are not available: {e}") from e
    dev = Metal.MTLCreateSystemDefaultDevice()
    if dev is None:
        raise CompileError("no Metal device available")
    url = NSURL.fileURLWithPath_(str(Path(metallib_path).resolve()))
    lib, err = dev.newLibraryWithURL_error_(url, None)
    if lib is None:
        raise CompileError(f"Metal could not load {metallib_path}: {err}")
    out = {}
    have = set(lib.functionNames())
    for n in names:
        if n not in have:
            raise CompileError(f"function {n!r} not found in {metallib_path} (has {len(have)})")
        fn = lib.newFunctionWithName_(n)
        if fn is None:
            raise CompileError(f"newFunctionWithName_({n!r}) returned nil")
        out[n] = fn
    return out


def compile_ll_to_metallib(ll_path: str | Path, out_path: str | Path, *,
                           verify_load: bool = True,
                           functions: Sequence[str] | None = None) -> Path:
    """Assemble textual AIR into a loadable .metallib (`metal-as` then `metallib`).

    With verify_load (default) the library is loaded through Metal and every kernel listed in
    `!air.kernel` (or `functions`) is instantiated with newFunctionWithName_; failures raise
    CompileError.  Functions that use function constants may still need constant values
    to build a pipeline; this check only creates the MTLFunction objects that do not.
    """
    ll_path, out_path = Path(ll_path), Path(out_path)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix=".airlean_air_", dir=out_path.parent) as td:
        td_path = Path(td)
        air = td_path / "module.air"
        try:
            # metal-as is a plain assembler: disassembling its output gives back the input IR
            # exactly.  (`metal -c x.ll` also works; it only permutes use-lists.)
            _run("metal-as", [str(ll_path), "-o", str(air)], reads=[ll_path.parent], writes=[td_path])
        except CompileError as e:
            try:
                _run("metal", ["-c", str(ll_path), "-o", str(air)], reads=[ll_path.parent], writes=[td_path])
            except CompileError:
                raise e from None
        _run("metallib", [str(air), "-o", str(out_path)], reads=[td_path], writes=[out_path.parent])
    if verify_load:
        text = ll_path.read_text()
        kernels = _kernel_names_in_ll(text)
        names = list(functions) if functions is not None else kernels
        if re.search(r"^!air\.function_constants = ", text, re.M):
            # a kernel can be instantiated without constant values only if the module has no
            # function constants: when it declares any, skip every kernel
            names = [n for n in names if n not in kernels]
        load_metallib_functions(out_path, names)
    return out_path


# --------------------------------------------------------------------------- verifier

def verify_air(ll_path: str | Path, level: str = "full", *, sdk: str = "macosx") -> tuple:
    """Run Apple's AIR verifier. Returns (ok, message)."""
    r = _run("metal-opt", ["-air-verify", f"--air-verification-level={level}", str(ll_path),
                           "-o", os.devnull], check=False, reads=[Path(ll_path).parent], sdk=sdk)
    msg = (r.stderr + r.stdout).strip()
    return r.returncode == 0, msg or "ok"


def _extract_ll_roundtrip_info(text: str, kernel: str) -> dict:
    """Extract structural kernel ABI & math-mode invariants from textual AIR `.ll`."""
    md = dict(_MD.findall(text))
    escaped = re.escape(kernel)
    defined = bool(
        re.search(rf'^define\b[^@]*@(?:{escaped}|"{escaped}")\(', text, re.M)
    )
    in_air_kernel = kernel in _kernel_names_in_ll(text)

    args: list[str] = []
    km = re.search(r"^!air\.kernel = !\{(.*)\}$", text, re.M)
    if km:
        for ref in re.findall(r"!(\d+)", km.group(1)):
            entry = md.get(ref, "")
            mm = re.search(r'@("[^"]*"|[-A-Za-z$._0-9]+)', entry)
            if not mm or mm.group(1).strip('"') != kernel:
                continue
            md_refs = re.findall(r"!(\d+)", entry)
            # !air.kernel entry has shape: !{<fn_ty> @kernel, !<fn_md>, !<arg_list>}
            if len(md_refs) >= 2:
                arg_list = md.get(md_refs[-1], "")
                for aref in re.findall(r"!(\d+)", arg_list):
                    abody = md.get(aref, "").strip()
                    if abody:
                        # Normalize whitespace and internal metadata indices
                        norm = re.sub(r"\s+", " ", re.sub(r"!\d+", "!", abody))
                        args.append(norm)
            break

    math_flags: set[str] = set()
    cm = re.search(r"^!air\.compile_options = !\{(.*)\}$", text, re.M)
    if cm:
        for ref in re.findall(r"!(\d+)", cm.group(1)):
            body = md.get(ref, "")
            for s in re.findall(r'!"([^"]*)"', body):
                if "math" in s or "denorm" in s:
                    math_flags.add(s)
    fm = re.search(r"^!llvm\.module\.flags = !\{(.*)\}$", text, re.M)
    if fm:
        for ref in re.findall(r"!(\d+)", fm.group(1)):
            body = md.get(ref, "")
            if "air.math_mode" in body or "fast_math" in body:
                math_flags.add(re.sub(r"\s+", " ", body.strip()))

    return {
        "defined": defined,
        "in_air_kernel": in_air_kernel,
        "arg_count": len(args),
        "args": args,
        "math_mode": sorted(math_flags),
    }


def verify_ll_roundtrip(ll_path: str | Path, kernel: str, *, verify_load: bool = True,
                        level: str = "full", sdk: str = "macosx") -> tuple[bool, dict]:
    """Assemble textual AIR `.ll` -> `.metallib` (`compile_ll_to_metallib`), disassemble `kernel`
    back to `.ll` (`ll_from_metallib`), run Apple's `verify_air`, and check structural round-trip
    fidelity (function name, `!air.kernel` arg count/ABI, and `air.math_mode` / compile options).

    Returns `(ok, report)` where `ok` is True iff verification succeeds with zero mismatches.
    """
    ll_p = Path(ll_path)
    orig_text = ll_p.read_text(encoding="utf-8")
    orig_info = _extract_ll_roundtrip_info(orig_text, kernel)

    with tempfile.TemporaryDirectory(prefix="airlean_rt_") as td:
        td_path = Path(td)
        mlib = td_path / "roundtrip.metallib"
        compile_ll_to_metallib(ll_p, mlib, verify_load=verify_load, functions=[kernel])
        rt_ll = ll_from_metallib(mlib, kernel, out_dir=td_path / "disasm")
        verify_ok, verify_msg = verify_air(rt_ll, level=level, sdk=sdk)
        rt_text = rt_ll.read_text(encoding="utf-8")
        rt_info = _extract_ll_roundtrip_info(rt_text, kernel)

    mismatches: list[str] = []
    if not verify_ok:
        mismatches.append(f"verify_air failed: {verify_msg}")
    if not orig_info["defined"] or not rt_info["defined"]:
        mismatches.append(
            f"function @{kernel} definition missing (orig={orig_info['defined']}, roundtrip={rt_info['defined']})"
        )
    if not orig_info["in_air_kernel"] or not rt_info["in_air_kernel"]:
        mismatches.append(
            f"!air.kernel entry for {kernel!r} missing "
            f"(orig={orig_info['in_air_kernel']}, roundtrip={rt_info['in_air_kernel']})"
        )
    if orig_info["arg_count"] != rt_info["arg_count"]:
        mismatches.append(
            f"!air.kernel arg count changed: orig={orig_info['arg_count']} vs roundtrip={rt_info['arg_count']}"
        )
    elif orig_info["args"] != rt_info["args"]:
        mismatches.append("!air.kernel argument ABI descriptors differ after round-trip")
    if orig_info["math_mode"] != rt_info["math_mode"]:
        mismatches.append(
            f"air.math_mode / compile options differ: orig={orig_info['math_mode']} vs "
            f"roundtrip={rt_info['math_mode']}"
        )

    ok = len(mismatches) == 0
    return ok, {
        "ok": ok,
        "kernel": kernel,
        "verify_air_ok": verify_ok,
        "verify_air_message": verify_msg,
        "orig": orig_info,
        "roundtrip": rt_info,
        "mismatches": mismatches,
    }


# --------------------------------------------------------------------------- metallib -> .ll

@dataclass
class MetallibFunction:
    name: str
    type: int | None          # TYPE tag (2 = kernel, 0 = vertex, 1 = fragment, ...)
    bitcode_offset: int          # absolute file offset of the wrapped bitcode
    bitcode_size: int


def list_metallib_functions(metallib_path: str | Path) -> dict:
    """Parse the function table of a .metallib (MTLB container). Memoised per file version
    (about 44 ms for MLX's 19,877 functions, and ll_from_metallib needs it per function)."""
    st = os.stat(metallib_path)
    return dict(_function_table(os.path.abspath(metallib_path), st.st_mtime_ns, st.st_size))


@functools.lru_cache(maxsize=4)
def _function_table(metallib_path: str, _mtime_ns: int, size: int) -> dict:
    try:
        return _parse_function_table(metallib_path, size)
    except (struct.error, KeyError, UnicodeDecodeError) as e:   # a forged or damaged file
        raise CompileError(f"{metallib_path}: malformed function table ({e!r})") from None


def _parse_function_table(metallib_path: str, size: int) -> dict:
    with open(metallib_path, "rb") as f:
        h = f.read(0x58)
        if h[:4] != b"MTLB":
            raise CompileError(f"{metallib_path} is not a metallib (magic {h[:4]!r})")
        fl_off, fl_size = struct.unpack_from("<QQ", h, 0x18)
        bc_off, _bc_size = struct.unpack_from("<QQ", h, 0x48)
        if fl_off + fl_size > size:
            raise struct.error(f"table [{fl_off}, +{fl_size}) beyond the file's {size} bytes")
        f.seek(fl_off)
        fl = f.read(fl_size + 4)
    n = struct.unpack_from("<I", fl, 0)[0]
    p, out = 4, {}
    for _ in range(n):
        sz = struct.unpack_from("<I", fl, p)[0]
        q, end, ent = p + 4, p + sz, {}
        while q < end:
            tag = fl[q:q + 4]
            q += 4
            if tag == b"ENDT":
                break
            ln = struct.unpack_from("<H", fl, q)[0]
            q += 2
            ent[tag] = fl[q:q + ln]
            q += ln
        name = ent[b"NAME"].split(b"\0")[0].decode()
        mdsz = struct.unpack("<Q", ent[b"MDSZ"])[0]
        offt = struct.unpack("<QQQ", ent[b"OFFT"])
        ty = ent.get(b"TYPE")
        out[name] = MetallibFunction(name, ty[0] if ty else None, bc_off + offt[2], mdsz)
        p = end
    return out


def ll_from_metallib(metallib_path: str | Path, function_name: str,
                     out_dir: str | Path | None = None) -> Path:
    """Extract one function module from a .metallib and disassemble it to textual AIR. With
    --untrusted the metallib must lie in the recording's libs/ folder (sandbox.library)."""
    if sandbox.untrusted():
        try:
            metallib_path = sandbox.library(metallib_path)
        except (OSError, ValueError) as e:
            raise CompileError(str(e)) from e
    funcs = list_metallib_functions(metallib_path)
    if function_name not in funcs:
        raise KeyError(f"{function_name!r} not in {metallib_path} ({len(funcs)} functions)")
    fe = funcs[function_name]
    st = os.stat(metallib_path)
    try:
        tv = toolchain_version()
    except CompileError:
        tv = ""
    key = hashlib.sha1(f"{tv}|{os.path.abspath(metallib_path)}|{st.st_mtime_ns}|{st.st_size}|"
                       f"{function_name}".encode()).hexdigest()[:16]
    dst = Path(out_dir) if out_dir is not None else _repo_out() / "cache" / "metallib_ll"
    dst.mkdir(parents=True, exist_ok=True)
    safe = re.sub(r"[^A-Za-z0-9_.-]", "_", function_name)[:120]
    out = dst / f"{safe}_{key}.ll"
    if out.exists() and out.stat().st_size > 0:
        return out
    with open(metallib_path, "rb") as f:
        f.seek(fe.bitcode_offset)
        bc = f.read(fe.bitcode_size)
    if bc[:4] not in (b"\xde\xc0\x17\x0b", b"BC\xc0\xde"):
        raise CompileError(f"unexpected bitcode magic {bc[:4].hex()} for {function_name}")
    with tempfile.TemporaryDirectory(dir=dst) as td:
        bcf = Path(td) / "f.bc"
        bcf.write_bytes(bc)
        tmp = Path(td) / "f.ll"
        try:
            _run("metal-opt", ["-S", str(bcf), "-o", str(tmp)], reads=[Path(td)], writes=[Path(td)])
        except CompileError as e:
            if sandbox.untrusted():     # llvmlite would parse the bitcode in this process
                raise CompileError(f"metal-opt cannot read {function_name} (the llvmlite fallback "
                                   f"is off with --untrusted)", e.cmd, e.stderr, e.returncode) from e
            try:
                import llvmlite.binding as llvm  # LLVM 14 reader as fallback (optional, [test] extra)
            except ImportError:
                raise CompileError(f"metal-opt cannot read {function_name}, and the llvmlite fallback is "
                                   f"not installed (pip install 'llvmlite<0.44; python_version < \"3.13\"')",
                                   e.cmd, e.stderr, e.returncode) from e
            try:
                llvm.initialize()           # llvmlite >= 0.45 initializes itself and raises here
            except RuntimeError:
                pass
            llvm.initialize_native_asmparser()
            tmp.write_text(str(llvm.parse_bitcode(bc)))
        os.replace(tmp, out)
    return out
