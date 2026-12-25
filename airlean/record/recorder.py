"""Record every Metal compute dispatch a process makes (DYLD_INSERT_LIBRARIES interposition).

    from airlean.record.recorder import record
    ds = record("import mlx.core as mx; ...", "out/recordings/softmax.jsonl")
    ds[0].kernel, ds[0].buffers[0].data_valid

The process is started by us with DYLD_INSERT_LIBRARIES=out/cache/record/libmtlrec-<hash>.dylib
(see ensure_built).  It must be a non-hardened, non-SIP-protected executable (e.g. a Homebrew,
uv or conda Python, or the project venv python); /usr/bin/python3 and other platform binaries silently drop DYLD_* variables,
which we detect up front and again after the run (no .meta.jsonl written).

Side files next to `out_path`:
  <out>.meta.jsonl   per-process: concrete Metal classes hooked, per-selector call counts,
                     unsupported API use (textures, render encoders, ...)
  <out>.after.jsonl  (after=True) bound-buffer contents when each command buffer completed
  <out>.gpu.jsonl    (snapshot=True) GPU-side snapshots: bindings whose bytes were not final at
                     encode time, copied on the GPU right before their dispatch
                     (docs/recording-format.md; env MTLREC_GPU_SNAPSHOT=0 turns it off)
  <out>.blobs        (snapshot=True) the blob store: snapshot bytes and long sources, each
                     distinct 64 KiB chunk once, compressed (docs/recording-format.md)
  <out>.events.jsonl ordering trace: command buffers, encoders (dispatch type), barriers,
                     fences, events, blits, commits, completion status, host waits, buffer
                     hazard-tracking modes, pipeline limits (airlean/hazard/; events=False
                     or MTLREC_EVENTS=0 turns it off; format in docs/usage.md)
  libs/              metallibs the process loaded from memory (newLibraryWithData:)

Tensor extents (extents=True, the default): Python programs get airlean/record/pyhook, and
nothing else, in front of their PYTHONPATH (a sitecustomize that chains to any existing one; it
never imports airlean); once the program imports torch it reports each aten op's MPS storages
to the recorder (airlean/record/pyhook/_airlean_torch_extents.py), so bindings carry `extent` /
`extent_src` and the interpreter can see reads past a tensor that stay inside its MTLBuffer
(finding kind "oob-tensor").
"""
from __future__ import annotations

import contextlib
import hashlib
import io
import json
import os
import plistlib
import shutil
import signal
import stat
import subprocess
import sys
import tempfile
import threading
import time
from collections.abc import Iterator
from dataclasses import dataclass
from pathlib import Path

from airlean.dispatch import Dispatch, load_jsonl


def files(out_path: str | Path) -> tuple[Path, ...]:
    """Recording file and all sidecar paths adjacent to `out_path`."""
    p = Path(out_path)
    return (
        p,
        p.with_name(p.name + ".meta.jsonl"),
        p.with_name(p.name + ".after.jsonl"),
        p.with_name(p.name + ".gpu.jsonl"),
        p.with_name(p.name + ".blobs"),
        p.with_name(p.name + ".events.jsonl"),
    )


def iter_meta(out_path: str | Path, notes: list | None = None) -> Iterator[dict]:
    meta = Path(out_path).with_name(Path(out_path).name + ".meta.jsonl")
    if not meta.is_file():
        return
    with meta.open("r", encoding="utf-8", errors="replace") as fh:
        for lineno, line in enumerate(fh, 1):
            s = line.strip()
            if not s:
                continue
            try:
                obj = json.loads(s)
            except ValueError as exc:
                if notes is not None:
                    notes.append(f"{meta.name}:{lineno}: invalid JSON ({exc})")
                continue
            if isinstance(obj, dict):
                yield obj


def read_after(out_path: str | Path, notes: list | None = None) -> dict:
    import base64
    after = Path(out_path).with_name(Path(out_path).name + ".after.jsonl")
    out: dict = {}
    if not after.is_file():
        return out
    with after.open("r", encoding="utf-8", errors="replace") as fh:
        for lineno, line in enumerate(fh, 1):
            s = line.strip()
            if not s:
                continue
            try:
                obj = json.loads(s)
            except ValueError as exc:
                if notes is not None:
                    notes.append(f"{after.name}:{lineno}: invalid JSON ({exc})")
                continue
            if not isinstance(obj, dict):
                continue
            key = (int(obj.get("pid", 0)), int(obj.get("epoch", 0)), int(obj.get("seq", 0)))
            bufs = {}
            for b in obj.get("buffers") or ():
                if isinstance(b, dict) and "index" in b:
                    raw = b.get("data_b64")
                    bufs[int(b["index"])] = base64.b64decode(raw) if isinstance(raw, str) else None
            out[key] = bufs
    return out

HERE = Path(__file__).resolve().parent
PYHOOK = HERE / "pyhook"        # the only folder put on a recorded program's PYTHONPATH
from airlean.paths import RECORDER_DIR  # noqa: E402

SRC = HERE / "interpose.m"
BUILD_SH = HERE / "build.sh"
STALE_SECONDS = 86400       # other dylibs unused this long are removed after a build

_PROTECTED = ("/usr/bin/", "/bin/", "/sbin/", "/usr/sbin/", "/usr/libexec/", "/System/")
_built: Path | None = None   # dylib this process already ensured


class RecorderError(RuntimeError):
    pass


def dylib_path() -> Path:
    """out/cache/record/libmtlrec-<hash12>.dylib, keyed by interpose.m and build.sh (which holds
    the compiler flags), so worktrees sharing out/ never load each other's build."""
    h = hashlib.sha256(SRC.read_bytes() + b"\0" + BUILD_SH.read_bytes()).hexdigest()
    return RECORDER_DIR / f"libmtlrec-{h[:12]}.dylib"


def _check_cached_dylib(dylib: Path) -> None:
    """Refuse to inject a cached dylib that is a symlink, owned by another user, or writable by
    group/other (prevents cache-poisoning via `DYLD_INSERT_LIBRARIES`)."""
    st = os.lstat(dylib)
    if not os.path.isfile(dylib) or dylib.is_symlink():
        raise RecorderError(f"refusing untrusted recorder dylib (not a regular file): {dylib}")
    if hasattr(os, "getuid") and st.st_uid != os.getuid():
        raise RecorderError(f"refusing recorder dylib owned by uid {st.st_uid} (expected {os.getuid()}): {dylib}")
    if st.st_mode & 0o022:
        raise RecorderError(f"refusing group/world-writable recorder dylib (mode {oct(st.st_mode & 0o777)}): {dylib}")


def ensure_built(force: bool = False) -> Path:
    """Return the recorder dylib for the current sources, building it if missing (or if
    `force`). The build goes to a temporary file that is renamed into place, so parallel
    callers on an empty cache all succeed and never load a half-written dylib."""
    global _built
    if _built is not None and not force and _built.exists():
        _check_cached_dylib(_built)
        return _built
    dylib = dylib_path()
    if force or not dylib.exists():
        _build(dylib)
        _remove_stale(dylib)
    else:
        _check_cached_dylib(dylib)
        try:
            os.utime(dylib)     # mtime = last use, read by _remove_stale in other worktrees
        except OSError:
            pass
    _built = dylib
    return dylib


def _open_append_nofollow(path: Path):
    flags = os.O_WRONLY | os.O_APPEND | os.O_CREAT | getattr(os, "O_NOFOLLOW", 0)
    fd = os.open(path, flags, 0o600)
    return os.fdopen(fd, "a", encoding="utf-8")


def _build(dylib: Path) -> None:
    dylib.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
    try:
        st_dir = os.lstat(dylib.parent)
    except OSError as exc:
        raise RecorderError(f"cannot stat recorder cache directory {dylib.parent}: {exc}") from exc
    if stat.S_ISLNK(st_dir.st_mode) or not stat.S_ISDIR(st_dir.st_mode):
        raise RecorderError(f"refusing non-directory or symlink recorder cache directory: {dylib.parent}")
    if hasattr(os, "getuid") and st_dir.st_uid != os.getuid():
        raise RecorderError(f"refusing recorder cache directory owned by uid {st_dir.st_uid}: {dylib.parent}")
    try:
        os.chmod(dylib.parent, 0o700)
        st_dir = os.lstat(dylib.parent)
    except OSError as exc:
        raise RecorderError(f"cannot secure recorder cache directory {dylib.parent}: {exc}") from exc
    if st_dir.st_mode & 0o022:
        raise RecorderError(f"refusing group/world-writable recorder cache directory: {dylib.parent}")
    tmp = dylib.with_name(f"{dylib.name}.{os.getpid()}-{threading.get_ident()}.tmp")
    dsym = Path(str(tmp) + ".dSYM")         # clang -g also runs dsymutil
    r = subprocess.run(["sh", str(BUILD_SH), str(tmp)], capture_output=True, text=True)
    if r.returncode != 0:
        tmp.unlink(missing_ok=True)
        shutil.rmtree(dsym, ignore_errors=True)
        raise RecorderError(f"building {dylib} failed:\n{r.stderr}")
    os.chmod(tmp, 0o700)
    os.replace(tmp, dylib)
    if dsym.exists():
        try:
            os.rename(dsym, str(dylib) + ".dSYM")
        except OSError:                     # another caller's identical dSYM is already there
            shutil.rmtree(dsym, ignore_errors=True)


def _remove_stale(keep: Path) -> None:
    """Remove other libmtlrec-* dylibs (and leftover temporary builds) unused for a day. A
    .dSYM ages with its dylib."""
    cutoff = time.time() - STALE_SECONDS
    for p in keep.parent.glob("libmtlrec-*"):
        owner = p.with_suffix("") if p.suffix == ".dSYM" else p
        if owner == keep:
            continue
        try:
            if (owner if owner.exists() else p).lstat().st_mtime > cutoff:
                continue
            if p.is_dir():
                shutil.rmtree(p)
            else:
                p.unlink()
        except OSError:
            pass


def _resolve_bundle_executable(path: str) -> tuple[str, Path | None]:
    """Resolve `path` (a binary or `.app` bundle) to `(executable_path, bundle_root_or_None)`."""
    p = Path(shutil.which(path) or path)
    real = Path(os.path.realpath(str(p)))
    if real.is_dir() and real.suffix == ".app":
        plist_path = real / "Contents" / "Info.plist"
        if not plist_path.is_file():
            raise RecorderError(f"{real}: app bundle has no Contents/Info.plist")
        try:
            info = plistlib.loads(plist_path.read_bytes())
        except Exception as exc:  # noqa: BLE001
            raise RecorderError(f"{real}: cannot read Contents/Info.plist ({exc})") from None
        exe_name = info.get("CFBundleExecutable")
        if not isinstance(exe_name, str) or not exe_name or "\x00" in exe_name:
            raise RecorderError(f"{real}: Info.plist has no valid CFBundleExecutable")
        if Path(exe_name).is_absolute():
            raise RecorderError(f"{real}: refusing absolute CFBundleExecutable {exe_name!r}")
        macos_dir = (real / "Contents" / "MacOS").resolve()
        if not macos_dir.is_relative_to(real):
            raise RecorderError(f"{real}: Contents/MacOS escapes bundle root")
        exe_path = (macos_dir / exe_name).resolve()
        if not exe_path.is_relative_to(macos_dir):
            raise RecorderError(f"{real}: CFBundleExecutable {exe_name!r} escapes Contents/MacOS")
        if not exe_path.is_file():
            raise RecorderError(f"{real}: bundle executable not found at {exe_path}")
        return str(exe_path), real

    # Check whether `real` lives inside a `.app` bundle (e.g. Foo.app/Contents/MacOS/Foo)
    for parent in real.parents:
        if parent.suffix == ".app" and (parent / "Contents" / "Info.plist").is_file():
            return str(real), parent
    return str(real), None


def check_interposable(exe: str, *, allow_resign: bool = False) -> str:
    """Raise RecorderError if DYLD_INSERT_LIBRARIES would be ignored for `exe`."""
    real, _ = _resolve_bundle_executable(exe)
    if not os.path.exists(real):
        raise RecorderError(f"executable not found: {exe}")
    if real.startswith(_PROTECTED):
        raise RecorderError(
            f"{exe} -> {real} is a SIP-protected platform binary; dyld strips DYLD_INSERT_LIBRARIES "
            f"for it. Use a non-system interpreter (Homebrew, uv, conda, or a venv created from one).")
    if allow_resign:
        return real
    r = subprocess.run(["codesign", "-dv", "--verbose=2", real], capture_output=True, text=True)
    info = r.stderr
    for line in info.splitlines():
        if line.startswith("CodeDirectory") and "runtime" in line:
            ent = subprocess.run(["codesign", "-d", "--entitlements", "-", "--xml", real],
                                 capture_output=True, text=True)
            if "com.apple.security.cs.allow-dyld-environment-variables" in ent.stdout:
                break
            raise RecorderError(
                f"{real} is signed with the hardened runtime ({line.strip()}); dyld ignores "
                f"DYLD_INSERT_LIBRARIES unless it has the allow-dyld-environment-variables "
                f"entitlement. Use an ad-hoc signed binary or pass `--resign-copy` to record a "
                f"temporary ad-hoc re-signed copy.")
    return real


@contextlib.contextmanager
def prepare_resigned_copy(exe: str) -> Iterator[str]:
    """Copy a hardened-runtime binary or `.app` bundle to a private temp dir, ad-hoc re-sign
    the copy without hardened runtime, yield its executable path, and remove the temp dir on exit.

    Never modifies the original binary or bundle, and refuses SIP-protected platform binaries.
    """
    real, bundle = _resolve_bundle_executable(exe)
    if not os.path.exists(real):
        raise RecorderError(f"executable not found: {exe}")
    if real.startswith(_PROTECTED):
        raise RecorderError(
            f"{exe} -> {real} is a SIP-protected platform binary; --resign-copy only applies to "
            f"non-system binaries and .app bundles.")

    with tempfile.TemporaryDirectory(prefix="airlean-resign-") as tmp:
        tmp_dir = Path(tmp)
        if bundle is not None:
            dst_bundle = tmp_dir / bundle.name
            shutil.copytree(bundle, dst_bundle, symlinks=True)
            rel_exe = Path(real).relative_to(bundle)
            dst_exe = dst_bundle / rel_exe
            sign_target = dst_bundle
            sign_cmd = ["codesign", "--force", "--deep", "--sign", "-", str(sign_target)]
        else:
            dst_exe = tmp_dir / Path(real).name
            shutil.copy2(real, dst_exe)
            dst_exe.chmod(dst_exe.stat().st_mode | 0o700)
            sign_target = dst_exe
            sign_cmd = ["codesign", "--force", "--sign", "-", str(sign_target)]

        res = subprocess.run(sign_cmd, capture_output=True, text=True)
        if res.returncode != 0:
            raise RecorderError(
                f"failed to ad-hoc re-sign copy of {exe} ({sign_target}): {res.stderr.strip()}"
            )
        yield str(dst_exe)


TAIL_BYTES = 64 << 10      # the end of the program's stderr kept for the status report
GRACE_SECONDS = 5.0        # SIGTERM -> SIGKILL at the time limit; also the wait for output


@dataclass
class ProgramStatus:
    """How the recorded program ended (docs/usage.md#exit-codes)."""
    returncode: int            # Popen convention: -N when killed by signal N
    timed_out: bool = False    # stopped at the time limit
    stderr_tail: str = ""      # the last TAIL_BYTES of its stderr
    stdout_tail: str = ""      # the last TAIL_BYTES of its stdout

    def describe(self) -> str:
        if self.timed_out:
            return "was stopped at the time limit"
        if self.returncode < 0:
            n = -self.returncode
            try:
                return f"was killed by signal {n} ({signal.Signals(n).name})"
            except ValueError:
                return f"was killed by signal {n}"
        return f"exited with status {self.returncode}"

    def ok(self) -> bool:
        return self.returncode == 0 and not self.timed_out


def _pump(src, sink, tail: bytearray | None) -> None:
    """Copy a pipe to `sink` as the data arrives, keeping its last TAIL_BYTES in `tail`. The
    pipe is drained to the end even if `sink` fails (e.g. a closed terminal), so the program
    never blocks on a full pipe."""
    while chunk := src.read1(1 << 16):
        try:
            if sink is not None:
                sink.write(chunk)
                sink.flush()
        except (OSError, ValueError):
            sink = None
        if tail is not None:
            tail += chunk
            del tail[:-TAIL_BYTES]


RUNNING: set = set()        # process groups of the programs run_program is running


def _stop(p: subprocess.Popen) -> None:
    """SIGTERM to the program's process group, SIGKILL after GRACE_SECONDS (or at once on
    another interrupt), so its children end too."""
    unsignalable = False
    for sig in (signal.SIGTERM, signal.SIGKILL):
        try:
            os.killpg(p.pid, sig)
        except ProcessLookupError:
            break
        except PermissionError:
            try:
                p.send_signal(sig)
            except ProcessLookupError:
                break
            except PermissionError:
                unsignalable = True
                break
        try:
            p.wait(GRACE_SECONDS)
        except (subprocess.TimeoutExpired, KeyboardInterrupt):
            pass
    try:
        p.wait(GRACE_SECONDS if unsignalable else None)
    except (subprocess.TimeoutExpired, KeyboardInterrupt):
        pass


def run_program(argv: list[str], *, env: dict | None = None, cwd: str | None = None,
                timeout: float | None = None, out=None, err=None) -> ProgramStatus:
    """Run `argv` in its own process group. Its stdout goes to the binary file `out` and its
    stderr to `err` as they are written; None: to this process's own stdout / stderr, so the
    user sees the program's output live; subprocess.DEVNULL: nowhere. `out` may also be a file
    descriptor the program writes to directly. Only the last TAIL_BYTES of stderr are kept.
    After `timeout` seconds (None: no limit), or if this process is interrupted, the process
    group is stopped (_stop). The program has ended when its main process has."""
    sys.stdout.flush()
    sys.stderr.flush()
    p = subprocess.Popen(argv, env=env, cwd=cwd, start_new_session=True,
                         stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    RUNNING.add(p.pid)
    tail = bytearray()
    out_tail = bytearray()
    sink_err = sys.stderr.buffer if err is None else None if err == subprocess.DEVNULL else err
    dup_out = None
    if out is None:
        sink_out = sys.stdout.buffer
    elif out == subprocess.DEVNULL:
        sink_out = None
    elif isinstance(out, int):
        dup_out = os.fdopen(os.dup(out), "wb", buffering=0)
        sink_out = dup_out
    else:
        sink_out = out
    pumps = [
        threading.Thread(target=_pump, daemon=True, args=(p.stderr, sink_err, tail)),
        threading.Thread(target=_pump, daemon=True, args=(p.stdout, sink_out, out_tail)),
    ]
    for t in pumps:
        t.start()
    timed_out = False
    try:
        p.wait(timeout)
    except subprocess.TimeoutExpired:
        timed_out = True
        _stop(p)
    except BaseException:   # Ctrl-C reaches only this process: the program has its own session
        _stop(p)
        raise
    finally:
        RUNNING.discard(p.pid)
    for t, f in zip(pumps, (p.stderr, p.stdout)):
        t.join(GRACE_SECONDS)   # a child left running may hold the pipe open
        if f is not None and not t.is_alive():
            f.close()
    if dup_out is not None:
        dup_out.close()
    return ProgramStatus(p.returncode, timed_out,
                         bytes(tail).decode(errors="replace"),
                         bytes(out_tail).decode(errors="replace"))


def hook_pythonpath(current: str | None) -> str:
    """PYTHONPATH of a recorded program with tensor extents: the self-contained pyhook folder,
    then the program's own PYTHONPATH. Never AIRLean's checkout or site-packages, so the program
    imports exactly the modules it would without the recorder."""
    return os.pathsep.join([str(PYHOOK)] + ([current] if current else []))


DEFAULT_MAX_BYTES = int(os.environ.get("AIRLEAN_RECORD_MAX_BYTES", str(1 << 30)))


def recorder_env(out_path: str | Path, base: dict, *, dylib: Path | None = None, snapshot: bool = True,
                 after: bool = False, snapshot_max: int | None = None, dedupe_n: int | None = None,
                 extents: bool = True, events: bool = True, max_bytes: int | None = DEFAULT_MAX_BYTES,
                 trace: bool = False, gpu_error_status: bool = False, guard: bool = False,
                 shared_blobs: str | Path | None = None,
                 blob_codec: str | None = None,
                 blob_level: int | None = None) -> dict:
    """`base` (an environment) with what makes a program started with it record into `out_path`:
    the recorder dylib (ensure_built), the MTLREC_* settings of record()'s arguments of the same
    names and, with extents, the pyhook in front of PYTHONPATH. Used by record(), `airlean env`
    and the pytest plugin, so the three record alike."""
    e = dict(base)
    if extents:
        e["PYTHONPATH"] = hook_pythonpath(e.get("PYTHONPATH"))
        e["MTLREC_TORCH_EXTENTS"] = "1"
    # resolved: the recorder finds itself (dladdr) by its real path, and counts a child as
    # recorded only when DYLD_INSERT_LIBRARIES holds that path
    e["DYLD_INSERT_LIBRARIES"] = str(Path(dylib or ensure_built()).resolve())
    resolved_out = Path(out_path).resolve()
    e["MTLREC_OUT"] = str(resolved_out)
    e["MTLREC_SNAPSHOT"] = "1" if snapshot else "0"
    e["MTLREC_AFTER"] = "1" if after else "0"
    e.setdefault("MTLREC_LIBDIR", str(resolved_out.parent / "libs"))
    if snapshot_max is not None:
        e["MTLREC_SNAPSHOT_MAX"] = str(int(snapshot_max))
    if dedupe_n is not None:
        e["MTLREC_DEDUPE_N"] = str(int(dedupe_n))
    if max_bytes:
        e["MTLREC_MAX_BYTES"] = str(int(max_bytes))
    if trace:
        e["MTLREC_TRACE"] = "1"
    if gpu_error_status:
        e["MTLREC_GPU_ERROR_STATUS"] = "1"
    if guard:
        e["MTLREC_GUARD"] = "1"
    if shared_blobs is not None:
        e["MTLREC_BLOB_FILE"] = str(Path(shared_blobs).resolve())
    if blob_codec is not None:
        e["MTLREC_BLOB_CODEC"] = str(blob_codec)
    if blob_level is not None:
        e["MTLREC_BLOB_LEVEL"] = str(int(blob_level))
    e["MTLREC_EVENTS"] = "1" if events else "0"
    return e


def record(cmd: list[str] | str, out_path: str | Path, *, snapshot: bool = True,
           env: dict | None = None, after: bool = False, snapshot_max: int | None = None,
           trace: bool = False, timeout: float | None = None, python: str | None = None,
           cwd: str | None = None, check: bool = True,
           dedupe_n: int | None = None, extents: bool = True,
           events: bool = True, max_bytes: int | None = DEFAULT_MAX_BYTES,
           tee: bool | tuple = False, partial: bool = False,
           api_validation: bool = False, keep_kernels: list[str] | None = None,
           gpu_error_status: bool = False, guard: bool = False, resign_copy: bool = False,
           shared_blobs: str | Path | None = None,
           blob_codec: str | None = None,
           blob_level: int | None = None) -> list[Dispatch]:
    """Run `cmd` (argv list, or Python source text run with `python -c`) under the recorder and
    return the recorded dispatches (also left in `out_path` as JSONL).

    How the program ended is left in `record.last_status` (ProgramStatus). A program that hit
    `timeout` (seconds; None: no limit) raises RecorderError, unless `partial` (and not check):
    then the dispatches recorded until then are returned. With check, a program that failed
    raises RecorderError too. tee: the program's output goes to this process's stdout / stderr
    (or to a pair (out, err) of run_program sinks) as it is written and `record.last_stderr`
    holds only its tail; otherwise `record.last_stdout` and `record.last_stderr` hold all of it.

    max_bytes: snapshot budget of the JSONL and the blob store (default 1 GiB, env
    AIRLEAN_RECORD_MAX_BYTES; None or 0: unlimited). Once they reach it, later dispatches are
    recorded without buffer data (not replayable, still analysed statically), so a long test
    suite cannot fill the disk.

    api_validation: run with Metal's API validation layer (MTL_DEBUG_LAYER=1, also honoured
    from `env` or the environment), its errors logged instead of aborting; the messages that
    name API misuse (apicheck.VALIDATION) go to the meta file as "api-validation" notes. Only
    what the program's stderr still holds is seen (its tail, with tee)."""
    dylib = ensure_built()
    out_path = Path(out_path).resolve()
    out_path.parent.mkdir(mode=0o700, parents=True, exist_ok=True)   # recording folders are private
    for p in files(out_path):
        p.unlink(missing_ok=True)
    if isinstance(cmd, str):
        argv = [python or sys.executable, "-c", cmd]
    else:
        argv = list(cmd)
    ctx = prepare_resigned_copy(argv[0]) if (resign_copy and argv) else contextlib.nullcontext(argv[0])
    with ctx as target_exe:
        argv = [target_exe, *argv[1:]]
        check_interposable(argv[0])

        e = dict(os.environ)
        if env:
            e.update(env)
        e = recorder_env(out_path, e, dylib=dylib, snapshot=snapshot, after=after, snapshot_max=snapshot_max,
                         dedupe_n=dedupe_n, extents=extents, events=events, max_bytes=max_bytes, trace=trace,
                         gpu_error_status=gpu_error_status, guard=guard, shared_blobs=shared_blobs,
                         blob_codec=blob_codec, blob_level=blob_level)
        if api_validation:
            e["MTL_DEBUG_LAYER"] = "1"
        if keep_kernels:
            e["MTLREC_KEEP_KERNELS"] = ",".join(keep_kernels)
        if e.get("MTL_DEBUG_LAYER") == "1":
            e.setdefault("MTL_DEBUG_LAYER_ERROR_MODE", "nslog")
            e.setdefault("MTL_DEBUG_LAYER_WARNING_MODE", "nslog")
        out, err = (tee if isinstance(tee, tuple) else (None, None)) if tee else (io.BytesIO(), io.BytesIO())
        st = run_program(argv, env=e, cwd=cwd, timeout=timeout, out=out, err=err)
    last_stdout, last_stderr = (
        ("", st.stderr_tail) if tee else tuple(f.getvalue().decode(errors="replace") for f in (out, err))
    )
    record.last_stdout, record.last_stderr = last_stdout, last_stderr  # type: ignore[attr-defined]
    record.last_status = st  # type: ignore[attr-defined]
    meta = Path(str(out_path) + ".meta.jsonl")
    if e.get("MTL_DEBUG_LAYER") == "1" and meta.exists():
        _validation_notes(meta, last_stderr)
    if meta.exists() and not st.ok() and not st.timed_out:
        err_part = last_stderr or st.stderr_tail or ""
        out_part = last_stdout or st.stdout_tail or ""
        combined = "\n".join(x for x in (err_part, out_part) if x)
        with _open_append_nofollow(meta) as fh:
            fh.write(json.dumps({
                "phase": "program-exit",
                "returncode": int(st.returncode),
                "stderr_tail": combined[-4000:],
            }) + "\n")
    if not meta.exists() and not st.timed_out:
        raise RecorderError(
            f"recorder did not load in {argv[0]} (no {meta.name}); DYLD_INSERT_LIBRARIES was "
            f"probably stripped (SIP / hardened runtime).\nstderr:\n{st.stderr_tail[-2000:]}")
    if check and not st.ok() or st.timed_out and not partial:
        raise RecorderError(f"recorded command {st.describe()}:\n{st.stderr_tail[-4000:]}")
    return load_jsonl(str(out_path)) if out_path.exists() else []


def load_meta(out_path: str | Path, notes: list | None = None) -> list[dict]:
    """The lines of the recording's meta file (airlean.record.reader.iter_meta)."""
    return list(iter_meta(out_path, notes))


def _validation_notes(meta: Path, stderr: str) -> None:
    """Append Metal API-validation lines from stderr to the recording's meta sidecar."""
    import re
    images = {m.get("pid"): m.get("epoch", 0) for m in iter_meta(meta.with_name(meta.name[:-len(".meta.jsonl")]))
              if m.get("phase") == "start"}
    pat = re.compile(r"\[(\d+):\d+\].*(?:MTLDebug|failed assertion|Validation).*")
    lines = []
    for raw_line in stderr.splitlines():
        if m := pat.search(raw_line):
            pid = int(m.group(1))
            if pid in images:
                lines.append(json.dumps({
                    "phase": "note", "what": "api-validation", "message": raw_line.strip(),
                    "pid": pid, "epoch": images[pid],
                }))
    if lines:
        with _open_append_nofollow(meta) as f:
            f.write("".join(x + "\n" for x in lines))


MARK_SNIPPET = "import ctypes as _c; _c.CDLL(None).mtlrec_mark({label!r}.encode())\n"


def mark_code(label: str) -> str:
    """Python line that, inside a recorded program, marks the current dispatch position."""
    return MARK_SNIPPET.format(label=label)


def marks(out_path: str | Path) -> dict:
    """label -> (pid, epoch, seq): the Dispatch.key() the first dispatch recorded after
    mtlrec_mark(label) gets, in the process image that called it (since_mark)."""
    return {m["label"]: (m.get("pid", 0), m.get("epoch", 0), m["seq"])
            for m in load_meta(out_path) if m.get("phase") == "mark"
            and not str(m.get("label")).startswith("airlean:")}     # the Python hook's own


def since_mark(dispatches: list[Dispatch], mark: tuple) -> list[Dispatch]:
    """The dispatches of the mark's process image recorded after it (mark: a marks() value)."""
    return [d for d in dispatches if d.key()[:2] == mark[:2] and d.seq >= mark[2]]


def load_after(out_path: str | Path, notes: list | None = None) -> dict:
    """Dispatch.key() -> {buffer index -> bytes | None}: buffer contents when the dispatch's
    command buffer completed (requires record(..., after=True); airlean.record.reader.read_after)."""
    return read_after(out_path, notes)


def oracle_buffers(dispatches: list[Dispatch], after: dict) -> dict:
    """Dispatch.key() -> {index -> expected bytes} for buffers whose completed-command-buffer
    contents are a valid oracle for that dispatch alone: the dispatch is the last one in its
    command buffer that binds the same MTLBuffer (so nothing recorded later could have
    overwritten it). Blit writes later in the same command buffer are not tracked per-dispatch."""
    last_binder: dict = {}
    for d in dispatches:
        for b in d.buffers:
            last_binder[(d.pid, d.epoch, d.command_buffer, b.buffer_id)] = d.key()
    res: dict = {}
    for d in dispatches:
        a = after.get(d.key(), {})
        for b in d.buffers:
            if (last_binder.get((d.pid, d.epoch, d.command_buffer, b.buffer_id)) == d.key()
                    and a.get(b.index) is not None):
                res.setdefault(d.key(), {})[b.index] = a[b.index]
    return res


def runnable(d: Dispatch) -> bool:
    """The grid is known and the code is obtainable."""
    return d.dispatch_kind in ("threads", "threadgroups") and bool(d.source or d.library_path)


def replayable(d: Dispatch) -> bool:
    """runnable, and all bound buffers have valid snapshots."""
    return runnable(d) and all(b.exact() for b in list(d.buffers) + list(d.pointer_targets()))


if __name__ == "__main__":
    import argparse
    ap = argparse.ArgumentParser(description="record Metal compute dispatches of a command")
    ap.add_argument("out")
    ap.add_argument("cmd", nargs=argparse.REMAINDER)
    ap.add_argument("--no-snapshot", action="store_true")
    ap.add_argument("--after", action="store_true")
    ap.add_argument("--no-extents", action="store_true", help="do not report PyTorch tensor extents")
    a = ap.parse_args()
    ds = record(a.cmd, a.out, snapshot=not a.no_snapshot, after=a.after, extents=not a.no_extents)
    for d in ds:
        print(d.seq, d.kernel, d.dispatch_kind, d.grid, d.threads_per_threadgroup,
              sum(b.data_valid for b in d.buffers), "/", len(d.buffers))
