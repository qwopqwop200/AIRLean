"""DYLD_INSERT_LIBRARIES Metal dispatch recorder launcher (`airlean/interpose/` + `airlean/pyhook/`)."""
from __future__ import annotations

import hashlib
import os
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
from contextlib import suppress
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from airlean.analyze import Dispatch, load_jsonl
from airlean.lean import RECORDER_DIR

HERE = Path(__file__).resolve().parent
PYHOOK, SRC_DIR = HERE / "pyhook", HERE / "interpose"
SRCS = tuple(sorted(SRC_DIR.glob("*.m")))
HEADERS = tuple(sorted(SRC_DIR.glob("*.h")))
_BUILD_FLAGS = (
    "-dynamiclib", "-fobjc-arc", "-fvisibility=hidden", "-O1", "-g", "-Wall", "-Wno-unused-variable",
    "-framework", "Metal", "-framework", "Foundation", "-lz", "-lcompression",
)
DEFAULT_MAX_BYTES = 1 << 30
_BUILD_LOCK = threading.Lock()
_DATA_VOLUME = "/system/volumes/data/"
_PROTECTED = ("/usr/bin/", "/bin/", "/sbin/", "/usr/sbin/", "/usr/libexec/", "/system/", "/library/apple/")
_SF_RESTRICTED = 0x00080000
_CLEAR_VARS = (
    "MTLREC_AFTER", "MTLREC_SNAPSHOT_MAX", "MTLREC_TRACE", "MTLREC_DEDUPE_N", "MTLREC_MAX_BYTES",
    "MTLREC_KEEP_KERNELS", "MTLREC_GPU_ERROR_STATUS", "MTLREC_GUARD", "MTLREC_BLOB_FILE",
    "MTLREC_BLOB_CODEC", "MTLREC_BLOB_LEVEL", "MTLREC_TORCH_EXTENTS",
)


class RecorderError(RuntimeError):
    pass


@dataclass
class ProgramStatus:
    returncode: int = 0
    timed_out: bool = False
    stderr_tail: str = ""

    def ok(self) -> bool:
        return self.returncode == 0 and not self.timed_out

    def describe(self) -> str:
        return "timed out" if self.timed_out else f"exited with status {self.returncode}"


def files(out_path: str | Path) -> tuple[Path, ...]:
    p = Path(out_path)
    return (
        p,
        *(
            p.with_name(p.name + s)
            for s in (
                ".meta.jsonl", ".after.jsonl", ".gpu.jsonl", ".blobs",
                ".events.jsonl", ".rotate-target", ".perf.jsonl",
            )
        ),
    )


def dylib_path() -> Path:
    h = hashlib.sha256()
    for p in sorted(SRC_DIR.glob("*.[hm]")):
        h.update(p.name.encode("utf-8") + b"\0" + p.read_bytes() + b"\0")
    h.update(" ".join(_BUILD_FLAGS).encode() + b"\0install_name=@rpath")
    return RECORDER_DIR / f"libmtlrec-{h.hexdigest()[:12]}.dylib"


def ensure_built(force: bool = False) -> Path:
    dylib = dylib_path()
    if not force and dylib.is_file():
        return dylib
    with _BUILD_LOCK:
        if not force and dylib.is_file():
            return dylib
        RECORDER_DIR.mkdir(mode=0o700, parents=True, exist_ok=True)
        fd, tmp_name = tempfile.mkstemp(prefix=f"{dylib.stem}.", suffix=".tmp", dir=RECORDER_DIR)
        os.close(fd)
        tmp = Path(tmp_name)
        try:
            cmd = [
                "clang", *_BUILD_FLAGS, f"-I{SRC_DIR}", f"-Wl,-install_name,@rpath/{dylib.name}",
                "-o", str(tmp), *(str(p) for p in SRCS),
            ]
            if (r := subprocess.run(cmd, capture_output=True, text=True)).returncode != 0 or not tmp.is_file():
                raise RecorderError(f"failed to build recorder dylib:\n{r.stderr[-2000:]}")
            os.replace(tmp, dylib)
            return dylib
        finally:
            tmp.unlink(missing_ok=True)
            shutil.rmtree(tmp.with_name(tmp.name + ".dSYM"), ignore_errors=True)


def _is_sip_protected(p: Path) -> bool:
    low = str(p).lower()
    if (low := ("/" + low.removeprefix(_DATA_VOLUME)) if low.startswith(_DATA_VOLUME) else low).startswith(_PROTECTED):
        return True
    with suppress(OSError):
        return bool(getattr(p.stat(), "st_flags", 0) & _SF_RESTRICTED)
    return False


def check_interposable(exe: str | Path, *, cwd: str | Path | None = None, env: dict[str, str] | None = None) -> Path:
    raw, base = str(exe), Path(cwd) if cwd is not None else Path.cwd()
    if os.sep not in raw and (os.altsep is None or os.altsep not in raw):
        p = next((c.resolve() for e in os.get_exec_path(os.environ if env is None else env)
                  if (c := ((base / e) if e else base) / raw).is_file() and os.access(c, os.X_OK)), None)
    else:
        p = ((base / raw) if cwd is not None and not Path(raw).is_absolute() else Path(raw)).resolve()
    if p is None or not p.is_file():
        raise RecorderError(f"executable not found: {exe}")
    if _is_sip_protected(p):
        raise RecorderError(f"{p} is SIP-protected and strips DYLD_INSERT_LIBRARIES; use a non-system Python")
    with suppress(OSError), p.open("rb") as fh:
        if (head := fh.read(512)).startswith(b"#!"):
            if parts := head[2:].split(b"\n", 1)[0].strip().decode("utf-8", "surrogateescape").split():
                ip = Path(parts[0])
                interp = ((base / ip) if cwd is not None and not ip.is_absolute() else ip).resolve()
                if interp.is_file() and _is_sip_protected(interp):
                    raise RecorderError(
                        f"{p} uses SIP-protected interpreter {interp} which strips DYLD_INSERT_LIBRARIES; "
                        "invoke a non-system interpreter directly"
                    )
    return p


def recorder_env(
    out_path: str | Path,
    base_env: dict[str, str] | None = None,
    *,
    snapshot: bool = True,
    after: bool = False,
    snapshot_max: int | None = None,
    trace: bool = False,
    dedupe_n: int | None = None,
    extents: bool = True,
    events: bool = True,
    max_bytes: int | None = DEFAULT_MAX_BYTES,
    api_validation: bool = False,
    keep_kernels: list[str] | None = None,
    gpu_error_status: bool = False,
    guard: bool = False,
    shared_blobs: str | Path | None = None,
    blob_codec: str | None = None,
    blob_level: int | None = None,
) -> dict[str, str]:
    dylib = ensure_built()
    env = {k: v for k, v in (os.environ if base_env is None else base_env).items() if k not in _CLEAR_VARS}
    dylib_res = str(dylib.resolve())
    prev = [
        x for x in env.get("DYLD_INSERT_LIBRARIES", "").split(":")
        if x and x != dylib_res and not (Path(x).name.startswith("libmtlrec") and Path(x).name.endswith(".dylib"))
    ]
    env["DYLD_INSERT_LIBRARIES"] = ":".join([dylib_res, *prev])
    env["MTLREC_OUT"] = str(Path(out_path).resolve())
    env["MTLREC_SNAPSHOT"] = "1" if snapshot else "0"
    env["MTLREC_EVENTS"] = "1" if events else "0"
    optional = {
        "MTLREC_AFTER": "1" if after else None,
        "MTLREC_SNAPSHOT_MAX": None if snapshot_max is None else str(snapshot_max),
        "MTLREC_TRACE": "1" if trace else None,
        "MTLREC_DEDUPE_N": None if dedupe_n is None else str(dedupe_n),
        "MTLREC_MAX_BYTES": None if max_bytes is None else str(max_bytes),
        "MTL_DEBUG_LAYER": "1" if api_validation else None,
        "MTLREC_KEEP_KERNELS": ",".join(keep_kernels) if keep_kernels else None,
        "MTLREC_GPU_ERROR_STATUS": "1" if gpu_error_status else None,
        "MTLREC_GUARD": "1" if guard else None,
        "MTLREC_BLOB_FILE": str(Path(shared_blobs).resolve()) if shared_blobs else None,
        "MTLREC_BLOB_CODEC": blob_codec or None,
        "MTLREC_BLOB_LEVEL": None if blob_level is None else str(blob_level),
    }
    env.update({k: v for k, v in optional.items() if v is not None})
    if env.get("MTL_DEBUG_LAYER") == "1":
        env.setdefault("MTL_DEBUG_LAYER_ERROR_MODE", "nslog")
        env.setdefault("MTL_DEBUG_LAYER_WARNING_MODE", "nslog")
    if extents:
        env["MTLREC_TORCH_EXTENTS"] = "1"
        env["PYTHONPATH"] = f"{PYHOOK}:{env['PYTHONPATH']}" if env.get("PYTHONPATH") else str(PYHOOK)
    return env


def _sink(s: Any) -> tuple[Any, Any]:
    if s is None or isinstance(s, int):
        return s, None
    with suppress(OSError, ValueError):
        if callable(fn := getattr(s, "fileno", None)):
            fn()
            return s, None
    return subprocess.PIPE, s


def _terminate_pg(proc: subprocess.Popen[bytes]) -> tuple[bytes | None, bytes | None]:
    with suppress(OSError):
        os.killpg(proc.pid, signal.SIGTERM)
    try:
        return proc.communicate(timeout=2.0)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except OSError:
            proc.kill()
        return proc.communicate()


def record(
    cmd: list[str] | str,
    out_path: str | Path,
    *,
    snapshot: bool = True,
    env: dict | None = None,
    after: bool = False,
    snapshot_max: int | None = None,
    trace: bool = False,
    timeout: float | None = None,
    python: str | None = None,
    cwd: str | None = None,
    check: bool = True,
    dedupe_n: int | None = None,
    extents: bool = True,
    events: bool = True,
    max_bytes: int | None = DEFAULT_MAX_BYTES,
    tee: bool | tuple = False,
    partial: bool = False,
    api_validation: bool = False,
    keep_kernels: list[str] | None = None,
    gpu_error_status: bool = False,
    guard: bool = False,
    resign_copy: bool = False,
    shared_blobs: str | Path | None = None,
    blob_codec: str | None = None,
    blob_level: int | None = None,
) -> list[Dispatch]:
    """Run `cmd` under `DYLD_INSERT_LIBRARIES=libmtlrec.dylib` and return recorded `Dispatch`es."""
    if resign_copy:
        raise ValueError("resign_copy=True is not supported in AIRLean v2.0.0")
    out = Path(out_path).resolve()
    out.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
    for p in files(out):
        p.unlink(missing_ok=True)
    argv = [python or sys.executable, "-c", cmd] if isinstance(cmd, str) else list(cmd)
    check_interposable(argv[0], cwd=cwd, env=env)
    run_env = recorder_env(
        out, env, snapshot=snapshot, after=after, snapshot_max=snapshot_max, trace=trace,
        dedupe_n=dedupe_n, extents=extents, events=events, max_bytes=max_bytes,
        api_validation=api_validation, keep_kernels=keep_kernels, gpu_error_status=gpu_error_status,
        guard=guard, shared_blobs=shared_blobs, blob_codec=blob_codec, blob_level=blob_level,
    )
    if isinstance(tee, tuple) and len(tee) == 2:
        (out_arg, out_sink), (err_arg, err_sink) = _sink(tee[0]), _sink(tee[1])
    else:
        arg = None if tee else subprocess.PIPE
        out_arg, out_sink, err_arg, err_sink = arg, None, arg, None
    st, exc_msg = ProgramStatus(), ""
    proc = subprocess.Popen(argv, cwd=cwd, env=run_env, stdout=out_arg, stderr=err_arg, start_new_session=True)
    try:
        raw_out, raw_err = proc.communicate(timeout=timeout)
        st.returncode = proc.returncode
    except subprocess.TimeoutExpired as exc:
        out_b2, err_b2 = _terminate_pg(proc)
        raw_out = (exc.stdout if isinstance(exc.stdout, bytes) else b"") + (out_b2 or b"")
        raw_err = (exc.stderr if isinstance(exc.stderr, bytes) else b"") + (err_b2 or b"")
        st.timed_out, st.returncode, exc_msg = True, -1, str(exc)
    except BaseException:
        _terminate_pg(proc)
        raise
    out_s, err_s = (raw_out or b"").decode("utf-8", "replace"), (raw_err or b"").decode("utf-8", "replace")
    for sink, raw_b, txt in ((out_sink, raw_out, out_s), (err_sink, raw_err, err_s)):
        if sink is not None and raw_b:
            try:
                sink.write(raw_b)
            except TypeError:
                sink.write(txt)
    tail = err_s[-4000:]
    st.stderr_tail = (tail or exc_msg) if st.timed_out else (tail if err_arg is subprocess.PIPE else "")
    record.last_stdout, record.last_stderr, record.last_status = out_s, err_s, st  # type: ignore[attr-defined]
    meta = out.with_name(out.name + ".meta.jsonl")
    if not meta.exists() and not st.timed_out:
        raise RecorderError(f"recorder did not load in {argv[0]} (no {meta.name}); stderr:\n{st.stderr_tail[-2000:]}")
    if (st.timed_out and not partial) or (not st.timed_out and check and not st.ok()):
        raise RecorderError(f"recorded command {st.describe()}:\n{st.stderr_tail[-4000:]}")
    return load_jsonl(str(out)) if out.exists() else []
