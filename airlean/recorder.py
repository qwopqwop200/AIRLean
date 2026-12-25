"""DYLD_INSERT_LIBRARIES Metal dispatch recorder launcher (`airlean/interpose.m` + `airlean/pyhook/`)."""
from __future__ import annotations

import hashlib
import json
import os
import subprocess
import sys
from collections.abc import Iterator
from dataclasses import dataclass
from pathlib import Path

from airlean.analyze import Dispatch, load_jsonl
from airlean.lean import RECORDER_DIR

HERE = Path(__file__).resolve().parent
PYHOOK = HERE / "pyhook"
SRC = HERE / "interpose.m"
_BUILD_FLAGS = (
    "-dynamiclib", "-fobjc-arc", "-O1", "-g", "-Wall", "-Wno-unused-variable",
    "-framework", "Metal", "-framework", "Foundation", "-lz", "-lcompression",
)
DEFAULT_MAX_BYTES = 1 << 30
_PROTECTED = ("/usr/bin/", "/bin/", "/sbin/", "/usr/sbin/", "/usr/libexec/", "/System/")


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
                if isinstance(obj, dict):
                    yield obj
            except ValueError as exc:
                if notes is not None:
                    notes.append(f"{meta.name}:{lineno}: invalid JSON ({exc})")


def load_meta(out_path: str | Path, notes: list | None = None) -> list[dict]:
    return list(iter_meta(out_path, notes))


def dylib_path() -> Path:
    h = hashlib.sha256(SRC.read_bytes() + b"\0" + " ".join(_BUILD_FLAGS).encode()).hexdigest()
    return RECORDER_DIR / f"libmtlrec-{h[:12]}.dylib"


def ensure_built() -> Path:
    dylib = dylib_path()
    if dylib.is_file():
        return dylib
    RECORDER_DIR.mkdir(mode=0o700, parents=True, exist_ok=True)
    tmp = dylib.with_suffix(f".{os.getpid()}.tmp")
    r = subprocess.run(["clang", *_BUILD_FLAGS, "-o", str(tmp), str(SRC)], capture_output=True, text=True)
    if r.returncode != 0 or not tmp.is_file():
        tmp.unlink(missing_ok=True)
        raise RecorderError(f"failed to build recorder dylib:\n{r.stderr[-2000:]}")
    os.replace(tmp, dylib)
    return dylib


def check_interposable(exe: str | Path) -> Path:
    p = Path(exe).resolve()
    if not p.is_file():
        raise RecorderError(f"executable not found: {exe}")
    if str(p).startswith(_PROTECTED):
        raise RecorderError(f"{p} is SIP-protected and strips DYLD_INSERT_LIBRARIES; use a non-system Python")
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
    env = dict(os.environ if base_env is None else base_env)
    for k in (
        "MTLREC_AFTER", "MTLREC_SNAPSHOT_MAX", "MTLREC_TRACE", "MTLREC_DEDUPE_N",
        "MTLREC_MAX_BYTES", "MTLREC_KEEP_KERNELS", "MTLREC_GPU_ERROR_STATUS",
        "MTLREC_GUARD", "MTLREC_BLOB_FILE", "MTLREC_BLOB_CODEC", "MTLREC_BLOB_LEVEL",
        "MTLREC_TORCH_EXTENTS",
    ):
        env.pop(k, None)
    prev_dyld = env.get("DYLD_INSERT_LIBRARIES", "")
    env["DYLD_INSERT_LIBRARIES"] = f"{dylib}:{prev_dyld}" if prev_dyld else str(dylib)
    env["MTLREC_OUT"] = str(Path(out_path).resolve())
    env["MTLREC_SNAPSHOT"] = "1" if snapshot else "0"
    env["MTLREC_EVENTS"] = "1" if events else "0"
    if after:
        env["MTLREC_AFTER"] = "1"
    if snapshot_max is not None:
        env["MTLREC_SNAPSHOT_MAX"] = str(snapshot_max)
    if trace:
        env["MTLREC_TRACE"] = "1"
    if dedupe_n is not None:
        env["MTLREC_DEDUPE_N"] = str(dedupe_n)
    if max_bytes is not None:
        env["MTLREC_MAX_BYTES"] = str(max_bytes)
    if api_validation:
        env["MTL_DEBUG_LAYER"] = "1"
    if keep_kernels:
        env["MTLREC_KEEP_KERNELS"] = ",".join(keep_kernels)
    if gpu_error_status:
        env["MTLREC_GPU_ERROR_STATUS"] = "1"
    if guard:
        env["MTLREC_GUARD"] = "1"
    if shared_blobs:
        env["MTLREC_BLOB_FILE"] = str(Path(shared_blobs).resolve())
    if blob_codec:
        env["MTLREC_BLOB_CODEC"] = blob_codec
    if blob_level is not None:
        env["MTLREC_BLOB_LEVEL"] = str(blob_level)
    if extents:
        env["MTLREC_TORCH_EXTENTS"] = "1"
        prev_pp = env.get("PYTHONPATH", "")
        env["PYTHONPATH"] = f"{PYHOOK}:{prev_pp}" if prev_pp else str(PYHOOK)
    return env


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
    del resign_copy
    out = Path(out_path).resolve()
    out.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
    for p in files(out):
        p.unlink(missing_ok=True)
    argv = [python or sys.executable, "-c", cmd] if isinstance(cmd, str) else list(cmd)
    check_interposable(argv[0])
    run_env = recorder_env(
        out, env, snapshot=snapshot, after=after, snapshot_max=snapshot_max, trace=trace,
        dedupe_n=dedupe_n, extents=extents, events=events, max_bytes=max_bytes,
        api_validation=api_validation, keep_kernels=keep_kernels,
        gpu_error_status=gpu_error_status, guard=guard, shared_blobs=shared_blobs,
        blob_codec=blob_codec, blob_level=blob_level,
    )
    st = ProgramStatus()
    try:
        proc = subprocess.run(argv, cwd=cwd, env=run_env, capture_output=not tee, text=True, timeout=timeout)
        st.returncode = proc.returncode
        st.stderr_tail = (proc.stderr or "")[-4000:] if not tee else ""
        record.last_stdout = proc.stdout or ""  # type: ignore[attr-defined]
        record.last_stderr = proc.stderr or ""  # type: ignore[attr-defined]
    except subprocess.TimeoutExpired as exc:
        st.timed_out = True
        st.returncode = -1
        st.stderr_tail = str(exc)
    record.last_status = st  # type: ignore[attr-defined]
    meta = out.with_name(out.name + ".meta.jsonl")
    if not meta.exists() and not st.timed_out:
        raise RecorderError(f"recorder did not load in {argv[0]} (no {meta.name}); stderr:\n{st.stderr_tail[-2000:]}")
    if (check and not st.ok()) or (st.timed_out and not partial):
        raise RecorderError(f"recorded command {st.describe()}:\n{st.stderr_tail[-4000:]}")
    return load_jsonl(str(out)) if out.exists() else []
