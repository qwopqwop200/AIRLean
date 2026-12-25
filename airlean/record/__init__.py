"""Dispatch recorder: DYLD interposition of Metal (interpose.m) + Python driver (recorder.py)."""
from airlean.record.recorder import (  # noqa: F401
    RecorderError,
    check_interposable,
    ensure_built,
    load_meta,
    record,
    recorder_env,
)
