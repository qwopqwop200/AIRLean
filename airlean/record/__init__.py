"""Dispatch recorder: DYLD interposition of Metal (interpose.m) + Python driver (recorder.py)."""
from airlean.record.recorder import (RecorderError, check_interposable, ensure_built,  # noqa: F401
                                       load_after, load_meta, oracle_buffers, record, replayable)
