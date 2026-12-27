"""AIRLean: Apple Metal GPU bug finder and formal verifier in Lean 4 (docs/usage.md)."""
from __future__ import annotations

import importlib
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from .analyze import CONFIRMED as CONFIRMED
    from .analyze import DEFINITE as DEFINITE
    from .analyze import KINDS as KINDS
    from .analyze import SUSPECT as SUSPECT
    from .analyze import Analysis as Analysis
    from .analyze import BufferBinding as BufferBinding
    from .analyze import Capture as Capture
    from .analyze import Dispatch as Dispatch
    from .analyze import Finding as Finding
    from .analyze import NotRecordedError as NotRecordedError
    from .analyze import Options as Options
    from .analyze import capture as capture
    from .analyze import check as check
    from .analyze import load_jsonl as load_jsonl
    from .analyze import run_pipeline as run_pipeline

    __version__: str

_PUBLIC = (
    "Analysis", "BufferBinding", "CONFIRMED", "Capture", "DEFINITE", "Dispatch", "Finding",
    "KINDS", "NotRecordedError", "Options", "SUSPECT", "capture", "check", "load_jsonl",
    "run_pipeline",
)
__all__ = list(_PUBLIC)


def _version() -> str:
    from importlib.metadata import PackageNotFoundError, version
    try:
        return version("airlean")
    except PackageNotFoundError:
        import tomllib
        from pathlib import Path
        try:
            return tomllib.loads((Path(__file__).parents[1] / "pyproject.toml").read_text("utf-8"))["project"]["version"]
        except (OSError, KeyError, tomllib.TOMLDecodeError):
            return "unknown"


def __getattr__(name: str) -> Any:
    if name == "__version__":
        globals()["__version__"] = v = _version()
        return v
    if name in _PUBLIC:
        globals()[name] = v = getattr(importlib.import_module(f"{__name__}.analyze"), name)
        return v
    raise AttributeError(f"module 'airlean' has no attribute {name!r}")


def __dir__() -> list[str]:
    return sorted(set(globals()) | set(_PUBLIC) | {"__version__"})
