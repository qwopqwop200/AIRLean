"""AIRLean: a bug finder for Apple Metal GPU compute kernels (docs/usage.md)."""
from __future__ import annotations

from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from .analyze import Analysis as Analysis
    from .analyze import Options as Options
    from .analyze import run_pipeline as run_pipeline
    from .api import Capture as Capture
    from .api import NotRecordedError as NotRecordedError
    from .api import capture as capture
    from .api import check as check
    from .dispatch import CONFIRMED as CONFIRMED
    from .dispatch import DEFINITE as DEFINITE
    from .dispatch import KINDS as KINDS
    from .dispatch import SUSPECT as SUSPECT
    from .dispatch import BufferBinding as BufferBinding
    from .dispatch import Dispatch as Dispatch
    from .dispatch import Finding as Finding
    from .dispatch import load_jsonl as load_jsonl

    __version__: str


def _version() -> str:
    """The installed package's version; in a checkout that is not installed, pyproject.toml's."""
    from importlib.metadata import PackageNotFoundError, version
    try:
        return version("airlean")
    except PackageNotFoundError:
        import tomllib
        from pathlib import Path
        try:
            with open(Path(__file__).parent.parent / "pyproject.toml", "rb") as fh:
                return tomllib.load(fh)["project"]["version"]
        except (OSError, KeyError, tomllib.TOMLDecodeError):
            return "unknown"


# The public API (docs/api.md): name -> module it lives in. Imported on first use, so that
# `import airlean` stays cheap (interpreter workers import it). Also public: the other names of
# docs/api.md's table, such as airlean.client's functions and airlean.record.recorder.record
# (which cannot be a name here: airlean.record is a package). The API is frozen: tests/contracts/
# api-v1.json holds its signatures (docs/compat.md#stability).
_PUBLIC = {
    "check": "api", "capture": "api", "Capture": "api", "NotRecordedError": "api",
    "run_pipeline": "analyze", "Options": "analyze", "Analysis": "analyze",
    "load_jsonl": "dispatch", "Dispatch": "dispatch", "BufferBinding": "dispatch", "Finding": "dispatch",
    "KINDS": "dispatch", "CONFIRMED": "dispatch", "DEFINITE": "dispatch", "SUSPECT": "dispatch",
}
__all__ = [
    "Analysis",
    "BufferBinding",
    "CONFIRMED",
    "Capture",
    "DEFINITE",
    "Dispatch",
    "Finding",
    "KINDS",
    "NotRecordedError",
    "Options",
    "SUSPECT",
    "capture",
    "check",
    "load_jsonl",
    "run_pipeline",
]


def __getattr__(name: str) -> Any:
    if name == "__version__":       # computed on first use: interpreter workers never need it
        global __version__
        __version__ = _version()
        return __version__
    if name in _PUBLIC:
        import importlib
        value = getattr(importlib.import_module(f"{__name__}.{_PUBLIC[name]}"), name)
        globals()[name] = value
        return value
    raise AttributeError(f"module 'airlean' has no attribute {name!r}")


def __dir__() -> list[str]:
    return sorted(set(globals()) | set(_PUBLIC) | {"__version__"})
