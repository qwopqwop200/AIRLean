"""Output and cache paths for the thin AIRLean Python boundary."""
from __future__ import annotations

import os
from pathlib import Path

_PKG = Path(__file__).resolve().parent
REPO = _PKG.parent
CHECKOUT = (REPO / "pyproject.toml").is_file() and (REPO / "lean" / "lakefile.toml").is_file()


def _default_out() -> Path:
    if env := os.environ.get("AIRLEAN_OUT"):
        return Path(env).expanduser().resolve()
    if CHECKOUT:
        return (REPO / "out").resolve()
    return (Path.home() / "Library" / "Caches" / "airlean").resolve()


OUT = _default_out()
CACHE = OUT / "cache"
RECORDINGS = OUT / "recordings"
RECORDER_DIR = CACHE / "record"


def recordings(*parts: str) -> Path:
    return (_default_out() / "recordings").joinpath(*parts)


def cache(*parts: str) -> Path:
    return (_default_out() / "cache").joinpath(*parts)
