"""The former Python AIR front end (airlean.air.ast, parse, tojson), now the reference Lean's
parser is tested against (tests/lean/test_lean_parse.py and the other differential tests), and
`air_file`: the AIR file of a module a test parsed, for the functions that take a path."""
from __future__ import annotations

import atexit
import os
import shutil
import tempfile
from pathlib import Path

_TEXTS: dict = {}       # text -> the file air_file wrote it to


def air_file(module) -> str:
    """The AIR file of a parsed module: the file it was read from, or for a module parsed from
    text, the text written once to a temporary file of this process."""
    if not module.text:
        return module.source_path
    p = _TEXTS.get(module.text)
    if p is None:
        d = Path(tempfile.gettempdir()) / f"airlean-air-{os.getpid()}"
        if not _TEXTS:
            d.mkdir(exist_ok=True)
            atexit.register(shutil.rmtree, d, True)
        p = _TEXTS[module.text] = str(d / f"{len(_TEXTS)}.ll")
        Path(p).write_text(module.text)
    return p
