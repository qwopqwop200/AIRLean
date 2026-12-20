"""Per-bug data kept outside the registries: one folder per bug.

Most known bugs live inline in their registries (bench cases in ``bench.py``, fuzz signatures in
``fuzz/triage.py``, ...). A bug can instead keep all of its code-level material in one folder,
``<root>/<ID>/`` (``ID`` as in BUGS.md, e.g. ``N11``), with one optional file per kind:

    bench.py          CASES = [...]        bench cases (``airlean.dev.bench``): (after, Case) pairs, each case
                                           put after the case id ``after`` ("" = first); optional
                                           ATTRS, VENVS, LIBVER entries
    bench_results.jsonl                    the committed bench run's result lines of those cases
    bench_venvs/                           package lists of the venvs those VENVS entries name
    fuzz_known.py     KNOWN = (...)        fuzz known-bug signatures (``airlean.fuzz.triage``), and
                                           KERNEL, ROW_KNOWN: (position in the table, entry) pairs;
                                           KERNEL_BINDINGS: (id, bindings) pairs
    fuzz_ops.py       OPS = {...}          extra fuzz ops or recipes, keyed by registry name
                                           (``"large.MLX_TESTS"``: (position, name, function))
    repro_candidates.py CANDIDATES = (...) ``airlean dev repro candidates`` entries (position, name, lib, ...)
    lean_fuzz.txt[.gz]                     fuzzcheck request lines (tests/lean/test_lean_fuzz.py)
    ggml_known.py     KNOWN = [...]        ggml audit known bugs (``KnownSig``, ``pos`` keeps the order)
    model_known.py    KNOWN = [...]        (target, finding) pairs of ``airlean.targets.models``
    known_bugs.json   [...]                known-bug label entries (Lean's KnownBug.ofJson)
    golden/ gate/     snapshot cases
    tests/            pytest files for this bug (collected by tests/conftest.py when pytest runs its default paths)

Roots, in order: ``bugdb/`` of the checkout, then the private root named by
``AIRLEAN_PRIVATE_BUGS`` (default: ``upstream/bugdb`` of the checkout, when it exists). The
private root holds bugs that are not yet reported upstream; publishing one is moving its folder
into ``bugdb/``, with no registry edit.
"""
from __future__ import annotations

import importlib.util
import json
import os
from pathlib import Path
from types import ModuleType

from airlean.paths import REPO

PUBLIC = REPO / "bugdb"


def private_root() -> Path | None:
    env = os.environ.get("AIRLEAN_PRIVATE_BUGS")
    if env is not None:
        return Path(env) if env else None
    p = REPO / "upstream" / "bugdb"
    return p if p.is_dir() else None


def roots() -> list[Path]:
    out = [PUBLIC]
    p = private_root()
    if p is not None and p.resolve() != PUBLIC.resolve():
        out.append(p)
    return [r for r in out if r.is_dir()]


def folders() -> list[Path]:
    """Bug folders of every root, public first, each root sorted by id."""
    return [d for r in roots() for d in sorted(r.iterdir(), key=lambda p: p.name)
            if d.is_dir() and not d.name.startswith((".", "_"))]


def has_private() -> bool:
    p = private_root()
    return p is not None and p.is_dir() and any(p.iterdir())


def _module(path: Path) -> ModuleType:
    name = f"airlean_bugdb_{path.parent.name}_{path.stem}".replace("-", "_")
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def modules(kind: str) -> list[tuple[str, ModuleType]]:
    """(bug id, module) for every folder with ``<kind>.py``."""
    return [(d.name, _module(d / f"{kind}.py")) for d in folders() if (d / f"{kind}.py").is_file()]


def items(kind: str, attr: str) -> list:
    """Concatenation of ``<kind>.py``'s ``attr`` over every folder, in folder order."""
    out: list = []
    for _, mod in modules(kind):
        out.extend(getattr(mod, attr))
    return out


def json_items(name: str) -> list:
    """Concatenation of the JSON lists ``<folder>/<name>`` over every folder."""
    out: list = []
    for d in folders():
        f = d / name
        if f.is_file():
            out.extend(json.loads(f.read_text()))
    return out


def public_json_items(name: str) -> list:
    """Concatenation of ``<folder>/<name>`` over public ``bugdb/`` folders only."""
    if not PUBLIC.is_dir():
        return []
    out: list = []
    for d in sorted(PUBLIC.iterdir(), key=lambda p: p.name):
        if d.is_dir() and not d.name.startswith((".", "_")):
            f = d / name
            if f.is_file():
                out.extend(json.loads(f.read_text()))
    return out


def paths(sub: str) -> list[Path]:
    """Every ``<folder>/<sub>`` that exists (a file or a directory)."""
    return [d / sub for d in folders() if (d / sub).exists()]
