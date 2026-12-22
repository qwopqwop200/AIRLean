"""Is a GPU-visible MLX bug still present in MLX HEAD's kernels? (`airlean dev upstream-check`)

Records a Python snippet with the installed MLX, then replays the whole dispatch chain on the GPU
twice: once with the AIR of the installed version and once with HEAD's AIR (same host-side
launches). Reports, per dispatch, whether HEAD's kernel produced different output bytes.
Only meaningful when HEAD's kernel has the same signature (otherwise reported as 'n/a').
Needs both AIR builds: `airlean setup --mlx-air <installed version> --mlx-air head`.

Recording: out/recordings/upstream/<snippet>.jsonl;  report: out/results/upstream/<snippet>.txt
"""
from __future__ import annotations

import subprocess
import sys
from pathlib import Path

from airlean.errors import ToolError, UsageError
from airlean.paths import mlx_air_dir, recordings, results


def _mlx_version(python: str | None) -> str:
    py = python or sys.executable
    p = subprocess.run([py, "-c", "import mlx.core as mx; print(mx.__version__)"],
                       capture_output=True, text=True, timeout=60)
    if p.returncode != 0 or not p.stdout.strip():
        detail = (p.stderr or p.stdout or f"exit {p.returncode}").strip()[-300:]
        raise ToolError(f"could not query mlx.core.__version__ from {py}: {detail}")
    return p.stdout.strip().splitlines()[-1]


def _sig(idx, kernel):
    p = idx.find(kernel)
    if p is None:
        return None
    from airlean.lean import airinfo
    return tuple((a["kind"], a["location_index"], a["type_name"]) for a in airinfo.kernel(p, kernel)["args"])


def run(snippet: str, *, head_air: str | None = None, python: str | None = None) -> int:
    from airlean.engine.pipeline import AirIndex
    from airlean.gpu.check import check_dispatches
    from airlean.record.recorder import record

    mlx_ver = _mlx_version(python)
    old_dir = mlx_air_dir(mlx_ver)
    head_dir = Path(head_air) if head_air else mlx_air_dir("head")
    if head_air and not head_dir.is_dir():
        raise UsageError(f"--head-air {head_air}: not a directory")
    for d in (old_dir, head_dir):
        if not d.is_dir():
            raise ToolError(f"AIR directory {d} missing; run `airlean setup --mlx-air "
                            f"{mlx_ver} --mlx-air head`")
    old, head = AirIndex([old_dir]), AirIndex([head_dir])
    stem = Path(snippet).stem
    rec = recordings("upstream", stem + ".jsonl")
    ds = record([python or sys.executable, snippet], rec, snapshot=True, check=False)
    ds = [d for d in ds if d.library_path and "mlx.metallib" in str(d.library_path)]
    res = {}
    for tag, idx in (("old", old), ("head", head)):
        def cf(d, idx=idx):
            p = idx.find(d.kernel)
            return str(p) if p else None
        res[tag] = {r.dispatch.key(): r for r in check_dispatches(ds, keep_outputs=True, validate=False,
                                                              dedupe=False, code_for=cf)}
    changed, lines = [], []
    for d in sorted(ds, key=lambda x: x.key()):
        so, sh = _sig(old, d.kernel), _sig(head, d.kernel)
        ro, rh = res["old"][d.key()], res["head"][d.key()]
        if so != sh:
            st = "n/a (signature changed at HEAD)" if sh else "n/a (kernel absent at HEAD)"
        elif ro.status != "ok" or rh.status != "ok":
            st = f"replay {ro.status}/{rh.status}"
        else:
            diff = [i for i in ro.outputs if ro.outputs[i] != rh.outputs.get(i)]
            st = f"HEAD output differs in buffer(s) {diff}" if diff else "same output"
            if diff:
                changed.append(d.kernel)
        lines.append(f"{d.seq:4d} {d.kernel[:60]:60s} {st}")
    verdict = ("kernel behaviour changed at HEAD for " + ", ".join(sorted(set(changed))) if changed
               else "no kernel output changes at HEAD (bug, if any, is still present or is host-side)")
    lines.append("VERDICT: " + verdict)
    print("\n".join(lines))
    out = results("upstream", stem + ".txt")
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text("\n".join(lines) + "\n")
    print(f"report: {out}")
    return 0
