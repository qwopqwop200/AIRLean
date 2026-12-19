#!/usr/bin/env python3
"""Re-run the repro script of every CONFIRMED record of a fuzz findings file in several venvs.

  python scripts/fuzz_versions.py out/results/fuzz/findings_mlx.jsonl out/venvs/mlx0325 .venv/bin/python

Each argument after the findings file is a venv folder or its bin/python. A repro path in the file
may be absolute or relative to the current folder, the findings file's folder or the checkout.
Runs go through `airlean dev versions` (one at a time, in a temporary folder). A run counts as
reproduced only when the script exits 1 and printed REPRODUCED, and as not reproduced only when it
exits 0 and printed NOT REPRODUCED: an uncaught exception also exits 1.

Writes versions_<basename>.json next to the findings file: {finding id: {venv: result}}.
"""
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from airlean.paths import REPO  # noqa: E402
from airlean.tools import versions  # noqa: E402


def venv_of(arg: str) -> Path:
    p = Path(arg)
    return p.parent.parent if p.name.startswith("python") else p


def find(rp: str, base: Path):
    for root in (Path.cwd(), base, REPO):
        if (root / rp).is_file():
            return (root / rp).resolve()
    return None


def result(r: dict) -> str:
    lines = [ln.strip() for ln in r["output"]]
    if r["exit"] == 1 and "REPRODUCED" in lines:
        return "reproduced"
    if r["exit"] == 0 and "NOT REPRODUCED" in lines:
        return "not reproduced"
    return f"error: {r['result']}: " + " | ".join(lines[-2:])[-200:]


def main(argv) -> int:
    if len(argv) < 2:
        print(__doc__, file=sys.stderr)
        return 2
    fpath = Path(argv[0]).resolve()
    vs = versions.venvs([venv_of(a) for a in argv[1:]])
    res = {}
    for line in fpath.read_text().splitlines():
        r = json.loads(line) if line.strip() else {}
        rp = r.get("repro")
        if r.get("tier") != "confirmed" or not isinstance(rp, str) or not rp.endswith(".py"):
            continue
        path = find(rp, fpath.parent)
        if path is None:
            print(r["id"], "repro not found:", rp, flush=True)
            continue
        res[r["id"]] = {}
        for v in vs:
            run = versions.run(path, v, 600)
            res[r["id"]][v.name] = f"{run['versions']}: {result(run)}"
            print(r["id"], v.name, res[r["id"]][v.name], flush=True)
    out = fpath.parent / ("versions_" + fpath.name.replace(".jsonl", ".json"))
    out.write_text(json.dumps(res, indent=1))
    print("wrote", out)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
