"""`airlean dev facts`: a facts sheet for a group of BUGS.md rows, from the rows and the runs
that `airlean dev versions` saved. Tested with a fake bug row; no GPU."""
from __future__ import annotations

import json

from airlean import cli
from airlean.cli import formatting as cli_fmt
from airlean.dev import facts, versions

ENV = {"gpu": "Apple M4 Pro", "machine": "arm64", "macos": "27.2", "macos_build": "27C5",
       "metal_compiler": "32023.922", "xcode": "27.0"}


def _ledger(tmp_path, monkeypatch):
    """A BUGS.md with fake row Z1 (its repro saved two runs) and Z2 (no repro)."""
    root = tmp_path / "repo"
    (root / "triage" / "z1-fake").mkdir(parents=True)
    (root / "triage" / "z1-fake" / "repro.py").write_text("")
    (root / "BUGS.md").write_text(
        "## A. Open\n\n| # | Library (versions checked) | What | Status upstream |\n|---|---|---|---|\n"
        "| Z1 | MLX **0.32.5** | `mx.fake_op` reads `a \\| b` past the end (`fake_kernel_f16`) "
        "([triage](triage/z1-fake/)) | no issue found |\n"
        "| Z2 | torch 2.15.0 | `torch.other` is wrong | no issue found |\n")
    monkeypatch.setattr(versions, "REPO", root)
    monkeypatch.setattr(facts, "REPO", root)
    monkeypatch.setenv("AIRLEAN_BUGS_REPO", str(root / "triage"))
    monkeypatch.setattr(versions, "results", lambda *p: tmp_path.joinpath("results", *p))
    monkeypatch.setattr(versions, "bug_rows", lambda path=root / "BUGS.md", f=versions.bug_rows: f(path))
    monkeypatch.setattr(cli, "host_environment", lambda: ENV)
    monkeypatch.setattr(cli_fmt, "host_environment", lambda: ENV)
    runs = {f"/x/out/venvs/{v}": {"venv": f"/x/out/venvs/{v}", "versions": f"mlx {ver}", "exit": code,
                                  "result": res, "reason": "", "date": "2026-12-13",
                                  "output": [f"mlx {ver}", "observed: 3 of 8 rows wrong", "expected: 0 rows wrong",
                                             "REPRODUCED" if code else "NOT REPRODUCED"]}
            for v, ver, code, res in (("mlx0325", "0.32.5", 1, "reproduced"),
                                      ("mlxmain", "0.33.0.dev", 0, "not reproduced"))}
    f = tmp_path / "results" / "versions" / "z1-fake.json"
    f.parent.mkdir(parents=True)
    f.write_text(json.dumps(runs))
    return root


def test_facts_sheet_of_a_fake_row(tmp_path, monkeypatch):
    _ledger(tmp_path, monkeypatch)
    out = tmp_path / "facts" / "z.md"
    assert cli.main(["dev", "facts", "Z1", "Z2", "--out", str(out)]) == 0
    text = out.read_text()
    assert text.startswith("# Facts: Z1, Z2\n") and "- gpu: Apple M4 Pro" in text and "- macos: 27.2" in text
    assert "| Library (versions checked) | MLX **0.32.5** |" in text and "| section | A |" in text
    assert "Names in the row: `a \\| b`, `fake_kernel_f16`, `mx.fake_op`" in text
    assert "Repro: `triage/z1-fake/repro.py`" in text
    assert ("| mlx0325 | mlx 0.32.5 | 2026-12-13 | 1 | reproduced | 3 of 8 rows wrong | 0 rows wrong |" in text)
    assert "| mlxmain | mlx 0.33.0.dev | 2026-12-13 | 0 | not reproduced |" in text
    assert "```text\nmlx 0.32.5\nobserved: 3 of 8 rows wrong" in text
    assert "Triage folder `triage/z1-fake/`: `repro.py`" in text
    assert "Repro: no repro.py, so no saved runs" in text.split("## Z2")[1]
    assert "/x/out" not in text         # venvs by name, no local paths


def test_facts_unknown_id_is_a_usage_error(tmp_path, monkeypatch, capsys):
    _ledger(tmp_path, monkeypatch)
    assert cli.main(["dev", "facts", "Z1", "Z9"]) == 2
    assert "not a BUGS.md id: Z9" in capsys.readouterr().err
