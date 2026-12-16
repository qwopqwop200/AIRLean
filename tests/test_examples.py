"""The programs in examples/ (docs/custom-kernels.md): `airlean check` on
each prints the lines of its .expected file, and exits 1 for a buggy program and 0 for its
fixed twin (`*_fixed.py`). `airlean demo` runs one of them.

An .expected line must appear in one output line; ` ... ` in it stands for any text, so the
volatile parts (AIR line numbers, witness threads) can be left out."""
import importlib.util
import sys

import pytest

from airlean import cli
from airlean.errors import FINDINGS, OK
from airlean.paths import REPO

EXAMPLES = REPO / "examples"


def missing(out: str, expected: str) -> list:
    """The lines of `expected` that no line of `out` matches."""
    def found(want, line):
        i = 0
        for part in want.split(" ... "):
            i = line.find(part, i)
            if i < 0:
                return False
            i += len(part)
        return True
    lines = out.splitlines()
    return [w for w in expected.splitlines() if w.strip() and not any(found(w, x) for x in lines)]


def test_missing_matches_parts_in_order():
    out = "[DEFINITE] oob-read in k [owner] (AIR line 3) thread (1, 0, 0): read of 4 bytes\nno findings"
    assert missing(out, "[DEFINITE] oob-read in k [owner] ... read of 4 bytes\n\nno findings") == []
    assert missing(out, "read of 4 bytes ... [DEFINITE]") == ["read of 4 bytes ... [DEFINITE]"]


@pytest.mark.gpu
@pytest.mark.parametrize("prog", sorted(EXAMPLES.glob("*.py")), ids=lambda p: p.stem)
def test_example(prog, capfd):
    lib = "torch" if prog.stem.startswith("torch") else "mlx"
    if importlib.util.find_spec(lib) is None:
        pytest.skip(f"{lib} is not installed")
    code = cli.main(["check", "-q", "--", sys.executable, str(prog)])
    out = capfd.readouterr().out
    assert missing(out, prog.with_suffix(".expected").read_text()) == [], out
    assert code == (OK if prog.stem.endswith("_fixed") else FINDINGS), out


@pytest.mark.gpu
def test_demo(capfd):
    if importlib.util.find_spec("mlx") is None:
        pytest.skip("mlx is not installed")
    assert cli.main(["demo"]) == FINDINGS
    out = capfd.readouterr().out
    assert missing(out, (EXAMPLES / "mlx_oob.expected").read_text() + "What happened:") == [], out


def test_demo_uses_torch_without_mlx(monkeypatch, capfd):
    real = importlib.util.find_spec
    monkeypatch.setattr(importlib.util, "find_spec", lambda n, *a: {"mlx": None, "torch": True}.get(n, real(n, *a)))
    ran = []
    monkeypatch.setattr(cli, "cmd_check", lambda a: ran.append(a.cmd) or FINDINGS)
    assert cli.main(["demo"]) == FINDINGS
    assert ran == [[sys.executable, str(EXAMPLES / "torch_oob.py")]]
    out = capfd.readouterr().out    # the commands name this interpreter, never a bare `python`
    assert f"check -- {cli.shown_path(sys.executable)} examples/torch_oob_fixed.py" in out
    assert "-- python " not in out


def test_demo_uses_bundled_metal_without_mlx_or_torch(monkeypatch, capfd):
    real = importlib.util.find_spec
    monkeypatch.setattr(importlib.util, "find_spec", lambda n, *a: None if n in ("mlx", "torch") else real(n, *a))
    ran = []
    monkeypatch.setattr(cli, "cmd_check", lambda a: ran.append(a.cmd) or FINDINGS)
    assert cli.main(["demo"]) == FINDINGS
    assert len(ran) == 1 and ran[0][1].endswith("airlean/examples/metal_oob.py")
    out = capfd.readouterr().out
    assert "custom Metal kernel" in out and "metal_oob_fixed.py" in out
