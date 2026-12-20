"""Tests for extending `airlean dev hunt` to tinygrad, ggml/llama.cpp, git-commit bisect, and target-harness diff."""
from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest

from airlean import cli
from airlean.cli import formatting as cli_fmt
from airlean.dev import versions
from airlean.hunt import builds as B
from airlean.hunt import diff as D
from airlean.hunt import report, schedule, store
from airlean.hunt import verify as V

HOSTENV = {"macos_build": "27C5", "metal_compiler": "32023.922", "airlean_commit": "abc"}


@pytest.fixture
def hunt_env(tmp_path, monkeypatch):
    monkeypatch.setattr(B, "ROOT", tmp_path / "hunt")
    monkeypatch.setattr(cli, "host_environment", lambda: HOSTENV)
    monkeypatch.setattr(cli_fmt, "host_environment", lambda: HOSTENV)
    monkeypatch.setattr(versions, "results", lambda *p: tmp_path.joinpath("results", *p))
    monkeypatch.setattr(store, "results", lambda *p: tmp_path.joinpath("results", *p))
    monkeypatch.setattr(D, "results", lambda *p: tmp_path.joinpath("results", *p))
    monkeypatch.setattr(report, "results", lambda *p: tmp_path.joinpath("results", *p))
    monkeypatch.setenv("AIRLEAN_GPU_LOCK", str(tmp_path / "gpu.lock"))
    monkeypatch.setattr(V, "wait_idle", lambda timeout=0: 0.5)
    monkeypatch.setattr(D, "wait_idle", lambda timeout=0: 0.5)
    return tmp_path


def _script(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")
    path.chmod(0o755)


def test_tinygrad_and_ggml_resolve_requirements_and_local_native_fetch(hunt_env: Path):
    assert B.resolve("tinygrad", "0.14.0") == ("release", "0.14.0")
    assert B.resolve("tinygrad", "deadbeef") == ("commit", "deadbeef")
    assert B.requirements("tinygrad", "release", "0.14.0") == ["tinygrad==0.14.0", "numpy"]
    assert "tinygrad @ git+https://github.com/tinygrad/tinygrad@deadbeef" in B.requirements(
        "tinygrad", "commit", "deadbeef"
    )
    assert B.resolve("ggml", "b13115") == ("release", "b13115")
    assert B.resolve("ggml", "latest") == ("release", "latest")

    # Register a local ggml build directory and verify native integrity checking
    local_ggml = hunt_env / "llama-b13115"
    _script(local_ggml / "build" / "bin" / "llama-completion", "#!/bin/sh\necho ok\n")
    _script(local_ggml / "build" / "bin" / "test-backend-ops", "#!/bin/sh\necho ok\n")
    b, new = B.fetch("ggml", str(local_ggml))
    assert new and b["lib"] == "ggml" and b["kind"] == "native"
    assert B.intact(b)
    # Tampering with a copied binary fails intact()
    (B.venv(b) / "bin" / "test-backend-ops").write_text("#!/bin/sh\necho tampered\n", encoding="utf-8")
    assert not B.intact(b)


def test_git_commit_bisect_over_local_repo(hunt_env: Path, capsys):
    repo = hunt_env / "mlx-repo"
    repo.mkdir()
    git_env = {
        "GIT_AUTHOR_NAME": "Test",
        "GIT_AUTHOR_EMAIL": "test@example.com",
        "GIT_COMMITTER_NAME": "Test",
        "GIT_COMMITTER_EMAIL": "test@example.com",
        "PATH": "/usr/bin:/bin:/opt/homebrew/bin",
    }
    subprocess.run(["git", "-C", str(repo), "init", "-q"], check=True, env=git_env, timeout=120)
    commits: list[str] = []
    for i in range(6):
        (repo / "ver.txt").write_text(f"{i}\n", encoding="utf-8")
        subprocess.run(["git", "-C", str(repo), "add", "ver.txt"], check=True, env=git_env, timeout=120)
        subprocess.run(["git", "-C", str(repo), "commit", "-q", "-m", f"c{i}"], check=True, env=git_env, timeout=120)
        sha = subprocess.run(["git", "-C", str(repo), "rev-parse", "HEAD"], check=True,
                             capture_output=True, text=True, env=git_env, timeout=120).stdout.strip()
        commits.append(sha)

    assert B.git_commits(repo, commits[0], commits[-1]) == commits

    # Commit index: 0,1,2 -> clean (0); 3 -> cannot tell (2); 4,5 -> reproduced (1)
    idx_of = {sha: i for i, sha in enumerate(commits)}

    def fake_builder(sha: str) -> dict:
        idx = idx_of[sha]
        bid = f"mlx-0.0-{sha[:12]}"
        v = B.ROOT / bid
        _script(v / "bin" / "python", f'#!/bin/sh\nCOMMIT_IDX={idx} exec "{sys.executable}" "$@"\n')
        d = v / "lib" / "python3.12" / "site-packages" / "mlx-0.0.dist-info"
        d.mkdir(parents=True, exist_ok=True)
        (d / "RECORD").write_text("mlx/__init__.py,sha256=x,1\n", encoding="utf-8")
        m = {"id": bid, "lib": "mlx", "version": "0.0", "commit": sha, "channel": "commit",
             "records": B.records(v), "metallibs": {}, "created": "2026-12-18T00:00:00"}
        (v / "manifest.json").write_text(json.dumps(m), encoding="utf-8")
        return m

    repro = hunt_env / "r" / "repro.py"
    _script(
        repro,
        "import os, sys\ni = int(os.environ['COMMIT_IDX'])\nsys.exit(2 if i == 3 else 1 if i >= 4 else 0)\n",
    )
    rc = V.bisect(str(repro), "mlx", commits[0], commits[-1], repo=repo, builder=fake_builder)
    assert rc == 0
    out = capsys.readouterr().out
    assert f"last commit like {commits[0][:12]}: {commits[2][:12]}" in out
    assert f"first commit like {commits[-1][:12]}: {commits[4][:12]}" in out
    assert commits[3][:12] in out


def test_target_harness_diff_for_ggml_and_tinygrad(hunt_env: Path, capsys):
    # 1. ggml native build diff via fake test-backend-ops binaries
    g_old = hunt_env / "ggml-old"
    g_new = hunt_env / "ggml-new"
    _script(g_old / "bin" / "test-backend-ops", "#!/bin/sh\necho 'MUL_MAT(type_a=f32): OK'\nexit 0\n")
    _script(g_new / "bin" / "test-backend-ops", "#!/bin/sh\necho 'MUL_MAT(type_a=f32): FAIL'\nexit 1\n")

    assert D.diff_target("ggml", str(g_old), str(g_new), only="tbo_mul_mat") == 0
    rep = json.loads((hunt_env / "results" / "hunt" / "target-diff-ggml-ggml-old-ggml-new.json").read_text())
    assert rep["changes"]["tbo_mul_mat"]["kind"] == D.VALUE_REGRESSION

    # 2. tinygrad target diff via custom runner hook
    v_old = hunt_env / "tg-old"
    v_new = hunt_env / "tg-new"
    _script(v_old / "bin" / "python", f'#!/bin/sh\nexec "{sys.executable}" "$@"\n')
    _script(v_new / "bin" / "python", f'#!/bin/sh\nexec "{sys.executable}" "$@"\n')

    def fake_runner(target, bpath, out_dir, **kw):
        if bpath == v_old:
            return {
                "dtype=bfloat16/kind=un/op=floor": {"key": "k1", "kind": "", "cls": "", "error": None},
                "dtype=float32/kind=matmul/op=matmul": {"key": "k2", "kind": "value", "cls": "", "error": None},
            }
        return {
            "dtype=bfloat16/kind=un/op=floor": {"key": "k1", "kind": "", "cls": "internal", "error": "compile fail"},
            "dtype=float32/kind=matmul/op=matmul": {"key": "k2", "kind": "", "cls": "", "error": None},
        }

    assert D.diff_target("tinygrad", str(v_old), str(v_new), runner=fake_runner) == 0
    rep2 = json.loads((hunt_env / "results" / "hunt" / "target-diff-tinygrad-tg-old-tg-new.json").read_text())
    assert rep2["changes"]["dtype=bfloat16/kind=un/op=floor"]["kind"] == D.LOAD_FAILURE
    assert rep2["changes"]["dtype=float32/kind=matmul/op=matmul"]["kind"] == D.IMPROVED


def test_schedule_dry_run_and_cli_parsing(hunt_env: Path, capsys):
    assert schedule.run(["mlx", "tinygrad", "ggml"], dry_run=True) == 0
    out = capsys.readouterr().out
    assert "[dry-run] mlx latest" in out
    assert "[dry-run] tinygrad latest: fetch -> verify -> target-diff" in out
    assert "[dry-run] ggml latest: fetch -> verify -> target-diff" in out

    # CLI parser accepts new libraries and flags
    p = cli.build_parser()
    a1 = p.parse_args(["dev", "hunt", "run", "--libs", "mlx", "tinygrad", "ggml", "--dry-run"])
    assert a1.libs == ["mlx", "tinygrad", "ggml"] and a1.dry_run is True
    a2 = p.parse_args(["dev", "hunt", "bisect", "repro.py", "abc1234", "def5678", "--lib", "mlx", "--repo", "/tmp/mlx"])
    assert a2.lib == "mlx" and a2.repo == "/tmp/mlx"
    a3 = p.parse_args(["dev", "hunt", "diff", "old", "new", "--target", "tinygrad", "--only", "op=floor"])
    assert a3.target == "tinygrad" and a3.only == "op=floor"
