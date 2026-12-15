"""Recorder dylib cache (airlean/record/recorder.py ensure_built), GPU-free: a fake build.sh
stands in for clang, so these tests check the path keying, the temp-file-and-rename build and
the stale cleanup, not the compiler. Also the recorded program's PYTHONPATH (the pyhook)."""
from __future__ import annotations

import os
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor

import pytest

from airlean.record import recorder

# slow enough that parallel callers overlap; copies the source so the output depends on it
FAKE_BUILD = 'sleep 0.3\n[ -s "$(dirname "$0")/fail" ] && exit 1\ncat "$(dirname "$0")/interpose.m" > "$1"\n'


@pytest.fixture
def fake(tmp_path, monkeypatch):
    src = tmp_path / "src"
    src.mkdir()
    (src / "interpose.m").write_text("v1")
    (src / "build.sh").write_text(FAKE_BUILD)
    cache = tmp_path / "cache"
    monkeypatch.setattr(recorder, "SRC", src / "interpose.m")
    monkeypatch.setattr(recorder, "BUILD_SH", src / "build.sh")
    monkeypatch.setattr(recorder, "RECORDER_DIR", cache)
    monkeypatch.setattr(recorder, "_built", None)
    return src, cache


def test_parallel_builds_on_empty_cache(fake):
    src, cache = fake
    with ThreadPoolExecutor(4) as ex:
        paths = list(ex.map(lambda _: recorder.ensure_built(), range(4)))
    assert len(set(paths)) == 1
    assert paths[0].parent == cache and paths[0].name.startswith("libmtlrec-")
    assert paths[0].read_text() == "v1"
    assert [p.name for p in cache.iterdir()] == [paths[0].name]    # no temporary files left


def test_source_change_gives_new_path(fake):
    src, cache = fake
    first = recorder.dylib_path()
    (src / "interpose.m").write_text("v2")
    assert recorder.dylib_path() != first
    (src / "interpose.m").write_text("v1")
    (src / "build.sh").write_text(FAKE_BUILD + "# other flags\n")
    assert recorder.dylib_path() != first


def test_existing_dylib_is_reused(fake):
    src, cache = fake
    cache.mkdir()
    dylib = recorder.dylib_path()
    dylib.write_text("prebuilt")
    assert recorder.ensure_built() == dylib and dylib.read_text() == "prebuilt"


def test_failed_build_leaves_nothing(fake):
    src, cache = fake
    (src / "fail").write_text("1")
    with pytest.raises(recorder.RecorderError):
        recorder.ensure_built()
    assert list(cache.iterdir()) == []


def test_stale_dylibs_removed_after_build(fake):
    src, cache = fake
    cache.mkdir()
    old = time.time() - 2 * recorder.STALE_SECONDS
    stale, stale_dsym, fresh = (cache / "libmtlrec-000000000000.dylib", cache / "libmtlrec-000000000000.dylib.dSYM",
                                cache / "libmtlrec-111111111111.dylib")
    stale.write_text("old")
    stale_dsym.mkdir()
    fresh.write_text("in use by another worktree")
    for p in (stale, stale_dsym):
        os.utime(p, (old, old))
    dylib = recorder.ensure_built()
    assert sorted(p.name for p in cache.iterdir()) == sorted([dylib.name, fresh.name])


# --------------------------------------------------------------------------- pyhook

def test_hook_pythonpath_adds_only_the_pyhook():
    hook = str(recorder.PYHOOK)
    assert recorder.hook_pythonpath(None) == recorder.hook_pythonpath("") == hook
    assert recorder.hook_pythonpath(f"a{os.pathsep}b") == os.pathsep.join([hook, "a", "b"])
    for f in recorder.PYHOOK.glob("*.py"):      # self-contained: runs in the recorded program
        assert "import airlean" not in f.read_text() and "from airlean" not in f.read_text(), f


def test_hook_runs_program_with_shadowing_modules(tmp_path):
    """The program's own `airlean`, `dispatch` and `pipeline` modules win, and the hook still
    runs after `import torch` (a stub torch here: extents report themselves disabled)."""
    (tmp_path / "airlean").mkdir()
    (tmp_path / "airlean" / "__init__.py").write_text("MINE = 'mine'\n")
    (tmp_path / "dispatch.py").write_text("X = 1\n")
    (tmp_path / "pipeline.py").write_text("X = 2\n")
    (tmp_path / "torch").mkdir()
    (tmp_path / "torch" / "__init__.py").write_text("")
    env = dict(os.environ, PYTHONPATH=recorder.hook_pythonpath(None), MTLREC_TORCH_EXTENTS="1")
    p = subprocess.run([sys.executable, "-c", "import sys, torch, airlean, dispatch, pipeline\n"
                        "print(airlean.MINE, dispatch.X, pipeline.X, 'airlean.record' in sys.modules)"],
                       cwd=tmp_path, env=env, capture_output=True, text=True, timeout=60)
    assert p.returncode == 0, p.stderr
    # no airlean.record grafted onto the program's own package (the old hook imported it)
    assert p.stdout.split() == ["mine", "1", "2", "False"]
    assert "[mtlrec] torch extents disabled: ModuleNotFoundError: No module named 'torch.utils'" in p.stderr


def test_hook_keeps_the_path_changes_of_the_sitecustomize_it_shadows(tmp_path):
    """The program's own sitecustomize runs, and what it adds to sys.path stays (one that
    appended another venv's site-packages lost it, so `import torch` failed when recorded)."""
    (tmp_path / "site").mkdir()
    (tmp_path / "site" / "sitecustomize.py").write_text(
        f"import sys\nsys.path.append({str(tmp_path / 'extra')!r})\n")
    (tmp_path / "extra").mkdir()
    (tmp_path / "extra" / "extramod.py").write_text("X = 3\n")
    env = dict(os.environ, PYTHONPATH=recorder.hook_pythonpath(str(tmp_path / "site")))
    p = subprocess.run([sys.executable, "-c", "import sys, extramod\n"
                        f"print(extramod.X, sys.path.count({str(recorder.PYHOOK)!r}))"],
                       cwd=tmp_path, env=env, capture_output=True, text=True, timeout=60)
    assert p.returncode == 0, p.stderr
    assert p.stdout.split() == ["3", "1"]
