"""The out/cache size cap: least recently used files of the rebuildable
caches go first, a file used within the last hour stays, air/ is never touched, and the trim
runs at most once a day. GPU-free."""
import os
import time

import pytest

from airlean import paths
from airlean.paths import trim_cache     # the real one: conftest stubs paths.trim_cache

MiB = 2 ** 20


def _file(root, rel, mib, age_h):
    p = root / rel
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_bytes(b"\0" * (mib * MiB))
    t = time.time() - age_h * 3600
    os.utime(p, (t, t))
    return p


def test_least_recently_used_go_first(monkeypatch, tmp_path):
    monkeypatch.setattr(paths, "CACHE", tmp_path)
    old = _file(tmp_path, "compile/a.ll", 3, age_h=50)
    mid = _file(tmp_path, "gpu/b.metallib", 3, age_h=30)
    new = _file(tmp_path, "jit/c.ll", 3, age_h=2)
    hot = _file(tmp_path, "metallib_ll/d.ll", 3, age_h=0.1)     # used within the hour
    air = _file(tmp_path, "air/mlx-head/ll/e.ll", 9, age_h=100)  # built by setup: never evicted
    os.utime(mid, (time.time() - 1 * 3600, mid.stat().st_mtime))  # read an hour ago: recent use

    assert trim_cache(7 * MiB) == 6 * MiB                        # 12 MiB evictable, cap 7
    assert [p.exists() for p in (old, mid, new, hot, air)] == [False, True, False, True, True]
    assert trim_cache(0, force=True) == 0                        # 0: no cap
    assert trim_cache(1 * MiB) == 0                              # stamp: once a day
    assert trim_cache(1 * MiB, force=True) == 3 * MiB            # the hot file stays
    assert [p.exists() for p in (mid, hot, air)] == [False, True, True]


def test_cap_from_the_environment(monkeypatch):
    monkeypatch.delenv(paths.CACHE_MAX_ENV, raising=False)
    assert paths.cache_cap() == 5 * 2 ** 30
    monkeypatch.setenv(paths.CACHE_MAX_ENV, "0.5")
    assert paths.cache_cap() == 2 ** 29
    monkeypatch.setenv(paths.CACHE_MAX_ENV, "lots")
    with pytest.raises(ValueError, match="AIRLEAN_CACHE_MAX_GB='lots' is not a number"):
        paths.cache_cap()


def test_clean_lists_then_deletes(monkeypatch, tmp_path, capsys):
    """`airlean clean`: a dry run by default; --yes deletes recordings and caches, results only
    when asked, and --older-than keeps what is newer. A broken link is an entry like any other."""
    from airlean.tools import clean
    for name in ("RECORDINGS", "CACHE", "RESULTS"):
        monkeypatch.setattr(clean, name, tmp_path / name.lower())
    monkeypatch.setattr(clean, "OUT", tmp_path)
    old = _file(tmp_path, "recordings/check/old/old.jsonl", 1, 72)
    _file(tmp_path, "recordings/check/new.jsonl", 1, 0)
    _file(tmp_path, "cache/gpu/x.metallib", 1, 72)
    _file(tmp_path, "results/check/f.json", 1, 72)
    gone = tmp_path / "recordings" / "gone"
    gone.symlink_to(tmp_path / "nowhere")
    os.utime(gone, (old.stat().st_mtime,) * 2, follow_symlinks=False)
    assert clean.run() == 0
    assert "would delete" in capsys.readouterr().out and old.exists()
    assert clean.run(older_than=1, yes=True) == 0
    assert not old.exists() and not (tmp_path / "cache" / "gpu").exists() and not gone.is_symlink()
    assert (tmp_path / "recordings/check/new.jsonl").exists() and (tmp_path / "results/check/f.json").exists()
