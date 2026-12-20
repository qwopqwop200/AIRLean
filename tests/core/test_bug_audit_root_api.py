"""Regression tests for root public API bug audit fixes (BUG014-BUG022)."""
from __future__ import annotations

import builtins
import errno
import importlib.metadata
import json
import os
import shutil
import threading
import warnings
from pathlib import Path
from types import SimpleNamespace

import pytest

from airlean import analyze, api, client, dispatch, pytest_plugin
from airlean.dispatch import ContentStore, active_content_store, use_content_store

pytest_plugins = ["pytester"]


@pytest.fixture(autouse=True)
def _clear_outer_xdist_env(monkeypatch):
    for k in ("PYTEST_XDIST_WORKER", "PYTEST_XDIST_WORKER_COUNT", "PYTEST_XDIST_TESTRUNUID"):
        monkeypatch.delenv(k, raising=False)


def _plugin() -> list[str]:
    eps = importlib.metadata.entry_points(group="pytest11")
    return [] if any(e.value == "airlean.pytest_plugin" for e in eps) else ["-p", "airlean.pytest_plugin"]


# --------------------------------------------------------------------------- BUG014


def test_bug014_begin_does_not_emit_premature_rotated_mark(monkeypatch, tmp_path):
    main = str(tmp_path / "main.jsonl")
    rec = tmp_path / "cap.jsonl"
    monkeypatch.setenv("MTLREC_OUT", main)
    monkeypatch.setattr(client, "running", lambda: True)
    marks: list[str] = []
    monkeypatch.setattr(client, "mark", marks.append)
    monkeypatch.setattr(api, "synchronize", lambda: None)

    def fail_rotate(_path: str) -> None:
        raise RuntimeError("rotate failed")

    monkeypatch.setattr(client, "rotate", fail_rotate)
    with pytest.raises(RuntimeError, match="rotate failed"):
        api.begin(rec)
    assert marks == []
    assert os.environ["MTLREC_OUT"] == main


def test_bug014_capture_restores_main_when_post_rotate_synchronize_raises(monkeypatch, tmp_path):
    main = str(tmp_path / "main.jsonl")
    monkeypatch.setenv("MTLREC_OUT", main)
    monkeypatch.setattr(client, "running", lambda: True)
    folder = tmp_path / "api-folder"
    folder.mkdir()
    monkeypatch.setattr(api, "new_folder", lambda _kind: folder)

    rotations: list[str] = []
    sync_calls = 0

    def fake_rotate(path: str) -> None:
        rotations.append(path)

    def fake_sync() -> None:
        nonlocal sync_calls
        sync_calls += 1
        if sync_calls == 2:
            raise RuntimeError("post-rotate sync error")

    monkeypatch.setattr(client, "rotate", fake_rotate)
    monkeypatch.setattr(api, "synchronize", fake_sync)

    with pytest.raises(RuntimeError, match="post-rotate sync error"):
        with api.capture():
            pass

    assert rotations == [str(folder / "capture.jsonl"), main]
    assert os.environ["MTLREC_OUT"] == main
    assert not folder.exists()


def test_bug014_capture_preserves_folder_if_restore_fails_after_post_rotate_error(monkeypatch, tmp_path):
    main = str(tmp_path / "main.jsonl")
    monkeypatch.setenv("MTLREC_OUT", main)
    monkeypatch.setattr(client, "running", lambda: True)
    folder = tmp_path / "api-folder"
    folder.mkdir()
    monkeypatch.setattr(api, "new_folder", lambda _kind: folder)

    sync_calls = 0

    def fake_rotate(path: str) -> None:
        if path == main:
            raise RuntimeError("restore rotate failed")

    def fake_sync() -> None:
        nonlocal sync_calls
        sync_calls += 1
        if sync_calls == 2:
            raise RuntimeError("post-rotate sync error")

    monkeypatch.setattr(client, "rotate", fake_rotate)
    monkeypatch.setattr(api, "synchronize", fake_sync)

    with warnings.catch_warnings(record=True) as caught:
        warnings.simplefilter("always")
        with pytest.raises(RuntimeError, match="post-rotate sync error"):
            with api.capture():
                pass

    assert any("failed to restore main recording" in str(w.message) for w in caught)
    assert os.environ["MTLREC_OUT"] == str(folder / "capture.jsonl")
    assert folder.exists()


# --------------------------------------------------------------------------- BUG015


def test_bug015_capture_body_exception_not_masked_when_move_main_fails(monkeypatch, tmp_path):
    main = str(tmp_path / "main.jsonl")
    monkeypatch.setenv("MTLREC_OUT", main)
    monkeypatch.setattr(client, "running", lambda: True)
    folder = tmp_path / "api-folder"
    folder.mkdir()
    monkeypatch.setattr(api, "new_folder", lambda _kind: folder)
    monkeypatch.setattr(api, "synchronize", lambda: None)

    end_called = []
    monkeypatch.setattr(api, "end", lambda p: end_called.append(p))

    def fake_rotate(path: str) -> None:
        if path == main:
            raise RuntimeError("gpu hung during restore")

    monkeypatch.setattr(client, "rotate", fake_rotate)

    with warnings.catch_warnings(record=True) as caught:
        warnings.simplefilter("always")
        with pytest.raises(ValueError, match="body boom"):
            with api.capture():
                raise ValueError("body boom")

    assert not end_called
    assert any("failed to restore main recording" in str(w.message) for w in caught)
    # Recorder never left folder/capture.jsonl, so folder must not be deleted.
    assert os.environ["MTLREC_OUT"] == str(folder / "capture.jsonl")
    assert folder.exists()


def test_bug015_capture_body_exception_cleans_folder_when_move_main_rotates_before_failing(monkeypatch, tmp_path):
    main = str(tmp_path / "main.jsonl")
    monkeypatch.setenv("MTLREC_OUT", main)
    monkeypatch.setattr(client, "running", lambda: True)
    folder = tmp_path / "api-folder"
    folder.mkdir()
    monkeypatch.setattr(api, "new_folder", lambda _kind: folder)

    monkeypatch.setattr(client, "rotate", lambda _path: None)
    sync_calls = 0

    def fake_sync() -> None:
        nonlocal sync_calls
        sync_calls += 1
        # Calls 1-2: begin(capture.jsonl); call 3: pre-rotate sync in move(main); call 4: post-rotate sync in move(main)
        if sync_calls == 4:
            raise RuntimeError("post-rotate sync failed on restore")

    monkeypatch.setattr(api, "synchronize", fake_sync)

    with warnings.catch_warnings(record=True) as caught:
        warnings.simplefilter("always")
        with pytest.raises(ValueError, match="body boom"):
            with api.capture():
                raise ValueError("body boom")

    assert any("failed to restore main recording" in str(w.message) for w in caught)
    assert os.environ["MTLREC_OUT"] == main
    assert not folder.exists()


def test_bug015_capture_end_exception_not_masked_when_move_main_fails(monkeypatch, tmp_path):
    main = str(tmp_path / "main.jsonl")
    monkeypatch.setenv("MTLREC_OUT", main)
    monkeypatch.setattr(client, "running", lambda: True)
    folder = tmp_path / "api-folder"
    folder.mkdir()
    monkeypatch.setattr(api, "new_folder", lambda _kind: folder)
    monkeypatch.setattr(api, "synchronize", lambda: None)
    monkeypatch.setattr(client, "rotate", lambda _path: None)

    def fail_end(_scratch: Path) -> None:
        raise RuntimeError("end timeout")

    def fail_move(path: str | Path) -> None:
        if str(path) == main:
            raise RuntimeError("move timeout")
        os.environ["MTLREC_OUT"] = str(path)

    monkeypatch.setattr(api, "end", fail_end)
    monkeypatch.setattr(api, "move", fail_move)

    with warnings.catch_warnings(record=True):
        warnings.simplefilter("always")
        with pytest.raises(RuntimeError, match="end timeout"):
            with api.capture():
                pass


def test_bug015_capture_cleans_folder_when_normal_move_main_fails_post_rotate(monkeypatch, tmp_path):
    main = str(tmp_path / "main.jsonl")
    monkeypatch.setenv("MTLREC_OUT", main)
    monkeypatch.setattr(client, "running", lambda: True)
    folder = tmp_path / "api-folder"
    folder.mkdir()
    monkeypatch.setattr(api, "new_folder", lambda _kind: folder)
    monkeypatch.setattr(api, "analyse", lambda _rec, _opts=None: analyze.Analysis())
    monkeypatch.setattr(client, "rotate", lambda _path: None)

    sync_calls = 0

    def fake_sync() -> None:
        nonlocal sync_calls
        sync_calls += 1
        # 1-2: begin; 3-4: end; 5: pre-rotate move(main); 6: post-rotate move(main)
        if sync_calls == 6:
            raise RuntimeError("restore sync2 error")

    monkeypatch.setattr(api, "synchronize", fake_sync)

    with pytest.raises(RuntimeError, match="restore sync2 error"):
        with api.capture():
            pass

    assert os.environ["MTLREC_OUT"] == main
    assert not folder.exists()


# --------------------------------------------------------------------------- BUG016


def test_bug016_pytest_runtest_call_restores_main_when_begin_fails_post_rotate(pytester, monkeypatch, tmp_path):
    main = str(tmp_path / "main.jsonl")
    monkeypatch.setattr(client, "running", lambda: True)
    monkeypatch.setenv("MTLREC_OUT", main)

    created_recs: list[Path] = []
    moved_to: list[str] = []

    def bad_begin(rec: Path) -> str:
        rec.write_text("{}\n")
        created_recs.append(rec)
        os.environ["MTLREC_OUT"] = str(rec)
        raise RuntimeError("post-rotate sync failure")

    def fake_move(path: str | Path) -> None:
        moved_to.append(str(path))
        os.environ["MTLREC_OUT"] = str(path)

    monkeypatch.setattr(api, "begin", bad_begin)
    monkeypatch.setattr(api, "move", fake_move)

    pytester.makepyfile("import pytest\n\n@pytest.mark.airlean\ndef test_one():\n    pass\n")
    r = pytester.runpytest(*_plugin())
    assert r.ret != 0
    assert moved_to == [main]
    assert os.environ["MTLREC_OUT"] == main
    assert created_recs and not created_recs[0].exists()


def test_bug016_pytest_runtest_call_preserves_rec_and_original_error_if_restore_fails(pytester, monkeypatch, tmp_path):
    main = str(tmp_path / "main.jsonl")
    rec_folder = tmp_path / "pytest-folder"
    rec_folder.mkdir()
    monkeypatch.setattr(client, "running", lambda: True)
    monkeypatch.setenv("MTLREC_OUT", main)
    monkeypatch.setattr(api, "new_folder", lambda _kind: rec_folder)

    created_recs: list[Path] = []

    def bad_begin(rec: Path) -> str:
        rec.write_text("{}\n")
        created_recs.append(rec)
        os.environ["MTLREC_OUT"] = str(rec)
        raise RuntimeError("original post-rotate failure")

    def fail_move(_path: str | Path) -> None:
        raise RuntimeError("restore also failed")

    monkeypatch.setattr(api, "begin", bad_begin)
    monkeypatch.setattr(api, "move", fail_move)

    pytester.makepyfile(
        "import pytest\n\n"
        "@pytest.mark.airlean\n"
        "def test_one():\n"
        "    pass\n\n"
        "def test_check_rec_still_exists():\n"
        "    import os\n"
        "    from pathlib import Path\n"
        "    assert Path(os.environ['MTLREC_OUT']).exists()\n"
    )
    r = pytester.runpytest(*_plugin())
    out = r.stdout.str()
    assert "original post-rotate failure" in out
    assert "restore also failed" not in out
    # test_check_rec_still_exists passed, proving active rec was not unlinked when restore failed.
    r.assert_outcomes(failed=1, passed=1)
    assert created_recs


# --------------------------------------------------------------------------- BUG017


def test_bug017_finish_move_failure_preserves_test_failure_and_summary(pytester, monkeypatch, tmp_path):
    sess = tmp_path / "sess"
    sess.mkdir()
    main_file = sess / "idle.jsonl"
    main_file.write_text("idle-content\n")

    monkeypatch.setattr(client, "running", lambda: True)
    monkeypatch.setenv("MTLREC_OUT", str(main_file))
    monkeypatch.setenv(pytest_plugin.REEXEC, str(sess))

    created_recs: list[Path] = []

    def fake_begin(rec: Path) -> str:
        rec.write_text("recorded\n")
        created_recs.append(rec)
        os.environ["MTLREC_OUT"] = str(rec)
        return str(main_file)

    def fail_end(_scratch: Path) -> None:
        raise RuntimeError("gpu timeout on end")

    def fail_move(_path: str | Path) -> None:
        raise RuntimeError("gpu timeout on move")

    monkeypatch.setattr(api, "begin", fake_begin)
    monkeypatch.setattr(api, "end", fail_end)
    monkeypatch.setattr(api, "move", fail_move)

    pytester.makepyfile(
        "import pytest\n\n"
        "@pytest.mark.airlean\n"
        "def test_fails_itself():\n"
        "    assert False, 'own test failure'\n\n"
        "@pytest.mark.airlean\n"
        "def test_passes_body():\n"
        "    pass\n"
    )
    r = pytester.runpytest(*_plugin(), "--airlean-keep")
    r.assert_outcomes(failed=2)
    out = r.stdout.str()
    assert "own test failure" in out
    assert "gpu timeout on end" in out
    assert "gpu timeout on move" in out
    assert "2 test(s) checked" in out
    # Old idle.jsonl was not deleted before failed move when api.end failed, and active recs remain intact.
    assert main_file.exists()
    assert len(created_recs) == 2 and all(p.exists() for p in created_recs)


def test_bug017_finish_move_failure_after_successful_analyse_surfaces_error(pytester, monkeypatch, tmp_path):
    main = str(tmp_path / "main.jsonl")
    json_out = tmp_path / "report.json"
    monkeypatch.setattr(client, "running", lambda: True)
    monkeypatch.setenv("MTLREC_OUT", main)

    def fake_begin(rec: Path) -> str:
        rec.write_text("rec\n")
        os.environ["MTLREC_OUT"] = str(rec)
        return main

    def fake_end(scratch: Path) -> None:
        scratch.write_text("scratch\n")
        os.environ["MTLREC_OUT"] = str(scratch)

    def fail_move(_path: str | Path) -> None:
        raise RuntimeError("restore boom")

    monkeypatch.setattr(api, "begin", fake_begin)
    monkeypatch.setattr(api, "end", fake_end)
    monkeypatch.setattr(api, "move", fail_move)
    monkeypatch.setattr(api, "analyse", lambda _rec, options=None: analyze.Analysis())

    pytester.makepyfile("import pytest\n\n@pytest.mark.airlean\ndef test_ok():\n    pass\n")
    r = pytester.runpytest(*_plugin(), "--airlean-json", str(json_out))
    r.assert_outcomes(failed=1)
    out = r.stdout.str()
    assert "AIRLean could not restore the main recording: RuntimeError: restore boom" in out
    assert "1 test(s) checked" in out
    doc = json.loads(json_out.read_text(encoding="utf-8"))
    assert doc["exit_code"] == 4
    assert any("restore boom" in n for n in doc["notes"])


# --------------------------------------------------------------------------- BUG018


def test_bug018_use_content_store_overlapping_threads_do_not_corrupt_active_store(monkeypatch, tmp_path):
    monkeypatch.delenv("AIRLEAN_CONTENT_STORE", raising=False)
    dir_a = tmp_path / "store_a"
    dir_b = tmp_path / "store_b"
    store_a = ContentStore(dir_a)
    store_b = ContentStore(dir_b)

    a_entered = threading.Event()
    b_entered = threading.Event()
    a_exited = threading.Event()
    errors: list[BaseException] = []
    observed: dict[str, ContentStore] = {}

    def worker_a() -> None:
        try:
            with use_content_store(store_a):
                a_entered.set()
                assert b_entered.wait(timeout=5)
                observed["a_while_b_active"] = active_content_store()
            shutil.rmtree(dir_a)
            a_exited.set()
        except BaseException as exc:  # noqa: BLE001
            errors.append(exc)
            a_entered.set()
            a_exited.set()

    def worker_b() -> None:
        try:
            assert a_entered.wait(timeout=5)
            with use_content_store(store_b):
                b_entered.set()
                assert a_exited.wait(timeout=5)
                observed["b_after_a_exit"] = active_content_store()
                assert os.environ.get("AIRLEAN_CONTENT_STORE") == str(dir_b)
            shutil.rmtree(dir_b)
        except BaseException as exc:  # noqa: BLE001
            errors.append(exc)
            b_entered.set()

    ta = threading.Thread(target=worker_a)
    tb = threading.Thread(target=worker_b)
    ta.start()
    tb.start()
    ta.join(timeout=10)
    tb.join(timeout=10)

    assert not errors
    assert observed["a_while_b_active"] is store_a
    assert observed["b_after_a_exit"] is store_b
    assert "AIRLEAN_CONTENT_STORE" not in os.environ
    # Subsequent active_content_store() must not return deleted store_a or store_b.
    cur = active_content_store()
    assert cur is not store_a and cur is not store_b
    assert cur.root.is_dir()
    ref = cur.put(b"fresh-bytes")
    assert ref.get() == b"fresh-bytes"


def test_bug018_use_content_store_preserves_preexisting_env_across_overlapping_threads(monkeypatch, tmp_path):
    pre = tmp_path / "preexisting"
    pre.mkdir()
    monkeypatch.setenv("AIRLEAN_CONTENT_STORE", str(pre))
    store_a = ContentStore(tmp_path / "sa")
    store_b = ContentStore(tmp_path / "sb")

    a_entered = threading.Event()
    b_entered = threading.Event()
    a_exited = threading.Event()

    def worker_a() -> None:
        with use_content_store(store_a):
            a_entered.set()
            b_entered.wait(timeout=5)
        a_exited.set()

    def worker_b() -> None:
        a_entered.wait(timeout=5)
        with use_content_store(store_b):
            b_entered.set()
            a_exited.wait(timeout=5)

    ta = threading.Thread(target=worker_a)
    tb = threading.Thread(target=worker_b)
    ta.start()
    tb.start()
    ta.join(timeout=10)
    tb.join(timeout=10)

    assert os.environ.get("AIRLEAN_CONTENT_STORE") == str(pre)
    assert active_content_store().root == pre


# --------------------------------------------------------------------------- BUG019


def test_bug019_content_store_put_and_put_blob_clean_tmp_on_errors(monkeypatch, tmp_path):
    store = ContentStore(tmp_path / "cstore")

    def fail_replace(_src, _dst):
        raise OSError(errno.ENOSPC, "No space left on device")

    monkeypatch.setattr(os, "replace", fail_replace)

    with pytest.raises(OSError, match="No space left"):
        store.put(b"some payload bytes")
    assert list(store.root.glob(".*.tmp")) == []

    class _FakeBlob:
        src = ("pack", ("blobs", 1), b"\x01" * 16)
        lo = 0
        n = 10

        def __len__(self) -> int:
            return 10

        def get(self) -> bytes:
            return b"0123456789"

    with pytest.raises(OSError, match="No space left"):
        store.put_blob(_FakeBlob())
    assert list(store.root.glob(".*.tmp")) == []

    # Write-time BaseException (e.g. KeyboardInterrupt) also removes the partial .tmp file.
    real_open = builtins.open

    class _FailingWriter:
        def __init__(self, fh):
            self._fh = fh

        def __enter__(self):
            return self

        def __exit__(self, exc_type, exc, tb):
            self._fh.close()
            return False

        def write(self, _data):
            raise KeyboardInterrupt("interrupted mid-write")

    def failing_open(file, mode="r", *args, **kwargs):
        fh = real_open(file, mode, *args, **kwargs)
        if "wb" in mode and str(file).endswith(".tmp"):
            return _FailingWriter(fh)
        return fh

    monkeypatch.setattr(builtins, "open", failing_open)
    with pytest.raises(KeyboardInterrupt, match="interrupted mid-write"):
        store.put(b"another payload")
    assert list(store.root.glob(".*.tmp")) == []
    assert dispatch.stored  # sanity import check


# --------------------------------------------------------------------------- BUG020


def test_bug020_extent_validates_uint64_bounds(monkeypatch):
    calls: list[tuple[str, tuple[int, ...]]] = []

    fake_lib = SimpleNamespace(
        mtlrec_extent_range=lambda a, o, n: calls.append(("start", (a, o, n))),
        mtlrec_extent_range_end=lambda a, o: calls.append(("end", (a, o))),
    )
    monkeypatch.setattr(client, "_lib", lambda: fake_lib)

    limit = 1 << 64
    bad_cases = [
        (-1, 0, 16),
        (limit, 0, 16),
        (0x1000, -1, 16),
        (0x1000, limit, 16),
        (0x1000, 0, -1),
        (0x1000, 0, limit),
        (0x1000, limit - 8, 8),
        (0x1000, limit - 1, 1),
    ]
    for addr, offset, nbytes in bad_cases:
        with pytest.raises(ValueError, match="extent"):
            with client.extent(addr, offset, nbytes):
                pass
    assert calls == []

    with client.extent(1, 0, limit - 1):
        pass
    with client.extent(limit - 1, limit - 1, 0):
        pass
    assert calls == [
        ("start", (1, 0, limit - 1)),
        ("end", (1, 0)),
        ("start", (limit - 1, limit - 1, 0)),
        ("end", (limit - 1, limit - 1)),
    ]


# --------------------------------------------------------------------------- BUG021


def test_bug021_restart_converts_recorder_env_error_and_removes_folder(monkeypatch, tmp_path):
    from airlean.record import recorder

    created: list[Path] = []

    def fake_new_folder(_kind: str) -> Path:
        p = tmp_path / "pytest-restart"
        p.mkdir()
        created.append(p)
        return p

    monkeypatch.delenv(pytest_plugin.REEXEC, raising=False)
    monkeypatch.setattr(api, "new_folder", fake_new_folder)
    monkeypatch.setattr(recorder, "check_interposable", lambda _exe: None)

    def fail_env(*_args, **_kwargs):
        raise recorder.RecorderError("compiler missing")

    monkeypatch.setattr(recorder, "recorder_env", fail_env)

    cfg = SimpleNamespace(option=SimpleNamespace(numprocesses=None))
    with pytest.raises(pytest.UsageError, match="compiler missing"):
        pytest_plugin._restart(cfg)
    assert created and not created[0].exists()


def test_bug021_restart_removes_folder_on_execve_failure(monkeypatch, tmp_path):
    from airlean.record import recorder

    created: list[Path] = []

    def fake_new_folder(_kind: str) -> Path:
        p = tmp_path / "pytest-execve"
        p.mkdir()
        created.append(p)
        return p

    monkeypatch.delenv(pytest_plugin.REEXEC, raising=False)
    monkeypatch.setattr(api, "new_folder", fake_new_folder)
    monkeypatch.setattr(recorder, "check_interposable", lambda _exe: None)
    monkeypatch.setattr(recorder, "recorder_env", lambda *_args, **_kwargs: {})
    monkeypatch.setattr(os, "chdir", lambda _d: None)

    def fail_execve(*_args, **_kwargs):
        raise OSError("execve failed")

    monkeypatch.setattr(os, "execve", fail_execve)

    cfg = SimpleNamespace(
        option=SimpleNamespace(numprocesses=None),
        pluginmanager=SimpleNamespace(getplugin=lambda _n: None),
        invocation_params=SimpleNamespace(dir=tmp_path, args=[]),
    )
    with pytest.raises(OSError, match="execve failed"):
        pytest_plugin._restart(cfg)
    assert created and not created[0].exists()


# --------------------------------------------------------------------------- BUG022


def test_bug022_invalid_suppress_file_fails_fast_before_restart(pytester, monkeypatch, tmp_path):
    restarts: list[object] = []
    monkeypatch.setattr(pytest_plugin, "_restart", lambda cfg: restarts.append(cfg))

    pytester.makepyfile("def test_a():\n    pass\n")

    missing = tmp_path / "does_not_exist.toml"
    r1 = pytester.runpytest(*_plugin(), "--airlean", "--airlean-suppress", str(missing))
    assert r1.ret == pytest.ExitCode.USAGE_ERROR
    assert "--airlean-suppress" in r1.stderr.str()
    assert not restarts

    malformed = tmp_path / "bad.toml"
    malformed.write_text("[[suppress]\nnot valid toml\n", encoding="utf-8")
    r2 = pytester.runpytest(*_plugin(), "--airlean", "--airlean-suppress", str(malformed))
    assert r2.ret == pytest.ExitCode.USAGE_ERROR
    assert "--airlean-suppress" in r2.stderr.str()
    assert not restarts


def test_bug022_expired_suppress_rule_warns_once_without_zero_match_spam(pytester, monkeypatch, tmp_path):
    sup = tmp_path / "suppress.toml"
    sup.write_text(
        '[[suppress]]\n'
        'kind = "oob-read"\n'
        'kernel = "k_old"\n'
        'expires = 2020-01-01\n'
        'reason = "old temporary waiver"\n'
        '\n'
        '[[suppress]]\n'
        'kind = "race"\n'
        'kernel = "k_other"\n'
        'reason = "active rule for another test"\n',
        encoding="utf-8",
    )

    monkeypatch.setattr(client, "running", lambda: True)
    monkeypatch.setenv("MTLREC_OUT", str(tmp_path / "main.jsonl"))
    for name in ("begin", "end", "move"):
        monkeypatch.setattr(api, name, lambda _p: None)
    monkeypatch.setattr(api, "analyse", lambda _rec, options=None: analyze.Analysis())

    pytester.makepyfile(
        "import pytest\n\n"
        "@pytest.mark.airlean\n"
        "def test_1():\n"
        "    pass\n\n"
        "@pytest.mark.airlean\n"
        "def test_2():\n"
        "    pass\n"
    )
    r = pytester.runpytest(*_plugin(), "--airlean-suppress", str(sup))
    r.assert_outcomes(passed=2)
    out = r.stdout.str()
    assert out.count("suppression rule expired (2020-01-01)") == 1
    assert "old temporary waiver" in out
    assert "matched 0 findings" not in out


def test_bug022_xdist_controller_deduplicates_expired_suppress_warnings(tmp_path):
    sess = tmp_path / "sess"
    sess.mkdir()
    warn = "suppression rule expired (2020-01-01): suppress.toml rule 1 (old waiver)"
    for wid, nid in (("gw0", "test_a.py::test_1"), ("gw1", "test_b.py::test_2")):
        (sess / f"summary-{wid}.jsonl").write_text(
            json.dumps({
                "worker": wid, "nodeid": nid, "error": "",
                "confirmed": 0, "definite": 0, "suspect": 0, "launches": 1, "full": 1,
                "notes": [], "test_s": 0.05, "analyse_s": 0.10,
                "suppress_warnings": [warn],
            }) + "\n",
            encoding="utf-8",
        )

    lines: list[str] = []
    tr = SimpleNamespace(section=lambda title: lines.append(f"[{title}]"), write_line=lines.append)
    st = pytest_plugin._State(
        folder=sess, main=str(sess / "idle.jsonl"), owned=True,
        fail_on=frozenset({"confirmed", "definite"}), keep=False,
        worker_id=None, session_dir=sess,
    )
    cfg = SimpleNamespace(stash={pytest_plugin.STATE: st})
    pytest_plugin.pytest_terminal_summary(tr, cfg)
    out = "\n".join(lines)
    assert out.count(warn) == 1
