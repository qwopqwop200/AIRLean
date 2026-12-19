from airlean.engine import bugdb


def test_roots_public_then_private(tmp_path, monkeypatch):
    (tmp_path / "Z9").mkdir()
    (tmp_path / "Z9" / "bench.py").write_text("CASES = ['z']\n")
    (tmp_path / "Z9" / "known_bugs.json").write_text('[{"id": "Z9"}]')
    (tmp_path / "Z9" / "golden").mkdir()
    monkeypatch.setenv("AIRLEAN_PRIVATE_BUGS", str(tmp_path))
    assert bugdb.roots()[-1] == tmp_path
    assert bugdb.has_private()
    assert bugdb.items("bench", "CASES")[-1] == "z"
    assert bugdb.json_items("known_bugs.json")[-1] == {"id": "Z9"}
    assert bugdb.paths("golden")[-1] == tmp_path / "Z9" / "golden"


def test_no_private_root(monkeypatch):
    monkeypatch.setenv("AIRLEAN_PRIVATE_BUGS", "")
    assert bugdb.private_root() is None
    assert not bugdb.has_private()
    assert all(r == bugdb.PUBLIC for r in bugdb.roots())
