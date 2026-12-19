"""Tests for OSV 1.6.0 known-bug feed export and offline version checking."""
from __future__ import annotations

import json

from airlean import cli
from airlean.report import osv


def test_osv_records_valid_schema_and_exclude_documented():
    recs = osv.to_osv_records()
    assert len(recs) >= 10
    ids = {r["id"] for r in recs}
    assert "AIRLEAN-MLX-4717" in ids
    assert "AIRLEAN-PYTORCH-207536" in ids
    # Documented library behavior (not a bug) must not appear in OSV feed.
    assert "AIRLEAN-TORCH" not in ids
    for r in recs:
        assert r["schema_version"] == "1.6.0"
        assert r["id"].startswith("AIRLEAN-")
        assert r["summary"]
        assert r["affected"]
        assert r["references"]
        aff = r["affected"][0]
        assert "ecosystem" in aff["package"] and "name" in aff["package"]
        assert aff["ranges"][0]["type"] == "ECOSYSTEM"
        assert aff["ranges"][0]["events"][0].get("introduced")


def test_osv_never_leaks_private_bugs(monkeypatch, tmp_path):
    priv = tmp_path / "private_bugdb" / "SECRET999"
    priv.mkdir(parents=True)
    (priv / "known_bugs.json").write_text(json.dumps([{
        "id": "SECRET999",
        "lib": "mlx",
        "kernels": ["secret_kernel_*"],
        "kinds": ["oob-read"],
        "title": "undisclosed secret bug",
        "upstream": "private",
        "order": 999,
    }]), encoding="utf-8")
    monkeypatch.setenv("AIRLEAN_PRIVATE_BUGS", str(tmp_path / "private_bugdb"))
    recs = osv.to_osv_records()
    assert all("SECRET999" not in r["id"] for r in recs)


def test_osv_check_versions_fixed_vs_affected():
    res_old = osv.check_versions({"mlx": "0.32.4"})
    matched_old = {m["airlean_id"]: m["status"] for m in res_old["matches"]}
    assert matched_old["mlx#4717"] == "affected"
    assert matched_old["mlx#4740"] == "affected"

    res_fixed = osv.check_versions({"mlx": "0.32.5"})
    matched_fixed = {m["airlean_id"] for m in res_fixed["matches"]}
    # mlx#4717 is explicitly fixed in 0.32.5 -> must not match 0.32.5
    assert "mlx#4717" not in matched_fixed

    res_torch = osv.check_versions({"torch": "2.15.0"})
    matched_torch = {m["airlean_id"] for m in res_torch["matches"]}
    assert "pytorch#207536" in matched_torch
    assert "pytorch#207900" in matched_torch


def test_osv_cli_export_and_check(tmp_path, capsys):
    bundle_path = tmp_path / "feed.json"
    rc = cli.main(["osv", "export", "-o", str(bundle_path)])
    assert rc == 0
    bundle = json.loads(bundle_path.read_text(encoding="utf-8"))
    assert bundle["schema_version"] == "1.6.0"
    assert len(bundle["vulnerabilities"]) >= 10

    dir_path = tmp_path / "advisories"
    rc = cli.main(["osv", "export", "--dir", "-o", str(dir_path)])
    assert rc == 0
    files = sorted(dir_path.glob("AIRLEAN-*.json"))
    assert len(files) == len(bundle["vulnerabilities"])

    capsys.readouterr()
    rc = cli.main(["osv", "check", "--version", "mlx=0.32.4", "--json"])
    assert rc == 0
    out = json.loads(capsys.readouterr().out)
    assert any(m["airlean_id"] == "mlx#4717" for m in out["matches"])

    rc_fail = cli.main(["osv", "check", "--version", "mlx=0.32.4", "--fail-on-match"])
    assert rc_fail == 1
