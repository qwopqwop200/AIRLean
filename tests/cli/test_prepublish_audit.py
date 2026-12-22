"""scripts/prepublish_audit.py on a planted tree: each check fails on its own kind of
leak, leads are reported and fail only with --fail-on-leads. GPU-free. The planted values are
built from parts so that this file does not trip the audit of the real tree."""
import gzip
import importlib.util

from airlean.paths import REPO

spec = importlib.util.spec_from_file_location("prepublish_audit", REPO / "scripts" / "prepublish_audit.py")
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)

BUGS = """# ledger

## A. Unreported

| # | Library | What | Found by | Status upstream | User-visible |
|---|---|---|---|---|---|
| N1 | MLX | a \\| b wrong | fuzz | no issue found | yes |
| N2 | MLX | c | fuzz | reported #123 | yes |
| N3 | PyTorch | d | sem | private advisory GHSA-abcd-efgh-ijkl | yes |

## B. Known
| N9 | x | y | z | no issue | w |
"""
NOTES = """# Notes

## Leads found (untriaged)

| Lead | Where |
|---|---|
| cumsum overlap is wrong | 12 |

## Done

| Lead | Where |
|---|---|
| not a lead | 1 |
"""


def write(root, rel, text):
    p = root / rel
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(text)


def run(root, capsys, *flags):
    code = audit.main([str(root), *flags])
    return code, capsys.readouterr().out


def test_clean_tree_passes_and_leads_are_reported(tmp_path, capsys):
    write(tmp_path, "BUGS.md", BUGS)
    write(tmp_path, "docs/notes.md", NOTES)
    write(tmp_path, "README.md", "Contact: noreply" + "@example.com, or github-actions[bot]@users.noreply.github.com\n"
                                  "see https://lore.kernel.org/x/2019.GG2368" + "@arrakis.arm.com/ and ~/proj/a.py\n"
                                  # the public address is no private name
                                  "git clone https://github.com/qwopqwop200/AIRLean && cd AIRLean\n"
                                  # a decorator after an escaped newline in a string is no address
                                  "src = 'import pytest\\n" + "@pytest.mark.airlean\\ndef test_a(): pass'\n")
    code, out = run(tmp_path, capsys)
    assert code == 0, out
    assert "note lead: BUGS.md section A: 1 rows with no filed report: N1\n" in out
    assert "note lead: docs/notes.md: untriaged lead: cumsum overlap is wrong\n" in out
    assert "not a lead" not in out and "FAIL" not in out
    code, out = run(tmp_path, capsys, "--fail-on-leads")
    assert code == 1 and "FAIL lead: BUGS.md" in out


def test_each_leak_fails(tmp_path, capsys):
    write(tmp_path, "upstream/draft.md", "draft\n")
    write(tmp_path, "a.md", "built in /Us" + "ers/alice/src/x and /private" + "/tmp/scratch/y\n")
    write(tmp_path, "b.py", "URL = 'https://github.com/qwopqwop200/" + "AIRLean" + "-upstream'\n")
    write(tmp_path, "c.txt", "token gh" + "p_" + "a1B2" * 9 + "\nkey hf_" + "x" * 34 + "\n")
    write(tmp_path, "d.pem", "-----BEGIN RSA " + "PRIVATE KEY-----\n")
    write(tmp_path, "e.md", "mail me: alice" + "@corp.com\n")
    (tmp_path / "f.jsonl.gz").write_bytes(gzip.compress(('{"path": "/ho' + 'me/bob/lib.metallib"}\n').encode()))
    code, out = run(tmp_path, capsys)
    assert code == 1
    for line in ("FAIL upstream: upstream/draft.md", "FAIL local-path: a.md:1: /Us" + "ers/alice/",
                 "FAIL local-path: a.md:1: /private" + "/tmp/", "FAIL private: b.py:1: AIRLean" + "-upstream",
                 "FAIL secret: c.txt:1: gh" + "p_a1B2a1B2...", "FAIL secret: c.txt:2: hf_xxxxxxxxx...",
                 "FAIL secret: d.pem:1:", "FAIL email: e.md:1: alice" + "@corp.com",
                 "FAIL local-path: f.jsonl.gz:1: /ho" + "me/bob/"):
        assert line in out, line


def test_b6_out_corpus_archives_and_real_repo_enforced(tmp_path, capsys):
    """B6: catches forbidden out/ and corpus/ trees, leaks inside .tar.gz/.zip archives,
    passes on the real repository tree, and is wired into preflight.sh and ci.yml."""
    import io
    import tarfile
    import zipfile

    write(tmp_path, "out/cache/x.txt", "cached\n")
    write(tmp_path, "corpus/rec.jsonl", "{}\n")

    with tarfile.open(tmp_path / "pack.tar.gz", "w:gz") as tf:
        payload = ("path=/Us" + "ers/alice/secret.metal\n").encode()
        info = tarfile.TarInfo("rec/a.jsonl")
        info.size = len(payload)
        tf.addfile(info, io.BytesIO(payload))

    with zipfile.ZipFile(tmp_path / "bundle.zip", "w") as zf:
        zf.writestr("meta.txt", "key=pypi-AgEI" + "A" * 44 + "\n")

    code, out = run(tmp_path, capsys)
    assert code == 1
    assert "FAIL out: out/cache/x.txt" in out
    assert "FAIL corpus: corpus/rec.jsonl" in out
    assert "FAIL local-path: pack.tar.gz!rec/a.jsonl:1:" in out
    assert "FAIL secret: bundle.zip!meta.txt:1:" in out

    # Real repo tree passes cleanly
    real_code = audit.main([])
    real_out = capsys.readouterr().out
    assert real_code == 0, real_out

    # Enforced in preflight.sh, which ci.yml runs
    assert "prepublish_audit.py" in (REPO / "scripts" / "preflight.sh").read_text()
    assert "preflight.sh" in (REPO / ".github" / "workflows" / "ci.yml").read_text()


def test_ci_test_shards_cover_every_test_directory():
    """The test job in .github/workflows/ci.yml covers every directory under tests/ that
    contains test_*.py files (either unsharded via full discovery or via explicit shards)."""
    import yaml

    doc = yaml.safe_load((REPO / ".github" / "workflows" / "ci.yml").read_text(encoding="utf-8"))
    tests_job = doc["jobs"]["tests"]
    checks_job = doc["jobs"]["checks"]
    shards = tests_job.get("strategy", {}).get("matrix", {}).get("shard")
    if shards is None:
        runs = "\n".join(s.get("run", "") for s in tests_job.get("steps", []))
        if "preflight.sh --only tests" not in runs:
            needs = tests_job.get("needs", [])
            assert needs == "checks" or "checks" in needs
            runs = "\n".join(s.get("run", "") for s in checks_job.get("steps", []))
        assert "preflight.sh --only tests" in runs
        assert "--paths" not in runs, "unsharded CI test job must not filter --paths"
        return
    listed = [p for s in shards for p in s["paths"].split()]
    assert len(listed) == len(set(listed)), f"overlapping CI test shards: {listed}"
    actual = sorted({str(p.parent.relative_to(REPO)) for p in (REPO / "tests").rglob("test_*.py")})
    assert sorted(listed) == actual, f"CI shards {sorted(listed)} != actual test dirs {actual}"


def test_binary_npz_and_local_path_variants(tmp_path, capsys):
    """prepublish_audit catches /Users/<name> without trailing slash, /var/folders/,
    binary files containing secrets/paths, and .npz archives."""
    import zipfile

    write(tmp_path, "note.txt", "home=/Us" + "ers/alice\ntmp=/var" + "/folders/ab/cdef/T/x\n")
    (tmp_path / "blob.bin").write_bytes(b"\x00\x01\x02path=/Us" + b"ers/bob/file\x00")
    with zipfile.ZipFile(tmp_path / "arr.npz", "w") as zf:
        zf.writestr("a.npy", b"\x93NUMPY\x01\x00\x00/Us" + b"ers/carol/data\x00")

    code, out = run(tmp_path, capsys)
    assert code == 1
    assert "FAIL local-path: note.txt:1: /Us" + "ers/alice" in out
    assert "FAIL local-path: note.txt:2: /var" + "/folders/ab/" in out
    assert "FAIL local-path: blob.bin (binary):" in out
    assert "FAIL local-path: arr.npz!a.npy (binary):" in out


def test_whl_uppercase_gz_and_corrupt_archive_fail(tmp_path, capsys):
    """prepublish_audit inspects .whl members, uppercase .GZ files, and fails on corrupt archives."""
    import zipfile

    with zipfile.ZipFile(tmp_path / "pkg-1.0.0.whl", "w") as zf:
        zf.writestr("pkg/mod.py", "path = '/Us" + "ers/eve/src'\n")
    (tmp_path / "DATA.JSONL.GZ").write_bytes(gzip.compress(("p=/ho" + "me/zoe/x\n").encode()))
    (tmp_path / "broken.zip").write_bytes(b"not a valid zip file")

    code, out = run(tmp_path, capsys)
    assert code == 1
    assert "FAIL local-path: pkg-1.0.0.whl!pkg/mod.py:1:" in out
    assert "FAIL local-path: DATA.JSONL.GZ:1:" in out
    assert "FAIL archive: broken.zip: corrupt archive:" in out


def test_whl_bundled_lean_licenses_skip_email_but_keep_secret_checks(tmp_path, capsys):
    """Bundled Lean 4 third-party license notices in wheels may contain upstream copyright emails,
    but secrets/local-paths inside them and emails in other wheel files must still fail."""
    import zipfile

    with zipfile.ZipFile(tmp_path / "airlean-1.0.0-py3-none-macosx_15_0_arm64.whl", "w") as zf:
        zf.writestr("airlean/_lean/licenses/Lean-LICENSES", "Copyright holder: author" + "@cs.cmu.edu\n")
        zf.writestr("airlean/mod.py", "x = 1\n")
    code, out = run(tmp_path, capsys)
    assert code == 0, out

    with zipfile.ZipFile(tmp_path / "airlean-1.0.0-py3-none-macosx_15_0_arm64.whl", "w") as zf:
        zf.writestr("airlean/_lean/licenses/Lean-LICENSES", "path=/Us" + "ers/alice/secret\n")
        zf.writestr("airlean/mod.py", "email = 'user" + "@company.io'\n")
    code, out = run(tmp_path, capsys)
    assert code == 1
    assert "FAIL local-path: airlean-1.0.0-py3-none-macosx_15_0_arm64.whl!airlean/_lean/licenses/Lean-LICENSES:1:" in out
    assert "FAIL email: airlean-1.0.0-py3-none-macosx_15_0_arm64.whl!airlean/mod.py:1:" in out


def test_ci_runner_home_allowed_when_running_on_github_runner(tmp_path, capsys, monkeypatch):
    """When Path.home() itself is /Users/runner (GitHub Actions macOS runner), /Users/runner
    paths embedded in prebuilt Lean binaries must not fail local-path audit."""
    from pathlib import Path

    monkeypatch.setattr(Path, "home", classmethod(lambda cls: Path("/Users/runner")))
    write(tmp_path, "trace.txt", "built at /Users/runner/work/lean4/src\n")
    (tmp_path / "lib.dylib").write_bytes(b"\x00\x01/Users/runner/work/lean4/lib/libleanshared.dylib\x00")
    code, out = run(tmp_path, capsys)
    assert code == 0, out

    write(tmp_path, "leak.txt", "home=/Us" + "ers/alice/proj\n")
    code, out = run(tmp_path, capsys)
    assert code == 1
    assert "FAIL local-path: leak.txt:1:" in out
