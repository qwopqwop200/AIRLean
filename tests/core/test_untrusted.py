"""`analyze --untrusted` (airlean/engine/sandbox.py): a crafted recording cannot
make AIRLean read a local file, through a library path or a Metal `#include`, nor feed the
toolchain an oversized source; a corrupt one is refused; stage A stays off; and the golden
v0.1 recordings give the same verdicts as without the flag."""
import json
import os
import struct
import warnings
from pathlib import Path

import pytest
from test_golden_v01 import EXPECTED, unpack

from airlean import cli
from airlean.air.compile import CompileError, compile_metal, list_metallib_functions
from airlean.dispatch import Dispatch
from airlean.engine import sandbox
from airlean.errors import FINDINGS, TOOL, UNTRUSTED, ToolError
from airlean.gpu.runner import resolve_code
from airlean.record.reader import RecordingWarning

SECRET = "airlean-secret-marker-5f1c"


def analyze(rec, *args) -> tuple:
    """(exit code, --json document, stdout + report) of `analyze rec --untrusted args`."""
    out, report = rec.parent / "f.json", rec.parent / "report.md"
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", RecordingWarning)      # /corpus/.../mlx.metallib is gone
        code = cli.main(["analyze", str(rec), "--untrusted", "--workers", "1", "--json", str(out),
                         "--report", str(report), *args])
    return code, json.loads(out.read_text()), report.read_text()


def rewrite(rec, seq: int, **fields) -> None:
    """Set `fields` of dispatch `seq` of recording `rec`."""
    lines = [json.loads(x) for x in rec.read_text().splitlines()]
    for d in lines:
        if d["seq"] == seq:
            d.update(fields)
    rec.write_text("".join(json.dumps(d) + "\n" for d in lines))


def test_library_paths_stay_in_the_recordings_libs(tmp_path, monkeypatch):
    libs = tmp_path / "rec" / "libs"
    libs.mkdir(parents=True)
    (libs / "ok.metallib").write_bytes(b"MTLB")
    (tmp_path / "secret.metallib").write_text(SECRET)
    (libs / "link.metallib").symlink_to(tmp_path / "secret.metallib")
    monkeypatch.setenv(sandbox.LIBS_ENV, str(libs))
    assert sandbox.library(libs / "ok.metallib") == (libs / "ok.metallib").resolve()
    for bad in (libs / ".." / ".." / "secret.metallib", libs / "link.metallib", "/etc/passwd"):
        with pytest.raises(ValueError, match="outside the recording's libs/ folder"):
            sandbox.library(bad)
    with pytest.raises(ValueError):         # nor does stage A load it (with --allow-gpu)
        resolve_code(Dispatch(kernel="k", library_path=str(libs / "link.metallib")))
    monkeypatch.setattr(sandbox, "MAX_LIBRARY", 3)
    with pytest.raises(ValueError, match="above the --untrusted cap"):
        sandbox.library(libs / "ok.metallib")


def test_a_libs_folder_that_is_a_link_is_refused(tmp_path, monkeypatch):
    """A recording whose libs/ is a symbolic link (to the home folder, say) does not widen the
    folder library() reads from."""
    (tmp_path / "secret.metallib").write_text(SECRET)
    (tmp_path / "rec").mkdir()
    libs = tmp_path / "rec" / "libs"
    libs.symlink_to(tmp_path)
    monkeypatch.setenv(sandbox.LIBS_ENV, str(libs))
    with pytest.raises(ValueError, match="libs/ folder is a symbolic link"):
        sandbox.library(libs / "secret.metallib")


@pytest.mark.parametrize("fl_off,fl_size,table", [
    (0x58, 100, b"\5\0\0\0"),                                         # table cut short
    (0x58, 8, struct.pack("<II", 1, 8) + b"ENDT"),                    # entry without NAME
    (0x58, 1 << 62, bytes(8)),                                        # size beyond the file
    (1 << 62, 4, b""),                                                # offset beyond the file
    (0x58, 64, struct.pack("<II", 1, 30) + b"NAME\2\0\xff\xfeENDT"),   # name not UTF-8
])
def test_a_malformed_metallib_is_a_compile_error(tmp_path, fl_off, fl_size, table):
    """A forged function table gives CompileError (the launch is not analysed), not a crash
    or an allocation of the size the header claims."""
    h = bytearray(0x58)
    h[:4] = b"MTLB"
    struct.pack_into("<QQ", h, 0x18, fl_off, fl_size)
    p = tmp_path / "x.metallib"
    p.write_bytes(bytes(h) + table)
    with pytest.raises(CompileError, match="malformed function table"):
        list_metallib_functions(p)


def test_the_profile_keeps_usr_local_out(tmp_path):
    """The profile reads /usr (system libraries) but not /usr/local, where Homebrew on Intel
    Macs keeps configuration and databases: a crafted `#include` of a file there would print
    its lines in the compiler's error, and so in the report."""
    import subprocess
    allowed = tmp_path / "allowed"
    allowed.mkdir()
    denied = tmp_path / "denied.txt"
    denied.write_text("secret\n")
    prof = sandbox.profile(Path("/bin"), [], [allowed])
    assert '(deny file-read* (subpath "/usr/local"))' in prof
    if not Path(sandbox.SANDBOX_EXEC).exists():
        pytest.skip("no sandbox-exec")

    def cat(p):
        return subprocess.run([sandbox.SANDBOX_EXEC, "-p", prof, "/bin/cat", str(p)], capture_output=True,
                              env={}, cwd=allowed, timeout=120).returncode

    assert cat("/System/Library/CoreServices/SystemVersion.plist") == 0     # the control
    assert cat(denied) != 0
    local = next((p for p in Path("/usr/local").rglob("*")
                  if p.is_file() and not p.is_symlink() and os.access(p, os.R_OK)), None)
    if local is not None:
        assert cat(local) != 0


def test_corrupt_recording_is_refused_and_the_mode_is_scoped(tmp_path):
    rec = unpack(tmp_path, "mlx_oob")
    with sandbox.untrusted_run(str(rec)):
        assert sandbox.untrusted() and sandbox.scratch().is_dir()
        scratch = sandbox.scratch()
    assert not sandbox.untrusted() and not scratch.exists()
    rewrite(rec, 1, grid="huge")
    with pytest.raises(ToolError, match="is corrupt"):
        with sandbox.untrusted_run(str(rec)):
            pass
    assert cli.main(["analyze", str(rec), "--untrusted"]) == TOOL


def test_stage_a_is_off_without_allow_gpu(tmp_path, monkeypatch):
    monkeypatch.delenv("AIRLEAN_NO_GPU", raising=False)     # CI sets it; the reason here is --untrusted
    code, doc, _ = analyze(unpack(tmp_path, "mlx_oob"), "--no-sem")
    assert doc["coverage"]["gpu_validation"] == "not run (--untrusted without --allow-gpu)"
    assert not sandbox.untrusted()


@pytest.mark.toolchain
@pytest.mark.parametrize("name", EXPECTED)
def test_golden_recordings_give_the_same_verdicts(tmp_path, name):
    code, doc, _ = analyze(unpack(tmp_path, name))
    assert (code, sorted((f["tier"], f["kind"], f["kernel"]) for f in doc["findings"])) == \
        (EXPECTED[name][2], EXPECTED[name][1])


@pytest.mark.toolchain
def test_include_of_a_local_file_is_blocked(tmp_path):
    rec = unpack(tmp_path, "mlx_oob")
    secret = tmp_path / "secret.h"          # even a file beside the recording
    secret.write_text(f"#error {SECRET}\n")
    text = f'#include "{secret}"\nkernel void k() {{}}\n'
    with pytest.raises(CompileError) as trusted:
        compile_metal(text=text)
    assert SECRET in str(trusted.value)     # the control: without --untrusted the file is read
    with sandbox.untrusted_run(str(rec)), pytest.raises(CompileError) as untrusted:
        compile_metal(text=text)
    assert "Operation not permitted" in str(untrusted.value) and SECRET not in str(untrusted.value)
    src = next(d["source"] for d in map(json.loads, rec.read_text().splitlines()) if d["seq"] == 1)
    rewrite(rec, 1, source=f'#include "{secret}"\n#include "/etc/passwd"\n' + src)
    code, doc, report = analyze(rec)
    reasons = {x["kernel"]: x["reason"] for x in doc["not_analysed"]}
    assert reasons["custom_kernel_diff_float_float"].startswith("compile failed") and code == UNTRUSTED
    assert SECRET not in report + json.dumps(doc) and "root:" not in report


@pytest.mark.toolchain
def test_library_path_traversal_is_refused(tmp_path):
    rec = unpack(tmp_path, "mlx_oob")
    (tmp_path / "secret.metallib").write_text(SECRET)
    (tmp_path / "libs").mkdir()
    rewrite(rec, 0, library_path=str(tmp_path / "libs" / ".." / "secret.metallib"))
    code, doc, text = analyze(rec)
    reasons = {x["kernel"]: x["reason"] for x in doc["not_analysed"]}
    assert "outside the recording's libs/ folder" in reasons["arangefloat32"]
    assert SECRET not in text and code == FINDINGS      # the other launch is still analysed


@pytest.mark.toolchain
def test_oversized_source_is_refused(tmp_path):
    rec = unpack(tmp_path, "mlx_oob")
    rewrite(rec, 1, source="//" + "x" * sandbox.MAX_SOURCE)
    code, doc, _ = analyze(rec)
    reasons = {x["kernel"]: x["reason"] for x in doc["not_analysed"]}
    assert "above the --untrusted cap" in reasons["custom_kernel_diff_float_float"]
    assert os.environ.get(sandbox.LIBS_ENV) is None


def test_b1_untrusted_blocks_meta_library_host_read_and_dev_zero(tmp_path, monkeypatch):
    """B1: --untrusted sets AIRLEAN_UNTRUSTED before validate(), and neither Python nor Lean
    check_library nor cache.code_hash opens or hashes host paths outside libs/ or /dev/zero."""
    import subprocess

    from conftest import lean_bin

    from airlean.engine import cache
    from airlean.record import reader as recording

    rec = unpack(tmp_path, "mlx_oob")
    meta = Path(str(rec) + ".meta.jsonl")
    extra = [
        {"phase": "library", "path": "/etc/passwd", "size": 1, "sha256": "0" * 64},
        {"phase": "library", "path": "/dev/zero", "size": 1, "sha256": "0" * 64},
    ]
    meta.write_text(meta.read_text() + "".join(json.dumps(x) + "\n" for x in extra))

    # 1. untrusted_run sets env BEFORE validate(), so validate() never hangs on /dev/zero or reads /etc/passwd
    with sandbox.untrusted_run(str(rec)):
        assert sandbox.untrusted()
        assert cache.code_hash(Dispatch(kernel="k", library_path="/etc/passwd")) is None
        assert cache.code_hash(Dispatch(kernel="k", library_path="/dev/zero")) is None

    # 2. Even outside --untrusted, /dev/zero is refused immediately as a non-regular file (never hangs)
    with pytest.raises(ToolError, match="not a regular file"):
        recording.check_library({"path": "/dev/zero", "size": 1, "sha256": "0" * 64}, "test")
    assert cache.code_hash(Dispatch(kernel="k", library_path="/dev/zero")) is None

    # 3. Lean recread with AIRLEAN_UNTRUSTED also refuses /etc/passwd and /dev/zero without hanging
    recread = lean_bin("recread") / "recread"
    env = {**os.environ, sandbox.LIBS_ENV: str(rec.parent / "libs")}
    r = subprocess.run([str(recread), "dump", str(rec)], capture_output=True, text=True, env=env, timeout=15)
    assert r.returncode == 0, r.stderr
    assert '"error"' not in r.stdout, r.stdout


def test_b2_scrub_env_and_rlimit_preexec(monkeypatch):
    """B2: scrub_env drops host secret variables while preserving safe/AIRLEAN_* vars, and
    rlimit_preexec enforces CPU/fsize caps on child processes."""
    import subprocess
    import sys

    monkeypatch.setenv("AWS_SECRET_ACCESS_KEY", "top-secret-aws-key")
    monkeypatch.setenv("GITHUB_TOKEN", "ghp_supersecret")
    monkeypatch.setenv("AIRLEAN_TEST_MARKER", "keep-me")
    env = sandbox.scrub_env(allow_airlean=True)
    assert "AWS_SECRET_ACCESS_KEY" not in env
    assert "GITHUB_TOKEN" not in env
    assert env["AIRLEAN_TEST_MARKER"] == "keep-me"
    assert "PATH" in env

    env_no_airlean = sandbox.scrub_env(allow_airlean=False)
    assert "AIRLEAN_TEST_MARKER" not in env_no_airlean

    r = subprocess.run(
        [sys.executable, "-c", "import resource; print(resource.getrlimit(resource.RLIMIT_CPU)[0])"],
        capture_output=True,
        text=True,
        env=env,
        preexec_fn=sandbox.rlimit_preexec(cpu_seconds=30, fsize_bytes=64 << 20),
        timeout=10,
        check=True,
    )
    assert int(r.stdout.strip()) <= 30


def test_b4_jsonl_line_cap_zlib_bomb_and_manifest_dag(tmp_path):
    """B4: read_lines enforces max_line_bytes, Store rejects oversized zlib records before
    decompressing, and Store.size memoizes diamond DAGs while rejecting deep/cyclic manifests."""
    import hashlib
    import zlib

    from airlean.record import reader as recording

    # 1. Oversized single JSONL line is rejected without reading unbounded memory
    big_jsonl = tmp_path / "big.jsonl"
    big_jsonl.write_text('{"x":"' + ("a" * 2048) + '"}\n')
    with pytest.raises(ToolError, match="line exceeds"):
        list(recording.read_lines(big_jsonl, max_line_bytes=256))

    # 2. Forged u32 uncompressed length > MAX_BLOB_RECORD_BYTES is rejected before zlib inflate
    bomb_path = tmp_path / "bomb.blobs"
    payload = zlib.compress(b"\x00" * 1024)
    fake_id = b"\xaa" * 16
    with bomb_path.open("wb") as fh:
        fh.write(recording._RECORD.pack(fake_id, 200 << 20, len(payload), 0, 1))
        fh.write(payload)
    fd0 = os.open(bomb_path, os.O_RDONLY)
    try:
        st_bomb = recording.Store((str(bomb_path), recording._stamp(fd0)))
    finally:
        os.close(fd0)
    with pytest.raises(ToolError, match="above cap"):
        st_bomb._record(fake_id)

    # 3. Diamond manifest DAG (2^12 = 4096 paths, depth 12) completes instantly via memoization;
    #    depth > MAX_MANIFEST_DEPTH (20) is rejected cleanly.
    dag_path = tmp_path / "dag.blobs"
    leaf = b"ABCD"
    leaf_id = hashlib.sha256(b"\x00" + leaf).digest()[:16]
    records = [(leaf_id, leaf, 0)]
    cur = leaf_id
    for _ in range(12):
        body = cur + cur
        mid = hashlib.sha256(b"\x01" + body).digest()[:16]
        records.append((mid, body, 1))
        cur = mid
    ok_root = cur
    for _ in range(8):
        body = cur + cur
        mid = hashlib.sha256(b"\x01" + body).digest()[:16]
        records.append((mid, body, 1))
        cur = mid
    too_deep_root = cur
    with dag_path.open("wb") as fh:
        for bid, body, kind in records:
            fh.write(recording._RECORD.pack(bid, len(body), len(body), kind, 0))
            fh.write(body)
    fd = os.open(dag_path, os.O_RDONLY)
    try:
        stamp = recording._stamp(fd)
    finally:
        os.close(fd)
    st_dag = recording.Store((str(dag_path), stamp))
    assert st_dag.size(ok_root) == 4 * (2 ** 12)
    # Fresh store (no warm cache from ok_root) hits MAX_MANIFEST_DEPTH on 20-level chain
    st_dag_deep = recording.Store((str(dag_path), stamp))
    with pytest.raises(ToolError, match="manifest depth exceeds"):
        st_dag_deep.size(too_deep_root)



