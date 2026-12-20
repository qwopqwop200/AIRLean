"""Result cache, PR mode and stable fingerprints. GPU-free: the
interpreter and stage A are stubbed, the command line runs as in test_output_formats."""
import json
import subprocess

import pytest
from forged import allow_forged, fault
from test_findings_json import SCHEMA, errors

from airlean import analyze, cli
from airlean.dispatch import DEFINITE, SUSPECT, BufferBinding, Dispatch, Finding
from airlean.engine import cache
from airlean.engine.pipeline import DispatchReport
from airlean.errors import FINDINGS, OK, UNTRUSTED, USAGE
from airlean.gpu.check import GpuCheck
from airlean.record.recorder import ProgramStatus
from airlean.report import output

SRC = "kernel void k(device float *a [[buffer(0)]]) {}"


def launch(seq, data=b"\0" * 16, offset=0, **kw):
    b = BufferBinding(0, 16, offset=offset, buffer_id=f"0x{seq:x}", data=data, data_valid=data is not None)
    kw.setdefault("source", SRC)
    return Dispatch(kernel="k", buffers=[b], seq=seq, pid=100 + seq, origin=f"rec:pid={100 + seq}", **kw)


# --------------------------------------------------------------------------- fingerprints

LL = """define void @k(float addrspace(1)* %{a}) {{
entry:
  %{x} = load float, float addrspace(1)* %{a}, align 4, !tbaa !{m}
  %{y} = load float, float addrspace(1)* %{a}, align 4, !tbaa !{m}
  store float %{x}, float addrspace(1)* %{a}, align 4{dbg}
  ret void
}}
"""


def test_air_anchor_ignores_what_compilers_renumber():
    old = LL.format(a="0", x="1", y="2", m="7", dbg="")
    new = "; a new header line\n" + LL.format(a="in", x="v12", y="v13", m="23", dbg=", !dbg !40")
    for line in (3, 4, 5):
        assert output.air_anchor(old, line) == output.air_anchor(new, line + 1) != ""
    # two identical loads differ by their count; another instruction differs
    assert len({output.air_anchor(old, n) for n in (3, 4, 5)}) == 3
    assert output.air_anchor(old, 2) == output.air_anchor(old, 99) == ""      # a label, no line
    fp = output.fingerprint("oob-read", "k", "", 3, output.air_anchor(old, 3))
    assert fp == output.fingerprint("oob-read", "k", "", 9, output.air_anchor(new, 4))
    assert fp != output.fingerprint("oob-read", "k", "", 3)
    # a source line wins over the AIR
    assert output.fingerprint("oob-read", "k", "/a/k.py:3", 3, "x") == output.fingerprint("oob-read", "k", "k.py:3", 8)


def test_findings_get_their_anchor(tmp_path):
    ll = tmp_path / "k.ll"
    ll.write_text(LL.format(a="0", x="1", y="2", m="7", dbg=""))
    f, g = Finding("oob-read", DEFINITE, "k", "m", line=4), Finding("oob-read", DEFINITE, "k", "m", line=4, src="k.py:1")
    analyze.anchor([f, g], lambda _f: str(ll))
    assert f.details["air_anchor"] == output.air_anchor(ll.read_text(), 4) and "air_anchor" not in g.details
    assert output.finding_fingerprint(f) == output.fingerprint("oob-read", "k", "", 4, f.details["air_anchor"])


# --------------------------------------------------------------------------- result cache

@pytest.fixture
def stub_stages(monkeypatch):
    """Stage B and stage A stubs that count what they run: (interpreted keys, validated keys)."""
    ran, validated = [], []

    def sem_one(args):
        d = args[0]
        ran.append(d.key())
        r = DispatchReport(dispatch=analyze.without_snapshots(d), ll=None, how="stub", tgs=(1, 1))
        r.findings = [fault("oob-read", DEFINITE, d.kernel, "read past the end", line=3,
                              thread=((0, 0, 0), (1, 0, 0)), dispatch_origin=d.origin)]
        r.symb_findings = []
        return r

    def check(ds, only=None, **kw):
        out = []
        for d in ds:
            if only is None or d.key() in only:
                validated.append(d.key())
                out.append(GpuCheck(d, "ok", True, findings=[Finding("race", SUSPECT, d.kernel, "gpu")]))
        return out
    monkeypatch.setattr(analyze, "_sem_one", sem_one)
    monkeypatch.setattr(analyze, "lean_replay", lambda fs, certs, stats, failures=None: None)   # Lean "verified" them
    monkeypatch.setattr("airlean.gpu.check.check_dispatches", check)
    return ran, validated


def run(ds, ctx="c"):
    return analyze.analyze_dispatches(ds, gpu=True, repeats=0, workers=1, cache_ctx=ctx)


def test_second_run_is_served_from_the_cache(stub_stages):
    ran, validated = stub_stages
    first = run([launch(1)])
    assert ran == validated == [(101, 0, 1)] and first.coverage.from_cache == 0
    # the same launch in another run: another pid and seq, nothing runs again
    second = run([launch(7)])
    assert ran == validated == [(101, 0, 1)] and second.coverage.from_cache == 1
    assert [(f.kind, f.tier, f.witness, f.dispatch_origin, f.thread) for f in second.findings] == \
        [("oob-read", DEFINITE, (107, 0, 7), "rec:pid=107", ((0, 0, 0), (1, 0, 0))), ("race", SUSPECT, (107, 0, 7), "", None)]
    assert second.coverage.full == 1 and second.stats["gpu:ok"] == 1


@pytest.mark.parametrize("other", [
    dict(data=b"\1" + b"\0" * 15),          # other input bytes
    dict(offset=16),                         # other buffer offset: other bytes of the MTLBuffer
    dict(grid=(2, 1, 1)),
])
def test_a_different_launch_is_analysed(stub_stages, other):
    ran, _ = stub_stages
    run([launch(1)])
    run([launch(2, **other)])
    assert ran == [(101, 0, 1), (102, 0, 2)]
    run([launch(1)], ctx="other options")
    assert len(ran) == 3


def test_unknown_inputs_are_never_served(stub_stages):
    ran, validated = stub_stages
    for seq in (1, 2):
        run([launch(seq, data=None)])
    assert ran == validated == [(101, 0, 1), (102, 0, 2)]
    assert cache.launch_key(launch(1, data=b"\0" * 8), "c") is None          # a window of the binding
    assert cache.launch_key(launch(1, source=None, library_path="/no/such.metallib"), "c") is None


def test_failed_runs_are_not_stored(stub_stages, monkeypatch):
    """A GPU replay that failed or timed out, or an interpreter error, may pass next time."""
    ran, validated = stub_stages
    monkeypatch.setattr("airlean.gpu.check.check_dispatches", lambda ds, only=None, **kw: [
        validated.append(d.key()) or GpuCheck(d, "timeout", True) for d in ds])
    sem_one = analyze._sem_one

    def failing(args):
        r = sem_one(args)
        r.error = "interpreter crashed"
        return r
    monkeypatch.setattr(analyze, "_sem_one", failing)
    run([launch(1)])
    run([launch(2)])
    assert ran == validated == [(101, 0, 1), (102, 0, 2)]


def test_a_launch_stage_a_left_as_duplicate_is_validated_next_time(stub_stages, monkeypatch):
    """"duplicate" says another launch of this run was validated in its place: a later run
    without that launch (another recording, a filter) must validate it, not serve the status."""
    _, validated = stub_stages

    def check(ds, only=None, **kw):
        out, seen = [], set()
        for d in ds:
            if only is None or d.key() in only:
                dup = d.kernel in seen
                seen.add(d.kernel)
                validated.extend([] if dup else [d.key()])
                out.append(GpuCheck(d, "duplicate" if dup else "ok", True))
        return out
    monkeypatch.setattr("airlean.gpu.check.check_dispatches", check)
    monkeypatch.setattr(analyze, "_data_dep_for_repeated", lambda groups: {})
    run([launch(1), launch(2, data=b"\1" * 16)])        # one signature, two keys
    assert validated == [(101, 0, 1)]
    run([launch(3, data=b"\1" * 16)])                    # the duplicate alone
    assert validated == [(101, 0, 1), (103, 0, 3)]


def test_buffer_ids_are_renumbered_not_dropped():
    a, b = launch(1), launch(2)
    assert cache.launch_key(a, "c") == cache.launch_key(b, "c")      # ids 0x1 and 0x2: one buffer each
    two = [BufferBinding(i, 16, buffer_id=bid, data=b"\0" * 16, data_valid=True) for i, bid in enumerate("xy")]
    alias = [BufferBinding(i, 16, buffer_id="x", data=b"\0" * 16, data_valid=True) for i in range(2)]
    assert cache.launch_key(Dispatch("k", source=SRC, buffers=two), "c") != \
        cache.launch_key(Dispatch("k", source=SRC, buffers=alias), "c")


# --------------------------------------------------------------------------- PR mode

@pytest.fixture
def check(monkeypatch, tmp_path):
    """cli.main(check ARGS) on one launch of kernel k with the given findings: (exit code,
    findings document, stdout)."""
    monkeypatch.chdir(tmp_path)

    def go(findings, *args, capsys=None):
        d = launch(1)
        for f in findings:
            f.witness = d.key()

        def stub(ds, only=None, **kw):
            cov = (analyze.Coverage(launches=1, full=1) if only != set()
                   else analyze.coverage(ds, [], only, unchanged=kw.get("unchanged", frozenset())))
            return analyze.Analysis(findings=[f for f in findings if only is None or f.witness in only],
                                    coverage=cov)
        monkeypatch.setattr(cli, "_record", lambda c, out, a, snapshot=True: ([d], ProgramStatus(0)))
        monkeypatch.setattr(analyze, "analyze_dispatches", stub)
        allow_forged(monkeypatch)
        (tmp_path / "f.json").unlink(missing_ok=True)
        code = cli.main(["check", "--out", "r.jsonl", "--no-hazard", "--no-gpu", "--json", "f.json", *args, "-c", "pass"])
        doc = json.loads((tmp_path / "f.json").read_text()) if (tmp_path / "f.json").exists() else None
        return code, doc, capsys.readouterr().out if capsys else ""
    return go


def f_oob(tier=DEFINITE):
    return fault("oob-read", tier, "k", "read past the end", line=3)


def test_new_since_counts_only_new_findings(check, tmp_path, capsys):
    code, doc, _ = check([f_oob()])
    assert code == FINDINGS and errors(doc, SCHEMA) == []
    (tmp_path / "base.json").write_text(json.dumps(doc))
    code, doc, out = check([f_oob()], "--new-since", "base.json", capsys=capsys)
    assert code == OK and "also in the baseline ./base.json" in out
    assert doc["findings"][0]["details"]["suppressed"] == "also in the baseline ./base.json"
    # a finding the baseline had at a weaker tier, or another kind, is new
    (tmp_path / "base.json").write_text(json.dumps(check([f_oob(SUSPECT)])[1]))
    assert check([f_oob()], "--new-since", "base.json")[0] == FINDINGS
    assert check([fault("oob-write", DEFINITE, "k", "m", line=3)], "--new-since", "base.json")[0] == FINDINGS
    assert check([], "--new-since", "nothing-here")[0] == USAGE


def test_changed_since_skips_unchanged_kernels_and_says_so(check, tmp_path, capsys):
    _, doc, _ = check([f_oob()])
    assert doc["kernels"] == [{"kernel": "k", "code": cache.code_hash(launch(1))}]
    (tmp_path / "base.json").write_text(json.dumps(doc))
    code, doc, out = check([f_oob()], "--changed-since", "base.json", capsys=capsys)
    # skipped, listed, and never a clean run
    assert code == UNTRUSTED and doc["findings"] == []
    assert "not analysed, code unchanged since the baseline: 1 launches of 1 kernels (k 1)" in out
    assert doc["skipped"] == [{"kernel": "k", "code": cache.code_hash(launch(1)), "launches": 1}]
    assert doc["coverage"]["not_analysed"] == {analyze.UNCHANGED: 1} and errors(doc, SCHEMA) == []
    # other code of the kernel is analysed
    (tmp_path / "base.json").write_text(json.dumps({**doc, "kernels": [{"kernel": "k", "code": "other"}]}))
    assert check([f_oob()], "--changed-since", "base.json")[0] == FINDINGS


def test_git_ref_finds_the_document_check_saved_there(check, tmp_path, monkeypatch):
    def git(*a):
        subprocess.run(["git", *a], cwd=tmp_path, check=True, capture_output=True, timeout=120)
    stamps = iter(range(100))       # a saved document's name has the time in seconds
    monkeypatch.setattr(cli.time, "strftime", lambda fmt, *a: f"t{next(stamps)}")
    git("init", "-q")
    git("-c", "user.name=t", "-c", "user.email=t@t", "commit", "-q", "--allow-empty", "-m", "base")
    assert check([f_oob()])[0] == FINDINGS              # saved under results("check"), at the commit
    assert check([f_oob()], "--new-since", "HEAD")[0] == OK
    git("-c", "user.name=t", "-c", "user.email=t@t", "commit", "-q", "--allow-empty", "-m", "next")
    assert check([f_oob()], "--new-since", "HEAD")[0] == USAGE         # nothing saved at this commit
    assert check([f_oob()], "--new-since", "HEAD~1")[0] == OK
    assert check([f_oob()], "--changed-since", "HEAD~1")[0] == UNTRUSTED


def test_a_new_package_version_is_another_key(monkeypatch):
    """Results computed with another numpy (the interpreter's arithmetic), PyObjC or Python
    are not served."""
    import importlib.metadata as md
    real = md.version
    monkeypatch.setattr(cache, "_out", lambda argv: "")     # no sysctl / xcrun runs
    cache.host_id.cache_clear()
    before = cache.context({})
    monkeypatch.setattr(md, "version", lambda name: "0.0" if name == "numpy" else real(name))
    cache.host_id.cache_clear()
    assert cache.context({}) != before
    cache.host_id.cache_clear()


def test_changed_lean_sources_are_another_key(monkeypatch):
    """Lean's deciders set the tiers a stored report holds (the taint monitor): results computed
    with other Lean sources are not served."""
    from airlean.lean import exe as leanexe
    before = cache.context({})
    monkeypatch.setattr(leanexe, "sources_hash", lambda root=None: "other")
    assert cache.context({}) != before
