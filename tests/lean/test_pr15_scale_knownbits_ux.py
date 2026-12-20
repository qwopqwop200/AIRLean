"""PR-15 verification tests:
- V05-meta: Rec/Recording.lean non-rejecting structured `gaps` metadata
- V29a: AirCheck `--serve` JSONL persistent server mode + Python helper parity
- V30a: Sem/RaceDet.lean inline `WordSlot` + singleton `VC` parity
- V44b/V45: Pure-Lean `KnownBits` wired into Overflow/Check (`and`/`or`/`xor`/`lshr`)
- V53a: Hazard/Ivs.lean canonical interval set wired into `HazardUnwritten`
- V54b: Sem/TensorProof.lean layout injectivity theorems
- V62b: airlean/report/explain.py optional causal slice (`--causal-slice`)
- V63e: llms.txt, skills/airlean/SKILL.md, and HTML SVG dispatch timeline (`render_timeline_svg`)
"""
from __future__ import annotations

import json
import subprocess
from pathlib import Path

import pytest

from airlean.cli.parser import build_parser
from airlean.dispatch import CONFIRMED, DEFINITE, SUSPECT, BufferBinding, Dispatch
from airlean.engine import verify
from airlean.lean import exe as leanexe
from airlean.paths import REPO
from airlean.record.reader import lean_gaps
from airlean.report.explain import causal_slice, format_causal_slice
from airlean.report.html import html_report, render_timeline_svg

pytestmark = pytest.mark.lean


def _write_small_rec(tmp_path: Path, *, drop_seq: int | None = None,
                     drop_exit: bool = False, drop_start: bool = False,
                     torn_dispatch: bool = False, write_failed_seq: int | None = None,
                     extra_late: bool = False, drop_ev_n: int | None = None,
                     unrecorded: str | None = None) -> Path:
    tmp_path.mkdir(parents=True, exist_ok=True)
    pid, epoch = 11, 3
    rec = tmp_path / "rec.jsonl"
    ds = [
        Dispatch(
            kernel=f"k{s}", seq=s, command_buffer=1, pid=pid, epoch=epoch,
            origin=f"rec:pid={pid}", grid=(1, 1, 1), threads_per_threadgroup=(4, 1, 1),
            buffers=[BufferBinding(index=0, length=16, buffer_id="B0", alloc_length=16,
                                   data=bytes(16), data_valid=True)],
        )
        for s in range(4 if extra_late else 3)
    ]
    d_lines = [d.to_json() for d in ds if d.seq != drop_seq]
    if torn_dispatch:
        d_lines.append('{"kernel": "torn_half_written')
    rec.write_text("".join(x + "\n" for x in d_lines), encoding="utf-8")

    ev = [
        {"ev": "buffer", "n": 0, "pid": pid, "epoch": epoch, "uid": 1, "buf": "B0", "len": 16},
        {"ev": "cb", "n": 1, "pid": pid, "epoch": epoch, "cb": 1, "q": 1},
        {"ev": "enc", "n": 2, "pid": pid, "epoch": epoch, "enc": 1, "cb": 1, "kind": "compute"},
        {"ev": "commit", "n": 3, "pid": pid, "epoch": epoch, "cb": 1},
        {"ev": "complete", "n": 4, "pid": pid, "epoch": epoch, "cb": 1, "status": 4},
    ]
    ev_lines = [json.dumps(x) for x in ev if x["n"] != drop_ev_n]
    Path(f"{rec}.events.jsonl").write_text("".join(x + "\n" for x in ev_lines), encoding="utf-8")

    meta: list[dict] = []
    if not drop_start:
        meta.append({
            "phase": "start", "pid": pid, "epoch": epoch, "dispatches": 0,
            "format": "airlean-recording", "format_version": "2.5",
            "requires": ["snapshot-validity"],
        })
    if write_failed_seq is not None:
        meta.append({
            "phase": "note", "what": "write-failed", "file": "dispatches",
            "pid": pid, "epoch": epoch, "seq": write_failed_seq,
        })
    if not drop_exit:
        ex: dict = {"phase": "exit", "pid": pid, "epoch": epoch, "dispatches": 3}
        if unrecorded is not None:
            ex["unsupported"] = [unrecorded]
        meta.append(ex)
    Path(f"{rec}.meta.jsonl").write_text(
        "".join(json.dumps(m) + "\n" for m in meta), encoding="utf-8"
    )
    return rec


# --------------------------------------------------------------------------- V05-meta

def test_v05_meta_structured_gaps_non_rejecting(tmp_path):
    # Intact recording: zero gaps, complete.
    ok_rec = _write_small_rec(tmp_path / "ok")
    res = lean_gaps(ok_rec)
    assert res == {"gaps": [], "incomplete": False}

    # Missing dispatch seq=1: non-rejecting, structured gap reported.
    miss_rec = _write_small_rec(tmp_path / "miss", drop_seq=1)
    res_miss = lean_gaps(miss_rec)
    assert res_miss["incomplete"] is True
    assert any(
        g["kind"] == "missing-dispatches" and g["runs"] == [[1, 1]] and g["count"] == 1
        for g in res_miss["gaps"]
    ), res_miss

    # Torn last dispatch line + missing exit + missing event: all structured, no hard rejection.
    torn_rec = _write_small_rec(
        tmp_path / "torn", torn_dispatch=True, drop_exit=True, drop_ev_n=2,
    )
    res_torn = lean_gaps(torn_rec)
    kinds = {g["kind"] for g in res_torn["gaps"]}
    assert res_torn["incomplete"] is True
    assert {"torn-record", "missing-exit", "missing-events"} <= kinds, res_torn

    # Missing start line, write-failed, late dispatch, unrecorded feature.
    mc_rec = _write_small_rec(
        tmp_path / "meta_cases",
        drop_seq=1, write_failed_seq=1, extra_late=True,
        unrecorded="MTL4CommandQueue (Metal 4 dispatches are not recorded)",
    )
    res_mc = lean_gaps(mc_rec)
    mc_kinds = {g["kind"] for g in res_mc["gaps"]}
    assert {"write-failed", "late-dispatches", "unrecorded-feature"} <= mc_kinds, res_mc
    # write-failed accounts for seq=1 so missing-dispatches is not double-reported.
    assert "missing-dispatches" not in mc_kinds, res_mc

    ns_rec = _write_small_rec(tmp_path / "nostart", drop_start=True)
    res_ns = lean_gaps(ns_rec)
    assert any(g["kind"] == "missing-start" for g in res_ns["gaps"]), res_ns

    # Parity between `recread gaps` (airlean-test) and `coveragecheck` `{"gaps": REC}` (airlean-bin).
    proc = subprocess.run(
        [*leanexe.cmd("recread", "gaps", str(miss_rec))],
        capture_output=True, text=True, timeout=60,
    )
    assert proc.returncode == 0, proc.stderr
    rec_ans = json.loads(proc.stdout.strip())
    assert rec_ans["gaps"] == res_miss["gaps"]
    assert rec_ans["incomplete"] is True


# --------------------------------------------------------------------------- V29a

def test_v29a_aircheck_serve_parity_and_recovery(tmp_path):
    # Build verified and refuted fuzzcheck decider certificates (CPU-only, deterministic).
    good_cert = verify.decider_certificate(
        "fuzzcheck",
        {"kind": "numeric", "tier": CONFIRMED, "source": "fuzz", "kernel": "right_shift"},
        {"request": "id=0 op=torch.right_shift dt=int32 odt=int32 gpu=-12 ref=-1 x=-12 y=32"},
    )
    bad_cert = verify.decider_certificate(
        "fuzzcheck",
        {"kind": "numeric", "tier": CONFIRMED, "source": "fuzz", "kernel": "right_shift"},
        {"request": "id=0 op=torch.right_shift dt=int32 odt=int32 gpu=-1 ref=-1 x=-12 y=32"},
    )

    good_p = tmp_path / "good.json"
    bad_p = tmp_path / "bad.json"
    missing_p = tmp_path / "does-not-exist.json"
    good_p.write_text(json.dumps(good_cert), encoding="utf-8")
    bad_p.write_text(json.dumps(bad_cert), encoding="utf-8")

    # 1) Exact parity between one-shot and --serve mode (file path + inline cert_json).
    for p in (good_p, bad_p, missing_p):
        one_v, one_why = verify.lean_check(p, serve=False)
        srv_v, srv_why = verify.lean_check(p, serve=True)
        assert (srv_v, srv_why) == (one_v, one_why), (p, one_v, srv_v)
    assert verify.lean_check_serve(cert_json=good_cert)[0] == verify.VERIFIED
    assert verify.lean_check_serve(cert_json=bad_cert)[0] == verify.REFUTED

    # 2) Direct JSONL protocol test: bad request line does not kill the server; EOF exits 0.
    req_lines = "\n".join([
        json.dumps({"cert": str(good_p)}),
        "not valid json",
        json.dumps({"cert": str(bad_p)}),
        json.dumps({"cert_json": good_cert}),
    ]) + "\n"
    proc = subprocess.run(
        [*leanexe.cmd("airlean-check", "--serve")],
        input=req_lines, capture_output=True, text=True, timeout=60,
    )
    assert proc.returncode == 0, proc.stderr
    resps = [json.loads(ln) for ln in proc.stdout.splitlines() if ln.strip()]
    assert [r["verdict"] for r in resps] == ["verified", "cannot check", "refuted", "verified"]
    assert [r["exit"] for r in resps] == [0, 3, 1, 0]

    # 3) Automatic restart after killing persistent server processes.
    leanexe.stop_all()
    assert verify.lean_check_serve(good_p)[0] == verify.VERIFIED


# --------------------------------------------------------------------------- V44b/V45

def test_v44b_knownbits_overflow_sharpening(tmp_path):
    """KnownBits in Overflow.Check sharpens `and`/`or`/`xor`/`lshr` bounds cleanly with zero FP."""
    clean_ll = """\
target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32"
define void @kb_clean(float addrspace(1)* %out, i32 %tid) {
entry:
  %m = and i32 %tid, 255
  %x = xor i32 %m, 3
  %s = lshr i32 %x, 1
  %idx1 = zext i32 %s to i64
  %gep1 = getelementptr inbounds float, float addrspace(1)* %out, i64 %idx1
  store float 1.0, float addrspace(1)* %gep1, align 4
  %o = or i32 %s, 16
  %idx2 = zext i32 %o to i64
  %gep2 = getelementptr inbounds float, float addrspace(1)* %out, i64 %idx2
  store float 2.0, float addrspace(1)* %gep2, align 4
  ret void
}
!air.kernel = !{!0}
!0 = !{void (float addrspace(1)*, i32)* @kb_clean, !1, !2}
!1 = !{}
!2 = !{!3, !4}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1}
!4 = !{i32 1, !"air.thread_position_in_grid"}
"""
    req = {
        "text": clean_ll, "kernel": "kb_clean",
        "tptg": [64, 1, 1], "tgpg": [16, 1, 1], "tpg": [1024, 1, 1],
    }
    ans = leanexe.ask_json("overflowcheck", "KnownBits overflow test", [req])[0]
    assert "error" not in ans, ans
    assert ans["checked"] is True, ans
    accs = ans.get("accesses") or []
    assert len(accs) == 2, ans
    for a in accs:
        assert a["verdict"] == "clean" and a["fits64"] is True, a
    # `and 255` -> `xor 3` -> `lshr 1` stays in [0, 127], * 4 bytes = [0, 508].
    off1 = accs[0].get("off")
    assert off1 is not None and off1[0] >= 0 and off1[1] <= 508, accs[0]
    # `or 16` on [0, 127] sets bit 4 => [16, 127], * 4 bytes = [64, 508].
    off2 = accs[1].get("off")
    assert off2 is not None and off2[0] >= 64 and off2[1] <= 508, accs[1]

    # Buggy/fixed pair: shifting by 24 without masking overflows 32-bit index on large grid.
    ovf_ll = """\
target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32"
define void @kb_ovf(float addrspace(1)* %out, i32 %tid) {
entry:
  %m = mul i32 %tid, 1048576
  %idx = zext i32 %m to i64
  %gep = getelementptr inbounds float, float addrspace(1)* %out, i64 %idx
  store float 1.0, float addrspace(1)* %gep, align 4
  ret void
}
!air.kernel = !{!0}
!0 = !{void (float addrspace(1)*, i32)* @kb_ovf, !1, !2}
!1 = !{}
!2 = !{!3, !4}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1}
!4 = !{i32 1, !"air.thread_position_in_grid"}
"""
    ovf_ans = leanexe.ask_json("overflowcheck", "KnownBits overflow wrap test", [{
        "text": ovf_ll, "kernel": "kb_ovf",
        "tptg": [1, 1, 1], "tgpg": [4097, 1, 1], "tpg": [4097, 1, 1],
    }])[0]
    assert ovf_ans["accesses"][0]["verdict"] == "maywrap", ovf_ans


# --------------------------------------------------------------------------- V30a

def test_v30a_racedet_wordslot_and_vc_multi_writer(tmp_path):
    """Sem/RaceDet inline WordSlot (0/1/2/many records) and singleton VC detect multi-writer
    races cleanly and do not report false races when ordered by a threadgroup barrier."""
    from airlean.lean import stageb as leanstageb

    race_ll = """\
target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8-i16:16:16-i32:32:32-i64:64:64-f32:32:32"
@sh = internal addrspace(3) global [4 x i32] undef, align 4
declare void @air.wg.barrier(i32, i32)
define void @multi_writer_race(i32 addrspace(1)* %out, i32 %lid) {
entry:
  %p0 = getelementptr inbounds [4 x i32], [4 x i32] addrspace(3)* @sh, i64 0, i64 0
  store i32 %lid, i32 addrspace(3)* %p0, align 4
  %v = load i32, i32 addrspace(3)* %p0, align 4
  %z = zext i32 %lid to i64
  %op = getelementptr inbounds i32, i32 addrspace(1)* %out, i64 %z
  store i32 %v, i32 addrspace(1)* %op, align 4
  ret void
}
define void @multi_writer_safe(i32 addrspace(1)* %out, i32 %lid) {
entry:
  %z = zext i32 %lid to i64
  %idx = and i64 %z, 3
  %p = getelementptr inbounds [4 x i32], [4 x i32] addrspace(3)* @sh, i64 0, i64 %idx
  store i32 %lid, i32 addrspace(3)* %p, align 4
  call void @air.wg.barrier(i32 2, i32 1)
  %v = load i32, i32 addrspace(3)* %p, align 4
  %op = getelementptr inbounds i32, i32 addrspace(1)* %out, i64 %z
  store i32 %v, i32 addrspace(1)* %op, align 4
  ret void
}
!air.kernel = !{!0, !10}
!0 = !{void (i32 addrspace(1)*, i32)* @multi_writer_race, !1, !2}
!10 = !{void (i32 addrspace(1)*, i32)* @multi_writer_safe, !1, !2}
!1 = !{}
!2 = !{!3, !4}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1}
!4 = !{i32 1, !"air.thread_position_in_threadgroup"}
"""
    ll_p = tmp_path / "racedet.ll"
    ll_p.write_text(race_ll, encoding="utf-8")
    # 64 threads (2 SIMD groups) all writing word 0 -> spills WordSlot .empty -> .one -> .two -> .many!
    d_race = Dispatch(
        kernel="multi_writer_race", dispatch_kind="threads",
        grid=(64, 1, 1), threads_per_threadgroup=(64, 1, 1),
        buffers=[BufferBinding(0, 256, buffer_id="out", data=bytes(256), data_valid=True)],
    )
    rep_race = leanstageb.run_dispatch(str(ll_p), d_race)
    assert any(f.kind == "race" and f.tier == DEFINITE for f in rep_race.findings), rep_race.findings

    # 4 threads each writing distinct word with barrier -> zero races (no false positives).
    d_safe = Dispatch(
        kernel="multi_writer_safe", dispatch_kind="threads",
        grid=(4, 1, 1), threads_per_threadgroup=(4, 1, 1),
        buffers=[BufferBinding(0, 16, buffer_id="out", data=bytes(16), data_valid=True)],
    )
    rep_safe = leanstageb.run_dispatch(str(ll_p), d_safe)
    assert not any(f.kind == "race" for f in rep_safe.findings), rep_safe.findings


# --------------------------------------------------------------------------- V53a

def test_v53a_hazard_unwritten_ivs(tmp_path):
    """HazardUnwritten uses canonical sorted disjoint `Hazard.Ivs` for `unwritten_gap`."""
    # Written bytes: [4, 8) and [12, 16) out of [0, 32).
    w_bytes = bytearray(32)
    for i in range(4, 8):
        w_bytes[i] = 1
    for i in range(12, 16):
        w_bytes[i] = 1
    (tmp_path / "w.bin").write_bytes(bytes(w_bytes))

    side = {
        "dir": str(tmp_path),
        "complete": True,
        "error": "",
        "tgs": [1, 1],
        "masks": [False, True, False],
        "final": False,
        "input": False,
    }
    ans = leanexe.ask_json(
        "hazardcheck", "unwritten_gap Ivs test",
        [{"unwritten_gap": [[side, 0, 32], [side, 4, 16], [side, 0, 65536]]}],
    )[0]
    assert "error" not in ans, ans
    gaps = ans["unwritten_gap"]
    assert gaps[0] == [[0, 4], [8, 12], [16, 32]]
    assert gaps[1] == [[8, 12]]
    # Large extent [0, 65536) with short 32-byte write mask: tail [16, 65536) coalesced cleanly.
    assert gaps[2] == [[0, 4], [8, 12], [16, 65536]]


# --------------------------------------------------------------------------- V62b

def test_v62b_explain_causal_slice_and_cli_flag():
    steps = [
        {"line": 10, "instruction": "%tid = call i32 @air.thread_position_in_grid()", "value": "5", "src": "k.metal:4"},
        {"line": 11, "instruction": "%noise = add i32 %tid, 99", "value": "104", "src": "k.metal:5"},
        {"line": 12, "instruction": "%idx = shl i32 %tid, 2", "value": "20", "src": "k.metal:6"},
        {"line": 13, "instruction": "%other = mul i32 %noise, 3", "value": "312", "src": "k.metal:7"},
        {"line": 14, "instruction": "%ptr = getelementptr float, float addrspace(1)* %buf, i32 %idx", "value": "0x10050", "src": "k.metal:8"},
    ]
    fault_instr = "%val = load float, float addrspace(1)* %ptr, align 4"
    sl = causal_slice(steps, fault_instr, fault_line=15)
    lines = [s["line"] for s in sl]
    # Unrelated %noise (line 11) and %other (line 13) are pruned; minimal chain 10 -> 12 -> 14 -> 15 remains.
    assert lines == [10, 12, 14, 15], sl
    assert [s["role"] for s in sl] == ["def", "def", "def", "fault"]

    rendered = format_causal_slice(sl, len(steps))
    assert "causal slice (3 of 5 trace instructions" in rendered[0]
    assert any("<- fault" in ln and "AIR line 15" in ln for ln in rendered)

    # CLI parser accepts `--causal-slice` on `airlean explain`.
    ns = build_parser().parse_args(["explain", "rec.jsonl", "--seq", "0", "--causal-slice"])
    assert ns.causal_slice is True
    ns_default = build_parser().parse_args(["explain", "rec.jsonl", "--seq", "0"])
    assert ns_default.causal_slice is False


# --------------------------------------------------------------------------- V63e

def test_v63e_agent_docs_and_html_svg_timeline():
    llms = REPO / "llms.txt"
    skill = REPO / "skills" / "airlean" / "SKILL.md"
    assert llms.is_file() and skill.is_file()
    llms_text = llms.read_text(encoding="utf-8")
    assert "Python searches, Lean decides" in llms_text
    assert "airlean check" in llms_text and "airlean verify" in llms_text
    skill_text = skill.read_text(encoding="utf-8")
    assert skill_text.startswith("---\nname: airlean\n")
    assert "airlean explain" in skill_text

    # Empty findings doc produces empty SVG string.
    empty_doc = {
        "schema": "airlean-findings", "schema_version": 1, "airlean_version": "0.1.0",
        "exit_code": 0, "cwd": ".", "findings": [], "coverage": {"launches": 0, "full": 0},
    }
    assert render_timeline_svg(empty_doc) == ""

    # Findings doc with single-dispatch + inter-dispatch race renders timeline SVG with arcs.
    doc = {
        "schema": "airlean-findings",
        "schema_version": 1,
        "airlean_version": "0.1.0",
        "exit_code": 1,
        "cwd": ".",
        "findings": [
            {
                "kind": "oob-read", "tier": DEFINITE, "kernel": "k_oob", "line": 42, "src": "",
                "message": "oob read", "details": {"seq": 0},
            },
            {
                "kind": "dispatch-race", "tier": CONFIRMED, "kernel": "k_reader", "line": 0, "src": "",
                "message": "RAW race",
                "details": {"seq_a": 1, "seq_b": 2, "kernel_a": "k_writer", "kernel_b": "k_reader"},
            },
            {
                "kind": "race", "tier": SUSPECT, "kernel": "k_sus", "line": 12, "src": "",
                "message": "suspect", "details": {"seq": 3},
            },
        ],
        "coverage": {"launches": 4, "full": 4},
    }
    svg = render_timeline_svg(doc)
    assert svg.startswith("<svg ") and svg.endswith("</svg>")
    assert "<title>Dispatch timeline" in svg
    assert "<path " in svg  # inter-dispatch race arc
    assert "#0" in svg and "#1" in svg and "#2" in svg and "#3" in svg
    assert 'href="#finding-' in svg

    page = html_report(doc)
    assert "<h2>Dispatch Timeline</h2>" in page
    assert '<div class="timeline">' in page
    assert "<svg " in page
    # Strictly offline: no external http(s) script/link/img assets.
    assert 'src="http' not in page and 'href="http' not in page
