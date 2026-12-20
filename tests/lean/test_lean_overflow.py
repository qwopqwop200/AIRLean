"""The 32-bit index overflow analysis in Lean (`lake exe airlean-bin overflowcheck`, lean/Cmd/OverflowCheck.lean)
on tests/kernels/overflow_cases.metal.

A `clean` access is proved: no narrow value on its offset wraps (theorems `clean_sound`,
`acc_exact`), under the same realism assumptions as the search, and is not searched. A search
report's model, run as a thread of the Lean model, wraps there (`run_sound`). With a recorded
launch the corner threads run: a wrap there with no data, no `nsw`/`nuw` on the way and inside
the buffer is DEFINITE.
"""
from __future__ import annotations

from functools import cache
from pathlib import Path

import pytest
from air_ref import air_file
from air_ref.parse import load_kernel
from conftest import lean_bin

from airlean.air.compile import compile_metal
from airlean.checks import overflow
from airlean.errors import ToolError
from airlean.lean import airinfo


def lean_request(module, kname, **kw):
    ll = air_file(module)
    return overflow.lean_request(ll, kname, airinfo.kernel(ll, kname), **kw)

SRC = Path(__file__).parents[1] / "kernels" / "overflow_cases.metal"

pytestmark = [pytest.mark.lean, pytest.mark.toolchain]

# (line of the access in the AIR, kind) -> Lean verdict, free sizes
FREE = {
    "ovf_i32_mul": {"load": "clean", "store": "maywrap"},
    "ovf_row": {"store": "maywrap"},
    "ovf_i64_mul": {"load": "clean", "store": "clean"},
    "ovf_uint_int": {"load": "clean", "store": "maywrap"},
    "ovf_uint_int_unguarded": {"load": "clean", "store": "maywrap"},
    "ovf_guarded": {"load": "clean", "store": "clean"},
    "ovf_vec_or": {"load": "clean", "store": "clean"},
    "ovf_rest": {"load": "clean", "store": "maywrap"},
    "ovf_acc_select": {"load": "maywrap", "store": "clean"},
    "ovf_acc_data": {"load": "clean", "store": "maywrap"},
    "ovf_swizzle": {"load": "clean", "store": "maywrap"},
    "ovf_bool_xor": {"load": "clean", "store": "maywrap"},
}


@pytest.fixture(scope="module")
def exe() -> Path:
    return lean_bin("overflowcheck") / "overflowcheck"


@cache
def _ll() -> str:
    return str(compile_metal(SRC))


def _ask(kernel, **kw):
    (a,) = overflow.lean_run([lean_request(load_kernel(_ll(), kernel), kernel, **kw)])
    assert a.get("error") is None and a["checked"], a
    return a


@pytest.mark.parametrize("kernel", sorted(FREE))
def test_free_verdicts(exe, kernel):
    a = _ask(kernel)
    assert {x["kind"]: x["verdict"] for x in a["accesses"]} == FREE[kernel]


def test_two_paths_of_one_pointer(exe):
    """The load's guard (stride < 2, tid.y < 1024) bounds the product: clean; the store's path
    does not. The `dst` store indexes with zext(tid.x) only."""
    a = _ask("ovf_two_paths")
    v = [(x["kind"], x["arg"], x["verdict"]) for x in a["accesses"]]
    assert v == [("load", 2, "clean"), ("load", 0, "clean"), ("store", 1, "clean"),
                 ("store", 0, "maywrap")]
    store = a["accesses"][3]
    assert store["flags"] == ["nsw"] and store["points"]


@pytest.mark.parametrize("kernel", ["ovf_row", "ovf_two_paths", "ovf_rest", "ovf_acc_select", "ovf_swizzle"])
def test_search_reports_wrap_in_lean(exe, kernel):
    """Every search report is on an access Lean cannot prove clean, and its model wraps there;
    here the search reports every access Lean does not prove clean."""
    (r,) = overflow.analyze_ll(_ll(), [kernel], budget_s=3600.0)
    assert r.error is None and r.reports
    a = _ask(kernel, witness=[x["model"] for x in r.reports])
    for rep, run in zip(r.reports, a["runs"]):
        acc = [x for x in a["accesses"] if (x["line"], x["kind"]) == (rep["air_line"], rep["access"])]
        assert acc and all(x["verdict"] == "maywrap" for x in acc)
        found = [f for f in run["found"] if f["id"] in {x["id"] for x in acc}]
        assert found and not found[0]["tainted"] and found[0]["ex"] == rep["exact_offset"]
    # the accesses Lean proves clean are the ones the search does not report
    reported = {(x["air_line"], x["access"]) for x in r.reports}
    assert reported == {(x["line"], x["kind"]) for x in a["accesses"] if x["verdict"] != "clean"}


def test_lean_clean_accesses_are_not_searched(exe):
    (r,) = overflow.analyze_ll(_ll(), ["ovf_two_paths"], budget_s=3600.0)
    assert r.lean_clean == 3 and r.lean_error is None and [x["air_line"] for x in r.reports] == [126]
    assert r.searched == [(126, "store")]


def _launch(rec, tptg, tgpg):
    return {"rec": rec, "tptg": tptg, "tgpg": tgpg, "tpg": [a * b for a, b in zip(tptg, tgpg)]}


def test_recorded_wrap_is_definite(exe):
    """out += tid.z * n in uint (no nsw): n = 2^20 wraps at threadgroup z = 4096."""
    n = {(1, 0, 32): 1 << 20}
    a = _ask("ovf_uint_int_unguarded", launch=_launch(n, [64, 1, 1], [1, 1, 4097]))
    (d,) = overflow.lean_definite(a)
    assert d["kind"] == "store" and d["wrap"]["ex"] == 1 << 34 and d["wrap"]["ir"] == 0
    assert d["wrap"]["thread"]["tgid.z"] == 4096
    a = _ask("ovf_uint_int_unguarded", launch=_launch(n, [64, 1, 1], [1, 1, 4096]))
    assert [x["verdict"] for x in a["accesses"]] == ["clean", "clean"]
    assert overflow.lean_definite(a) == []


def test_recorded_bool_xor_follows_the_branch(exe):
    """The store runs only when `lid < 100000` and `n > 5` differ (an `xor i1`): never with
    n = 2^20, so no DEFINITE although tg.z * n wraps; with n = 3 it runs and wraps."""
    big = _ask("ovf_bool_xor", launch=_launch({(1, 0, 32): 1 << 20}, [64, 1, 1], [1, 1, 4097]))
    assert overflow.lean_definite(big) == []
    z = (1 << 32) // 3 + 1
    small = _ask("ovf_bool_xor", launch=_launch({(1, 0, 32): 3}, [64, 1, 1], [1, 1, z]))
    (d,) = overflow.lean_definite(small)
    th = d["wrap"]["thread"]
    assert th["tgid.z"] == z - 1 and d["wrap"]["ex"] == 4 * (3 * (z - 1) + th["lid.x"])


def test_recorded_nsw_wrap_is_not_definite(exe):
    """int(tid.y) * 4096 wraps for tid.y >= 2^19, but the product is `mul nsw`: the wrap is
    undefined behaviour the compiler may evaluate in 64 bits, so it stays a report."""
    a = _ask("ovf_row", launch=_launch({}, [32, 8, 1], [1, 75000, 1]))
    (store,) = a["accesses"]
    assert store["wrap"] and store["flags"] == ["nsw"] and overflow.lean_definite(a) == []
    a = _ask("ovf_row", launch=_launch({}, [32, 8, 1], [1, 60000, 1]))
    assert a["accesses"][0]["verdict"] == "clean"


FC_AIR = """
@fc = linkonce_odr hidden local_unnamed_addr addrspace(2) externally_initialized constant i32 undef, section "air.fc_initializer", align 4

define void @k(float addrspace(1)* %out, i32 %lid) {
  %n = load i32, i32 addrspace(2)* @fc, align 4
  %m = add i32 %n, -1
  %x = call i32 @llvm.umax.i32(i32 %m, i32 100)
  %z = zext i32 %x to i64
  %p = getelementptr inbounds float, float addrspace(1)* %out, i64 %z
  store float 1.0, float addrspace(1)* %p, align 4
  ret void
}

declare i32 @llvm.umax.i32(i32, i32)

!air.kernel = !{!0}
!0 = !{void (float addrspace(1)*, i32)* @k, !1, !2}
!1 = !{}
!2 = !{!3, !4}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"out"}
!4 = !{i32 1, !"air.thread_index_in_threadgroup", !"air.arg_type_name", !"uint", !"air.arg_name", !"lid"}
"""


def test_recorded_unknown_function_constant_is_data(exe):
    """umax(fc - 1, 100) wraps only for fc = 0. A recorded launch whose function constant value is
    unknown must not pick one: the wrap the model finds is tainted, never DEFINITE (it was, with
    the model's default 0, although fc = 7 makes the access clean)."""
    from air_ref.parse import parse_module
    from test_sem_ir import DL
    m = parse_module(DL + FC_AIR, "fc.ll")
    launch = _launch({}, [64, 1, 1], [1, 1, 1])

    def ask(fcv):
        (a,) = overflow.lean_run([lean_request(m, "k", fc_values=fcv, launch=launch)])
        return a
    unknown, zero, seven = ask(None), ask({"fc": 0}), ask({"fc": 7})
    assert unknown["accesses"][0]["wrap"]["tainted"] and overflow.lean_definite(unknown) == []
    (d,) = overflow.lean_definite(zero)
    assert d["wrap"]["ex"] == 400 and d["wrap"]["ir"] == 4 * (2 ** 32 - 1)
    assert [x["verdict"] for x in seven["accesses"]] == ["clean"]


def test_recording_reports_definite(exe, tmp_path, monkeypatch, capsys):
    """`airlean.overflow` on a recording: the recorded n and grid make the unsigned batch offset
    wrap; the report names the thread."""
    import json

    from test_recording import _put, _rec

    from airlean.dispatch import BytesBinding, Dispatch
    from airlean.record.reader import FORMAT
    with open(tmp_path / "r.jsonl.blobs", "wb") as f:
        bid = _put(f, SRC.read_bytes())
    d = Dispatch(kernel="ovf_uint_int_unguarded", grid=(1, 1, 4097),
                 threads_per_threadgroup=(64, 1, 1),
                 bytes_args=[BytesBinding(1, (1 << 20).to_bytes(4, "little"))])
    line = {**json.loads(d.to_json()), "source": None, "source_blob": bid, "fmt": 2}
    meta = [{"phase": "start", "pid": 0, "format": FORMAT, "format_version": "2.0",
             "requires": ["snapshot-validity", "blob-store"]}]
    rec = _rec(tmp_path, [json.dumps(line)], meta)
    (r,) = overflow.analyze_recording(rec)
    (x,) = r.lean_definite
    assert x["wrap"]["ex"] == 1 << 34 and x["wrap"]["thread"]["tgid.z"] == 4096
    assert r.reports == []      # not searched
    overflow.main([str(rec)])
    assert "DEFINITE overflow  ovf_uint_int_unguarded  store" in capsys.readouterr().out


def test_without_overflowcheck_is_a_tool_failure(monkeypatch, capsys):
    """No Lean executables: exit 4 naming `airlean setup --lean`, never the search alone (the
    kernel's arguments come from verdictcheck, its accesses from overflowcheck)."""
    monkeypatch.setattr("airlean.lean.exe.BIN", Path("/nonexistent"))
    with pytest.raises(ToolError, match="(overflowcheck|verdictcheck).*airlean setup --lean"):
        overflow.analyze_ll(_ll(), ["ovf_row"], budget_s=3600.0)
    assert overflow.main([_ll(), "-k", "^ovf_row$"]) == 4
    assert "airlean setup --lean" in capsys.readouterr().err


def test_unparsable_air_is_not_checked(exe):
    """overflowcheck parses the .ll itself (lean/AIRLean/IR/Parse.lean): a module it rejects is
    an error answer, so no access is clean by Lean, and the next request is answered."""
    bad = {"kernel": "k", "text": "define void @k() {\n  %1 = load ptr, ptr null\n}\n"}
    good = lean_request(load_kernel(_ll(), "ovf_guarded"), "ovf_guarded")
    a, b = overflow.lean_run([bad, good])
    assert a["error"].startswith("parse error at line 2") and "checked" not in a, a
    assert b.get("error") is None and b["checked"], b


def _kmeta(kname: str, arg1_type: str = "int", arg1_space: int = 2) -> str:
    return (
        "\n!air.kernel = !{!0}\n"
        f"!0 = !{{void (float addrspace(1)*, i32 addrspace({arg1_space})*, i32)* @{kname}, !1, !2}}\n"
        "!1 = !{}\n"
        "!2 = !{!3, !4, !5}\n"
        '!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", '
        '!"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", '
        'i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"out"}\n'
        f'!4 = !{{i32 1, !"air.buffer", !"air.location_index", i32 1, i32 1, !"air.read", '
        f'!"air.address_space", i32 {arg1_space}, !"air.arg_type_size", i32 4, '
        f'!"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"{arg1_type}", '
        '!"air.arg_name", !"arg1"}\n'
        '!5 = !{i32 2, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", '
        '!"air.arg_name", !"tid"}\n'
    )


def test_malformed_request_fields_return_error(exe):
    """LBUG056: malformed or negative request fields return an error rather than coercing."""
    from test_sem_ir import DL

    ir = (
        DL
        + "define void @k_ok(float addrspace(1)* %out, i32 addrspace(2)* %arg1, i32 %tid) {\n"
        + "  ret void\n}\n"
        + _kmeta("k_ok")
    )
    base = {"kernel": "k_ok", "text": ir}
    bad_reqs = [
        {**base, "tptg": [1, 2]},
        {**base, "tptg": [-1, 1, 1]},
        {**base, "rec": [[1, 0, 32]]},
        {**base, "rec": [["bad", 0, 32, 1]]},
        {**base, "fc": [["g"]]},
        {**base, "fc": [["g", "bad"]]},
        {**base, "cap": -1},
        {**base, "fuel": -5},
        {**base, "search": {"launch": {"tptg": [-1, 1, 1]}}},
    ]
    good_null_opt = {
        **base,
        "cap": None,
        "fuel": None,
        "tptg": None,
        "fc": [["g", None]],
    }
    answers = overflow.lean_run(bad_reqs + [good_null_opt])
    for req, ans in zip(bad_reqs, answers[:-1]):
        assert "error" in ans and "checked" not in ans, (req, ans)
    ok = answers[-1]
    assert ok.get("error") is None and ok["checked"], ok


def test_unknown_ptr_icmp_null_not_folded_constant(exe):
    """LBUG065: icmp eq/ne on unknown-root pointer and null must not fold to a constant."""
    from test_sem_ir import DL

    ir = (
        DL
        + """
define void @k_ptr_null(float addrspace(1)* %out, i64 %raw, i32 %tid) {
entry:
  %p = inttoptr i64 %raw to float addrspace(1)*
  %isnull = icmp eq float addrspace(1)* %p, null
  br i1 %isnull, label %then, label %exit
then:
  %m = mul i32 %tid, 65536
  %z = zext i32 %m to i64
  %q = getelementptr inbounds float, float addrspace(1)* %out, i64 %z
  store float 1.0, float addrspace(1)* %q, align 4
  br label %exit
exit:
  ret void
}
!air.kernel = !{!0}
!0 = !{void (float addrspace(1)*, i64, i32)* @k_ptr_null, !1, !2}
!1 = !{}
!2 = !{!3, !4, !5}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"out"}
!4 = !{i32 1, !"air.arg_type_size", i32 8, !"air.arg_type_align_size", i32 8, !"air.arg_type_name", !"ulong", !"air.arg_name", !"raw"}
!5 = !{i32 2, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"tid"}
"""
    )
    req = {
        "kernel": "k_ptr_null",
        "text": ir,
        "recorded": True,
        "rec": [],
        "tptg": [1, 1, 1],
        "tgpg": [65537, 1, 1],
        "tpg": [65537, 1, 1],
    }
    (ans,) = overflow.lean_run([req])
    assert ans.get("error") is None and ans["checked"], ans
    assert overflow.lean_definite(ans) == [], ans


def test_struct_typename_prefix_not_trusted_for_sign(exe):
    """LBUG066: struct typeName starting with 'int' (e.g. 'int_params') must not bypass sign guard."""
    from test_sem_ir import DL

    body = """
define void @k_sign(float addrspace(1)* %out, i32 addrspace(2)* %arg1, i32 %tid) {
entry:
  %v = load i32, i32 addrspace(2)* %arg1, align 4
  %m = sub i32 0, %v
  %idx = sext i32 %m to i64
  %p = getelementptr inbounds float, float addrspace(1)* %out, i64 %idx
  store float 1.0, float addrspace(1)* %p, align 4
  ret void
}
"""
    struct_req = {
        "kernel": "k_sign",
        "text": DL + body + _kmeta("k_sign", arg1_type="int_params"),
        "recorded": True,
        "rec": [[1, 0, 32, 1 << 31]],
        "tptg": [1, 1, 1],
        "tgpg": [1, 1, 1],
        "tpg": [1, 1, 1],
    }
    scalar_req = {
        **struct_req,
        "text": DL + body + _kmeta("k_sign", arg1_type="int"),
    }
    a_struct, a_scalar = overflow.lean_run([struct_req, scalar_req])
    assert a_struct.get("error") is None and a_struct["checked"], a_struct
    assert overflow.lean_definite(a_struct) == [], a_struct
    assert a_scalar.get("error") is None and a_scalar["checked"], a_scalar
    assert len(overflow.lean_definite(a_scalar)) == 1, a_scalar


def test_alloca_select_not_forwarded_stale(exe):
    """LBUG067: alloca address flowing through select must not forward stale constants."""
    from test_sem_ir import DL

    ir = (
        DL
        + """
define void @k_alloca_sel(float addrspace(1)* %out, i32 addrspace(2)* %arg1, i32 %tid) {
entry:
  %a = alloca i32, align 4
  %b = alloca i32, align 4
  store i32 0, i32* %a, align 4
  %s = load i32, i32 addrspace(2)* %arg1, align 4
  %mul = mul i32 %tid, %s
  %cond = icmp eq i32 %tid, 0
  %p = select i1 %cond, i32* %a, i32* %b
  store i32 %mul, i32* %p, align 4
  %idx32 = load i32, i32* %a, align 4
  %idx64 = sext i32 %idx32 to i64
  %q = getelementptr inbounds float, float addrspace(1)* %out, i64 %idx64
  store float 1.0, float addrspace(1)* %q, align 4
  ret void
}
"""
        + _kmeta("k_alloca_sel")
    )
    (ans,) = overflow.lean_run([{"kernel": "k_alloca_sel", "text": ir}])
    assert ans.get("error") is None and ans["checked"], ans
    stores = [x for x in ans["accesses"] if x["kind"] == "store"]
    assert len(stores) == 1 and stores[0]["verdict"] == "maywrap", ans
    assert overflow.lean_definite(ans) == [], ans


def test_inline_budget_precheck_and_reject_cache(exe):
    """LBUG068: repeated calls to an over-budget helper skip redundant recursive inlining."""
    from test_sem_ir import DL

    helper_blks = ["h0:\n  br label %h1\n"] + [
        f"h{i}:\n  br label %h{i + 1}\n" for i in range(1, 260)
    ]
    helper_blks.append("h260:\n  ret i32 %x\n")
    calls = "\n".join(f"  %r{i} = call i32 @big(i32 %tid)" for i in range(16))
    ir = (
        DL
        + "define internal i32 @big(i32 %x) {\n"
        + "".join(helper_blks)
        + "}\n"
        + "define void @k_bigcalls(float addrspace(1)* %out, i32 addrspace(2)* %arg1, i32 %tid) {\n"
        + "entry:\n"
        + calls
        + "\n  %idx = sext i32 %r15 to i64\n"
        + "  %p = getelementptr inbounds float, float addrspace(1)* %out, i64 %idx\n"
        + "  store float 1.0, float addrspace(1)* %p, align 4\n"
        + "  ret void\n}\n"
        + _kmeta("k_bigcalls")
    )
    (ans,) = overflow.lean_run([{"kernel": "k_bigcalls", "text": ir}])
    assert ans.get("error") is None and ans["checked"], ans
    stores = [x for x in ans["accesses"] if x["kind"] == "store"]
    assert len(stores) == 1 and stores[0]["verdict"] == "maywrap", ans


def test_sdiv_int_min_minus_one_is_tainted_ub(exe):
    """LBUG074: sdiv/srem (INT_MIN, -1) is immediate UB and must not produce DEFINITE overflow."""
    from test_sem_ir import DL

    ir = (
        DL
        + """
define void @k_sdiv_ovf(float addrspace(1)* %out, i32 addrspace(2)* %arg1, i32 %tid) {
entry:
  %x = load i32, i32 addrspace(2)* %arg1, align 4
  %q = sdiv i32 %x, -1
  %idx = sext i32 %q to i64
  %p = getelementptr inbounds float, float addrspace(1)* %out, i64 %idx
  store float 1.0, float addrspace(1)* %p, align 4
  ret void
}
"""
        + _kmeta("k_sdiv_ovf", arg1_type="int")
    )
    req = {
        "kernel": "k_sdiv_ovf",
        "text": ir,
        "recorded": True,
        "rec": [[1, 0, 32, 1 << 31]],
        "tptg": [1, 1, 1],
        "tgpg": [1, 1, 1],
        "tpg": [1, 1, 1],
    }
    (ans,) = overflow.lean_run([req])
    assert ans.get("error") is None and ans["checked"], ans
    assert overflow.lean_definite(ans) == [], ans
