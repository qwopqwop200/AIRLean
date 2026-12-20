"""The verdict rules in Lean, against expected answers (docs/lean.md
"Verdict rules").

`lake exe airlean-bin verdictcheck` (lean/Cmd/VerdictCheck.lean) alone decides the tier guards, the preview gate
and the known-bug labels (airlean/engine/findings.py), stage D's decision (airlean/gpu/diffexec.py), stage
A's rules (airlean/gpu/check.py) and the float-CAS lint (airlean/air/lint.py). The requests below
are built here from fixed seeds: the tables, random findings and observations, every 16-bit
pattern for the format signature, random compare-exchange loops. Lean's answers must equal the
expected answers in tests/fixtures/lean_verdict_expected.json.gz, recorded on 2026-12-14 from
the Python rules of that time, which agreed with Lean on every request (the Python rules are
gone since). "stage-a" was recorded again on 2026-12-15, when the nondeterminism requests began
to name the kernel's AIR instead of an atomics flag: every answer is the one
recorded before for the flag the file stands for, plus the atomics verdictcheck read. "known" was
recorded again on 2026-12-15 for Lean's own known-bug table, when the unreported bugs' entries
moved to their bug folders: every answer is the one recorded before with those entries' labels
left out. A change of the requests (a new KNOWN_BUGS entry, a new pool value) fails until the
expected answers are recorded again from Lean's, checked by hand.
"""
from __future__ import annotations

import functools
import gzip
import hashlib
import json
import random
import struct
import subprocess
from pathlib import Path

import pytest
import verdict_tables_ref as tables
from conftest import lean_bin

from airlean.engine import findings
from airlean.gpu import diffexec
from airlean.record import reader as recording

pytestmark = pytest.mark.lean
EXPECTED = Path(__file__).resolve().parents[1] / "fixtures" / "lean_verdict_expected.json.gz"


@pytest.fixture(scope="module")
def verdictcheck() -> Path:
    return lean_bin("verdictcheck") / "verdictcheck"


def lean(binary: Path, reqs: list) -> list:
    import leandiff
    prefix = "tests/data/leandiff/"
    resolved = [
        {**q, "ll": str(leandiff.corpus_dir() / q["ll"].removeprefix(prefix))}
        if isinstance(q.get("ll"), str) and q["ll"].startswith(prefix)
        else q
        for q in reqs
    ]
    r = subprocess.run([str(binary)], input="".join(json.dumps(q) + "\n" for q in resolved),
                       capture_output=True, text=True, timeout=600, cwd=Path(__file__).resolve().parents[2])
    assert r.returncode == 0, r.stderr
    return [json.loads(x) for x in r.stdout.splitlines()]


def digest(reqs: list) -> str:
    return hashlib.sha256(json.dumps(reqs, sort_keys=True).encode()).hexdigest()[:16]


@functools.cache
def expected() -> dict:
    """name -> {"requests": digest of the requests, "answers": the distinct answers, "index":
    the answer of each request, as an index into answers}."""
    with gzip.open(EXPECTED, "rt") as f:
        return json.load(f)


def check(binary: Path, name: str, reqs: list, e: dict | None = None, extra: dict | None = None) -> list:
    """Lean's answers to reqs (each with the fields `extra` added), which must be the expected
    answers recorded for `name` (or `e`)."""
    e = e or expected()[name]
    assert digest(reqs) == e["requests"], (
        f"the requests of {name} changed: check Lean's answers to them and record them in {EXPECTED.name}")
    if extra:
        reqs = [dict(q, **extra) for q in reqs]
    got = lean(binary, reqs)
    assert len(got) == len(reqs) == len(e["index"])
    bad = [(q, g, w) for q, g, i in zip(reqs, got, e["index"]) if g != (w := e["answers"][i])]
    assert not bad, (f"{len(bad)} of {len(reqs)} differ; first: request {json.dumps(bad[0][0])[:2000]}, "
                     f"Lean {json.dumps(bad[0][1])[:1000]}, expected {json.dumps(bad[0][2])[:1000]}")
    return got


# ----------------------------------------------------------------------------------- tables

def _table(kbs) -> list:
    """Known-bug entries as verdictcheck's `tables` lists them."""
    return [{"id": kb.id, "lib": kb.lib, "kernels": list(kb.kernels), "kinds": list(kb.kinds), "title": kb.title,
             "upstream": kb.upstream, "order": kb.order, "last_affected": kb.last_affected, "fixed": list(kb.fixed),
             "macos": list(kb.macos), "when": kb.when, "documented": kb.documented} for kb in kbs]


def test_tables_are_pythons(verdictcheck):
    """The tables the Lean rules use equal the tests' copies (tests/verdict_tables_ref.py) and
    Python's data (a new known bug or preview entry is made in lean/AIRLean/Verdict/Guards.lean and
    the copy, or in a bug folder; a new producer or a changed constant in Guards.lean too). The
    bug folders' known bugs (airlean.engine.bugdb) come in with the request, in their `order`."""
    from airlean.engine import bugdb
    from airlean.hazard import DEVICE_MAX_THREADS, M4_TG_MEMORY_WORKS, OBSERVED_UNORDERED, apicheck
    from airlean.hazard.gpu_error import _PROGRAM_ERROR_CODES
    from airlean.hazard.host import IN_FLIGHT
    (t, alone) = lean(verdictcheck, [{"op": "tables", "known_bugs": bugdb.json_items("known_bugs.json")},
                                     {"op": "tables"}])
    assert t["known_bugs"] == _table(tables.known_bugs())
    assert alone["known_bugs"] == _table(tables.KNOWN_BUGS)
    assert t["preview"] == tables.PREVIEW and set(t["rules"]) == set(findings.LEAN)
    assert set(t["observed_unordered"]) == {r for (r, _d), v in OBSERVED_UNORDERED.items() if v}
    assert {d for (_r, d) in OBSERVED_UNORDERED} == {"RAW", "WAR", "WAW"}
    assert set(t["program_error_codes"]) == _PROGRAM_ERROR_CODES and set(t["in_flight"]) == set(IN_FLIGHT)
    assert (t["device_max_threads"], t["tg_memory_works"], t["completed"]) == (
        DEVICE_MAX_THREADS, M4_TG_MEMORY_WORKS, recording.COMPLETED)
    assert t["api_validation"] == apicheck.VALIDATION and tuple(t["sig_caps"]) == tables.SIG_CAPS
    assert tuple(t["packages"]) == tables.PACKAGES and tuple(t["branched"]) == findings.BRANCHED


# ----------------------------------------------------------------------------- random findings



# ----------------------------------------------------------------------------- random findings

INTS = [-1, 0, 1, 2, 3, 4, 9, 12, 16, 256, 1024, 65536, 70000]
FLAGS = [True, False, None, 0, 1, "x"]
CAPS = ["atomics: final values may depend on the order", "pointer fixups: memory", "sampled",
        "interpreter findings: race/definite", "tensor operations: preview", "it's tainted"]
SIGS = ["half-bits-in-bfloat", "bfloat-bits-in-half", None]
API_MSG, API_KIND = next(iter(__import__("airlean.hazard.apicheck", fromlist=["VALIDATION"]).VALIDATION.items()))
POOL = {
    "inputs_exact": FLAGS, "dead": FLAGS, "replay_skipped": FLAGS, "exact_address": FLAGS,
    "residency_complete": FLAGS, "unretained": FLAGS, "committed": FLAGS, "signals": FLAGS,
    "seen_later": FLAGS, "accessed": FLAGS, "apple_code": [False, False, True, None], "symb_condition": ["i >= n", "", None],
    "witness_tg": [None, [0, 0, 0]], "cmpxchg_line": [None, 0, 9], "predicate": ["oeq", "", None],
    "observed": ["gpu-validation", "neighbour-fill", True, None, "x"],
    "fill": [{"observed": True}, {"observed": False}, {}, None],
    "offset": INTS, "size": INTS, "bytes": INTS, "threadgroups_executed": INTS + [None],
    "threadgroups_launched": INTS + [None, (1 << 26) + 3], "grid": [[(1 << 26) + 3, 1, 1], [1 << 32, 1, 1],
                                                                    [(1 << 32) + 64, 2, 1], [1, 1], [], None, [1.5], [True]],
    "kind": ["threads", "threadgroups", None, 1], "scope_simdgroups": [2, 4, None], "launch_simdgroups": [2, 4, None],
    "what": ["threads-per-threadgroup", "threadgroup-memory", None, "x"],
    "tpt": [[1024, 1, 1], [1025, 1, 1], [512, 2, 2], [256, 1, 1], [], None], "max_threads": [0, 256, 1024, 1025, 2048, None],
    "static": INTS + [None], "dynamic": INTS + [None],
    "relation": ["concurrent-encoder", "cross-encoder", "cross-command-buffer", "cross-queue",
                 "cross-queue-tracked", None],
    "directions": [["RAW"], ["WAR", "WAW"], [], ["XYZ"], None, "RAW"],
    "op_a": ["dispatch", "blit"], "op_b": ["dispatch", "blit"], "seq_a": [1, 2], "seq_b": [1, 2],
    "replay": [{"status": "ok", "ref_stable": True, "differs": 3}, {"status": "ok", "ref_stable": False},
               {"status": "failed", "ref_stable": True, "differs": 1}, None],
    "error_code": [1, 3, 9, 10, 12, None, "x", True], "later_ops": [0, 1, 2, None],
    "cpu": ["read", "write"], "gpu": ["read", "write"], "status": [0, 1, 2, 3, 4, 5],
    "use": ["value stored", "", None], "seq_p": [1, 2], "seq_q": [1, 2],
    "raw": [["Invalid load"], [], None], "buffers": [[1], [], None],
    "path": ["exact", "approx", None], "caps": "caps", "signature": [["half-bits-in-bfloat"], None, []],
    "elements": "elements", "n_elements": [None, 0, 1, 2, 70], "misaligned_models": [{"confirmed": True},
                                                                                     {"confirmed": False}, None],
    "round_to": [None, 0, 4], "how": ["free", "purgeable"], "tids": [[5, 5], [5, 6], [0, 6], None, []],
    "validation": [API_MSG + " 0x1", "unused binding", None, ""],
    "order": [0, 1, None, False], "code": ["lib:/System/Library/x", "lib:/usr/lib/x", None, 3],
    "rule": ["dispatch-race-war-waw", "dispatch-race", None], "via": ["linked-pipeline", None],
    "promoted_from": ["definite", "suspect", "confirmed", None],
}
KINDS = ["oob-read", "oob-write", "race", "launch-limit", "dispatch-race", "gpu-error", "host-race",
         "unwritten-read", "float-cas-compare", "gpu-interp-mismatch", "misaligned", "non-resident",
         "use-after-free", "api-concurrent-use", "precision-loss", "uninit-read", "infinite-loop",
         "special-values", "oob-annotated"]
TIERS = ["confirmed", "definite", "definite", "confirmed", "suspect"]
ORIGINS = ["", "mps (unsupported)", "a textures-bound(unsupported)", "x\tfoo(unsupported) y",
           "x (unsupported)", "icb"]
THREADS = [None, [[0, 0, 0], [0, 0, 0]], [[0, 0, 0], [1, 0, 0]]]


def _value(rng, k):
    v = POOL[k]
    if v == "caps":
        return rng.sample(CAPS, rng.randint(0, 2)) if rng.random() < 0.9 else None
    if v == "elements":
        sig = rng.choice(SIGS)
        return [{"signature": sig if rng.random() < 0.8 else rng.choice(SIGS)} for _ in range(rng.randint(0, 3))]
    return rng.choice(v)


# the kinds each producer's rule accepts (and one it does not)
SOURCE_KINDS = {
    "sem": ["oob-read", "oob-write", "race", "non-resident", "precision-loss"], "hazard-sem": ["oob-read", "race"],
    "tensor-op": ["oob-read", "launch-limit"], "symb": ["oob-write", "race"], "lint": ["float-cas-compare", "race"],
    "launch": ["launch-limit", "race"], "hazard": ["dispatch-race", "race"], "hazard-launch": ["launch-limit", "race"],
    "hazard-gpu-error": ["gpu-error", "race"], "hazard-host": ["host-race", "race"],
    "hazard-unwritten": ["unwritten-read", "race"], "gpu-validation": ["oob-read", "oob-write", "race"],
    "gpu-nondeterminism": ["race", "oob-read"], "diffexec": ["gpu-interp-mismatch", "misaligned", "race"],
    "api-lifetime": ["use-after-free", "race"], "api-concurrent": ["api-concurrent-use", "race"],
    "api-validation": sorted(set(__import__("airlean.hazard.apicheck", fromlist=["VALIDATION"]).VALIDATION.values())) + ["race"],
    "api-residency": ["non-resident", "race"], "precision": ["precision-loss"], "live-validation": ["oob-read", "race"],
}


# a finding each producer's rule lets keep its tier: (kind, tier, details)
VALID = {
    "sem": ("oob-read", "definite", {"offset": 16, "size": 16, "bytes": 4}),
    "hazard-sem": ("race", "definite", {"offset": 0}),
    "tensor-op": ("launch-limit", "definite", {"scope_simdgroups": 4, "launch_simdgroups": 2}),
    "symb": ("oob-write", "definite", {"witness_tg": [0, 0, 0], "symb_condition": "i >= n"}),
    "lint": ("float-cas-compare", "definite", {"cmpxchg_line": 9, "predicate": "oeq"}),
    "launch": ("launch-limit", "definite", {"grid": [(1 << 26) + 3, 1, 1], "tpt": [64, 1, 1], "kind": "threadgroups",
                                            "threadgroups_executed": 3, "threadgroups_launched": (1 << 26) + 3}),
    "hazard": ("dispatch-race", "confirmed", {"relation": "concurrent-encoder", "directions": ["RAW"],
                                              "bytes": 4, "op_a": "dispatch", "seq_a": 1, "op_b": "dispatch",
                                              "seq_b": 2, "replay": {"status": "ok", "ref_stable": True,
                                                                     "differs": 3}}),
    "hazard-launch": ("launch-limit", "confirmed", {"what": "threads-per-threadgroup", "tpt": [1025, 1, 1],
                                                    "max_threads": 2048, "replay_skipped": True}),
    "hazard-gpu-error": ("gpu-error", "confirmed", {"error_code": 3, "later_ops": 1}),
    "hazard-host": ("host-race", "definite", {"cpu": "read", "gpu": "write", "status": 2}),
    "hazard-unwritten": ("unwritten-read", "definite", {"bytes": 4, "use": "value stored", "seq_p": 1, "seq_q": 2}),
    "gpu-validation": ("oob-write", "confirmed", {"inputs_exact": True, "raw": ["Invalid store"]}),
    "gpu-nondeterminism": ("race", "confirmed", {"inputs_exact": True, "buffers": [1]}),
    "diffexec": ("gpu-interp-mismatch", "confirmed", {"path": "approx", "caps": ["sampled"],
                                                      "signature": ["half-bits-in-bfloat"],
                                                      "elements": [{"signature": "half-bits-in-bfloat"}] * 2}),
    "api-lifetime": ("use-after-free", "definite", {"how": "free", "unretained": True, "committed": True,
                                                    "status": 2, "accessed": True}),
    "api-concurrent": ("api-concurrent-use", "definite", {"tids": [5, 6]}),
    "api-validation": (API_KIND, "definite", {"validation": API_MSG + " 0x1"}),
    "api-residency": ("non-resident", "definite", {"exact_address": True, "residency_complete": True}),
    "live-validation": ("oob-read", "confirmed", {"order": 0}),
}


def random_finding(rng) -> dict:
    """Mostly a finding its producer's rule accepts (VALID) with a few fields changed or
    dropped; else one of a random producer with random fields."""
    if rng.random() < 0.7:
        source = rng.choice(sorted(VALID))
        kind, tier, det = VALID[source]
        det = dict(det, source=source)
        for k in rng.sample(sorted(POOL), rng.choice([0, 0, 1, 1, 2, 3])):
            det[k] = _value(rng, k)
        for k in [k for k in det if k != "source" and rng.random() < 0.05]:
            del det[k]
        kind = kind if rng.random() < 0.9 else rng.choice(KINDS)
        tier = tier if rng.random() < 0.9 else rng.choice(TIERS)
    else:
        source = rng.choice(sorted(SOURCE_KINDS) + ["fuzz", "boundary-rows", None])
        det = {k: _value(rng, k) for k in POOL if rng.random() < 0.3}
        if source is not None or rng.random() < 0.5:
            det["source"] = source
        kind, tier = rng.choice(SOURCE_KINDS.get(source, KINDS)), rng.choice(TIERS)
    if det.get("source") == "api-lifetime" and det.get("status") is None:
        det["status"] = 4                       # int(None): Python raises
    return {"kind": kind, "tier": tier, "kernel": "k", "message": "m",
            "line": 3, "src": "", "thread": rng.choice(THREADS[1:]), "other_thread": rng.choice(THREADS),
            "address": None, "dispatch_origin": rng.choice(ORIGINS[:1] * 4 + ORIGINS), "details": det}


def guard_requests() -> list:
    rng = random.Random(20261214)
    fs = [random_finding(rng) for _ in range(1500)]
    return ([{"op": "guard", "finding": f} for f in fs]
            + [{"op": "preview", "finding": f, "preview": rng.random() < 0.3} for f in fs[:500]])


def test_guards_and_preview_gate(verdictcheck):
    reqs = guard_requests()
    got = check(verdictcheck, "guards", reqs)
    kept = sum(q["op"] == "guard" and g["violation"] is None and q["finding"]["tier"] != "suspect"
               for q, g in zip(reqs, got))
    assert kept > 500 and sum(q["op"] == "guard" and g["violation"] is not None for q, g in zip(reqs, got)) > 300
    assert sum(q["op"] == "preview" and g["mark"] for q, g in zip(reqs, got)) > 50


# ------------------------------------------------------------------------------- known bugs

OWNERS = ["library mlx 0.32.4", "library mlx 0.32.5", "library mlx 0.33.0", "library mlx 0.32.5rc1",
          "library mlx 0.32", "library mlx", "library torch 2.15.0", "library torch 2.15.1",
          "library torch 2.16.0a0+git1", "library ggml", "library /x/site-packages/mlx/lib/mlx.metallib",
          "library /x/site-packages/torch/lib/k.metallib", "library loaded from memory (owner not recorded)",
          "runtime-compiled source", "generated code (MLX JIT)", "generated code (torch.compile)",
          "your kernel (mx.fast.metal_kernel)", "Apple framework (MPS)", "metallib /opt/mlx/mlx.metallib",
          "metallib /opt/app/kernels.metallib", "unknown", ""]
SNIPPETS = ["'offset'", "'scales'", "'w'", "'v'", "simdgroup_sums", ".v2i32 ", "x",
            "offset -8 of setBytes(12) 'in_strides'", "offset -8 of setBytes() 'in_strides'"]
ADDRESSES = [None, "buffer(2)+4 (size 16)", "buffer(0)+4 (size 16)", "threadgroup 4",
             "buffer(1) aka buffer(2) (size 4)", "device 0x10"]


def _kernel(rng, table) -> str:
    """A kernel name made from a glob of the table, or a random one."""
    kb = rng.choice(table)
    g = rng.choice(kb.kernels)
    out, i = "", 0
    while i < len(g):
        c = g[i]
        if c == "*":
            out += rng.choice(["", "x", "_dv80_", "_dv64", "float_", "_dv"])
        elif c == "[":
            j = g.index("]", i)
            out += rng.choice("v0a9_")
            i = j
        else:
            out += c
        i += 1
    return out if rng.random() < 0.9 else rng.choice(["k", "rope", "softmax_x", "kernel_flash_attn_ext_vec_dv80"])


def known_requests(table) -> list:
    rng = random.Random(4962)
    reqs = []
    for _ in range(1500):
        kb = rng.choice(table)
        f = {"kind": rng.choice(list(kb.kinds) + ["oob-read", "race"]), "tier": "definite", "kernel": _kernel(rng, table),
             "message": " ".join(rng.sample(SNIPPETS, rng.randint(0, 2))), "address": rng.choice(ADDRESSES),
             "details": {"owner": rng.choice(OWNERS), "source": rng.choice(["sem", "gpu-validation"]),
                         "signature": rng.choice([["half-bits-in-bfloat"], ["bfloat-bits-in-half"], None])}}
        reqs.append({"op": "known", "finding": f, "macos": rng.choice(["27.2", "27.1", "28.0", "26.5.1", ""])})
    return reqs


def test_known_bug_labels(verdictcheck):
    """Lean's own table (Guards.lean knownBugs), no bug folder's entries."""
    got = check(verdictcheck, "known", known_requests(tables.KNOWN_BUGS))
    assert sum(bool(a["known_bugs"]) for a in got) > 125


def test_known_bug_labels_with_the_bug_folders(verdictcheck):
    """The table with the private bug folders' entries (airlean.engine.bugdb), sent with each request,
    against the answers the private root keeps (_lean/known_expected.json.gz: Lean's answers when
    those entries were in Guards.lean). Publishing a bug (moving its folder into bugdb/) leaves
    the merged table, and so these answers, unchanged."""
    from airlean.engine import bugdb
    root = bugdb.private_root()
    f = root / "_lean" / "known_expected.json.gz" if root else None
    if f is None or not f.is_file():
        pytest.skip("no private bug folders")
    with gzip.open(f, "rt") as fh:
        e = json.load(fh)
    got = check(verdictcheck, "known (bug folders)", known_requests(tables.known_bugs()), e,
                {"known_bugs": bugdb.json_items("known_bugs.json")})
    assert sum(bool(a["known_bugs"]) for a in got) > 125


def test_known_bug_entry_conditions(verdictcheck):
    """The conditions a bug folder's entry can have (Lean's When.ofJson), their order in the
    table, and the requests that are not an entry."""
    e = {"id": "X1", "lib": "mlx", "kernels": ["k_*"], "kinds": ["oob-read"], "title": "t", "upstream": "u",
         "order": 15}
    cases = [  # when, finding fields, labelled
        ("always", {}, True),
        ("device_only", {"address": "threadgroup t (size 4) +4"}, False),
        ("device_only", {"address": "buffer(0) 'a' (size 4) +4"}, True),
        ({"address_arg": "buffer(3)"}, {"address": "buffer(1) 'b' = buffer(3) 'c' (size 8) +8"}, True),
        ({"address_arg": "buffer(3)"}, {"address": "buffer(1) 'b' (size 8) buffer(3)"}, False),
        ({"address_arg": "buffer(3)"}, {"address": "device 0x10"}, True),
        ({"named_number": ["at offset -4 of setBytes(", ") 'p'"]}, {"message": "at offset -4 of setBytes(16) 'p'"}, True),
        ({"named_number": ["at offset -4 of setBytes(", ") 'p'"]}, {"message": "at offset -4 of setBytes() 'p'"}, False),
        ({"named_kernel_number": ["'q'", "_n", 32]}, {"message": "'q'", "kernel": "k_n_n48"}, True),
        ({"named_kernel_number": ["'q'", "_n", 32]}, {"message": "'q'", "kernel": "k_n64"}, False),
        ({"named_kernel_number": ["'q'", "_n", 32]}, {"message": "'q'", "kernel": "k_m"}, False),
        ({"named_kernel_number": ["'q'", "_n", 32]}, {"message": "'r'", "kernel": "k_n48"}, False),
        ({"signature": "s1"}, {"details": {"signature": ["s0", "s1"]}}, True),
        ({"signature": "s1"}, {"details": {"signature": None}}, False),
        ({"named_or_gpu": ["'z'"]}, {"details": {"source": "gpu-validation"}}, True),
        ({"named": ["'z'"]}, {"message": "of 'z'"}, True),
    ]
    reqs = []
    for when, fields, _ in cases:
        f = {"kind": "oob-read", "tier": "definite", "kernel": "k_1", "message": "m", "address": None,
             "details": {"owner": "library mlx 0.32.5"}, **fields}
        reqs.append({"op": "known", "finding": f, "macos": "", "known_bugs": [dict(e, when=when)]})
    got = lean(verdictcheck, reqs)
    assert [[h["id"] for h in a["known_bugs"]] for a in got] == [["X1"] if c[2] else [] for c in cases]
    # placed by order between Lean's entries, and the same entry twice is two labels
    (t,) = lean(verdictcheck, [{"op": "tables", "known_bugs": [dict(e, order=5), e, dict(e, order=500)]}])
    ids = [x["id"] for x in t["known_bugs"]]
    assert ids[0] == "X1" and ids[2] == "X1" and ids[-1] == "X1" and ids[1] == tables.KNOWN_BUGS[0].id
    for bad in ({"order": -1}, {"order": None}, {"when": {"named": "x"}}, {"when": "never"}, {"macos": ["1"]},
                {"kernels": "k_*"}, {"title": None}):
        (a,) = lean(verdictcheck, [{"op": "known", "finding": reqs[0]["finding"], "known_bugs": [dict(e, **bad)]}])
        assert "error" in a, bad


# ----------------------------------------------------------------------------------- stage D

def _bits(kind, v) -> int:
    if kind == "half":
        return struct.unpack("<H", struct.pack("<e", v))[0]
    return struct.unpack("<I", struct.pack("<f", v))[0] >> 16


def signature_requests() -> list:
    """Every GPU bit pattern against the smallest subnormal (where float64 differences round)
    and 2.0 (where the two readings are close); the patterns near the other format's encoding
    of the edges of both formats (smallest normal, largest finite, negatives); random pairs."""
    rng = random.Random(7)
    reqs = []
    for kind, es in (("half", [0x03FF, 0x0400, 0x7BFF, 0x8001, 0xBC00, 0x3C00]),
                     ("bfloat", [0x3380, 0x0080, 0x7F7F, 0x8001, 0xBF80, 0x3F80])):
        cases = [(e, g) for e in (0x0001, 0x4000) for g in range(65536)]
        for e in es:
            v = diffexec._decode(kind, e.to_bytes(2, "little"))
            other = _bits("bfloat", v) if kind == "half" else _bits("half", max(-65504.0, min(v, 65504.0)))
            cases += [(e, (other + dg) % 65536) for dg in range(-64, 65)]
        cases += [(rng.randrange(65536), rng.randrange(65536)) for _ in range(5000)]
        reqs.append({"op": "mismatch", "path": "exact", "kind": kind, "caps": ["sampled"], "full": False,
                     "mis": False, "elements": [[2, e, g, True] for e, g in cases]})
    return reqs


def test_format_signature_all_patterns(verdictcheck):
    got = check(verdictcheck, "signatures", signature_requests())
    assert sum(s is not None for g in got for s in g["signatures"]) > 50


def stage_d_requests() -> list:
    rng = random.Random(1)
    reqs = []
    for _ in range(1200):
        kind = rng.choice([None, "float", "half", "bfloat"])
        els = []
        for _ in range(rng.choice([0, 1, 1, 2, 3, 70])):
            size = rng.choice([2, 2, 4, 1, 8]) if kind != "float" else rng.choice([4, 4, 2])
            e = rng.randrange(1 << (8 * size))
            if size == 2 and kind in ("half", "bfloat") and rng.random() < 0.6:
                v = rng.choice([3.0, 0.0898, 0.75, -1.5, 1e-6, 2.0])
                other = "bfloat" if kind == "half" else "half"
                e, g = _bits(kind, v), _bits(other, v)
            else:
                g = rng.choice([e, rng.randrange(1 << (8 * size)), 0x7FC0, 0x7E00, 0x7FC00000])
                g %= 1 << (8 * size)
                if rng.random() < 0.2 and size in (2, 4):
                    e = g | 1 if size == 4 else 0x7E01      # NaN pairs
            els.append([size, e, g, rng.random() < 0.9])
        reqs.append({"op": "mismatch", "path": rng.choice(["exact", "approx"]), "kind": kind,
                     "caps": rng.sample(CAPS, rng.choice([0, 0, 1, 2])), "full": rng.random() < 0.7,
                     "mis": rng.random() < 0.2, "elements": els})
    for _ in range(400):
        models = [{"round_to": r, "matches": False,
                   **({"why": "no load moved"} if rng.random() < 0.2 else
                      {"mismatches": rng.choice([0, 0, 1]), "covered": rng.choice([True, False]),
                       "exact_bytes": rng.choice([0, 8]), "approx_elems": rng.choice([0, 2])})}
                  for r in rng.sample([4, 8, 16], rng.randint(0, 3))]
        reqs.append({"op": "misaligned", "blocked": rng.choice([[], [], ["interpreter sampled threadgroups"]]),
                     "models": models})
    return reqs


def test_stage_d_decisions(verdictcheck):
    got = check(verdictcheck, "stage-d", stage_d_requests())
    tiers = [g.get("tier") for g in got]
    assert tiers.count("confirmed") > 120 and tiers.count("suspect") > 120
    assert sum(g.get("confirmed") is True for g in got) > 30



# ----------------------------------------------------------------------------------- stage A

VAL = ["Invalid load in 'device' address space at offset 12",
       "Invalid store in 'threadgroup' or 'device' address space at offset 4096",
       "Invalid atomic load in 'device' address space at GPU address 0x1a2B",
       "Invalid atomic in 'device' address space at offset 8",
       "Invalid atomic x in y in 'device' address space at offset 7",
       "Invalid load in 'Device' address space at offset 1", "Invalid load in 'device' address space at ",
       "Invalid loadx in 'device' address space at offset 3", "Invalid store in 'device' or 'X' address space at offset 5",
       "Invalid load in 'device' address space at offset 012"]
FN = ['executing compute function "k"', 'executing compute function: "other"', 'executing compute function ""',
      "Stack Overflow executing compute function", ""]


def _message(rng) -> str:
    if rng.random() < 0.15:
        return rng.choice(["* frame #0: k() - a.metal:3:1", "* frame #1: x", "noise"])
    parts = rng.sample(VAL, rng.randint(0, 2)) + [rng.choice(FN)]
    rng.shuffle(parts)
    return rng.choice([" ", "; ", "\n"]).join(parts)


def stage_a_requests() -> list:
    rng = random.Random(3)
    reqs = [{"op": "validation", "messages": [_message(rng) for _ in range(rng.randint(0, 4))], "kernel": "k",
             "exact": rng.random() < 0.8, "late": rng.random() < 0.2, "sure": rng.random() < 0.8,
             "may_form_pointers": rng.choice([True, False, None])} for _ in range(1500)]
    return reqs + [{"op": "nondet", "exact": a, "plain_ok": b, "ll": c, "differs": d, "fixups": e, "oob": o}
                   for a in (True, False) for b in (True, False) for c in NONDET_LL
                   for d in (True, False) for e in (True, False) for o in (True, False)]


# the kernel's AIR, which verdictcheck reads for atomics (relative to the repository, where `lean`
# runs it): with atomics, without, none
NONDET_LL = ("tests/data/leandiff/dlb_scan_relacq-3edbdf7998/kernel.ll", "tests/data/leandiff/k-13b8c9c1b9/kernel.ll",
             None)


def test_stage_a_rules(verdictcheck):
    got = check(verdictcheck, "stage-a", stage_a_requests())
    assert sum(r["tier"] == "confirmed" for g in got if "reports" in g for r in g["reports"]) > 100
    assert sum(g.get("tier") == "confirmed" for g in got) == 1     # the one nondet case with every condition


# ------------------------------------------------------------------------------ float-CAS lint

PREDS = ["false", "oeq", "ogt", "oge", "olt", "ole", "one", "ord", "ueq", "ugt", "uge", "ult", "ule",
         "une", "uno", "true"]


def _cas_function(rng: random.Random, name: str) -> str:
    """A compare-exchange loop with random callee, compare, operands, attachments and branch."""
    callee, ret = rng.choice([("air.atomic.global.cmpxchg.weak.f32", "float"),
                              ("air.atomic.local.cmpxchg.strong.f32", "float"),
                              ("air.atomic.global.cmpxchg.weak.i32", "i32"),
                              ("air.atomic.global.xchg.f32", "float"),
                              ("air.atomic.global.load.f32", "float")])
    ptr = "float" if ret == "float" else "i32"
    a, b = rng.choice([("%r", "%v"), ("%v", "%r"), ("%v", "%w"), ("%r", "1.0")])
    if ret != "float":
        a, b = "%v", "%w"
    pred = rng.choice(PREDS)
    md = rng.choice(["", ", !dbg !7"])
    cond = rng.choice(["%c", "%c", "%z"])
    tail = (f"  br i1 {cond}, label %loop, label %done{md}\n" if rng.random() < 0.8 else
            "  %s = select i1 %c, float %v, float %w\n  br label %done\n")
    return (f"define void @{name}({ptr} addrspace(1)* %p, {ptr}* %e, float %v, float %w, i1 %z) {{\n"
            "entry:\n  br label %loop\nloop:\n"
            f"  store {ptr} {'%v' if ret == 'float' else '0'}, {ptr}* %e\n"
            f"  %r = {rng.choice(['', 'tail ', 'notail '])}call {rng.choice(['', 'fast '])}{ret} @{callee}("
            f"{ptr} addrspace(1)* %p, {ptr}* %e, {ptr} {'%v' if ret == 'float' else '0'}, i32 0, i32 0, i32 2, i1 true)"
            f"{rng.choice(['', md])}\n"
            f"  %c = fcmp {rng.choice(['', 'fast '])}{pred} float {a}, {b}{md}\n" + tail +
            "done:\n  ret void\n}\n")


def lint_requests() -> list:
    from test_air_lint import BAD, GOOD, NOBRANCH, ORDERING
    rng = random.Random(11)
    texts = [BAD, GOOD, NOBRANCH, ORDERING, BAD.replace("%72, %81\n", "%72, %81, !dbg !12\n")]
    texts += ["\n".join(_cas_function(rng, f"k{j}") for j in range(rng.randint(1, 3))) for _ in range(600)]
    return [{"op": "lint", "text": t} for t in texts]


def test_float_cas_lint(verdictcheck):
    got = check(verdictcheck, "lint", lint_requests())
    assert bool(got[0]["findings"]) and not got[1]["findings"]
    assert sum(bool(g.get("findings")) for g in got) > 30
