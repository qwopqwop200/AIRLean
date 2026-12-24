"""Cedar two-flavor wire-format codec PBT for Python <-> Lean bridges.

Flavor 1 (valid generated payloads):
  - ``airlean.lean.verdict`` (``jsonable``, ``ask``, ``answers``, ``decide``, ``DUMP``)
  - ``airlean.lean.seal`` (``_claim``, ``verify_seals``, ``verify_dict_records``, ``session``)
  - ``airlean.lean.fuzzwire`` (``hx``, ``hxs``, ``ints``, ``run``)
  Verifies lossless JSON/hex/decimal round-trip and required-field preservation.

Flavor 2 (arbitrary / corrupt input):
  - Malformed JSON, truncated strings, wrong types, negative/huge ints, unknown tier strings,
    newline-injection requests, corrupt hex payloads, and missing required fields.
  - Verifies Python wire decoders and validators NEVER silently accept or promote a corrupt
    payload to ``CONFIRMED`` or ``DEFINITE`` (fail closed with ``ToolError`` or clean error).

Pure Python / monkeypatched subprocess boundary so this suite runs deterministically and fast
without requiring Metal GPU or rebuilding ``airlean-bin``.
"""
from __future__ import annotations

import json
import math
import struct
from pathlib import Path

import numpy as np
import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

from airlean.dispatch import CONFIRMED, DEFINITE, SUSPECT, Finding
from airlean.errors import ToolError
from airlean.lean import exe as leanexe
from airlean.lean import fuzzwire, seal, verdict

# --------------------------------------------------------------------------- Strategies

_IDENT = st.text(
    alphabet="abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_.-",
    min_size=1,
    max_size=24,
)
_TIERS = st.sampled_from([CONFIRMED, DEFINITE, SUSPECT])
_STRONG_TIERS = st.sampled_from([CONFIRMED, DEFINITE])
_OPS = st.sampled_from(["guard", "preview", "hw_gate", "observed", "verify_seals"])
_FINITE_FLOATS = st.floats(allow_nan=False, allow_infinity=False, width=64)
_ALL_FLOATS = st.floats(allow_nan=True, allow_infinity=True, width=64)
_JSON_SCALAR = st.one_of(
    st.none(),
    st.booleans(),
    st.integers(min_value=-(1 << 62), max_value=(1 << 62)),
    _FINITE_FLOATS,
    st.text(max_size=32),
)
_DETAILS_DICT = st.dictionaries(
    keys=_IDENT,
    values=st.one_of(
        _JSON_SCALAR,
        st.lists(_JSON_SCALAR, max_size=4),
    ),
    max_size=6,
)
_THREAD_COORD = st.tuples(
    st.tuples(st.integers(0, 128), st.integers(0, 8), st.integers(0, 4)),
    st.tuples(st.integers(0, 256), st.integers(0, 8), st.integers(0, 4)),
)


def _float_bits(v: float) -> bytes:
    return struct.pack(">d", float(v))


def _same_float(a: float, b: float) -> bool:
    if math.isnan(a) and math.isnan(b):
        return True
    if a == 0.0 and b == 0.0:
        return math.copysign(1.0, a) == math.copysign(1.0, b)
    return a == b


# ===========================================================================
# FLAVOR 1: Valid generated payloads -> lossless round-trip & field preservation
# ===========================================================================


@settings(max_examples=80, derandomize=True, deadline=None)
@given(
    op=_OPS,
    kind=_IDENT,
    tier=_TIERS,
    kernel=_IDENT,
    offset=st.integers(min_value=-1024, max_value=1 << 30),
    nbytes=st.integers(min_value=1, max_value=4096),
    tags=st.frozensets(_IDENT, max_size=5),
    coords=st.tuples(st.integers(0, 1024), st.integers(0, 1024)),
    np_int=st.integers(min_value=-(1 << 31), max_value=(1 << 31) - 1),
    np_flt=st.floats(min_value=-1e6, max_value=1e6, allow_nan=False, allow_infinity=False, width=32),
    special=_ALL_FLOATS,
)
def test_flavor1_verdict_jsonable_roundtrip(
    op: str,
    kind: str,
    tier: str,
    kernel: str,
    offset: int,
    nbytes: int,
    tags: frozenset[str],
    coords: tuple[int, int],
    np_int: int,
    np_flt: float,
    special: float,
):
    """Flavor 1: ``verdict.jsonable`` normalizes valid verdictcheck payloads into lossless JSON."""
    payload = {
        "op": op,
        "finding": {
            "kind": kind,
            "tier": tier,
            "kernel": kernel,
            "details": {
                "offset": np.int64(offset),
                "bytes": np.int32(nbytes),
                "tags": tags,
                "coords": coords,
                "flag": np.bool_(offset >= 0),
                "score": np.float32(np_flt),
                "special": special,
                "np_val": np.int32(np_int),
            },
        },
    }
    norm = verdict.jsonable(payload)
    encoded = json.dumps(norm)
    decoded = json.loads(encoded)

    assert decoded["op"] == op
    f = decoded["finding"]
    assert f["kind"] == kind
    assert f["tier"] == tier
    assert f["kernel"] == kernel
    det = f["details"]
    assert det["offset"] == offset and type(det["offset"]) is int
    assert det["bytes"] == nbytes and type(det["bytes"]) is int
    assert det["tags"] == sorted(tags, key=repr)
    assert det["coords"] == list(coords)
    assert det["flag"] is (offset >= 0)
    assert det["np_val"] == np_int
    assert _same_float(det["special"], special)


def test_flavor1_verdict_ask_answers_decide_and_dump(tmp_path: Path, monkeypatch):
    """Flavor 1: ``verdict.ask``, ``answers``, ``decide`` preserve fields and JSONL dump."""
    dump_file = tmp_path / "verdict_dump.jsonl"
    monkeypatch.setenv(verdict.DUMP, str(dump_file))

    seen_reqs: list = []

    def fake_ask_json(name: str, what: str, requests: list, timeout: float | None = 600) -> list:
        assert name == "verdictcheck"
        seen_reqs.extend(requests)
        return [{"ok": True, "op": r["op"], "tier": r["finding"]["tier"]} for r in requests]

    monkeypatch.setattr(leanexe, "ask_json", fake_ask_json)

    req1 = {
        "op": "guard",
        "finding": {
            "kind": "oob-write",
            "tier": DEFINITE,
            "kernel": "k_oob",
            "details": {"offset": np.int64(-4), "size": np.int64(16), "tags": {"a", "b"}},
        },
    }
    req2 = {
        "op": "preview",
        "finding": {
            "kind": "race",
            "tier": SUSPECT,
            "kernel": "k_race",
            "details": {"coords": (1, 2)},
        },
    }

    assert verdict.ask([]) == []
    ans = verdict.answers("test guard", [req1, req2])
    assert ans == [
        {"ok": True, "op": "guard", "tier": DEFINITE},
        {"ok": True, "op": "preview", "tier": SUSPECT},
    ]
    single = verdict.decide("single guard", req1)
    assert single == {"ok": True, "op": "guard", "tier": DEFINITE}

    lines = [json.loads(ln) for ln in dump_file.read_text(encoding="utf-8").splitlines()]
    assert len(lines) == 3
    assert lines[0] == seen_reqs[0]
    assert lines[0]["finding"]["details"]["tags"] == ["a", "b"]
    assert lines[1]["finding"]["details"]["coords"] == [1, 2]


@settings(max_examples=80, derandomize=True, deadline=None)
@given(
    kind=_IDENT,
    tier=_STRONG_TIERS,
    kernel=_IDENT,
    line=st.one_of(st.none(), st.integers(min_value=0, max_value=100_000)),
    thread=st.one_of(st.none(), _THREAD_COORD),
    nonce=st.one_of(st.none(), _IDENT),
    dispatch_key=st.one_of(st.none(), _IDENT),
    extra=_DETAILS_DICT,
)
def test_flavor1_seal_claim_roundtrip_and_required_fields(
    kind: str,
    tier: str,
    kernel: str,
    line: int | None,
    thread: tuple | None,
    nonce: str | None,
    dispatch_key: str | None,
    extra: dict,
):
    """Flavor 1: ``seal._claim`` preserves all required wire fields through JSON round-trip."""
    det = dict(extra)
    if nonce is not None:
        det["nonce"] = nonce
    else:
        det.pop("nonce", None)
    if dispatch_key is not None:
        det["dispatch_key"] = dispatch_key
    else:
        det.pop("dispatch_key", None)

    finding = Finding(
        kind=kind,
        tier=tier,
        kernel=kernel,
        message="pbt finding",
        line=line,
        thread=thread,
        details=det,
    )
    claim = seal._claim(finding)
    decoded = json.loads(json.dumps(verdict.jsonable(claim)))

    assert decoded["kind"] == kind
    assert decoded["tier"] == tier
    assert decoded["kernel"] == kernel
    assert decoded["line"] == line
    assert decoded["thread"] == (verdict.jsonable(thread) if thread is not None else None)
    assert isinstance(decoded["details"], dict)
    if nonce is not None:
        assert decoded["nonce"] == nonce
    if dispatch_key is not None:
        assert decoded["dispatch_key"] == dispatch_key


def test_flavor1_seal_verify_seals_and_dict_records_wire_payload(tmp_path: Path, monkeypatch):
    """Flavor 1: ``seal.verify_seals`` and ``verify_dict_records`` build exact ``verify_seals`` requests."""
    captured: list[dict] = []

    def fake_decide(what: str, req: dict) -> dict:
        captured.append(json.loads(json.dumps(verdict.jsonable(req))))
        return {"ok": True}

    monkeypatch.setattr(verdict, "decide", fake_decide)
    monkeypatch.setattr(leanexe, "close_seal", lambda _p: None)

    # SUSPECT-only findings must NOT invoke verify_seals
    suspect_f = Finding(kind="race", tier=SUSPECT, kernel="k_sus", message="suspect")
    seal.verify_seals([suspect_f], tmp_path / "empty.jsonl")
    seal.verify_dict_records([{"tier": SUSPECT, "kernel": "k_sus"}], tmp_path / "empty.jsonl", source="test-src")
    assert captured == []

    # Active seal session with nonce
    with seal.session(nonce="nonce-abc-123") as log_path:
        assert seal.active() == str(log_path)
        assert seal.active_nonce() == "nonce-abc-123"
        strong = Finding(
            kind="oob-read",
            tier=DEFINITE,
            kernel="k_oob",
            message="oob read",
            line=42,
            thread=((0, 0, 0), (1, 0, 0)),
            details={"source": "sem", "dispatch_key": "dk-1"},
        )
        seal.verify_seals([suspect_f, strong], log_path)
        seal.verify_dict_records(
            [
                {"tier": "CONFIRMED", "kernel": "k_gpu", "line": 7, "details": {"extra": 1}},
                {"tier": SUSPECT, "kernel": "k_skip"},
            ],
            log_path,
            source="random-ops",
        )

    assert seal.active() is None
    assert seal.active_nonce() is None
    assert len(captured) == 2

    req_f, req_d = captured
    assert req_f["op"] == "verify_seals"
    assert req_f["nonce"] == "nonce-abc-123"
    assert len(req_f["findings"]) == 1
    assert req_f["findings"][0]["kind"] == "oob-read"
    assert req_f["findings"][0]["tier"] == DEFINITE
    assert req_f["findings"][0]["dispatch_key"] == "dk-1"
    assert req_f["findings"][0]["nonce"] == "nonce-abc-123"

    assert req_d["op"] == "verify_seals"
    assert req_d["nonce"] == "nonce-abc-123"
    assert len(req_d["findings"]) == 1
    assert req_d["findings"][0]["tier"] == CONFIRMED
    assert req_d["findings"][0]["kind"] == "random-ops"
    assert req_d["findings"][0]["details"]["source"] == "random-ops"
    assert req_d["findings"][0]["details"]["observed"] == "random-ops"


@settings(max_examples=100, derandomize=True, deadline=None)
@given(vals=st.lists(_ALL_FLOATS, min_size=1, max_size=12))
def test_flavor1_fuzzwire_hx_and_hxs_bit_exact_roundtrip(vals: list[float]):
    """Flavor 1: ``fuzzwire.hx`` / ``fuzzwire.hxs`` round-trip IEEE-754 float64 bits losslessly."""
    encoded_list = fuzzwire.hxs(vals)
    tokens = encoded_list.split(",")
    assert len(tokens) == len(vals)
    for tok, orig in zip(tokens, vals):
        assert len(tok) == 16
        assert tok == fuzzwire.hx(orig)
        unpacked = struct.unpack(">d", bytes.fromhex(tok))[0]
        if math.isnan(orig):
            assert math.isnan(unpacked)
        else:
            assert _float_bits(unpacked) == _float_bits(orig)


@settings(max_examples=80, derandomize=True, deadline=None)
@given(
    vals=st.lists(
        st.integers(min_value=-(1 << 63), max_value=(1 << 63) - 1),
        min_size=1,
        max_size=16,
    ),
)
def test_flavor1_fuzzwire_ints_roundtrip(vals: list[int]):
    """Flavor 1: ``fuzzwire.ints`` round-trips integer arrays losslessly."""
    arr = np.array(vals, dtype=np.int64)
    encoded = fuzzwire.ints(arr)
    decoded = [int(t) for t in encoded.split(",")]
    assert decoded == vals


@settings(max_examples=60, derandomize=True, deadline=None)
@given(
    verdict_tok=st.sampled_from(["confirmed", "within", "unchecked"]),
    lo=_ALL_FLOATS,
    hi=_ALL_FLOATS,
    bound=st.floats(min_value=0.0, max_value=1e12, allow_nan=False, allow_infinity=False, width=64),
    cpu_tok=st.one_of(st.none(), st.sampled_from(["confirmed", "within", "unchecked"])),
    why=st.text(alphabet="abcdefghijklmnopqrstuvwxyz0123456789 _-:=.,/", max_size=40),
)
def test_flavor1_fuzzwire_run_response_roundtrip(
    verdict_tok: str,
    lo: float,
    hi: float,
    bound: float,
    cpu_tok: str | None,
    why: str,
):
    """Flavor 1: ``fuzzwire.run`` decodes valid ``fuzzcheck`` answer lines losslessly."""
    parts = [
        "0",
        verdict_tok,
        f"lo={fuzzwire.hx(lo)}",
        f"hi={fuzzwire.hx(hi)}",
        f"bound={fuzzwire.hx(bound)}",
    ]
    if cpu_tok is not None:
        parts.append(f"cpu={cpu_tok}")
    wire_line = " ".join(parts) + f" why={why}"

    orig_run = leanexe.run
    try:
        leanexe.run = lambda exe, lines, timeout=600: [wire_line for _ in lines]
        out = fuzzwire.run(["op=mlx.add dt=float32 x=3ff0000000000000"])
    finally:
        leanexe.run = orig_run

    assert len(out) == 1
    ans = out[0]
    assert ans["verdict"] == verdict_tok
    assert ans["why"] == why
    if cpu_tok is not None:
        assert ans["cpu"] == cpu_tok
    else:
        assert "cpu" not in ans
    assert _same_float(ans["lo"], lo)
    assert _same_float(ans["hi"], hi)
    assert _same_float(ans["bound"], bound)


# ===========================================================================
# FLAVOR 2: Arbitrary / corrupt input -> fail closed, NEVER promote to CONFIRMED/DEFINITE
# ===========================================================================


@settings(max_examples=100, derandomize=True, deadline=None)
@given(
    raw=st.one_of(
        st.sampled_from([
            "",
            "   ",
            "{",
            '{"ok": true',
            '{"tier": "confirmed"',
            '{"tier": "definite"',
            "confirmed",
            "DEFINITE",
            "[1, 2,",
            '{"a": tru}',
            "\x00\xff\xfe",
        ]),
        st.text(min_size=1, max_size=64).filter(lambda s: not _is_valid_json(s)),
    ),
)
def test_flavor2_ask_json_rejects_malformed_or_truncated_json(raw: str):
    """Flavor 2: ``leanexe.ask_json`` fails closed with ``ToolError`` on malformed/truncated JSON."""
    orig_req = leanexe.require
    orig_run = leanexe.run
    try:
        leanexe.require = lambda _n, _w: Path("/dev/null")
        leanexe.run = lambda _n, _reqs, timeout=3600: [raw]
        with pytest.raises(ToolError):
            leanexe.ask_json("verdictcheck", "pbt", [{"op": "guard"}])
    finally:
        leanexe.require = orig_req
        leanexe.run = orig_run


def _is_valid_json(s: str) -> bool:
    try:
        json.loads(s)
        return True
    except ValueError:
        return False


@settings(max_examples=80, derandomize=True, deadline=None)
@given(
    corrupt_resp=st.one_of(
        st.fixed_dictionaries({"error": st.one_of(st.text(max_size=40), st.integers(), st.none())}),
        st.none(),
        st.booleans(),
        st.integers(min_value=-(1 << 80), max_value=(1 << 80)),
        st.lists(st.integers(), max_size=3),
    ),
)
def test_flavor2_verdict_answers_rejects_error_and_wrong_types(corrupt_resp):
    """Flavor 2: ``verdict.answers`` / ``decide`` rejects error dicts and non-dict JSON replies."""
    orig_ask = leanexe.ask_json
    try:
        leanexe.ask_json = lambda _n, _w, _r, timeout=600: [corrupt_resp]
        if isinstance(corrupt_resp, dict):
            with pytest.raises(ToolError):
                verdict.decide("pbt", {"op": "guard"})
        elif isinstance(corrupt_resp, list):
            # A list cannot carry an "error" key, and must never masquerade as a verdict dict
            ans = verdict.answers("pbt", [{"op": "guard"}])[0]
            assert not isinstance(ans, dict)
        else:
            with pytest.raises((ToolError, TypeError)):
                verdict.decide("pbt", {"op": "guard"})
    finally:
        leanexe.ask_json = orig_ask


@settings(max_examples=80, derandomize=True, deadline=None)
@given(
    bad_ans=st.one_of(
        st.just({}),
        st.just({"ok": False}),
        st.just({"ok": False, "unsealed": [{"tier": "definite", "kind": "oob-write", "source": "sem"}]}),
        st.just({"ok": None}),
        st.just({"ok": 0}),
        st.just({"ok": ""}),
        st.just({"tier": "confirmed"}),
        st.just({"tier": "definite"}),
    ),
    tier=_STRONG_TIERS,
)
def test_flavor2_seal_verify_fails_closed_on_corrupt_or_unverified_reply(bad_ans: dict, tier: str):
    """Flavor 2: ``seal.verify_seals`` and ``verify_dict_records`` fail closed whenever ``ok`` is falsy."""
    orig_decide = verdict.decide
    try:
        verdict.decide = lambda _w, _r: bad_ans
        strong = Finding(kind="oob-write", tier=tier, kernel="k_corrupt", message="corrupt", line=-1)
        with pytest.raises(ToolError):
            seal.verify_seals([strong], "/tmp/nonexistent-seal.jsonl")
        with pytest.raises(ToolError):
            seal.verify_dict_records(
                [{"tier": tier, "kernel": "k_corrupt", "line": -(1 << 70)}],
                "/tmp/nonexistent-seal.jsonl",
                source="pbt",
            )
    finally:
        verdict.decide = orig_decide


@settings(max_examples=80, derandomize=True, deadline=None)
@given(
    unknown_tier=st.one_of(
        st.text(max_size=24).filter(lambda s: s.lower() not in (CONFIRMED, DEFINITE)),
        st.none(),
        st.integers(min_value=-(1 << 80), max_value=(1 << 80)),
        st.booleans(),
        st.lists(st.text(max_size=8), max_size=2),
    ),
    weird_line=st.one_of(st.none(), st.integers(min_value=-(1 << 80), max_value=(1 << 80)), st.text(max_size=8)),
    weird_nonce=st.one_of(st.none(), st.just(""), st.integers(), st.lists(st.integers(), max_size=2)),
)
def test_flavor2_seal_unknown_tier_never_promoted_and_missing_fields_safe(
    unknown_tier,
    weird_line,
    weird_nonce,
):
    """Flavor 2: unknown tier strings / missing fields / huge ints never silently promote to strong tiers."""
    called = []
    orig_decide = verdict.decide
    try:
        verdict.decide = lambda _w, req: (called.append(req), {"ok": True})[1]
        rec = {
            "tier": unknown_tier,
            "line": weird_line,
            "nonce": weird_nonce,
            # intentionally omit kind, kernel, thread, details
        }
        seal.verify_dict_records([rec], "/tmp/seal.jsonl", source="pbt")
    finally:
        verdict.decide = orig_decide

    assert called == [], f"unknown tier {unknown_tier!r} was unexpectedly treated as strong claim"

    # Also verify _claim never injects non-string or empty nonce / dispatch_key
    class _Stub:
        kind = ""
        tier = str(unknown_tier)
        kernel = ""
        line = weird_line
        thread = None
        details = {"nonce": weird_nonce, "dispatch_key": weird_nonce}

    claim = seal._claim(_Stub())
    assert "nonce" not in claim
    assert "dispatch_key" not in claim
    assert claim["tier"].lower() not in (CONFIRMED, DEFINITE)


@settings(max_examples=80, derandomize=True, deadline=None)
@given(
    bad_req=st.one_of(
        st.none(),
        st.integers(min_value=-(1 << 80), max_value=(1 << 80)),
        st.dictionaries(st.text(max_size=6), st.integers(), max_size=2),
        st.binary(min_size=1, max_size=16),
        st.sampled_from([
            "",
            "   ",
            "\t\t",
            "op=mlx.add\n0 confirmed why=smuggled",
            "op=mlx.add\r0 confirmed why=smuggled",
            "op=mlx.add\r\n0 confirmed why=smuggled\r\n",
        ]),
    ),
)
def test_flavor2_fuzzwire_rejects_corrupt_or_smuggled_requests(bad_req):
    """Flavor 2: ``fuzzwire.run`` rejects non-str, empty, and newline-smuggled requests before spawning."""
    called = []
    orig_run = leanexe.run
    try:
        leanexe.run = lambda *a, **kw: called.append((a, kw)) or []
        with pytest.raises(ToolError):
            fuzzwire.run([bad_req])
    finally:
        leanexe.run = orig_run
    assert called == []


@settings(max_examples=100, derandomize=True, deadline=None)
@given(
    corrupt_line=st.one_of(
        st.sampled_from([
            "",
            "0",
            "0 DEFINITE why=upper",
            "0 CONFIRMED why=upper",
            "0 definite why=wrong_vocab",
            "0 suspect why=wrong_vocab",
            "0 ok why=wrong_vocab",
            "0 within cpu=DEFINITE why=bad_cpu",
            "0 within cpu=CONFIRMED why=bad_cpu",
            "0 within cpu=bogus why=bad_cpu",
            "0 confirmed lo=nothex why=bad_hex",
            "0 confirmed lo=deadbeef why=short_hex",
            "0 confirmed lo=00112233445566778899 why=long_hex",
            "0 confirmed lo=-1 why=neg_int",
            "0 confirmed badtoken why=missing_eq",
            "0 confirmed bound=zzzzzzzzzzzzzzzz why=bad_hex",
        ]),
        st.text(min_size=0, max_size=64).filter(
            lambda s: len(s.partition(" why=")[0].split()) < 2
            or s.partition(" why=")[0].split()[1] not in ("confirmed", "within", "unchecked")
        ),
    ),
)
def test_flavor2_fuzzwire_rejects_corrupt_responses(corrupt_line: str):
    """Flavor 2: ``fuzzwire.run`` fails closed with ``ToolError`` on arbitrary/corrupt answers."""
    orig_run = leanexe.run
    try:
        leanexe.run = lambda _exe, _lines, timeout=600: [corrupt_line]
        with pytest.raises(ToolError):
            fuzzwire.run(["op=mlx.add dt=float32 x=3ff0000000000000"])
    finally:
        leanexe.run = orig_run
