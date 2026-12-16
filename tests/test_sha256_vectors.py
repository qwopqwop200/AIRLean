"""Exhaustive NIST FIPS 180-4 & boundary vector differential tests for Rec/Sha256.lean (#76 D11)."""
from __future__ import annotations

import hashlib
import subprocess
from pathlib import Path

import pytest
from conftest import lean_bin

pytestmark = pytest.mark.lean


NIST_VECTORS = [
    ("empty", b"", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
    ("abc", b"abc", "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
    (
        "448bit",
        b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1",
    ),
    (
        "896bit",
        b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmno"
        b"ijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu",
        "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1",
    ),
    (
        "64k_a",
        b"a" * 65536,
        hashlib.sha256(b"a" * 65536).hexdigest(),
    ),
]


def _recread_sha256(bins: Path, payloads: list[bytes]) -> list[str]:
    stdin = "".join(b.hex() + "\n" for b in payloads)
    r = subprocess.run(
        [str(bins / "recread"), "sha256"],
        input=stdin,
        capture_output=True,
        text=True,
        timeout=120,
        check=True,
    )
    return [line.strip() for line in r.stdout.splitlines()]


def test_nist_fips_180_4_vectors():
    bins = lean_bin("recread")
    payloads = [data for _, data, _ in NIST_VECTORS]
    expected = [digest for _, _, digest in NIST_VECTORS]
    for _, data, digest in NIST_VECTORS:
        assert hashlib.sha256(data).hexdigest() == digest
    got = _recread_sha256(bins, payloads)
    assert got == expected


def test_all_lengths_0_to_260_match_hashlib():
    """Every byte length 0..260 (covering every padding and 64-byte block boundary,
    plus incremental 1,2,3,... chunking inside `recread sha256`)."""
    bins = lean_bin("recread")
    payloads = [bytes((i * 37 + n) & 0xFF for i in range(n)) for n in range(261)]
    expected = [hashlib.sha256(p).hexdigest() for p in payloads]
    got = _recread_sha256(bins, payloads)
    assert got == expected
