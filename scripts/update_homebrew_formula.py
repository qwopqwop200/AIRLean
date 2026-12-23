#!/usr/bin/env python3
"""Render or verify the Homebrew formula at packaging/homebrew/airlean.rb.

Usage:
    python3 scripts/update_homebrew_formula.py --version 1.1.0 --wheel-path dist/airlean-1.1.0-py3-none-macosx_15_0_arm64.whl
    python3 scripts/update_homebrew_formula.py --version 1.1.0 --wheel-sha256 <64-hex> --check
"""
from __future__ import annotations

import argparse
import hashlib
import re
import sys
import tomllib
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
DEFAULT_OUTPUT = REPO / "packaging" / "homebrew" / "airlean.rb"
WHEEL_PLATFORM = "macosx_15_0_arm64"
DEFAULT_URL_TEMPLATE = (
    "https://github.com/qwopqwop200/AIRLean/releases/download/"
    "v{version}/airlean-{version}-py3-none-" + WHEEL_PLATFORM + ".whl"
)
PLACEHOLDER_SHA256 = "0" * 64

_VERSION_RE = re.compile(
    r"^[0-9]+(?:\.[0-9]+)*(?:(?:a|b|rc)[0-9]+)?(?:\.post[0-9]+)?(?:\.dev[0-9]+)?$"
)
_SHA256_RE = re.compile(r"^[0-9a-fA-F]{64}$")


def normalize_version(raw: str) -> str:
    """Strip whitespace and an optional leading 'v', validating the release version string."""
    version = raw.strip()
    if version.startswith("v"):
        version = version[1:]
    if not _VERSION_RE.fullmatch(version):
        raise ValueError(f"invalid version {raw!r}; expected PEP 440 version like '1.1.0'")
    return version


def validate_sha256(raw: str) -> str:
    """Validate and normalize a 64-character hexadecimal SHA-256 digest."""
    digest = raw.strip()
    if not _SHA256_RE.fullmatch(digest):
        raise ValueError(f"invalid SHA-256 digest {raw!r}; expected 64 hex characters")
    return digest.lower()


def sha256_file(path: Path) -> str:
    """Compute the lowercase SHA-256 hex digest of a file."""
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def default_version(repo: Path = REPO) -> str:
    """Read the current package version from pyproject.toml."""
    data = tomllib.loads((repo / "pyproject.toml").read_text(encoding="utf-8"))
    return normalize_version(data["project"]["version"])


def default_url(version: str) -> str:
    """Build the default GitHub Release macOS arm64 wheel URL for `version`."""
    ver = normalize_version(version)
    return DEFAULT_URL_TEMPLATE.format(version=ver)


def render_formula(version: str, sha256: str, url: str | None = None) -> str:
    """Render a valid Homebrew formula installing AIRLean's macOS arm64 wheel into a libexec venv."""
    ver = normalize_version(version)
    digest = validate_sha256(sha256)
    wheel_url = default_url(ver) if url is None else url.strip()
    if not wheel_url or any(ch in wheel_url for ch in ('"', "\n", "\r")):
        raise ValueError(f"invalid wheel URL {url!r}")
    sha_note = (
        "  # Placeholder SHA-256 — stamp from the built release wheel via scripts/update_homebrew_formula.py\n"
        if digest == PLACEHOLDER_SHA256
        else ""
    )
    return (
        "# Homebrew formula for AIRLean (Apple silicon macOS 15+ prebuilt wheel with Lean 4 deciders).\n"
        "# Update URL and SHA-256 for a release with:\n"
        "#   python3 scripts/update_homebrew_formula.py \\\n"
        f"#     --version {ver} \\\n"
        f"#     --wheel-path dist/airlean-{ver}-py3-none-{WHEEL_PLATFORM}.whl\n"
        "class Airlean < Formula\n"
        '  desc "Bug finder for Apple Metal GPU compute kernels with Lean 4 AIR evaluator"\n'
        '  homepage "https://github.com/qwopqwop200/AIRLean"\n'
        f'  url "{wheel_url}",\n'
        "      using: :nounzip\n"
        f"{sha_note}"
        f'  sha256 "{digest}"\n'
        '  license "Apache-2.0"\n'
        "\n"
        "  depends_on :macos\n"
        "  depends_on arch: :arm64\n"
        '  depends_on "python@3.12"\n'
        "\n"
        "  def install\n"
        '    python3 = Formula["python@3.12"].opt_bin/"python3.12"\n'
        '    venv = libexec/"venv"\n'
        '    system python3, "-m", "venv", venv\n'
        "    wheel = cached_download\n"
        '    system venv/"bin/pip", "install", "--no-cache-dir", wheel\n'
        '    bin.install_symlink venv/"bin/airlean"\n'
        "  end\n"
        "\n"
        "  def caveats\n"
        "    <<~EOS\n"
        "      AIRLean requires macOS 15+ on Apple silicon with Xcode and the Metal toolchain installed.\n"
        "      Verify your environment after installation:\n"
        "        airlean doctor\n"
        "    EOS\n"
        "  end\n"
        "\n"
        "  test do\n"
        '    system bin/"airlean", "--version"\n'
        "  end\n"
        "end\n"
    )


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Render or verify packaging/homebrew/airlean.rb for an AIRLean release wheel.",
    )
    parser.add_argument(
        "--version",
        default=None,
        help="Release version (optional leading 'v' is stripped; defaults to pyproject.toml version).",
    )
    sha_group = parser.add_mutually_exclusive_group(required=True)
    sha_group.add_argument(
        "--wheel-sha256",
        help="64-character hex SHA-256 digest of the macOS arm64 release wheel.",
    )
    sha_group.add_argument(
        "--wheel-path",
        type=Path,
        help="Path to a built .whl file whose SHA-256 will be computed directly.",
    )
    parser.add_argument(
        "--url",
        default=None,
        help="Override the release wheel download URL.",
    )
    parser.add_argument(
        "--output",
        type=Path,
        default=DEFAULT_OUTPUT,
        help=f"Formula output path (default: {DEFAULT_OUTPUT}).",
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Exit 0 if --output already matches the rendered formula, non-zero otherwise.",
    )
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    try:
        version = default_version() if args.version is None else normalize_version(args.version)
        if args.wheel_path is not None:
            if not args.wheel_path.is_file():
                print(f"error: wheel file not found: {args.wheel_path}", file=sys.stderr)
                return 2
            digest = sha256_file(args.wheel_path)
        else:
            digest = validate_sha256(args.wheel_sha256)
        rendered = render_formula(version, digest, url=args.url)
    except ValueError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2

    out_path: Path = args.output
    if args.check:
        if not out_path.is_file():
            print(f"error: formula missing: {out_path}", file=sys.stderr)
            return 1
        current = out_path.read_text(encoding="utf-8")
        if current != rendered:
            print(f"error: formula out of date: {out_path}", file=sys.stderr)
            return 1
        return 0

    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(rendered, encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
