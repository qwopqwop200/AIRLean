# Homebrew formula for AIRLean (Apple silicon macOS 15+ prebuilt wheel with Lean 4 deciders).
# Update URL and SHA-256 for a release with:
#   python3 scripts/update_homebrew_formula.py \
#     --version 1.1.0 \
#     --wheel-path dist/airlean-1.1.0-py3-none-macosx_15_0_arm64.whl
class Airlean < Formula
  desc "Bug finder for Apple Metal GPU compute kernels with Lean 4 AIR evaluator"
  homepage "https://github.com/qwopqwop200/AIRLean"
  url "https://github.com/qwopqwop200/AIRLean/releases/download/v1.1.0/airlean-1.1.0-py3-none-macosx_15_0_arm64.whl",
      using: :nounzip
  # Placeholder SHA-256 — stamp from the built release wheel via scripts/update_homebrew_formula.py
  sha256 "0000000000000000000000000000000000000000000000000000000000000000"
  license "Apache-2.0"

  depends_on :macos
  depends_on arch: :arm64
  depends_on "python@3.12"

  def install
    python3 = Formula["python@3.12"].opt_bin/"python3.12"
    venv = libexec/"venv"
    system python3, "-m", "venv", venv
    wheel = cached_download
    system venv/"bin/pip", "install", "--no-cache-dir", wheel
    bin.install_symlink venv/"bin/airlean"
  end

  def caveats
    <<~EOS
      AIRLean requires macOS 15+ on Apple silicon with Xcode and the Metal toolchain installed.
      Verify your environment after installation:
        airlean doctor
    EOS
  end

  test do
    system bin/"airlean", "--version"
  end
end
