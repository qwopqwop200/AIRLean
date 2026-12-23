"""An installed wheel works without the checkout: every
committed file of the package is in the wheel, optional dependencies stay optional, and `setup`
asks before it downloads the Metal toolchain. GPU-free; the wheel build is `slow`."""
import shutil
import subprocess
import sys
import tarfile
import zipfile

import pytest

from airlean.air import compile as C
from airlean.paths import REPO
from airlean.tools import setup


def test_llvmlite_is_not_imported_by_check():
    code = ("import sys, airlean.cli, airlean.analyze, airlean.engine.pipeline, airlean.gpu.check, airlean.hazard; "
            "print(sorted({'llvmlite'} & set(sys.modules)))")
    out = subprocess.run([sys.executable, "-c", code], capture_output=True, text=True, check=True,
                         cwd=REPO, env={"PYTHONPATH": str(REPO), "AIRLEAN_NO_GPU": "1"}, timeout=120).stdout
    assert out.strip() == "[]"


def test_llvmlite_fallback_missing_is_a_compile_error(monkeypatch, tmp_path):
    lib = tmp_path / "k.metallib"
    lib.write_bytes(b"BC\xc0\xde" + bytes(12))
    monkeypatch.setattr(C, "list_metallib_functions", lambda p: {"k": C.MetallibFunction("k", 2, 0, 16)})

    def fail(tool, args, **kw):
        raise C.CompileError(f"{tool} failed", [tool])
    monkeypatch.setattr(C, "_run", fail)
    monkeypatch.setitem(sys.modules, "llvmlite", None)         # import llvmlite raises ImportError
    monkeypatch.setitem(sys.modules, "llvmlite.binding", None)
    with pytest.raises(C.CompileError, match="llvmlite fallback is not installed"):
        C.ll_from_metallib(lib, "k", out_dir=tmp_path / "ll")


@pytest.mark.parametrize("tty,answer,runs", [(True, "y", True), (True, "", False), (False, "y", False)])
def test_setup_asks_before_downloading_the_toolchain(monkeypatch, tty, answer, runs):
    missing = subprocess.CompletedProcess([], 1, "", "error: cannot execute tool 'metal' due to missing Metal Toolchain")
    found = subprocess.CompletedProcess([], 0, "Apple metal version 1", "")
    ran, asked = [], []
    monkeypatch.setattr(setup, "_run", lambda cmd, **kw: found if ran else missing)
    monkeypatch.setattr(setup.shutil, "which", lambda name: "/usr/bin/" + name)
    monkeypatch.setattr(setup.sys.stdin, "isatty", lambda: tty, raising=False)
    monkeypatch.setattr("builtins.input", lambda prompt: asked.append(prompt) or answer)
    monkeypatch.setattr(setup.subprocess, "run", lambda cmd, **kw: ran.append(cmd) or found)
    cl = setup.Checklist()
    assert setup.check_toolchain(cl) is runs
    assert ran == ([setup.DOWNLOAD_TOOLCHAIN] if runs else [])
    assert len(asked) == (1 if tty else 0) and all("xcodebuild -downloadComponent MetalToolchain" in a for a in asked)
    assert cl.failed() == ([] if runs else cl.rows)


def test_setup_failed_check_is_a_tool_failure(monkeypatch, capsys):
    """A failed check exits 4 like doctor's (1 means a finding); an interpreter that does not
    exist is a failed check, not a crash of the library check."""
    from airlean.errors import TOOL
    from airlean.record import recorder
    for name in ("check_toolchain", "check_device", "check_math_tables", "check_recorder"):
        monkeypatch.setattr(setup, name, lambda cl, **kw: True)
    real_check = recorder.check_interposable
    monkeypatch.setattr(recorder, "check_interposable",
                        lambda exe: exe if exe == sys.executable else real_check(exe))
    libs = []
    monkeypatch.setattr(setup, "check_libraries", lambda cl, py: libs.append(py))
    assert setup.run(python=["/nonexistent/python"]) == TOOL
    assert libs == [sys.executable]
    assert "[FAIL] interpreter can be recorded (/nonexistent/python): executable not found" in capsys.readouterr().out


def test_setup_math_tables_tell_a_failed_measurement_from_other_tables(monkeypatch, tmp_path, capsys):
    """Both fail (exit 4), but only tables with another hash are reported as differing."""
    import airlean.tools.doctor
    from airlean.gpu import mathtab
    monkeypatch.setattr(airlean.tools.doctor, "device", lambda: ("Apple M4 Pro", "Apple9"))
    monkeypatch.setattr(mathtab, "_want", lambda: (tmp_path / "t.bin", "0" * 64))

    def broken():
        raise RuntimeError("math tables: timeout")
    for measure, said in [(broken, "the measurement failed: math tables: timeout"),
                          (lambda: b"other", "the tables of this Apple M4 Pro differ from the recorded ones")]:
        monkeypatch.setattr(mathtab, "measure", measure)
        cl = setup.Checklist()
        setup.check_math_tables(cl)
        assert cl.failed() == [(False, "math tables", said)], cl.rows
        assert mathtab.table_file() is None and not (tmp_path / "t.bin").exists()


@pytest.mark.slow
def test_wheel_holds_every_package_file(tmp_path):
    """Build the sdist and from it the wheel, from the committed files only, as the release
    workflow does (`uv build`). The sdist holds no tests: they need the whole repository."""
    uv = shutil.which("uv")
    if not uv:
        pytest.skip("needs uv to build the wheel")
    src = tmp_path / "src"
    files = subprocess.run(["git", "-C", str(REPO), "ls-files"], capture_output=True, text=True,
                           check=True, timeout=120).stdout.split()
    for f in files:
        if (REPO / f).is_file():
            (src / f).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(REPO / f, src / f)
    subprocess.run([uv, "build", "-q", "-o", str(tmp_path / "dist"), str(src)], check=True, timeout=120)
    (sdist,) = (tmp_path / "dist").glob("airlean-*.tar.gz")
    with tarfile.open(sdist) as t:
        assert [n for n in t.getnames() if "/tests/" in n] == []
    (whl,) = (tmp_path / "dist").glob("airlean-*.whl")
    names = set(zipfile.ZipFile(whl).namelist())
    dev_prefixes = ("airlean/dev/", "airlean/fuzz/", "airlean/hunt/", "airlean/targets/")
    package = {f for f in files if f.startswith("airlean/") and not f.startswith(dev_prefixes)}
    assert package - names == set()
    assert not any(n.startswith(dev_prefixes) for n in names)
    info = next(n.split("/")[0] for n in names if n.endswith(".dist-info/METADATA"))
    assert {f"{info}/licenses/LICENSE", f"{info}/licenses/NOTICE"} <= names
    assert {n for n in names if not n.startswith(("airlean/", info))} == set()
    assert "airlean = airlean.cli:main" in zipfile.ZipFile(whl).read(f"{info}/entry_points.txt").decode()


def test_version_synced_across_metadata():
    """pyproject.toml and lean/lakefile.toml share one version."""
    import tomllib
    pyproject = tomllib.loads((REPO / "pyproject.toml").read_text())["project"]["version"]
    lakefile = tomllib.loads((REPO / "lean" / "lakefile.toml").read_text())["version"]
    assert pyproject == lakefile


def test_bundled_demo_examples_match_repo():
    """Bundled airlean/examples/ stays in sync with examples/ and includes the Metal fallback."""
    pkg_ex = REPO / "airlean" / "examples"
    for name in ("mlx_oob.py", "mlx_oob_fixed.py", "torch_oob.py", "torch_oob_fixed.py"):
        assert (pkg_ex / name).read_text() == (REPO / "examples" / name).read_text(), name
    for name in ("metal_oob.py", "metal_oob_fixed.py"):
        assert (pkg_ex / name).is_file(), name


@pytest.mark.slow
@pytest.mark.gpu
def test_wheel_doctor_demo_selftest(tmp_path):
    """Install only the built macOS arm64 wheel into a clean venv outside the checkout;
    `doctor --probes`, `demo` and `selftest` must all succeed."""
    import os
    uv = shutil.which("uv")
    if not uv:
        pytest.skip("needs uv to build and install the wheel")
    dist = tmp_path / "dist"
    subprocess.run([sys.executable, str(REPO / "scripts" / "build_wheel.py"), "--allow-dirty", str(dist)],
                   cwd=REPO, check=True, timeout=120)
    (whl,) = dist.glob("airlean-*.whl")
    venv = tmp_path / "venv"
    subprocess.run([uv, "venv", "--python", sys.executable, str(venv)], check=True, timeout=120)
    subprocess.run([uv, "pip", "install", "--python", str(venv / "bin" / "python"), str(whl)], check=True, timeout=120)
    airlean_bin = str(venv / "bin" / "airlean")
    env = {k: v for k, v in os.environ.items() if k != "PYTHONPATH"}
    env["AIRLEAN_OUT"] = str(tmp_path / "out")
    work = tmp_path / "work"
    work.mkdir()
    doc = subprocess.run([airlean_bin, "doctor", "--probes"], cwd=work, env=env, capture_output=True, text=True, timeout=120)
    assert doc.returncode == 0, doc.stdout + doc.stderr
    demo = subprocess.run([airlean_bin, "demo"], cwd=work, env=env, capture_output=True, text=True, timeout=120)
    assert demo.returncode == 1, demo.stdout + demo.stderr
    assert "[CONFIRMED] oob-read" in demo.stdout and "[DEFINITE] oob-read" in demo.stdout
    st = subprocess.run([airlean_bin, "selftest"], cwd=work, env=env, capture_output=True, text=True, timeout=120)
    assert st.returncode == 0, st.stdout + st.stderr
    assert "metal_oob: pass" in st.stdout and "metal_oob_fixed: pass" in st.stdout


def test_release_workflow_gates_publish_on_preflight():
    """Publish jobs in release.yml depend on both `build` and `preflight`."""
    import re
    text = (REPO / ".github" / "workflows" / "release.yml").read_text()
    assert re.search(r"^  preflight:\s*$", text, re.M)
    for job in ("pypi", "github-release", "testpypi"):
        m = re.search(rf"^  {job}:\n(.*?)(?=^  \S|\Z)", text, re.M | re.S)
        assert m, f"missing job {job}"
        needs = re.search(r"^\s+needs:\s*(.+)$", m.group(1), re.M)
        assert needs and "build" in needs.group(1) and "preflight" in needs.group(1), (job, needs and needs.group(1))


def test_sdist_install_without_bundled_lean_gives_actionable_error(tmp_path, monkeypatch):
    """B10: an install outside a git checkout with no _lean/ dir explains macOS 15+ arm64 wheel / checkout."""
    from airlean.lean import exe as leanexe

    monkeypatch.setattr(leanexe, "BUNDLED", True)
    monkeypatch.setattr(leanexe, "BIN", tmp_path / "missing_lean" / "bin")
    why = leanexe.stale("verdictcheck")
    assert "sdist or unsupported platform" in why
    assert "macosx_15_0_arm64" in why


def test_sbom_uses_lean_toolchain_version_and_licenses_for_libleanshared(tmp_path):
    """P3: SBOM records the actual Lean version and licenses for bundled libleanshared.dylib."""
    import importlib.util
    import zipfile

    spec = importlib.util.spec_from_file_location("generate_sbom", REPO / "scripts" / "generate_sbom.py")
    gs = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(gs)

    whl = tmp_path / "airlean-1.0.0-py3-none-macosx_15_0_arm64.whl"
    with zipfile.ZipFile(whl, "w") as zf:
        zf.writestr("airlean/_lean/lib/libleanshared.dylib", b"fake-dylib")
        zf.writestr("airlean/_lean/bin/cadical", b"fake-cadical")

    sbom = gs.build_sbom(REPO, artifacts=[whl])
    comps = {c["bom-ref"]: c for c in sbom["components"]}
    lib = comps["bundled-lib:libleanshared.dylib"]
    tc = (REPO / "lean" / "lean-toolchain").read_text().strip()
    want_ver = tc.rsplit(":", 1)[-1].lstrip("v")
    assert lib["version"] == want_ver
    lic_ids = {x["license"]["id"] for x in lib["licenses"]}
    assert {"Apache-2.0", "LGPL-3.0-or-later", "MIT"} <= lic_ids
    cad = comps["bundled-bin:cadical"]
    assert cad["version"] == f"lean-{want_ver}"
    assert {x["license"]["id"] for x in cad["licenses"]} == {"MIT"}


def test_build_wheel_rewrites_all_readme_relative_links_for_pypi():
    """PyPI wheel README has zero relative Markdown/HTML links or image srcs."""
    import importlib.util
    import re

    spec = importlib.util.spec_from_file_location("build_wheel_readme", REPO / "scripts" / "build_wheel.py")
    bw = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(bw)

    rewritten = bw.rewrite_readme_for_pypi((REPO / "README.md").read_text(encoding="utf-8"), "v1.0.0")
    assert "raw.githubusercontent.com/qwopqwop200/AIRLean/v1.0.0/docs/assets/airlean-banner.svg" in rewritten
    assert "raw.githubusercontent.com/qwopqwop200/AIRLean/v1.0.0/docs/assets/airlean-demo-promo.gif" in rewritten
    assert "user-attachments/assets/" not in rewritten
    assert "<!-- pypi-img:" not in rewritten
    assert "github.com/qwopqwop200/AIRLean/blob/v1.0.0/docs/lean.md" in rewritten
    assert "github.com/qwopqwop200/AIRLean/blob/v1.0.0/.github/CONTRIBUTING.md" in rewritten
    assert "github.com/qwopqwop200/AIRLean/blob/v1.0.0/.github/SECURITY.md" in rewritten
    assert "/blob/v1.0.0/github/" not in rewritten
    assert "```mermaid" not in rewritten
    video_sample = (
        "<!-- pypi-img: Demo | docs/assets/airlean-demo-promo.gif | 780 -->\n"
        "https://github.com/user-attachments/assets/00000000-0000-0000-0000-000000000000\n"
        "<!-- /pypi-img -->\n"
    )
    video_out = bw.rewrite_readme_for_pypi(video_sample, "v1.1.0")
    assert "user-attachments/assets/" not in video_out
    assert 'src="https://raw.githubusercontent.com/qwopqwop200/AIRLean/v1.1.0/docs/assets/airlean-demo-promo.gif"' in video_out
    assert 'width="780"' in video_out
    fenced_sample = "See [a](docs/a.md)\n```md\n[keep](docs/b.md)\n```\n"
    fenced_out = bw.rewrite_readme_for_pypi(fenced_sample, "v1.0.0")
    assert "github.com/qwopqwop200/AIRLean/blob/v1.0.0/docs/a.md" in fenced_out
    assert "[keep](docs/b.md)" in fenced_out
    for url in re.findall(r'\]\(([^)\s]+)\)', rewritten):
        assert url.startswith(("http://", "https://", "mailto:", "#")), f"relative markdown link left: {url}"
    for url in re.findall(r'(?:src|href)="([^"]+)"', rewritten):
        assert url.startswith(("http://", "https://", "mailto:", "#")), f"relative HTML link left: {url}"


