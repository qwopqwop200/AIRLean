"""scripts/lean_forbidden.py: the Lean sources use nothing that makes a proof or verdict untrusted."""

from __future__ import annotations

import importlib.util
from pathlib import Path

import pytest

REPO = Path(__file__).resolve().parent.parent
_spec = importlib.util.spec_from_file_location("lean_forbidden", REPO / "scripts" / "lean_forbidden.py")
lf = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(lf)


def test_the_lean_sources_are_clean():
    assert lf.scan(REPO / "lean") == []


def _scan(tmp_path, text):
    root = tmp_path / "lean"
    root.mkdir(parents=True, exist_ok=True)
    (root / "A.lean").write_text(text)
    return lf.scan(root)


@pytest.mark.parametrize("code, word", [
    ("theorem t : 1 = 2 := by sorry", "sorry"),
    ("theorem t : 1 = 2 := by admit", "admit"),
    ("theorem t : 2 + 2 = 4 := by native_decide", "native_decide"),
    ("axiom bad : False", "axiom"),
    ("private axiom bad : False", "axiom"),
    ("theorem t (x : BitVec 8) : x &&& x = x := by bv_decide", "bv_decide"),
    ("@[implemented_by g] def f : Nat := 0", "implemented_by"),
    ('@[extern "c_f"] opaque f : Nat → Nat', "extern"),
    ("unsafe def f : Nat := 0", "unsafe"),
    ("set_option debug.skipKernelTC true", "skipKernelTC"),
    ("theorem t : True := Lean.ofReduceBool _ _ rfl", "ofReduceBool"),
])
def test_each_forbidden_construct_is_found(tmp_path, code, word):
    bad = _scan(tmp_path, f"namespace X\n{code}\nend X\n")
    assert any(f"`{word}`" in b and "A.lean:2:" in b for b in bad), bad


def test_prose_and_strings_may_name_them(tmp_path):
    text = """/-! Module doc: no `sorry`, no `native_decide`, no `axiom`. -/
/-- Doc comment: `bv_decide` is kept out; /- nested `admit` -/ still a comment. -/
def f : String := "sorry, unsafe, implemented_by, extern"  -- trailing comment: sorry
def g : Char := 'a'
theorem t : True := trivial  -- #print axioms t
partial def loop (n : Nat) : Nat := loop n
def admits (x : Nat) : Nat := x  -- `admits` is not `admit`
"""
    assert _scan(tmp_path, text) == []


def test_a_word_after_a_closed_comment_is_found(tmp_path):
    bad = _scan(tmp_path, "/- comment -/ theorem t : False := by sorry\n")
    assert bad and "`sorry`" in bad[0]


def test_interpolated_string_dotted_name_and_lakefile_options_are_scanned(tmp_path):
    bad_interp = _scan(tmp_path / "interp", 'def f : String := s!"val={by sorry}"\n')
    assert any("`sorry`" in b for b in bad_interp), bad_interp

    bad_decl = _scan(tmp_path / "decl", "def g := Lean.Environment.addDeclWithoutChecking\n")
    assert any("`addDeclWithoutChecking`" in b for b in bad_decl), bad_decl

    root = tmp_path / "lake_bad"
    root.mkdir()
    (root / "lakefile.toml").write_text('[leanOptions]\n"debug.skipKernelTC" = true\n')
    bad_lake = lf.scan(root)
    assert any("lakefile.toml" in b and "`skipKernelTC`" in b for b in bad_lake), bad_lake


def test_raw_strings_all_interpolators_guillemets_and_lakefile_args(tmp_path):
    """Audit bypasses: raw strings r"\\", non-s! interpolators, «debug».byAsSorry,
    extra forbidden identifiers, and TOML values containing '#' or '-Ddebug.*'."""
    # Raw string ending in backslash must not swallow following code
    bad_raw = _scan(tmp_path / "raw", 'def s := r"\\"\ntheorem t : False := by sorry\n')
    assert any("`sorry`" in b for b in bad_raw), bad_raw

    # Non-s! interpolators (`m!`, `f!`, `throwError`) keep `{...}` scanned
    bad_m = _scan(tmp_path / "m_interp", 'def e := m!"oops {by sorry}"\n')
    assert any("`sorry`" in b for b in bad_m), bad_m

    # French-quoted «debug».byAsSorry and extra forbidden identifiers
    bad_guil = _scan(tmp_path / "guil", "set_option «debug».byAsSorry true\n")
    assert any("`debug`" in b for b in bad_guil) and any("`byAsSorry`" in b for b in bad_guil), bad_guil
    for sym in ("sorryAx", "mkSorry", "admitGoal", "axiomDecl", "addDecl", "ofReduceCustom",
                "csimp", "addAndCompile"):
        bad_sym = _scan(tmp_path / f"sym_{sym}", f"def x := {sym}\n")
        assert any(f"`{sym}`" in b for b in bad_sym), (sym, bad_sym)

    # lakefile.toml: '#' inside string array must not comment out -DtrustCompiler / -Ddebug.*
    root = tmp_path / "lake_args"
    root.mkdir()
    (root / "lakefile.toml").write_text(
        'name = "demo"\nmoreLeanArgs = ["#", "-DtrustCompiler=1", "-Ddebug.byAsSorry=true"]\n'
    )
    bad_lake = lf.scan(root)
    assert any("`trustCompiler`" in b for b in bad_lake), bad_lake
    assert any("`byAsSorry`" in b for b in bad_lake), bad_lake

    # A plain string containing "{" must NOT flip interpolation state and hide following code
    plain_brace = (
        'def f (s : String) : Bool := s.startsWith "{"\n'
        "unsafe def hidden1 : Nat := 0\n"
        "@[implemented_by hidden1] def hidden2 : Nat := 0\n"
        "theorem hidden3 : False := by sorry\n"
        "set_option debug.skipKernelTC true\n"
    )
    bad_brace = _scan(tmp_path / "plain_brace", plain_brace)
    for tok in ("unsafe", "implemented_by", "sorry", "skipKernelTC"):
        assert any(f"`{tok}`" in b for b in bad_brace), (tok, bad_brace)
