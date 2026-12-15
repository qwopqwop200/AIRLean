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
    root.mkdir()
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
