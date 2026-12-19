"""Direct unit tests for AIR text rewriting in `airlean/engine/pipeline.py`.

Covers `_split_top_level`, `_strip_param_type`, `_parse_define_sig`, `_fc_scalar_const`,
`_fc_llvm_const`, `_specialize_linked_ll`, and `_stitched_ll`.
"""
from __future__ import annotations

import base64
import struct
from pathlib import Path

import pytest

from airlean.engine import pipeline as P
from airlean.errors import Unsupported

# --------------------------------------------------------------------------- signature / parameter helpers

def test_split_top_level_respects_nesting_and_quotes():
    s = (
        'float addrspace(1)* nocapture %a, <4 x i32> %v, '
        '{ i32, [2 x float] } %agg, i8* "attr,with,commas" %p'
    )
    assert P._split_top_level(s) == [
        "float addrspace(1)* nocapture %a",
        "<4 x i32> %v",
        "{ i32, [2 x float] } %agg",
        'i8* "attr,with,commas" %p',
    ]
    assert P._split_top_level("") == []
    assert P._split_top_level("   ") == []


def test_strip_param_type_removes_attributes_and_names():
    assert P._strip_param_type('float addrspace(1)* nocapture readonly align 16 "air-buffer-no-alias" %0') == (
        "float addrspace(1)*"
    )
    assert P._strip_param_type("i32 noundef signext %idx.0") == "i32"
    assert P._strip_param_type("ptr dereferenceable(64) noalias %buf") == "ptr"
    assert P._strip_param_type("<4 x half> %vec") == "<4 x half>"


def test_parse_define_sig_handles_attrs_addrspace_and_rejects_varargs():
    ll = (
        'define hidden noundef float @my_fn('
        'float addrspace(1)* nocapture readonly align 4 %a, '
        '<2 x i32> noundef %b) local_unnamed_addr #0 {\n'
        "entry:\n  ret float 0.0\n}\n"
    )
    assert P._parse_define_sig(ll, "my_fn") == ("float", ["float addrspace(1)*", "<2 x i32>"])

    ll_void = "define void @no_args() {\nentry:\n  ret void\n}\n"
    assert P._parse_define_sig(ll_void, "no_args") == ("void", [])

    ll_vararg = "define i32 @va(i32 %x, ...) {\nentry:\n  ret i32 %x\n}\n"
    with pytest.raises(Unsupported, match="parameter types"):
        P._parse_define_sig(ll_vararg, "va")

    with pytest.raises(Unsupported, match="not defined"):
        P._parse_define_sig(ll_void, "missing_fn")


# --------------------------------------------------------------------------- function constant encoding

def test_fc_scalar_const_all_types_and_raw_bytes():
    # i1
    assert P._fc_scalar_const("i1", True, None) == "true"
    assert P._fc_scalar_const("i1", False, None) == "false"
    assert P._fc_scalar_const("i1", 0, b"\x02") == "true"   # raw wins over val
    assert P._fc_scalar_const("i1", 1, b"\x00") == "false"

    # i8 / i16 / i32 / i64 (unsigned two's-complement bit patterns + little-endian raw)
    assert P._fc_scalar_const("i8", -1, None) == "255"
    assert P._fc_scalar_const("i16", -2, None) == "65534"
    assert P._fc_scalar_const("i32", -1, None) == "4294967295"
    assert P._fc_scalar_const("i64", -1, None) == str((1 << 64) - 1)
    assert P._fc_scalar_const("i32", None, struct.pack("<I", 0x12345678)) == str(0x12345678)
    assert P._fc_scalar_const("i16", True, None) == "1"

    # float -> IEEE-754 double hex (LLVM textual IR requirement for float literals)
    f_hex = P._fc_scalar_const("float", 1.5, None)
    assert f_hex == f"0x{struct.unpack('<Q', struct.pack('<d', 1.5))[0]:016X}"
    neg_zero = P._fc_scalar_const("float", None, struct.pack("<f", -0.0))
    assert neg_zero == "0x8000000000000000"

    # half -> 0xHxxxx
    assert P._fc_scalar_const("half", 1.0, None) == "0xH3C00"
    assert P._fc_scalar_const("half", None, struct.pack("<H", 0x7E00)) == "0xH7E00"  # quiet NaN

    # bfloat -> 0xRxxxx
    assert P._fc_scalar_const("bfloat", 1.0, None) == "0xR3F80"
    assert P._fc_scalar_const("bfloat", None, struct.pack("<H", 0xBF80)) == "0xRBF80"  # -1.0

    with pytest.raises(Unsupported, match="LLVM type"):
        P._fc_scalar_const("double", 1.0, None)
    with pytest.raises(Unsupported, match="function constant value"):
        P._fc_scalar_const("i32", "bad", None)


def test_fc_llvm_const_vectors_and_raw_b64():
    raw_i32 = base64.b64encode(struct.pack("<2I", 7, 0xFFFFFFFF)).decode()
    assert P._fc_llvm_const("<2 x i32>", {"raw": raw_i32}) == "<i32 7, i32 4294967295>"

    assert P._fc_llvm_const("<2 x half>", {"value": [1.0, -2.0]}) == "<half 0xH3C00, half 0xHC000>"

    raw_f = base64.b64encode(struct.pack("<2f", 0.5, 2.0)).decode()
    got = P._fc_llvm_const("<2 x float>", {"raw": raw_f})
    d0 = struct.unpack("<Q", struct.pack("<d", 0.5))[0]
    d1 = struct.unpack("<Q", struct.pack("<d", 2.0))[0]
    assert got == f"<float 0x{d0:016X}, float 0x{d1:016X}>"

    with pytest.raises(Unsupported, match="neither value nor raw"):
        P._fc_llvm_const("i32", {})
    with pytest.raises(Unsupported, match="malformed"):
        P._fc_llvm_const("i32", "not-a-dict")


# --------------------------------------------------------------------------- _specialize_linked_ll

_FC_LINKED_LL = """\
target datalayout = "e-p:64:64:64"
target triple = "air64-apple-macosx15.0.0"

@fc_scale = external addrspace(2) constant float undef, section "air.fc_initializer", align 4
@fc_opt = external addrspace(2) constant i1 undef, section "air.fc_initializer", align 1

declare i1 @air.is_function_constant_defined(i8 addrspace(2)*)

define float @orig_helper(float %x) {
entry:
  %has = call i1 @air.is_function_constant_defined(i8 addrspace(2)* bitcast (i1 addrspace(2)* @fc_opt to i8 addrspace(2)*))
  %s = load float, float addrspace(2)* @fc_scale, align 4
  %r = fmul float %x, %s
  ret float %r
}

!air.function_constants = !{!10, !11}
!10 = !{float addrspace(2)* @fc_scale, !"float", !"scale", i32 0}
!11 = !{i1 addrspace(2)* @fc_opt, !"bool", !"opt", i32 1}
"""


def test_specialize_linked_ll_substitutes_constants_and_renames(tmp_path: Path):
    src = tmp_path / "lib.ll"
    src.write_text(_FC_LINKED_LL)

    out = P._specialize_linked_ll(
        src,
        linked_name="spec_helper",
        orig_name="orig_helper",
        fc={"0": {"value": 2.0}},
        out_dir=tmp_path / "out",
    )
    txt = out.read_text()
    d2 = struct.unpack("<Q", struct.pack("<d", 2.0))[0]
    assert f"@fc_scale = private unnamed_addr addrspace(2) constant float 0x{d2:016X}, align 4" in txt
    assert "air.fc_initializer" not in txt
    assert "!air.function_constants" not in txt
    # Undefined guarded constant @fc_opt folds is_function_constant_defined -> false and stays undef
    assert "@fc_opt = private unnamed_addr addrspace(2) constant i1 undef, align 1" in txt
    assert "and i1 false, false" in txt
    # Symbol renamed cleanly
    assert "define float @spec_helper(float %x)" in txt
    assert "@orig_helper(" not in txt


def test_specialize_linked_ll_rejects_missing_required_fc_and_symbol_collision(tmp_path: Path):
    src = tmp_path / "lib.ll"
    src.write_text(_FC_LINKED_LL)

    # @fc_scale is loaded without an air.is_function_constant_defined guard -> Unsupported
    with pytest.raises(Unsupported, match="requires function constant scale"):
        P._specialize_linked_ll(src, "orig_helper", "orig_helper", {}, tmp_path / "out")

    # Renaming into a symbol already defined in the same module -> Unsupported
    src_dup = tmp_path / "dup.ll"
    src_dup.write_text("define void @a() {\n  ret void\n}\ndefine void @b() {\n  ret void\n}\n")
    with pytest.raises(Unsupported, match="already exists"):
        P._specialize_linked_ll(src_dup, "b", "a", {}, tmp_path / "out")


# --------------------------------------------------------------------------- _stitched_ll

def test_stitched_ll_builds_topologically_ordered_wrapper_and_catches_errors(tmp_path: Path):
    add_ll = tmp_path / "add.ll"
    add_ll.write_text("define float @add_one(float %x) {\nentry:\n  %y = fadd float %x, 1.0\n  ret float %y\n}\n")
    mul_ll = tmp_path / "mul.ll"
    mul_ll.write_text("define float @mul_two(float %x) {\nentry:\n  %y = fmul float %x, 2.0\n  ret float %y\n}\n")
    int_ll = tmp_path / "int.ll"
    int_ll.write_text("define i32 @to_i32(float %x) {\nentry:\n  ret i32 0\n}\n")
    fake_lib = tmp_path / "lib.metallib"
    fake_lib.write_bytes(b"MTLB")
    by_fn = {"add_one": add_ll, "mul_two": mul_ll, "to_i32": int_ll}

    def fake_ll_from_metallib(_path, fn, **_kw):
        return by_fn[fn]

    entry = {
        "stitched": {
            "functions": [
                {"name": "add_one", "library_path": str(fake_lib)},
                {"name": "mul_two", "library_path": str(fake_lib)},
            ],
            "graphs": [{
                "name": "fused_op",
                "attributes": [],
                "output": 0,  # node 0 depends on node 1 -> tests topological reorder!
                "nodes": [
                    {"name": "mul_two", "args": [{"node": 1}], "deps": []},
                    {"name": "add_one", "args": [{"input": 0}], "deps": []},
                ],
            }],
        }
    }
    kernel_hdr = 'target datalayout = "e-p:64:64:64"\ntarget triple = "air64-apple-macosx15.0.0"\n'
    parts = P._stitched_ll(entry, "fused_op", kernel_hdr, fake_ll_from_metallib, tmp_path / "stitch")
    assert len(parts) == 3  # wrapper + 2 component .ll files
    wrapper = parts[0].read_text()
    assert "define float @fused_op(float %in0)" in wrapper
    # Node 1 (add_one) must be emitted before Node 0 (mul_two)
    pos_add = wrapper.index("%n1 = call float @add_one(float %in0)")
    pos_mul = wrapper.index("%n0 = call float @mul_two(float %n1)")
    assert pos_add < pos_mul
    assert "ret float %n0" in wrapper

    # Cycle detection
    cyc = {
        "stitched": {
            "functions": [{"name": "add_one", "library_path": str(fake_lib)}],
            "graphs": [{
                "name": "cyc_op",
                "nodes": [
                    {"name": "add_one", "args": [{"node": 1}]},
                    {"name": "add_one", "args": [{"node": 0}]},
                ],
                "output": 0,
            }],
        }
    }
    with pytest.raises(Unsupported, match="cycle"):
        P._stitched_ll(cyc, "cyc_op", kernel_hdr, fake_ll_from_metallib, tmp_path / "stitch")

    # Edge type mismatch
    bad_ty = {
        "stitched": {
            "functions": [
                {"name": "to_i32", "library_path": str(fake_lib)},
                {"name": "mul_two", "library_path": str(fake_lib)},
            ],
            "graphs": [{
                "name": "bad_ty",
                "nodes": [
                    {"name": "to_i32", "args": [{"input": 0}]},
                    {"name": "mul_two", "args": [{"node": 0}]},
                ],
                "output": 1,
            }],
        }
    }
    with pytest.raises(Unsupported, match="type mismatch"):
        P._stitched_ll(bad_ty, "bad_ty", kernel_hdr, fake_ll_from_metallib, tmp_path / "stitch")
