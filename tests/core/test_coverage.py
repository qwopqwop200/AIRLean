"""Kernel coverage (airlean/dev/coverage.py): name parsing, universe parsing, scanning, aggregation.

No GPU, no library install, no local data needed."""
from __future__ import annotations

import json
import struct
from collections import Counter

import pytest

from airlean.dev import coverage as C

# --------------------------------------------------------------------------- name parsing

@pytest.mark.parametrize("name,family,dtypes,variant", [
    ("steel_gemm_fused_nn_float32_float32_bm64_bn64_bk16_wm2_wn2", "steel_gemm_fused_nn",
     ("float32", "float32"), "bm64_bn64_bk16_wm2_wn2"),
    ("v_Absfloat32float32", "unary_Abs", ("float32", "float32"), "v"),
    ("gn4large_Tanhfloat16float16", "unary_Tanh", ("float16", "float16"), "gn4large"),
    ("g3large_DivModuint64", "binary_DivMod", ("uint64",), "g3large"),
    ("vv_Addfloat16", "binary_Add", ("float16",), "vv"),
    ("g1_Multiplybool_", "binary_Multiply", ("bool",), "g1"),
    ("vn_Selectint8", "ternary_Select", ("int8",), "vn"),
    ("g1large_copybool_complex64", "copy", ("bool", "complex64"), "g1large"),
    ("gg1_dynamic_copyint16int16", "copy", ("int16", "int16"), "gg1_dynamic"),
    ("sn_copyfloat16float16", "copy", ("float16", "float16"), "sn"),
    ("v_Log10float16float16", "unary_Log10", ("float16", "float16"), "v"),
    ("ss_NaNEqualbfloat16", "binary_NaNEqual", ("bfloat16",), "ss"),
    ("col_reduce_small_1_reduce_maxfloat32", "col_reduce_small", ("float32",), "1_reduce_max"),
    ("col_reduce_longcolumn_large_5_reduce_orbool_", "col_reduce_longcolumn_large", ("bool",),
     "5_reduce_or"),
    ("all_reduce_minfloat16", "all_reduce", ("float16",), "min"),
    ("init_reduce_sumcomplex64", "init_reduce", ("complex64",), "sum"),
    ("layer_normfloat32", "layer_norm", ("float32",), ""),
    ("rmsbfloat16", "rms", ("bfloat16",), ""),
    ("arangeuint64", "arange", ("uint64",), ""),
    ("affine_qmm_t_float16_t_gs_32_b_3_hgs_0_alN_1_batch_0_bm_32_bn_32", "affine_qmm_t",
     ("float16",), "gs_32_b_3_hgs_0_alN_1_batch_0_bm_32_bn_32"),
    ("gemv_outmask_bool__opmask_nomask_float32_bm2_bn1_sm4_sn8_tm1_tn4_nc1", "gemv_outmask",
     ("bool", "float32"), "opmask_nomask_bm2_bn1_sm4_sn8_tm1_tn4_nc1"),
    ("strided_scan_inclusive_prod_bool__bool_", "strided_scan_inclusive_prod", ("bool", "bool"), ""),
    ("four_step_mem_2048_float2_float2_0_false", "four_step_mem", ("complex64", "complex64"),
     "2048_0_false"),
    ("steel_attention_float16_bq32_bk16_bd192_bv192_wm4_wn1_maskbool_", "steel_attention",
     ("float16", "bool"), "bq32_bk16_bd192_bv192_wm4_wn1_mask"),
    ("implicit_gemm_conv_2d_float16_bm32_bn64_bk16_wm2_wn2_channel_2_filter_l",
     "implicit_gemm_conv_2d", ("float16",), "bm32_bn64_bk16_wm2_wn2_channel_2_filter_l"),
])
def test_parse_mlx(name, family, dtypes, variant):
    k = C.parse_kernel(name, "mlx")
    assert (k.family, k.dtypes, k.variant) == (family, dtypes, variant)


@pytest.mark.parametrize("name,family,dtypes", [
    ("gather_frontfloat32_int32_int_1", "jit:gather_front", ("float32", "int32")),
    ("gatherbfloat16uint8_2_3_int64_t", "jit:gather", ("bfloat16", "uint8")),
    ("gatherfloat32_0_0_int", "jit:gather", ("float32",)),
    ("scatterfloat16int64_max_1_updc_true_nwork1_int", "jit:scatter", ("float16", "int64")),
    ("gather_axisint8int32_intcnc", "jit:gather_axis", ("int8", "int32")),
    ("scatter_axiscomplex64uint32_sum_int64_tcc", "jit:scatter_axis", ("complex64", "uint32")),
    ("masked_assign_bool__true", "jit:masked_assign", ("bool",)),
    ("compute_dynamic_offset_int64", "jit:compute_dynamic_offset", ("int64",)),
    ("n2hadamard_256_float16", "jit:hadamard", ("float16",)),
])
def test_parse_mlx_jit(name, family, dtypes):
    k = C.parse_kernel(name, "mlx")
    assert (k.family, k.dtypes) == (family, dtypes)
    slot = C.jit_slot(k)
    assert slot in C.mlx_jit_slots()


def test_mlx_jit_slots_shape():
    slots = C.mlx_jit_slots()
    fams = Counter(s[0] for s in slots)
    assert fams["jit:gather_axis"] == 13 * 8
    assert fams["jit:scatter"] == 13 * 8 * 5 + 13 * 5
    assert fams["jit:hadamard"] == 3
    assert C.parse_mlx_jit("v_Absfloat32float32") is None


@pytest.mark.parametrize("name,family,dtypes,variant", [
    ("fill_scalar_dense_int", "fill", ("int32",), "scalar_dense"),
    ("add_alpha_dense_scalar_lhs_cast_half_half_half", "add_alpha",
     ("float16", "float16", "float16"), "dense_scalar_lhs_cast"),
    ("cumsum_strided_decoupled_8_4_float", "cumsum", ("float32",), "strided_decoupled_8_4"),
    ("max_reduction_outer_small_dim_char_char", "max_reduction", ("int8", "int8"),
     "outer_small_dim"),
    ("copy_conj_neg_inner_contiguous_float2_float2", "copy_conj_neg", ("complex64", "complex64"),
     "inner_contiguous"),
    ("sin_dense_castout_ilp_float2", "sin", ("complex64",), "dense_castout_ilp"),
    ("replication_pad3d_forward_bfloat_i32", "replication_pad3d_forward", ("bfloat16",), "i32"),
    ("copy_identity_strided_float8_e4m3fn_float8_e4m3fn", "copy_identity", ("float8", "float8"),
     "strided"),
    ("masked_fill_scalar_dense_8bit", "masked_fill", (), "scalar_dense_8bit"),
    ("group_norm_half_half_bfloat_void_uint64_t", "group_norm",
     ("float16", "float16", "bfloat16"), "void_uint64_t"),
    ("mb_sort_block_char_tptg1024_stable", "mb_sort_block", ("int8",), "tptg1024_stable"),
    ("addmm_half2", "addmm", ("complex32",), ""),
    ("lt_strided_castout_bool_ulong", "lt", ("bool", "uint64"), "strided_castout"),
])
def test_parse_torch(name, family, dtypes, variant):
    k = C.parse_kernel(name, "torch")
    assert (k.family, k.dtypes, k.variant) == (family, dtypes, variant)


@pytest.mark.parametrize("name,family,dtypes", [
    ("kernel_mul_mv_q4_0_f32", "mul_mv", ("q4_0", "float32")),
    ("kernel_get_rows_iq2_xxs", "get_rows", ("iq2_xxs",)),
    ("kernel_flash_attn_ext_bf16_dk128_dv96", "flash_attn_ext", ("bfloat16",)),
    ("kernel_bin_fuse_f8_e4m3_f32_f8_e4m3", "bin_fuse", ("f8_e4m3", "float32", "f8_e4m3")),
    ("kernel_argmax_f32", "argmax", ("float32",)),
])
def test_parse_ggml(name, family, dtypes):
    k = C.parse_kernel(name, "ggml")
    assert (k.family, k.dtypes) == (family, dtypes)


def test_parse_unknown_lib():
    with pytest.raises(ValueError):
        C.parse_kernel("x", "cuda")


# --------------------------------------------------------------------------- universes

def _mtlb(entries) -> bytes:
    """A minimal MTLB container: header + function list (NAME/TYPE tags)."""
    fl = struct.pack("<I", len(entries))
    for name, ty in entries:
        body = b"NAME" + struct.pack("<H", len(name) + 1) + name.encode() + b"\0"
        body += b"TYPE" + struct.pack("<H", 1) + bytes([ty])
        body += b"ENDT"
        fl += struct.pack("<I", len(body) + 4) + body
    hdr = bytearray(0x58)
    hdr[:4] = b"MTLB"
    struct.pack_into("<QQQ", hdr, 0x10, 0x58 + len(fl), 0x58, len(fl))
    return bytes(hdr) + fl


def test_metallib_names(tmp_path):
    blob = _mtlb([("k_a", 2), ("k_b", 2), ("vert", 0)])
    p = tmp_path / "x.metallib"
    p.write_bytes(blob)
    assert C.metallib_kernels(p) == {"k_a", "k_b"}
    dy = tmp_path / "lib.dylib"
    dy.write_bytes(b"\0" * 100 + b"MTLB junk" + b"\0" * 50 + blob + b"tail" + _mtlb([("k_c", 2)]))
    found = C.embedded_metallibs(dy)
    assert [f[2] for f in found] == [{"k_a", "k_b"}, {"k_c"}]


def test_metal_source_kernels():
    src = '''
template <typename T> kernel void kernel_tmpl(device T * x [[buffer(0)]]) {}
typedef decltype(kernel_tmpl<float>) tmpl_t;
template [[host_name("kernel_tmpl_f32")]] kernel tmpl_t kernel_tmpl<float>;
template [[host_name( "kernel_tmpl_f16" )]] kernel tmpl_t kernel_tmpl<half>;
kernel void kernel_plain_f32(device float * x [[buffer(0)]]) {}
template<typename T,
         int N>
kernel void kernel_tmpl2(device T * x) {}
'''
    assert C.metal_source_kernels(src) == {"kernel_tmpl_f32", "kernel_tmpl_f16", "kernel_plain_f32"}


# --------------------------------------------------------------------------- scanning

def _line(kernel, kind="metallib", path="/x/mlx.metallib", pad=0):
    d = {"library_kind": kind, "pointer_fixups": [], "kernel": kernel, "grid": [1, 1, 1],
         "source": None if kind == "metallib" else "kernel void f() {}",
         "library_path": path if kind == "metallib" else None,
         "buffers": [{"data": "A" * pad}]}
    return json.dumps(d, separators=(",", ":"))


@pytest.mark.parametrize("chunk", [64, 97, 1000, 1 << 20])
def test_scan_file_chunk_boundaries(tmp_path, chunk):
    lines = [_line("k1", pad=300), _line("k2", kind="source", pad=5),
             _line("k1", pad=1000), _line("k3", path="/a/b/48a7.metallib", pad=0)]
    p = tmp_path / "r.jsonl"
    p.write_text("\n".join(lines) + "\n")
    c = C.scan_file(p, chunk=chunk)
    assert c == Counter({("k1", "metallib", "mlx.metallib"): 2, ("k2", "source", ""): 1,
                         ("k3", "metallib", "48a7.metallib"): 1})


def test_scan_file_library_path_across_a_chunk_boundary(tmp_path):
    """The library_path look-ahead (4096 bytes after the kernel field) may reach past the
    chunk: the kernel then waits for the next chunk."""
    line = ('{"library_kind":"metallib","kernel":"k1","buffers":[{"data":"' + "A" * 4030
            + '"}],"library_path":"/x/mlx.metallib"}')
    p = tmp_path / "r.jsonl"
    p.write_text(line + "\n")
    s = line.index('"kernel"')
    for chunk in range(s + 4097, s + 4140, 7):
        assert C.scan_file(p, chunk=chunk) == Counter({("k1", "metallib", "mlx.metallib"): 1})


def test_scan_file_findings_format(tmp_path):
    p = tmp_path / "f.findings.jsonl"
    p.write_text('{"kernel": "gemv_float32", "kind": "oob"}\n{"op": "x"}\n')
    assert C.scan_file(p) == Counter({("gemv_float32", "", ""): 1})


def test_collect_exercised_cache(tmp_path):
    root = tmp_path / "out"
    (root / "recordings").mkdir(parents=True)
    (root / "venvs").mkdir()
    (root / "recordings" / "a.jsonl").write_text(_line("k1") + "\n")
    (root / "recordings" / "a.jsonl.meta.jsonl").write_text('{"kernel":"meta_only"}\n')
    (root / "venvs" / "v.jsonl").write_text(_line("venv_only") + "\n")
    cache = tmp_path / "scan.json"
    ex = C.collect_exercised([root], cache_file=cache)
    assert ex == {("k1", "metallib", "mlx.metallib"): 1}
    # cached: the file is not rescanned (scan=False still returns the cached entry)
    assert C.collect_exercised([root], cache_file=cache, scan=False) == ex
    (root / "recordings" / "b.jsonl").write_text(_line("k9") + "\n")
    assert C.collect_exercised([root], cache_file=cache, scan=False) == ex


# --------------------------------------------------------------------------- aggregation

def test_aggregate_and_render(tmp_path):
    u = C.Universe("mlx", "MLX test", {"vv_Addfloat32", "vv_Addfloat16", "v_Absfloat32float32",
                                       "steel_gemm_fused_nax_nn_float16_float16_bm64"},
                   slots={("jit:masked_assign", ("float32",)), ("jit:masked_assign", ("bool",))})
    ex = {("vv_Addfloat32", "metallib", "mlx.metallib"): 3,
          ("vv_Addfloat32", "", ""): 1,
          ("masked_assign_float32_true", "source", ""): 2,
          ("generated_kernel_0__abc", "source", ""): 1,
          ("Bf4IRoundACf4_V_f4_1_contiguous", "source", ""): 1,
          ("ndArrayFFTRadix7", "metallib", "default.metallib"): 1,
          ("torch.norm", "", ""): 1}
    cov = C.aggregate(u, ex)
    assert (cov.names_hit, cov.names_total, cov.slots_hit, cov.slots_total) == (1, 4, 1, 2)
    add = cov.families["binary_Add"]
    assert (add.total, add.hit, add.dispatches) == (2, 1, 4)
    assert add.dtypes_never() == ["float16"]
    assert cov.families["jit:masked_assign"].dtypes_never() == ["bool"]
    assert cov.dt_hit["float32"] == 2 and cov.dt_total["float32"] == 3
    assert C.hw_gated("mlx", "steel_gemm_fused_nax_nn")
    other = C.other_exercised(ex, {"mlx": u})
    assert other == Counter({"torch.compile / Inductor generated kernels": 1,
                             "mx.compile fused kernels": 1,
                             "Apple MPS / MPSGraph internal kernels": 1,
                             "API names in fuzz logs (not kernels)": 1})
    text = C.render({"mlx": cov}, other, {"mlx": {"add", "abs", "int_add"}})
    assert "| MLX test | 1 / 4 (25.0%)" in text
    assert "`unary_Abs`" in text and "mx.abs" in text
    md = tmp_path / "c.md"
    md.write_text("# T\n\nintro\n\n" + C.BEGIN + "\nold\n" + C.END + "\n\n## Hand-written\n")
    C.write_md(md, "NEW")
    t = md.read_text()
    assert "intro" in t and "## Hand-written" in t and "NEW" in t and "old" not in t
    js = C.to_json({"mlx": cov}, other)
    assert js["mlx"]["families"]["binary_Add"]["missing"] == ["vv_Addfloat16"]


def test_api_for():
    assert C.api_for("mlx", "binary_FloorDivide") == "mx.floor_divide"
    assert C.api_for("mlx", "unary_ArcTanh") == "mx.arctanh"
    assert C.api_for("mlx", "binary_LeftShift") == "mx.left_shift"
    assert "gather_qmm" in C.api_for("mlx", "mxfp4_gather_qmm_rhs")
    assert "take_along_axis" in C.api_for("mlx", "jit:gather_axis")
    assert C.api_for("torch", "chebyshev_polynomial_t") == "torch.special.chebyshev_polynomial_t"
    assert C.api_for("torch", "sigmoid_backward") == "autograd of torch.sigmoid"
    assert "sort" in C.api_for("torch", "mb_sort_block")
    assert C.api_for("ggml", "mul_mm_id") == "GGML_OP_MUL_MAT_ID"
    assert C.fuzz_hits("torch.special.zeta", "zeta", {"zeta", "c_exp", "u_cumsum"}) == ["zeta"]


# --------------------------------------------------------------------------- docs/benchmark.md (coverage)

def test_headline_figures_come_from_the_committed_name_file():
    """Each headline figure of docs/benchmark.md is a count of the committed name file:
    recorded = lines of the library, at most analysed = those not catalog-only."""
    import gzip
    import re

    from airlean.paths import REPO
    lines = gzip.decompress((REPO / "tests/data/coverage/coverage-exercised.txt.gz").read_bytes()).decode().splitlines()
    doc = (REPO / "docs/benchmark.md").read_text()
    head = doc.split("## Headline", 1)[1].split("\n## ", 1)[0]
    for lib in ("mlx", "torch", "ggml"):
        rows = [x.split() for x in lines if x.split(" ", 1)[0] == lib]
        jit = [x.split() for x in lines if x.split(" ", 1)[0] == f"{lib}-jit"]
        header = next(x for x in lines if x.startswith(f"# {lib}: "))
        n, only = len(rows), sum(r[-1] == "catalog-only" for r in rows)
        assert re.search(rf": {n} of \d+ kernels \({only} catalog-only\)", header)
        assert f"| {n:,} (" in head and f"| {n - only:,} |" in head
        if jit:
            assert f"JIT slots {len(jit)} of" in head


# --------------------------------------------------------------------------- support scan

def test_support_lists_unmodelled_constructs(tmp_path):
    """A declared intrinsic the interpreter lacks is listed once per kernel, without its line;
    a kernel of modelled instructions lists nothing; recordings count launches."""
    from test_sem_ir import DECLS, DL, HDR, MD
    body = ("  %a = call float @air.frobnicate.f32(float 1.0)\n"
            "  %b = call float @air.frobnicate.f32(float 2.0)\n  ret void\n")
    ll = tmp_path / "k.ll"
    ll.write_text(DL + HDR + body + "}\ndeclare float @air.frobnicate.f32(float)\n" + DECLS + MD)
    res, launches = C.support_scan([tmp_path])
    assert res == {"k": ["intrinsic air.frobnicate.f32"]}
    text = C.render_support(res, Counter(k=3))
    assert "1 of 1 kernels" in text and "| intrinsic air.frobnicate.f32 | 1 | 3 |" in text
    ll.write_text(DL + HDR + "  ret void\n}\n" + DECLS + MD)
    assert C.support_scan([ll])[0] == {"k": []}


def test_stageb_support_ledger_matches_docs():
    """docs/benchmark.md's committed Stage B support ledger and runtime stop histogram match
    tests/data/coverage/stageb-support.json."""
    from airlean.paths import REPO
    data = json.loads((REPO / "tests/data/coverage/stageb-support.json").read_text())
    doc = (REPO / "docs/benchmark.md").read_text()
    sec = doc.split("### Committed support ledger", 1)[1]
    assert f"`{data['commit']}`" in sec
    for lib in ("mlx", "torch", "ggml"):
        row = data["static_support"][lib]
        tot, blk = row["shipped_kernels"], row["blocked_kernels"]
        pct = f"{100.0 * (tot - blk) / tot:.2f}%"
        assert f"| {row['version']} | {tot:,} | {blk:,} | {pct} |" in sec
        for construct, count in row["by_construct"].items():
            short = construct.removeprefix("intrinsic ")
            assert f"`{short}` ({count})" in sec
    for name, r in data["runtime_stops"]["runs"].items():
        stops_n = sum(r["value_dependent_stops"].values())
        assert (f"| `{name}` | {r['library']} | {r['launches']} | {r['analysed']} | "
                f"{r['apple_code_skipped']} | {stops_n} |") in sec
