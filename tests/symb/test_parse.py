"""Unit tests for air_ref.parse (and a smoke test of airlean.air.compile)."""
from __future__ import annotations


import pytest

from air_ref.ast import (ArrType, ConstAgg, ConstExpr, ConstFloat, ConstInt, ConstNull,
                               FloatType, FuncType, GlobalRef, IntType, Local, MetadataValue,
                               NamedTypeRef, Poison, PtrType, StructType, Undef, Unsupported,
                               VecType, ZeroInit)
from air_ref.parse import _float_bits, list_kernels, load_kernel, parse_module

I1, I8, I32, I64 = IntType(1), IntType(8), IntType(32), IntType(64)
F16, BF16, F32, F64 = FloatType("half"), FloatType("bfloat"), FloatType("float"), FloatType("double")

HEADER = '''; ModuleID = 'test.metal'
source_filename = "test.metal"
target datalayout = "e-p:64:64:64-i1:8:8-i8:8:8"
target triple = "air64_v29-apple-macosx27.2.0"
'''


def body(fn_body: str, decls: str = "", sig: str = "define void @f(i32 %0, float %1)") -> str:
    return HEADER + decls + "\n" + sig + " {\n" + fn_body + "\n}\n"


def instrs(text: str, fn: str = "f"):
    m = parse_module(text, "t.ll")
    return [i for b in m.functions[fn].blocks for i in b.instrs]


# --------------------------------------------------------------------------- types / globals

TYPES_GLOBALS = HEADER + r'''
%struct.node = type { i32, %struct.node addrspace(1)* }
%"struct.mlx::steel::Tile" = type { [4 x float], <2 x half> }
%struct.packed = type <{ i8, i32 }>
%struct.opaque = type opaque

@tg = internal unnamed_addr addrspace(3) global [32 x float] undef, align 4
@fc = linkonce_odr hidden local_unnamed_addr addrspace(2) externally_initialized constant i32 undef, section "air.fc_initializer", align 4
@p = internal addrspace(2) global float addrspace(3)* getelementptr inbounds ([32 x float], [32 x float] addrspace(3)* @tg, i64 0, i64 1), align 8
@b = internal global i8* bitcast ([32 x float] addrspace(3)* @tg to i8*)
@a = internal global i8* addrspacecast (i8 addrspace(2)* @k to i8*)
@k = internal addrspace(2) global i8 0, align 1
@s = private unnamed_addr constant [4 x i8] c"a\22\00\5C", align 1
@z = internal global %struct.node zeroinitializer
@pz = internal global <2 x i32> poison
@arr = internal constant [2 x { i32, half }] [{ i32, half } { i32 -7, half 0xH3C00 }, { i32, half } { i32 1, half 0xH0000 }]
@vec = internal constant <4 x i32> <i32 0, i32 1, i32 undef, i32 3>
@t = internal constant %"struct.mlx::steel::Tile" { [4 x float] [float 1.000000e+00, float 0x3FB99999A0000000, float -0.000000e+00, float 0x7FF8000000000000], <2 x half> <half 0xH7C00, half 0xHFC00> }
@pk = internal constant %struct.packed <{ i8 1, i32 2 }>
@n = internal global i32 addrspace(1)* null
@llvm.global_ctors = appending global [1 x { i32, void ()*, i8* }] [{ i32, void ()*, i8* } { i32 65535, void ()* @init, i8* null }]
@ext = external global i32

define internal void @init() {
  ret void
}
'''


def test_named_types_and_recursion():
    m = parse_module(TYPES_GLOBALS, "t.ll")
    node = m.types["struct.node"]
    assert node.name == "struct.node" and not node.packed
    assert node.fields == (I32, PtrType(NamedTypeRef("struct.node"), 1))
    assert m.resolve(node.fields[1].pointee) is node
    tile = m.types["struct.mlx::steel::Tile"]
    assert tile.fields == (ArrType(4, F32), VecType(2, F16))
    assert m.types["struct.packed"].packed and m.types["struct.packed"].fields == (I8, I32)
    assert m.types["struct.opaque"].opaque
    assert str(PtrType(NamedTypeRef("struct.node"), 1)) == "%struct.node addrspace(1)*"


def test_globals():
    m = parse_module(TYPES_GLOBALS, "t.ll")
    g = m.globals
    assert g["tg"].addrspace == 3 and g["tg"].ty == ArrType(32, F32) and g["tg"].align == 4
    assert isinstance(g["tg"].init, Undef) and g["tg"].linkage == "internal"
    fc = g["fc"]
    assert fc.externally_initialized and fc.is_const and fc.section == "air.fc_initializer"
    assert fc.addrspace == 2 and fc.linkage == "linkonce_odr"
    gep = g["p"].init
    assert isinstance(gep, ConstExpr) and gep.op == "getelementptr" and "inbounds" in gep.flags
    assert dict(gep.extra)["src_ty"] == ArrType(32, F32)
    assert gep.ty == PtrType(F32, 3)
    assert gep.args[0] == GlobalRef("tg", PtrType(ArrType(32, F32), 3))
    assert [a.value for a in gep.args[1:]] == [0, 1]
    bc = g["b"].init
    assert bc.op == "bitcast" and bc.ty == PtrType(I8, 0)
    assert g["a"].init.op == "addrspacecast"
    s = g["s"].init
    assert isinstance(s, ConstAgg) and [e.value for e in s.elems] == [ord("a"), 0x22, 0, 0x5C]
    assert isinstance(g["z"].init, ZeroInit) and isinstance(g["pz"].init, Poison)
    arr = g["arr"].init
    assert arr.elems[0].elems[0] == ConstInt(I32, -7)
    assert arr.elems[0].elems[1] == ConstFloat(F16, 0x3C00)
    v = g["vec"].init
    assert isinstance(v.elems[2], Undef) and v.elems[3] == ConstInt(I32, 3)
    t = g["t"].init.elems
    fl = [e.bits for e in t[0].elems]
    assert fl == [0x3F800000, 0x3DCCCCCD, 0x80000000, 0x7FC00000]
    assert [e.bits for e in t[1].elems] == [0x7C00, 0xFC00]
    assert [e.value for e in g["pk"].init.elems] == [1, 2]
    assert isinstance(g["n"].init, ConstNull)
    assert g["ext"].init is None and g["ext"].linkage == "external"
    assert m.static_inits == ["init"]


# --------------------------------------------------------------------------- float literals

@pytest.mark.parametrize("tok,ty,bits", [
    ("0.000000e+00", F32, 0),
    ("-0.000000e+00", F32, 0x80000000),
    ("1.000000e+00", F32, 0x3F800000),
    ("1.500000e+00", F64, 0x3FF8000000000000),
    ("0x3FB99999A0000000", F32, 0x3DCCCCCD),
    ("0x3FB999999999999A", F64, 0x3FB999999999999A),
    ("0x7FF0000000000000", F32, 0x7F800000),
    ("0xFFF0000000000000", F32, 0xFF800000),
    ("0x7FF8000000000000", F32, 0x7FC00000),
    ("0x7FF0000020000000", F32, 0x7F800001),           # signalling NaN keeps its payload
    ("0x36A0000000000000", F32, 0x00000001),           # smallest float subnormal
    ("0xH3C00", F16, 0x3C00),
    ("0xR3F80", BF16, 0x3F80),
    ("1.000000e+00", F16, 0x3C00),
    ("0x3FF0000000000000", BF16, 0x3F80),
])
def test_float_literals(tok, ty, bits):
    assert _float_bits(tok, ty) == (bits, None)


@pytest.mark.parametrize("tok,ty", [
    ("0x3FB999999999999A", F32),       # 0.1 as double is not a float
    ("1.000000e-01", F32),
    ("0x47F0000000000000", F32),       # overflow
    ("0xK3FFF8000000000000000", F32),  # x86_fp80
    ("0xH3C00", F32),                  # wrong type
    ("0x3FF0100000000000", BF16),
])
def test_float_literals_rejected(tok, ty):
    assert _float_bits(tok, ty)[1] is not None


def test_float_literal_in_ir_rejected_with_line():
    text = body("  %3 = fadd float %1, 0x3FB999999999999A\n  ret void")
    with pytest.raises(Unsupported) as ei:
        parse_module(text, "t.ll")
    assert ei.value.line == 7 and "t.ll:7:" in str(ei.value)
    assert "not exactly representable" in ei.value.reason


# --------------------------------------------------------------------------- instructions

def test_arith_flags_and_cmp():
    ins = instrs(body('''  %3 = add nuw nsw i32 %0, 1
  %4 = sdiv exact i32 %3, -2
  %5 = fadd fast float %1, 1.000000e+00
  %6 = fmul nnan ninf nsz arcp contract afn reassoc float %5, %5
  %7 = fneg float %6
  %8 = icmp slt i32 %4, 0
  %9 = fcmp une float %7, 0.000000e+00
  %10 = fcmp nnan oge float %7, %1
  %11 = select i1 %8, i32 %3, i32 %4
  %12 = icmp eq <2 x i32> zeroinitializer, <i32 1, i32 2>
  %13 = freeze i32 %11
  %14 = xor i1 %8, true
  ret void'''))
    assert ins[0].op == "add" and ins[0].flags == {"nuw", "nsw"} and ins[0].args[1] == ConstInt(I32, 1)
    assert ins[1].flags == {"exact"} and ins[1].args[1] == ConstInt(I32, -2)
    assert ins[2].flags == {"fast"} and ins[2].args[1] == ConstFloat(F32, 0x3F800000)
    assert ins[3].flags == {"nnan", "ninf", "nsz", "arcp", "contract", "afn", "reassoc"}
    assert ins[4].op == "fneg" and ins[4].ty == F32
    assert ins[5].pred == "slt" and ins[5].ty == I1
    assert ins[6].pred == "une" and ins[7].flags == {"nnan"} and ins[7].pred == "oge"
    assert ins[8].op == "select" and ins[8].ty == I32 and len(ins[8].args) == 3
    assert ins[9].ty == VecType(2, I1) and isinstance(ins[9].args[0], ZeroInit)
    assert ins[10].op == "freeze" and ins[10].ty == I32
    assert ins[11].args[1] == ConstInt(I1, 1)


def test_casts():
    ins = instrs(body('''  %3 = zext i32 %0 to i64
  %4 = sext i32 %0 to i64
  %5 = trunc i64 %4 to i8
  %6 = fpext float %1 to double
  %7 = fptrunc float %1 to half
  %8 = bitcast float %1 to i32
  %9 = fptosi float %1 to i32
  %10 = uitofp i32 %0 to bfloat
  %11 = inttoptr i64 %3 to float addrspace(1)*
  %12 = ptrtoint float addrspace(1)* %11 to i64
  %13 = addrspacecast float addrspace(1)* %11 to float*
  ret void'''))
    assert [i.op for i in ins[:-1]] == ["zext", "sext", "trunc", "fpext", "fptrunc", "bitcast",
                                        "fptosi", "uitofp", "inttoptr", "ptrtoint",
                                        "addrspacecast"]
    assert ins[0].ty == I64 and ins[4].ty == F16 and ins[7].ty == BF16
    assert ins[8].ty == PtrType(F32, 1) and ins[10].ty == PtrType(F32, 0)


def test_memory_and_gep():
    decls = '%struct.S = type { i32, [4 x <2 x float>] }\n'
    ins = instrs(body('''  %3 = alloca [4 x float], align 16
  %4 = alloca i32, i32 %0, align 4
  %5 = getelementptr inbounds [4 x float], [4 x float]* %3, i64 0, i64 2
  %6 = load volatile float, float* %5, align 4, !tbaa !5
  store float %6, float* %5, align 8
  store volatile i32 7, i32* %4
  %7 = getelementptr %struct.S, %struct.S addrspace(1)* %2, i64 1, i32 1, i64 3
  %8 = getelementptr inbounds float, float addrspace(3)* %9, <2 x i64> <i64 0, i64 1>
  %9 = getelementptr inbounds float, float addrspace(3)* null, i64 0
  ret void''', decls, "define void @f(i32 %0, float %1, %struct.S addrspace(1)* %2)"))
    a = ins[0]
    assert a.op == "alloca" and a.args == [] and a.extra["alloc_ty"] == ArrType(4, F32)
    assert a.extra["align"] == 16 and a.ty == PtrType(ArrType(4, F32), 0)
    assert ins[1].args == [Local("0", I32)]
    g = ins[2]
    assert g.flags == {"inbounds"} and g.extra["src_ty"] == ArrType(4, F32) and g.ty == PtrType(F32)
    ld = ins[3]
    assert ld.flags == {"volatile"} and ld.extra["align"] == 4 and ld.extra["md"] == {"tbaa": "!5"}
    st = ins[4]
    assert st.res is None and st.ty is None and st.extra["align"] == 8
    assert st.args == [Local("6", F32), Local("5", PtrType(F32))]
    assert ins[5].extra["align"] is None and ins[5].flags == {"volatile"}
    assert ins[6].ty == PtrType(VecType(2, F32), 1) and ins[6].flags == frozenset()
    assert ins[7].ty == VecType(2, PtrType(F32, 3))


def test_phi_br_switch():
    ins = instrs(body('''  br label %3

3:                                                ; preds = %2, %6
  %4 = phi i32 [ 0, %2 ], [ %7, %6 ]
  %5 = icmp ult i32 %4, %0
  br i1 %5, label %6, label %10, !llvm.loop !7

6:
  %7 = add i32 %4, 1
  switch i32 %7, label %3 [
    i32 0, label %8
    i32 -1, label %9
  ]

8:
  unreachable

9:
  ret void

10:
  ret void'''))
    m = parse_module(body('  ret void'), "t.ll")
    assert m.functions["f"].blocks[0].label == "2"      # implicit entry label after %0, %1
    assert ins[0].op == "br" and ins[0].extra["target"] == "3"
    assert ins[1].extra["incoming"] == [(ConstInt(I32, 0), "2"), (Local("7", I32), "6")]
    cb = ins[3]
    assert cb.op == "condbr" and cb.extra["true"] == "6" and cb.extra["false"] == "10"
    assert cb.extra["md"] == {"llvm.loop": "!7"}
    sw = ins[5]
    assert sw.op == "switch" and sw.extra["default"] == "3"
    assert sw.extra["cases"] == [(0, "8"), (-1, "9")]
    assert ins[6].op == "unreachable" and ins[7].op == "ret"


def test_switch_with_debug_location():
    # -gline-tables-only puts `, !dbg !N` after the closing ']' of a multi-line switch (MLX
    # fp_quantized qmv_wide / qmv_mma kernels); the case list used to swallow the following lines
    ins = instrs(body('''  %3 = trunc i32 %0 to i8
  switch i8 %3, label %4 [
    i8 0, label %5
    i8 -1, label %6
  ], !dbg !7

4:                                                ; preds = %2
  %8 = zext i8 %3 to i32, !dbg !7
  ret void

5:
  switch i32 %0, label %6 [ i32 1, label %4 ], !dbg !7

6:
  ret void''') + '!7 = !DILocation(line: 1, scope: !8)\n')
    sw = ins[1]
    assert sw.op == "switch" and sw.extra["default"] == "4"
    assert sw.extra["cases"] == [(0, "5"), (-1, "6")] and sw.extra["md"] == {"dbg": "!7"}
    assert ins[2].op == "zext"
    sw2 = ins[4]
    assert sw2.op == "switch" and sw2.extra["cases"] == [(1, "4")] and sw2.extra["default"] == "6"
    assert [i.op for i in ins] == ["trunc", "switch", "zext", "ret", "switch", "ret"]


def test_vector_and_aggregate_ops():
    ins = instrs(body('''  %3 = insertelement <4 x float> undef, float %1, i32 0
  %4 = shufflevector <4 x float> %3, <4 x float> poison, <4 x i32> zeroinitializer
  %5 = shufflevector <4 x float> %3, <4 x float> %4, <2 x i32> <i32 7, i32 undef>
  %6 = extractelement <4 x float> %5, i64 1
  %7 = insertvalue { float, [2 x i32] } undef, i32 %0, 1, 0
  %8 = extractvalue { float, [2 x i32] } %7, 1, 1
  %9 = shufflevector <2 x half> undef, <2 x half> undef, <3 x i32> <i32 0, i32 poison, i32 3>
  ret void'''))
    assert ins[0].ty == VecType(4, F32) and isinstance(ins[0].args[0], Undef)
    assert ins[1].extra["mask"] == [0, 0, 0, 0] and ins[1].ty == VecType(4, F32)
    assert ins[2].extra["mask"] == [7, -1] and ins[2].ty == VecType(2, F32)
    assert ins[3].ty == F32
    assert ins[4].extra["indices"] == [1, 0]
    assert ins[5].extra["indices"] == [1, 1] and ins[5].ty == I32
    assert ins[6].extra["mask"] == [0, -1, 3] and ins[6].ty == VecType(3, F16)


def test_calls():
    decls = '''%struct.D = type { i32 }
@d = internal constant %struct.D { i32 1 }
declare float @llvm.fmuladd.f32(float, float, float) #1
declare void @air.wg.barrier(i32, i32, i32) local_unnamed_addr #2
declare i32 @printf(i8*, ...)
declare void @use(i8* noundef nonnull align 4 dereferenceable(4), i16 noundef zeroext)
declare float @llvm.experimental.constrained.fadd.f32(float, float, metadata, metadata)
declare noundef zeroext i1 @pred(i32 noundef) "air-function-attr"
'''
    ins = instrs(body('''  %3 = tail call fast float @llvm.fmuladd.f32(float %1, float 2.000000e+00, float %1) #3
  call void @air.wg.barrier(i32 2, i32 1, i32 1) #4
  %4 = musttail call i32 (i8*, ...) @printf(i8* null, i32 %0)
  notail call void @use(i8* noundef nonnull align 4 dereferenceable(4) bitcast (%struct.D* @d to i8*), i16 noundef zeroext 3)
  %5 = call float @llvm.experimental.constrained.fadd.f32(float %1, float %1, metadata !"round.dynamic", metadata !"fpexcept.strict"), !dbg !9
  %6 = call noundef zeroext i1 @pred(i32 noundef %0) "k"="v" nounwind
  call void bitcast (void (i8*, i16)* @use to void (i32*, i16)*)(i32* null, i16 1)
  ret void''', decls))
    c = ins[0]
    assert c.op == "call" and c.extra["callee"] == "llvm.fmuladd.f32" and c.extra["tail"] == "tail"
    assert c.flags == {"fast"} and c.extra["attrs"] == ("#3",) and c.ty == F32
    assert c.extra["fn_ty"] == FuncType(F32, (F32, F32, F32))
    b = ins[1]
    assert b.res is None and b.ty is None and [a.value for a in b.args] == [2, 1, 1]
    p = ins[2]
    assert p.extra["tail"] == "musttail" and p.extra["fn_ty"] == FuncType(I32, (PtrType(I8),), True)
    u = ins[3]
    assert u.extra["tail"] == "notail"
    assert u.extra["arg_attrs"][0] == ("noundef", "nonnull", "align 4", "dereferenceable(4)")
    assert isinstance(u.args[0], ConstExpr) and u.args[0].op == "bitcast"
    assert u.args[1] == ConstInt(IntType(16), 3)
    md = ins[4]
    assert md.args[2] == MetadataValue('!"round.dynamic"') and md.extra["md"] == {"dbg": "!9"}
    pr = ins[5]
    assert pr.extra["ret_attrs"] == ("noundef", "zeroext") and pr.ty == I1
    assert pr.extra["attrs"] == ('"k"="v"', "nounwind")
    bc = ins[6]
    assert bc.extra["callee"] == "use" and bc.extra["callee_value"].op == "bitcast"
    m = parse_module(body("  ret void", decls), "t.ll")
    assert m.functions["printf"].is_decl and m.functions["printf"].attrs == ("...",)
    assert m.functions["use"].params[0].attrs == ("noundef", "nonnull", "align 4",
                                                  "dereferenceable(4)")
    assert m.functions["pred"].attrs == ('"air-function-attr"',)


def test_atomics():
    ins = instrs(body('''  %3 = atomicrmw add i32 addrspace(1)* %2, i32 1 seq_cst, align 4
  %4 = cmpxchg weak i32 addrspace(1)* %2, i32 0, i32 1 syncscope("workgroup") acq_rel monotonic, align 4
  %5 = extractvalue { i32, i1 } %4, 0
  fence syncscope("agent") release
  ret void''', sig="define void @f(i32 %0, float %1, i32 addrspace(1)* %2)"))
    assert ins[0].extra["op"] == "add" and ins[0].extra["ordering"] == "seq_cst"
    assert ins[0].extra["align"] == 4 and ins[0].ty == I32
    cx = ins[1]
    assert cx.flags == {"weak"} and cx.extra["ordering"] == ("acq_rel", "monotonic")
    assert cx.extra["scope"] == "workgroup" and cx.ty == StructType((I32, I1))
    assert ins[3].op == "fence" and ins[3].extra == {"scope": "agent", "ordering": "release"}


def test_params_and_attributes():
    text = HEADER + '''
define linkonce_odr hidden void @k(float addrspace(1)* nocapture noundef readonly align 4 dereferenceable(16) "air-buffer-no-alias" %0, i32 noundef %idx) local_unnamed_addr #0 align 2 section "air.static_init" {
entry:
  ret void
}

attributes #0 = { mustprogress nounwind "frame-pointer"="all" }
'''
    m = parse_module(text, "t.ll")
    f = m.functions["k"]
    assert f.params[0].attrs == ("nocapture", "noundef", "readonly", "align 4",
                                 "dereferenceable(16)", '"air-buffer-no-alias"')
    assert f.params[1].name == "idx" and f.params[1].ty == I32
    assert f.attrs == ("local_unnamed_addr", "#0", "align 2") and f.section == "air.static_init"
    assert f.blocks[0].label == "entry"
    assert m.attr_groups["#0"] == 'mustprogress nounwind "frame-pointer"="all"'
    assert m.static_inits == ["k"]


# --------------------------------------------------------------------------- unsupported

@pytest.mark.parametrize("snippet,needle", [
    ("  %3 = va_arg i8* null, i32\n  ret void", "unsupported instruction 'va_arg'"),
    ("  %3 = load ptr, ptr null\n  ret void", "opaque pointer"),
    ("  %3 = alloca x86_fp80\n  ret void", "unknown type"),
    ("  %3 = load atomic i32, i32* null seq_cst, align 4\n  ret void", "atomic load"),
    ("  %3 = fadd x86_fp80 0xK3FFF8000000000000000, 0xK3FFF8000000000000000\n  ret void",
     "unknown type"),
    ("  %3 = fadd float %1, 0xK3FFF8000000000000000\n  ret void", "80/128-bit"),
    ("  %3 = add i32 %0, 1 garbage\n  ret void", "unexpected trailing"),
    ("  %3 = add i32 %0, 1", "terminator"),
])
def test_unsupported(snippet, needle):
    with pytest.raises(Unsupported) as ei:
        parse_module(body(snippet, sig="define void @f(i32 %0, float %1, void ()* %2)"), "t.ll")
    assert needle in str(ei.value)
    assert ei.value.line > 0


def test_an_indirect_call_is_a_call_of_the_reserved_callee():
    """`call T %f(args)` parses as a call of INDIRECT_CALLEE with %f first (no evaluator models
    it: a run that reaches it stops), so the rest of the module can be checked."""
    from air_ref.ast import INDIRECT_CALLEE, FuncType, Local, PtrType
    m = parse_module(body("  %3 = call i32 %2(i32 %0)\n  ret void",
                          sig="define void @f(i32 %0, float %1, i32 (i32)* %2)"), "t.ll")
    ins = m.functions["f"].blocks[0].instrs[0]
    fn_ty = FuncType(I32, (I32,), False)
    assert ins.extra["callee"] == INDIRECT_CALLEE and ins.extra["fn_ty"] == fn_ty
    assert ins.args == [Local("2", PtrType(fn_ty, 0)), Local("0", I32)]


@pytest.mark.parametrize("text", [
    'define void @f() addrspace 1 {\n  ret void\n}\n',     # a bracket group that is not one
    '@s = constant [3 x i8] c"a\\zz"\n',                      # escapes need two hex digits
    '@s = constant [2 x i8] c"ab\\"\n',
    '@s = constant [1 x i8] c"\\4"\n',                        # LLVM reads this as two bytes
])
def test_malformed_text_is_unsupported_not_a_crash(text):
    with pytest.raises(Unsupported):
        parse_module(text, "t.ll")


def test_unsupported_toplevel():
    with pytest.raises(Unsupported):
        parse_module(HEADER + "@a = alias i32, i32* @b\n", "t.ll")
    with pytest.raises(Unsupported):
        parse_module(HEADER + "module asm \"nop\"\n", "t.ll")


# --------------------------------------------------------------------------- kernel metadata

KERNEL_MODULE = HEADER + r'''
%struct.P = type { i32, float }

@_Z5ker_h.MTL_FC_INIT_0_i = linkonce_odr hidden local_unnamed_addr addrspace(2) externally_initialized constant i32 undef, section "air.fc_initializer", align 4
@_ZL5ker_h = internal unnamed_addr addrspace(2) global i32 undef, align 4
@tgmem = internal unnamed_addr addrspace(3) global [64 x float] undef, align 4
@unused_g = internal addrspace(3) global [8 x i8] undef
@desc = internal constant %struct.P { i32 3, float 2.000000e+00 }
@llvm.global_ctors = appending global [1 x { i32, void ()*, i8* }] [{ i32, void ()*, i8* } { i32 65535, void ()* @_GLOBAL__sub_I_t.metal, i8* null }]

; Function Attrs: nounwind
define void @kern(float addrspace(1)* noundef "air-buffer-no-alias" %0, i32 addrspace(2)* noundef "air-buffer-no-alias" %1, float addrspace(3)* noundef %2, i32 noundef %3) local_unnamed_addr #0 {
  %5 = load i32, i32 addrspace(2)* @_ZL5ker_h, align 4
  %6 = getelementptr inbounds [64 x float], [64 x float] addrspace(3)* @tgmem, i64 0, i64 1
  %7 = tail call float @helper(float addrspace(3)* %6, %struct.P* @desc) #1
  call void bitcast (void (i8*)* @helper2 to void (float addrspace(1)*)*)(float addrspace(1)* %0)
  tail call void @air.wg.barrier(i32 2, i32 5, i32 1) #2
  store float %7, float addrspace(1)* %0, align 4
  ret void
}

define internal float @helper(float addrspace(3)* %0, %struct.P* %1) #0 {
  %3 = load float, float addrspace(3)* %0, align 4
  ret float %3
}

define internal void @helper2(i8* %0) #0 {
  ret void
}

define void @other(i32 addrspace(1)* %0) #0 {
  %2 = load i32, i32 addrspace(1)* %0, align 4
  ret void
}

define internal void @_GLOBAL__sub_I_t.metal() #0 section "air.static_init" {
  %1 = load i32, i32 addrspace(2)* @_Z5ker_h.MTL_FC_INIT_0_i, align 4
  store i32 %1, i32 addrspace(2)* @_ZL5ker_h, align 4
  ret void
}

declare void @air.wg.barrier(i32, i32, i32) #2
declare void @air.unused(i32) #2

attributes #0 = { nounwind }
attributes #1 = { nounwind readonly }
attributes #2 = { convergent nounwind }

!air.kernel = !{!0, !10}
!air.compile_options = !{!20, !21}
!air.version = !{!22}
!air.language_version = !{!23}
!air.function_constants = !{!24}

!0 = !{void (float addrspace(1)*, i32 addrspace(2)*, float addrspace(3)*, i32)* @kern, !1, !2, !9}
!1 = !{}
!2 = !{!3, !4, !5, !6}
!3 = !{i32 0, !"air.buffer", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 1, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"out"}
!4 = !{i32 1, !"air.buffer", !"air.buffer_size", i32 4, !"air.location_index", i32 1, i32 1, !"air.read", !"air.address_space", i32 2, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"uint", !"air.arg_name", !"n", !"air.arg_unused"}
!5 = !{i32 2, !"air.threadgroup", !"air.location_index", i32 0, i32 1, !"air.read_write", !"air.address_space", i32 3, !"air.arg_type_size", i32 4, !"air.arg_type_align_size", i32 4, !"air.arg_type_name", !"float", !"air.arg_name", !"scratch"}
!6 = !{i32 3, !"air.thread_position_in_grid", !"air.arg_type_name", !"uint", !"air.arg_name", !"gid"}
!9 = !{!"air.max_work_group_size", i32 256}
!10 = !{void (i32 addrspace(1)*)* @other, !1, !11}
!11 = !{!12}
!12 = !{i32 0, !"air.function_constant", !13, !"air.texture", !"air.location_index", i32 0, i32 1, !"air.write", !"air.arg_type_name", !"texture2d<float, write>", !"air.arg_name", !"tex"}
!13 = !{i8 addrspace(2)* null, !"bool", !"has_tex"}
!20 = !{!"air.compile.denorms_disable"}
!21 = !{!"air.compile.fast_math_disable"}
!22 = !{i32 2, i32 9, i32 0}
!23 = !{!"Metal", i32 4, i32 1, i32 0}
!24 = !{i32 addrspace(2)* @_Z5ker_h.MTL_FC_INIT_0_i, !"int", !"ker_h", i32 0}
'''


def _check_kernel_info(m):
    k = m.kernels["kern"]
    assert k.max_work_group_size == 256
    a0, a1, a2, a3 = k.args
    assert (a0.kind, a0.name, a0.type_name, a0.access, a0.address_space, a0.location_index,
            a0.type_size, a0.align_size) == ("buffer", "out", "float", "read_write", 1, 0, 4, 4)
    assert (a1.kind, a1.access, a1.buffer_size, a1.unused) == ("buffer", "read", 4, True)
    assert (a2.kind, a2.name, a2.address_space) == ("threadgroup", "scratch", 3)
    assert (a3.kind, a3.builtin, a3.name, a3.type_name) == ("builtin",
                                                            "air.thread_position_in_grid",
                                                            "gid", "uint")
    assert m.compile_options == ["air.compile.denorms_disable", "air.compile.fast_math_disable"]
    assert m.air_version == (2, 9, 0) and m.language_version == ("Metal", 4, 1, 0)
    assert m.function_constants == [{"global": "_Z5ker_h.MTL_FC_INIT_0_i", "type": "int",
                                     "name": "ker_h", "index": 0}]


def test_kernel_metadata_full_parse():
    m = parse_module(KERNEL_MODULE, "t.ll")
    _check_kernel_info(m)
    assert set(m.kernels) == {"kern", "other"}
    t = m.kernels["other"].args[0]
    assert (t.kind, t.access, t.type_name) == ("texture", "write", "texture2d<float, write>")
    assert m.static_inits == ["_GLOBAL__sub_I_t.metal"]
    assert m.metadata["!9"] == '!{!"air.max_work_group_size", i32 256}'


def test_load_kernel(tmp_path, monkeypatch):
    monkeypatch.setenv("AIRLEAN_OUT", str(tmp_path / "out"))
    ll = tmp_path / "k.ll"
    ll.write_text(KERNEL_MODULE)
    assert list_kernels(str(ll)) == ["kern", "other"]
    m = load_kernel(str(ll), "kern")
    assert list(m.kernels) == ["kern"]
    _check_kernel_info(m)
    assert set(m.functions) == {"kern", "helper", "helper2", "air.wg.barrier",
                                "_GLOBAL__sub_I_t.metal"}
    assert m.functions["air.wg.barrier"].is_decl
    assert set(m.globals) == {"_Z5ker_h.MTL_FC_INIT_0_i", "_ZL5ker_h", "tgmem", "desc",
                              "llvm.global_ctors"}
    assert set(m.types) == {"struct.P"}
    assert set(m.attr_groups) == {"#0", "#1", "#2"}
    assert m.static_inits == ["_GLOBAL__sub_I_t.metal"]
    assert m.functions["kern"].line == 16 and m.functions["kern"].blocks[0].instrs[0].line == 17
    # same result as the full parse for the kernel function itself
    full = parse_module(KERNEL_MODULE, str(ll))
    assert [(i.op, i.res, i.args, i.line) for b in m.functions["kern"].blocks for i in b.instrs] \
        == [(i.op, i.res, i.args, i.line) for b in full.functions["kern"].blocks for i in b.instrs]
    # index cached on disk and reused
    assert list((tmp_path / "out" / "cache" / "air_index").glob("*.pkl"))
    m2 = load_kernel(str(ll), "other")
    assert set(m2.functions) == {"other", "_GLOBAL__sub_I_t.metal"}
    with pytest.raises(KeyError):
        load_kernel(str(ll), "helper")


# --------------------------------------------------------------------------- toolchain

@pytest.mark.toolchain
def test_compile_metal_and_parse(tmp_path):
    from airlean.air.compile import compile_metal, verify_air
    src = '''#include <metal_stdlib>
using namespace metal;
kernel void saxpy(device float* y [[buffer(0)]], device const float* x [[buffer(1)]],
                  constant float& a [[buffer(2)]], uint i [[thread_position_in_grid]],
                  uint n [[threads_per_grid]]) {
  threadgroup float tmp[32];
  tmp[i % 32] = x[i];
  threadgroup_barrier(mem_flags::mem_threadgroup);
  if (i < n) y[i] = a * tmp[(i + 1) % 32] + y[i];
}
'''
    ll = compile_metal(text=src, out_dir=tmp_path)
    assert ll.exists() and ll.suffix == ".ll"
    ok, msg = verify_air(ll)
    assert ok, msg
    m = parse_module(ll.read_text(), str(ll))
    k = m.kernels["saxpy"]
    assert [a.kind for a in k.args] == ["buffer", "buffer", "buffer", "builtin", "builtin"]
    assert k.args[2].address_space == 2 and k.args[2].buffer_size == 4
    assert k.args[4].builtin == "air.threads_per_grid"
    assert "air.compile.fast_math_disable" in m.compile_options
    ops = {i.op for b in m.functions["saxpy"].blocks for i in b.instrs}
    assert {"load", "store", "getelementptr", "call"} <= ops
    assert any(g.addrspace == 3 for g in m.globals.values())
    # cached second compile returns the same file
    assert compile_metal(text=src, out_dir=tmp_path) == ll


def test_text_compiled_into_out_dir_leaves_nothing_in_the_shared_cache(tmp_path, monkeypatch):
    """compile_metal(text=..., out_dir=D) writes its source file into D, not into
    out/cache/compile, so long random-kernel runs do not fill out/ (toolchain-free)."""
    from pathlib import Path

    from airlean.air import compile as C

    def fake_run(tool, args, **kw):
        assert Path(args[-3]).parent == tmp_path / "d"
        Path(args[-1]).write_text("; fake AIR\n")
    monkeypatch.setenv("AIRLEAN_OUT", str(tmp_path / "out"))
    monkeypatch.setattr(C, "_run", fake_run)
    monkeypatch.setattr(C, "toolchain_version", lambda: "fake")
    ll = C.compile_metal(text="kernel void k() {}\n", out_dir=tmp_path / "d")
    assert ll.parent == tmp_path / "d"
    assert not (tmp_path / "out" / "cache" / "compile").exists() or \
        not any((tmp_path / "out" / "cache" / "compile").iterdir())


def test_recorded_source_naming_a_file_is_compiled_as_text(tmp_path, monkeypatch):
    """A recorded `source` equal to the path of an existing .metal file is
    compiled as that literal text; the file is never read (toolchain-free: `metal` is faked)."""
    from pathlib import Path

    from airlean import pipeline
    from airlean.air import compile as C
    from airlean.dispatch import Dispatch
    secret = tmp_path / "secret.metal"
    secret.write_text("kernel void k() {}  // must not be read\n")
    seen = []

    def fake_run(tool, args, **kw):
        seen.append(Path(args[-3]).read_text())          # [..., src, "-o", out]
        Path(args[-1]).write_text("; fake AIR\n")
    monkeypatch.setenv("AIRLEAN_OUT", str(tmp_path / "out"))
    monkeypatch.setattr(pipeline, "OUT", tmp_path / "out")
    monkeypatch.setattr(C, "_run", fake_run)
    monkeypatch.setattr(C, "toolchain_version", lambda: "fake")
    ll, how = pipeline.ll_for_dispatch(Dispatch(kernel="k", source=str(secret)), None)
    assert how == "compiled-captured-source" and ll.exists()
    assert seen == [str(secret)]
    with pytest.raises(TypeError):
        C.compile_metal()
    with pytest.raises(TypeError):
        C.compile_metal(secret, text="x")


@pytest.mark.parametrize("installed,index,found", [
    ("0.32.4", "mlx-0.32.4", True), ("0.32.5", "mlx-0.32.4", False), (None, "mlx-0.32.4", False),
    ("0.32.4", "mine", False)])
def test_aot_index_only_for_the_recorded_version(tmp_path, installed, index, found):
    """The AOT-index fallback matches kernels by name only when the index was
    built (`airlean setup --mlx-air`) for the version of the package that installed the recorded
    library (its dist-info)."""
    from airlean.dispatch import Dispatch
    from airlean.pipeline import AirIndex, ll_for_dispatch
    site = tmp_path / "lib" / "python3.12" / "site-packages"
    (site / "mlx" / "lib").mkdir(parents=True)
    if installed:
        (site / f"mlx-{installed}.dist-info").mkdir()
    ll_dir = tmp_path / index / "ll"
    ll_dir.mkdir(parents=True)
    (ll_dir / "k.ll").write_text("define void @k(i32 %x) {\n  ret void\n}\n")
    d = Dispatch(kernel="k", library_path=str(site / "mlx" / "lib" / "mlx.metallib"))
    ll, how = ll_for_dispatch(d, AirIndex([ll_dir]))
    if found:
        assert how == "aot-index" and ll.name == "k.ll"
    else:
        assert ll is None and how.startswith("AIR index is for another version")


@pytest.mark.gpu   # compile_ll_to_metallib loads the library through Metal
@pytest.mark.toolchain
def test_ll_to_metallib_roundtrip(tmp_path):
    from airlean.air.compile import (compile_ll_to_metallib, compile_metal,
                                       list_metallib_functions, ll_from_metallib)
    src = '''#include <metal_stdlib>
using namespace metal;
kernel void inc(device uint* a [[buffer(0)]], uint i [[thread_position_in_grid]]) { a[i] += 1; }
'''
    ll = compile_metal(text=src, out_dir=tmp_path)
    lib = compile_ll_to_metallib(ll, tmp_path / "inc.metallib")   # also loads it via Metal
    funcs = list_metallib_functions(lib)
    assert list(funcs) == ["inc"] and funcs["inc"].type == 2
    back = ll_from_metallib(lib, "inc", tmp_path)
    m = parse_module(back.read_text(), str(back))
    m0 = parse_module(ll.read_text(), str(ll))
    assert list(m.kernels) == ["inc"]
    ops = [i.op for b in m.functions["inc"].blocks for i in b.instrs]
    assert ops == [i.op for b in m0.functions["inc"].blocks for i in b.instrs]
