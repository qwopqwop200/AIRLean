// AIRLean ggml Metal supports_op audit harness.
//
// Every case is one ggml op given as a text spec (see airlean/targets/ggml_audit/cases.py):
//
//     OP[:p0,p1,...]|src0|src1|...      src = type:ne0xne1xne2xne3[:layout[:fill]]   or "-" (null)
//
// For each case the harness builds the graph, asks the CPU and Metal (MTL0) backends
// supports_op for every node, and if both accept it runs
//   cpu     the graph as given (strided / permuted views included),
//   cpuref  the same graph on ggml_cont() copies of the non-contiguous inputs (CPU only),
//   mtl     the graph as given on Metal,
// each with a guard tensor allocated right after the output (stray writes change it).
// It prints a line protocol on stdout (stderr is redirected there):
//   BEGIN <i> <spec> / PHASE <name> / LOG <ggml log line> / CPUCHECK <json> / ABORT_MSG <file:line: msg> /
//   CRASH_SIG <n> + CRASH_BT <frame> / RESULT <json> / DONE
// A crash or GGML_ASSERT kills the process; the Python driver records the phase and restarts
// after the case.
//
//   harness run <cases file> <from> <to>      cases [from, to) of a file (one spec per line)
//   harness one '<spec>'                     one case (standalone repro), human readable too
#include "ggml.h"
#include "ggml-alloc.h"
#include "ggml-backend.h"
#include "ggml-cpu.h"

#include <execinfo.h>
#include <signal.h>
#include <strings.h>
#include <unistd.h>

#include <algorithm>
#include <cctype>
#include <cmath>
#include <cfloat>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <numeric>
#include <sstream>
#include <string>
#include <vector>

// ------------------------------------------------------------------ spec parsing

struct SrcSpec {
    bool        null = true;
    ggml_type   type = GGML_TYPE_F32;
    int64_t     ne[4] = {1, 1, 1, 1};
    std::string layout = "c";
    std::string fill = "r";
};

struct CaseSpec {
    std::string              text;
    std::string              op;
    std::vector<std::string> params;
    std::vector<SrcSpec>     srcs;
};

static std::vector<std::string> split(const std::string & s, char sep) {
    std::vector<std::string> out;
    std::string cur;
    for (char ch : s) {
        if (ch == sep) { out.push_back(cur); cur.clear(); } else { cur += ch; }
    }
    out.push_back(cur);
    return out;
}

static void die(const char * msg, const std::string & ctx) {
    printf("SPEC_ERROR %s: %s\n", msg, ctx.c_str());
    fflush(stdout);
    exit(5);
}

static ggml_type parse_type(const std::string & s) {
    for (int t = 0; t < GGML_TYPE_COUNT; t++) {
        if (ggml_type_size((ggml_type) t) == 0) continue;
        const char * n = ggml_type_name((ggml_type) t);
        if (n && s == n) return (ggml_type) t;
    }
    die("unknown type", s);
    return GGML_TYPE_F32;
}

static CaseSpec parse_spec(const std::string & text) {
    CaseSpec c;
    c.text = text;
    std::vector<std::string> parts = split(text, '|');
    std::vector<std::string> head = split(parts[0], ':');
    c.op = head[0];
    if (head.size() > 1 && !head[1].empty()) c.params = split(head[1], ',');
    for (size_t i = 1; i < parts.size(); i++) {
        SrcSpec s;
        if (parts[i] != "-") {
            std::vector<std::string> f = split(parts[i], ':');
            if (f.size() < 2) die("bad src", parts[i]);
            s.null = false;
            s.type = parse_type(f[0]);
            std::vector<std::string> d = split(f[1], 'x');
            for (size_t k = 0; k < 4 && k < d.size(); k++) s.ne[k] = atoll(d[k].c_str());
            if (f.size() > 2 && !f[2].empty()) s.layout = f[2];
            if (f.size() > 3 && !f[3].empty()) s.fill = f[3];
        }
        c.srcs.push_back(s);
    }
    return c;
}

// ------------------------------------------------------------------ tensors

static bool g_ref = false;   // build the CPU reference graph: non-contiguous inputs are ggml_cont()-ed

// Large-offset layouts (bD_N, oN) put a small view into a large base tensor. Only the elements of
// the view are written (the rest of the base stays untouched, so it costs no resident memory);
// their values are those of a contiguous tensor of the view's shape with the same fill.
struct BigView { ggml_tensor * base; ggml_tensor * view; };
static std::vector<BigView> g_big;

// 1-D base of `type` holding at least `bytes` bytes
static ggml_tensor * new_base_bytes(ggml_context * ctx, ggml_type type, uint64_t bytes) {
    const uint64_t ts = ggml_type_size(type);
    const int64_t  nblk = (int64_t) ((bytes + ts - 1) / ts);
    return ggml_new_tensor_1d(ctx, type, nblk * ggml_blck_size(type));
}

// A src tensor in the requested layout. The leaf ("base") is named F:<fill>; the view on top of it
// has the requested logical shape. In the reference build the view is copied with ggml_cont.
static ggml_tensor * make_src(ggml_context * ctx, const SrcSpec & s) {
    if (s.null) return nullptr;
    const int64_t * ne = s.ne;
    const std::string & L = s.layout;
    const bool quant = ggml_blck_size(s.type) > 1;
    ggml_tensor * b = nullptr, * v = nullptr;
    if (L.size() > 3 && L[0] == 'b' && L[1] >= '1' && L[1] <= '3' && L[2] == '_') {
        // bD_N: the stride of dim D is N bytes; the other dims form a compact block (in their
        // order) inside each slice of dim D. Element (.., i_D, ..) sits at i_D * N + (offset in
        // the block): with N near 2^31 a few slices start just past 2^31 / 2^32.
        const int D = L[1] - '0';
        const uint64_t N = strtoull(L.c_str() + 3, nullptr, 10);
        size_t nb[4];
        nb[0] = ggml_type_size(s.type);
        size_t run = ggml_row_size(s.type, ne[0]);
        for (int k = 1; k < 4; k++) {
            if (k == D) continue;
            nb[k] = run;
            run *= ne[k];
        }
        nb[D] = N;
        if (N < run && ne[D] > 1) die("bD_N stride smaller than the block of the other dims", L);
        uint64_t last = ggml_row_size(s.type, ne[0]);
        for (int k = 1; k < 4; k++) last += (uint64_t) (ne[k] - 1) * nb[k];
        if (N % ggml_type_size(s.type)) die("bD_N stride not a multiple of the type size", L);
        b = new_base_bytes(ctx, s.type, last);
        v = ggml_view_4d(ctx, b, ne[0], ne[1], ne[2], ne[3], nb[1], nb[2], nb[3], 0);
        g_big.push_back({b, v});
    } else if (L.size() > 1 && L[0] == 'o' && isdigit((unsigned char) L[1])) {
        // oN: contiguous, at byte offset N into a larger tensor
        const uint64_t off = strtoull(L.c_str() + 1, nullptr, 10);
        if (off % ggml_type_size(s.type)) die("oN offset not a multiple of the type size", L);
        const size_t r = ggml_row_size(s.type, ne[0]);
        b = new_base_bytes(ctx, s.type, off + r * ne[1] * ne[2] * ne[3]);
        v = ggml_view_4d(ctx, b, ne[0], ne[1], ne[2], ne[3], r, r * ne[1], r * ne[1] * ne[2], off);
        g_big.push_back({b, v});
    } else if (L == "c") {
        b = ggml_new_tensor_4d(ctx, s.type, ne[0], ne[1], ne[2], ne[3]);
        v = b;
    } else if (L.rfind("pad", 0) == 0) {   // rows padded: nb1 > ne0 * type size ("pad" = 3 elements, or
        // 2 blocks for block types; "padN" = N elements)
        const int64_t p = L.size() > 3 ? atoll(L.c_str() + 3) : (quant ? 2 * ggml_blck_size(s.type) : 3);
        b = ggml_new_tensor_4d(ctx, s.type, ne[0] + p, ne[1], ne[2], ne[3]);
        v = ggml_view_4d(ctx, b, ne[0], ne[1], ne[2], ne[3], b->nb[1], b->nb[2], b->nb[3], 0);
    } else if (L == "off") {           // contiguous, at a non-zero offset (one row) into a larger tensor
        b = ggml_new_tensor_4d(ctx, s.type, ne[0], ne[1] * ne[2] * ne[3] + 1, 1, 1);
        const size_t r = ggml_row_size(s.type, ne[0]);
        v = ggml_view_4d(ctx, b, ne[0], ne[1], ne[2], ne[3], r, r * ne[1], r * ne[1] * ne[2], r);
    } else if (L == "p12") {           // dims 1 and 2 swapped in memory
        b = ggml_new_tensor_4d(ctx, s.type, ne[0], ne[2], ne[1], ne[3]);
        v = ggml_permute(ctx, b, 0, 2, 1, 3);
    } else if (L == "p23") {           // dims 2 and 3 swapped in memory
        b = ggml_new_tensor_4d(ctx, s.type, ne[0], ne[1], ne[3], ne[2]);
        v = ggml_permute(ctx, b, 0, 1, 3, 2);
    } else if (L == "s2") {            // every other slice of dim 2 (odd ones)
        b = ggml_new_tensor_4d(ctx, s.type, ne[0], ne[1], 2 * ne[2], ne[3]);
        v = ggml_view_4d(ctx, b, ne[0], ne[1], ne[2], ne[3], b->nb[1], 2 * b->nb[2], b->nb[3], b->nb[2]);
    } else if (L == "t") {             // dims 0 and 1 swapped in memory (element stride != type size)
        if (quant) die("layout t on a block type", s.layout);
        b = ggml_new_tensor_4d(ctx, s.type, ne[1], ne[0], ne[2], ne[3]);
        v = ggml_transpose(ctx, b);
    } else if (L == "cwhn") {          // dim 2 innermost in memory (channels last)
        if (quant) die("layout cwhn on a block type", s.layout);
        b = ggml_new_tensor_4d(ctx, s.type, ne[2], ne[0], ne[1], ne[3]);
        v = ggml_permute(ctx, b, 2, 0, 1, 3);
    } else if (L == "cwhnk") {         // weights of a channels-last depthwise convolution
        // (test-backend-ops test_conv_2d_dw, cwhn): dim 3 innermost, then dims 2, 0, 1
        if (quant) die("layout cwhnk on a block type", s.layout);
        b = ggml_new_tensor_4d(ctx, s.type, ne[3], ne[2], ne[0], ne[1]);
        v = ggml_permute(ctx, b, 3, 2, 0, 1);
    } else {
        die("unknown layout", L);
    }
    ggml_set_name(b, ("F:" + s.fill).c_str());
    if (g_ref && v != b) v = ggml_cont(ctx, v);
    return v;
}

static int    ip(const CaseSpec & c, size_t i, int def = 0)      { return i < c.params.size() && !c.params[i].empty() ? atoi(c.params[i].c_str()) : def; }
static float  fp(const CaseSpec & c, size_t i, float def = 0.0f) { return i < c.params.size() && !c.params[i].empty() ? (float) atof(c.params[i].c_str()) : def; }
static std::string sp(const CaseSpec & c, size_t i, const char * def = "") { return i < c.params.size() ? c.params[i] : std::string(def); }

static ggml_unary_op unary_by_name(const std::string & n) {
    for (int u = 0; u < GGML_UNARY_OP_COUNT; u++) if (!strcasecmp(n.c_str(), ggml_unary_op_name((ggml_unary_op) u))) return (ggml_unary_op) u;
    die("unknown unary op", n);
    return GGML_UNARY_OP_ABS;
}
static ggml_glu_op glu_by_name(const std::string & n) {
    for (int u = 0; u < GGML_GLU_OP_COUNT; u++) if (!strcasecmp(n.c_str(), ggml_glu_op_name((ggml_glu_op) u))) return (ggml_glu_op) u;
    die("unknown glu op", n);
    return GGML_GLU_OP_REGLU;
}
static ggml_op_pool pool_by_name(const std::string & n) { return n == "avg" ? GGML_OP_POOL_AVG : GGML_OP_POOL_MAX; }

static ggml_tensor * build(ggml_context * ctx, const CaseSpec & c) {
    std::vector<ggml_tensor *> s;
    for (const SrcSpec & x : c.srcs) s.push_back(make_src(ctx, x));
    while (s.size() < 8) s.push_back(nullptr);
    const std::string & op = c.op;
    ggml_tensor * a = s[0], * b = s[1];

    if (op == "SUM")            return ggml_sum(ctx, a);
    if (op == "SUM_ROWS")       return ggml_sum_rows(ctx, a);
    if (op == "MEAN")           return ggml_mean(ctx, a);
    if (op == "CUMSUM")         return ggml_cumsum(ctx, a);
    if (op == "ARGMAX")         return ggml_argmax(ctx, a);
    if (op == "COUNT_EQUAL")    return ggml_count_equal(ctx, a, b);
    if (op == "ARGSORT")        return ggml_argsort(ctx, a, sp(c, 0, "asc") == "desc" ? GGML_SORT_ORDER_DESC : GGML_SORT_ORDER_ASC);
    if (op == "TOP_K")          return ggml_top_k(ctx, a, ip(c, 0, 3));
    if (op == "NORM")           return ggml_norm(ctx, a, fp(c, 0, 1e-5f));
    if (op == "RMS_NORM")       return ggml_rms_norm(ctx, a, fp(c, 0, 1e-5f));
    if (op == "L2_NORM")        return ggml_l2_norm(ctx, a, fp(c, 0, 1e-5f));
    if (op == "GROUP_NORM")     return ggml_group_norm(ctx, a, ip(c, 0, 2), fp(c, 1, 1e-5f));
    if (op == "SOFT_MAX")       return ggml_soft_max_ext(ctx, a, b, fp(c, 0, 1.0f), fp(c, 1, 0.0f));
    if (op == "SCALE")          return ggml_scale_bias(ctx, a, fp(c, 0, 0.7f), fp(c, 1, 0.0f));
    if (op == "CLAMP")          return ggml_clamp(ctx, a, fp(c, 0, -0.3f), fp(c, 1, 0.4f));
    if (op == "SQR")            return ggml_sqr(ctx, a);
    if (op == "SQRT")           return ggml_sqrt(ctx, a);
    if (op == "LOG")            return ggml_log(ctx, a);
    if (op == "SIN")            return ggml_sin(ctx, a);
    if (op == "COS")            return ggml_cos(ctx, a);
    if (op == "LEAKY_RELU")     return ggml_leaky_relu(ctx, a, fp(c, 0, 0.1f), false);
    if (op == "FILL")           return ggml_fill(ctx, a, fp(c, 0, 0.25f));
    if (op == "TRI")            return ggml_tri(ctx, a, (ggml_tri_type) ip(c, 0, 3));
    if (op == "DIAG")           return ggml_diag(ctx, a);
    if (op == "PAD")            return ggml_pad(ctx, a, ip(c, 0), ip(c, 1), ip(c, 2), ip(c, 3));
    if (op == "PAD_REFLECT_1D") return ggml_pad_reflect_1d(ctx, a, ip(c, 0, 2), ip(c, 1, 3));
    if (op == "UPSCALE")        return ggml_interpolate(ctx, a, ip(c, 1), ip(c, 2), ip(c, 3), ip(c, 4), (uint32_t) ip(c, 0));
    if (op == "ROLL")           return ggml_roll(ctx, a, ip(c, 0), ip(c, 1), ip(c, 2), ip(c, 3));
    if (op == "CONT")           return ggml_cont(ctx, a);
    if (op == "DUP")            return ggml_dup(ctx, a);
    if (op == "REPEAT")         return ggml_repeat(ctx, a, ggml_new_tensor_4d(ctx, a->type, ip(c, 0), ip(c, 1), ip(c, 2), ip(c, 3)));
    if (op == "CONCAT")         return ggml_concat(ctx, a, b, ip(c, 0));
    if (op == "CPY_INTO")       return ggml_cpy(ctx, a, b);   // into src1 (a view, e.g. of a large buffer)
    if (op == "CPY") {
        ggml_tensor * d = ggml_new_tensor(ctx, parse_type(sp(c, 0, "f32")), 4, a->ne);
        return ggml_cpy(ctx, a, d);
    }
    if (op == "POOL_1D")        return ggml_pool_1d(ctx, a, pool_by_name(sp(c, 0)), ip(c, 1), ip(c, 2), ip(c, 3));
    if (op == "POOL_2D")        return ggml_pool_2d(ctx, a, pool_by_name(sp(c, 0)), ip(c, 1), ip(c, 2), ip(c, 3), ip(c, 4), fp(c, 5), fp(c, 6));
    if (op == "UNARY") {
        const std::string n = sp(c, 0);
        if (n == "xielu") return ggml_xielu(ctx, a, 0.8f, 0.6f, 0.5f, 1e-6f);
        return ggml_unary(ctx, a, unary_by_name(n));
    }
    if (op == "GLU")            return ggml_glu(ctx, a, glu_by_name(sp(c, 0)), ip(c, 1) != 0);
    if (op == "GLU_SPLIT") {
        const std::string n = sp(c, 0);
        if (n == "swiglu_oai") return ggml_swiglu_oai(ctx, a, b, 1.702f, 7.0f);
        return ggml_glu_split(ctx, a, b, glu_by_name(n));
    }
    if (op == "GET_ROWS")       return ggml_get_rows(ctx, a, b);
    if (op == "SET_ROWS")       return ggml_set_rows(ctx, a, b, s[2]);
    if (op == "ADD")            return ggml_add(ctx, a, b);
    if (op == "SUB")            return ggml_sub(ctx, a, b);
    if (op == "MUL")            return ggml_mul(ctx, a, b);
    if (op == "DIV")            return ggml_div(ctx, a, b);
    if (op == "ADD_ID")         return ggml_add_id(ctx, a, b, s[2]);
    if (op == "SILU_BACK")      return ggml_silu_back(ctx, a, b);
    if (op == "ACC" || op == "SET") {   // b written into (a copy of) a at element offset p0; the
        // strides are those of the contiguous result, independent of a's input layout
        const size_t ts = ggml_type_size(a->type);
        const size_t nb1 = ts * a->ne[0], nb2 = nb1 * a->ne[1], nb3 = nb2 * a->ne[2];
        const size_t off = (size_t) ip(c, 0) * ts;
        return op == "ACC" ? ggml_acc(ctx, a, b, nb1, nb2, nb3, off) : ggml_set(ctx, a, b, nb1, nb2, nb3, off);
    }
    if (op == "MUL_MAT")        return ggml_mul_mat(ctx, a, b);
    if (op == "MUL_MAT_ID")     return ggml_mul_mat_id(ctx, a, b, s[2]);
    if (op == "OUT_PROD")       return ggml_out_prod(ctx, a, b);
    if (op == "IM2COL")         return ggml_im2col(ctx, a, b, ip(c, 0), ip(c, 1), ip(c, 2), ip(c, 3), ip(c, 4, 1), ip(c, 5, 1),
                                                   ip(c, 6) != 0, parse_type(sp(c, 7, "f32")));
    if (op == "CONV_TRANSPOSE_1D") return ggml_conv_transpose_1d(ctx, a, b, ip(c, 0, 1), ip(c, 1, 0), ip(c, 2, 1));
    if (op == "CONV_TRANSPOSE_2D") return ggml_conv_transpose_2d_p0(ctx, a, b, ip(c, 0, 1));
    if (op == "CONV_2D")        return ggml_conv_2d_direct(ctx, a, b, ip(c, 0, 1), ip(c, 1, 1), ip(c, 2), ip(c, 3), ip(c, 4, 1), ip(c, 5, 1));
    if (op == "CONV_2D_DW")     return ggml_conv_2d_dw_direct(ctx, a, b, ip(c, 0, 1), ip(c, 1, 1), ip(c, 2), ip(c, 3), ip(c, 4, 1), ip(c, 5, 1));
    if (op == "COL2IM_1D")      return ggml_col2im_1d(ctx, a, ip(c, 0, 1), ip(c, 1, 1), ip(c, 2, 0));
    if (op == "ROPE") {         // params: n_dims, mode, [sections...]; src1 = positions, src2 = freq factors
        const int n_dims = ip(c, 0), mode = ip(c, 1);
        if (mode & GGML_ROPE_TYPE_MROPE) {
            int sec[GGML_MROPE_SECTIONS] = {0};
            for (int k = 0; k < GGML_MROPE_SECTIONS; k++) sec[k] = ip(c, 2 + k);
            return ggml_rope_multi(ctx, a, b, s[2], n_dims, sec, mode, 4096, 10000.0f, 1.0f, 0.0f, 1.0f, 32.0f, 1.0f);
        }
        return ggml_rope_ext(ctx, a, b, s[2], n_dims, mode, 4096, 10000.0f, 1.0f, 0.0f, 1.0f, 32.0f, 1.0f);
    }
    if (op == "FLASH_ATTN_EXT") {
        return ggml_flash_attn_ext(ctx, a, b, s[2], s[3], fp(c, 0, 0.125f), fp(c, 1, 0.0f), fp(c, 2, 0.0f));
    }
    if (op == "SSM_CONV")       return ggml_ssm_conv(ctx, a, b);
    if (op == "SSM_SCAN")       return ggml_ssm_scan(ctx, a, b, s[2], s[3], s[4], s[5], s[6], 1);
    if (op == "RWKV_WKV6")      return ggml_rwkv_wkv6(ctx, a, b, s[2], s[3], s[4], s[5]);
    if (op == "RWKV_WKV7")      return ggml_rwkv_wkv7(ctx, a, b, s[2], s[3], s[4], s[5], s[6]);
    if (op == "GATED_LINEAR_ATTN") return ggml_gated_linear_attn(ctx, a, b, s[2], s[3], s[4], fp(c, 0, 0.125f));
    if (op == "GATED_DELTA_NET") return ggml_gated_delta_net_ext(ctx, ggml_l2_norm(ctx, a, 1e-6f), ggml_l2_norm(ctx, b, 1e-6f),
                                                             s[2], s[3], s[4], s[5], nullptr, nullptr, nullptr, nullptr, false);
    if (op == "SOLVE_TRI")      return ggml_solve_tri(ctx, a, b, ip(c, 0, 1) != 0, ip(c, 1, 1) != 0, ip(c, 2, 0) != 0);
    if (op == "TIMESTEP_EMBEDDING") return ggml_timestep_embedding(ctx, a, ip(c, 0, 16), ip(c, 1, 10000));
    if (op == "ARANGE")         return ggml_arange(ctx, fp(c, 0), fp(c, 1), fp(c, 2, 1.0f));
    die("unknown op", op);
    return nullptr;
}

// ------------------------------------------------------------------ fill

static uint64_t mix(uint64_t x) {
    x ^= x >> 33; x *= 0xff51afd7ed558ccdULL; x ^= x >> 33; x *= 0xc4ceb9fe1a85ec53ULL; x ^= x >> 33;
    return x;
}

// fill kinds: r uniform(-1,1); w uniform(-150,150); x uniform(-10,10); p positive (0.1..1.1); n negative; z zero; m mask (0 or -inf, never a
// whole row); u distinct values (a permutation of 0..n-1 scaled, ties impossible); d diagonal
// dominant (2+|r| on the diagonal, 0.1*r elsewhere); iN integers (r*7+c) % N, distinct within a
// row of length <= N; s position (index % ne0); gK small integers in [0, K); qK signed small
// integers in [-K, K] (exact order-independent integer fill for float ops); eN integers
// N - 1 - (r*7+c) % N (indices of the last rows of an N-row table); lN mask that leaves only the
// last N columns visible (attention to the last N KV positions).
struct FillGen {
    std::string kind;
    int64_t     n, ne0, a;
    int         idx;
    double      scale;
    FillGen(const std::string & k, int64_t n_, int64_t ne0_, int idx_) : kind(k), n(n_), ne0(ne0_), idx(idx_) {
        a = 40503;  // permutation multiplier coprime with n
        while (std::gcd(a, std::max<int64_t>(n, 1)) != 1) a++;
        scale = 1.0; while (scale < (double) n) scale *= 2.0;
    }
    // value of the element with flat (logical) index i
    float operator()(int64_t i) const {
        const uint64_t h = mix((uint64_t) i * 0x9E3779B97F4A7C15ULL + (uint64_t) (idx + 1) * 0x632BE59BD9B4E019ULL);
        const float r = (float) ((h >> 11) * (1.0 / 9007199254740992.0)) * 2.0f - 1.0f;
        const int64_t row = i / ne0, col = i % ne0;
        float v = r;
        switch (kind[0]) {
            case 'p': v = 0.1f + 0.5f * (r + 1.0f); break;
            case 'w': v = 150.0f * r; break;                       // test-backend-ops unary / glu range
            case 'x': v = 10.0f * r; break;                        // ... f16 exp / expm1 range
            case 'n': v = -0.1f - 0.5f * (r + 1.0f); break;
            case 'z': v = 0.0f; break;
            case 'm': v = (col != 0 && (h % 5) == 0) ? -INFINITY : 0.0f; break;
            case 'l': { int64_t N = std::max<int64_t>(1, atoll(kind.c_str() + 1)); v = col >= ne0 - N ? 0.0f : -INFINITY; break; }
            case 'u': v = (float) ((double) (((a * i) + (idx * 7919)) % n) / scale - 0.5); break;
            case 'd': v = (col == (row % ne0)) ? 2.0f + std::fabs(r) : 0.1f * r; break;
            case 'i': { int64_t N = std::max<int64_t>(1, atoll(kind.c_str() + 1)); v = (float) ((row * 7 + col) % N); break; }
            case 's': v = (float) col; break;
            case 'g': { int64_t K = std::max<int64_t>(1, atoll(kind.c_str() + 1)); v = (float) (h % K); break; }
            case 'q': { int64_t K = std::max<int64_t>(1, atoll(kind.c_str() + 1)); v = (float) ((int64_t) (h % (uint64_t) (2 * K + 1)) - K); break; }
            case 'e': { int64_t N = std::max<int64_t>(1, atoll(kind.c_str() + 1)); v = (float) (N - 1 - (row * 7 + col) % N); break; }
            default: break;
        }
        return v;
    }
};

// rows [r0, r0 + nr) of length ne0 (flat indices from r0 * ne0) converted to `type`, appended to buf
static void gen_rows(const FillGen & g, ggml_type type, int64_t r0, int64_t nr, std::vector<uint8_t> & buf) {
    const int64_t ne0 = g.ne0, n = nr * ne0;
    std::vector<float> f(n);
    for (int64_t k = 0; k < n; k++) f[k] = g(r0 * ne0 + k);
    buf.resize(ggml_row_size(type, ne0) * nr);
    switch (type) {
        case GGML_TYPE_F32: memcpy(buf.data(), f.data(), n * sizeof(float)); break;
        case GGML_TYPE_I32: for (int64_t i = 0; i < n; i++) ((int32_t *) buf.data())[i] = (int32_t) f[i]; break;
        case GGML_TYPE_I64: for (int64_t i = 0; i < n; i++) ((int64_t *) buf.data())[i] = (int64_t) f[i]; break;
        case GGML_TYPE_I16: for (int64_t i = 0; i < n; i++) ((int16_t *) buf.data())[i] = (int16_t) f[i]; break;
        case GGML_TYPE_I8:  for (int64_t i = 0; i < n; i++) ((int8_t  *) buf.data())[i] = (int8_t)  f[i]; break;
        default: {
            std::vector<float> im(ne0, 1.0f);
            ggml_quantize_chunk(type, f.data(), buf.data(), 0, nr, ne0,
                                ggml_quantize_requires_imatrix(type) ? im.data() : nullptr);
        }
    }
}

static std::string fill_kind(const ggml_tensor * t) {
    const std::string name = ggml_get_name(t);
    return name.size() > 2 && name[0] == 'F' && name[1] == ':' ? name.substr(2) : "r";
}

// Contiguous leaves are written in chunks of about 2^20 elements.
static void fill_tensor(ggml_tensor * t, int idx) {
    const int64_t n = ggml_nelements(t), ne0 = t->ne[0];
    const FillGen g(fill_kind(t), n, ne0, idx);
    const int64_t nrows = n / ne0;
    const int64_t chunk = std::max<int64_t>(1, (1 << 20) / std::max<int64_t>(ne0, 1));
    const size_t rs = ggml_row_size(t->type, ne0);
    std::vector<uint8_t> buf;
    if (ggml_is_quantized(t->type) && ggml_nbytes(t) > ((size_t) 256 << 20)) {
        // quantizing GiBs (q4_K: minutes) is replaced by repeating the first 1021 rows (a prime
        // period, so a row offset that wraps by 2^31 or 2^32 bytes lands on a different row)
        const int64_t P = std::min<int64_t>(nrows, 1021);
        gen_rows(g, t->type, 0, P, buf);
        for (int64_t r0 = 0; r0 < nrows; r0 += P)
            ggml_backend_tensor_set(t, buf.data(), r0 * rs, std::min(P, nrows - r0) * rs);
        return;
    }
    for (int64_t r0 = 0; r0 < nrows; r0 += chunk) {
        const int64_t nr = std::min(chunk, nrows - r0);
        gen_rows(g, t->type, r0, nr, buf);
        ggml_backend_tensor_set(t, buf.data(), r0 * rs, buf.size());
    }
}

// Large-offset layouts: write only the rows of the view (values of a contiguous tensor of the
// view's shape); runs of rows that are adjacent in memory are written together.
static void fill_view_sparse(ggml_tensor * base, ggml_tensor * v, int idx) {
    const int64_t n = ggml_nelements(v), ne0 = v->ne[0];
    const FillGen g(fill_kind(base), n, ne0, idx);
    const size_t rs = ggml_row_size(v->type, ne0);
    const bool run1 = v->nb[1] == rs;
    std::vector<uint8_t> buf;
    for (int64_t i3 = 0; i3 < v->ne[3]; i3++)
    for (int64_t i2 = 0; i2 < v->ne[2]; i2++)
    for (int64_t i1 = 0; i1 < v->ne[1]; i1 += run1 ? v->ne[1] : 1) {
        const int64_t nr = run1 ? v->ne[1] : 1;
        const int64_t r0 = (i3 * v->ne[2] + i2) * v->ne[1] + i1;
        gen_rows(g, v->type, r0, nr, buf);
        ggml_backend_tensor_set(base, buf.data(), v->view_offs + i3 * v->nb[3] + i2 * v->nb[2] + i1 * v->nb[1], buf.size());
    }
}

static std::vector<float> to_f32(ggml_tensor * t) {
    const size_t rs = ggml_row_size(t->type, t->ne[0]);
    if (ggml_nbytes(t) > ((size_t) 256 << 20) && t->nb[0] == ggml_type_size(t->type)) {
        // a view spread over a large buffer (large-offset layouts): read it row by row
        std::vector<float> out;
        out.reserve(ggml_nelements(t));
        std::vector<uint8_t> row(rs);
        const auto * tt = ggml_get_type_traits(t->type);
        for (int64_t i3 = 0; i3 < t->ne[3]; i3++)
        for (int64_t i2 = 0; i2 < t->ne[2]; i2++)
        for (int64_t i1 = 0; i1 < t->ne[1]; i1++) {
            ggml_backend_tensor_get(t, row.data(), i3 * t->nb[3] + i2 * t->nb[2] + i1 * t->nb[1], rs);
            std::vector<float> tmp(t->ne[0]);
            switch (t->type) {
                case GGML_TYPE_F32: memcpy(tmp.data(), row.data(), rs); break;
                case GGML_TYPE_I32: for (int64_t k = 0; k < t->ne[0]; k++) tmp[k] = (float) ((const int32_t *) row.data())[k]; break;
                default:
                    if (tt->to_float) tt->to_float(row.data(), tmp.data(), t->ne[0]);
                    else std::fill(tmp.begin(), tmp.end(), NAN);
            }
            out.insert(out.end(), tmp.begin(), tmp.end());
        }
        return out;
    }
    std::vector<uint8_t> raw(ggml_nbytes(t));
    ggml_backend_tensor_get(t, raw.data(), 0, raw.size());
    std::vector<float> out;
    out.reserve(ggml_nelements(t));
    const int64_t bs = ggml_blck_size(t->type);
    const auto * tr = ggml_get_type_traits(t->type);
    std::vector<float> tmp(bs);
    for (int64_t i3 = 0; i3 < t->ne[3]; i3++)
    for (int64_t i2 = 0; i2 < t->ne[2]; i2++)
    for (int64_t i1 = 0; i1 < t->ne[1]; i1++)
    for (int64_t i0 = 0; i0 < t->ne[0]; i0 += bs) {
        const uint8_t * p = raw.data() + i3 * t->nb[3] + i2 * t->nb[2] + i1 * t->nb[1] + (i0 / bs) * t->nb[0];
        switch (t->type) {
            case GGML_TYPE_F32: out.push_back(*(const float *) p); break;
            case GGML_TYPE_I32: out.push_back((float) *(const int32_t *) p); break;
            case GGML_TYPE_I64: out.push_back((float) *(const int64_t *) p); break;
            case GGML_TYPE_I16: out.push_back((float) *(const int16_t *) p); break;
            case GGML_TYPE_I8:  out.push_back((float) *(const int8_t *) p); break;
            default:
                if (tr->to_float) { tr->to_float(p, tmp.data(), bs); for (int64_t k = 0; k < bs; k++) out.push_back(tmp[k]); }
                else out.push_back(NAN);
        }
    }
    return out;
}

// ------------------------------------------------------------------ execution

struct RunOut {
    int                status = 0;      // 0 ok, 1 unsupported, 3 compute failed
    std::string        why;
    std::vector<float> out;
    int64_t            ne[4] = {0, 0, 0, 0};
    std::string        out_type;
    size_t             guard_bytes = 0;
    size_t             guard_changed = 0;
    std::vector<bool>  poison;          // output elements still holding the 0x7f poison (unwritten)
};

static const char * g_phase = "init";
static void set_phase(const char * p) { g_phase = p; printf("PHASE %s\n", p); fflush(stdout); }

static int unsupported_node(ggml_backend_t be, ggml_cgraph * gf, std::string & why) {
    for (int i = 0; i < ggml_graph_n_nodes(gf); i++) {
        ggml_tensor * n = ggml_graph_node(gf, i);
        if (!ggml_backend_supports_op(be, n)) { why = ggml_op_desc(n); return 1; }
    }
    return 0;
}

static ggml_context * new_ctx() {
    ggml_init_params ip = { 256 * ggml_tensor_overhead() + ggml_graph_overhead_custom(512, false), NULL, true };
    return ggml_init(ip);
}

// supports_op of every node of the graph as given (raw layout)
static int check_support(ggml_backend_t be, const CaseSpec & c, std::string & why) {
    g_ref = false;
    g_big.clear();
    ggml_context * ctx = new_ctx();
    ggml_tensor * o = build(ctx, c);
    ggml_cgraph * gf = ggml_new_graph_custom(ctx, 512, false);
    ggml_build_forward_expand(gf, o);
    int r = unsupported_node(be, gf, why);
    ggml_free(ctx);
    return r;
}

static RunOut exec(ggml_backend_t be, const CaseSpec & c, bool ref) {
    RunOut r;
    g_ref = ref;
    g_big.clear();
    ggml_context * ctx = new_ctx();
    ggml_tensor * o = build(ctx, c);
    g_ref = false;
    // guard: allocated right after the output (ggml_backend_alloc_ctx_tensors places tensors in
    // creation order; the output's allocation size already includes any backend extra space)
    const int64_t gn = std::min<int64_t>(std::max<int64_t>(4096, (int64_t) (ggml_nbytes(o) / 4)), 1 << 20);
    ggml_tensor * guard = ggml_new_tensor_1d(ctx, GGML_TYPE_I32, gn);
    ggml_set_name(guard, "guard");
    ggml_cgraph * gf = ggml_new_graph_custom(ctx, 512, false);
    ggml_build_forward_expand(gf, o);
    if (unsupported_node(be, gf, r.why)) { r.status = 1; ggml_free(ctx); return r; }
    ggml_backend_buffer_t buf = ggml_backend_alloc_ctx_tensors(ctx, be);
    if (!buf) { r.status = 3; r.why = "buffer allocation failed"; ggml_free(ctx); return r; }
    int idx = 0;
    for (ggml_tensor * t = ggml_get_first_tensor(ctx); t; t = ggml_get_next_tensor(ctx, t)) {
        if (t == guard) continue;
        if (t->op == GGML_OP_NONE && t->view_src == nullptr) {
            ggml_tensor * big = nullptr;
            for (const BigView & bv : g_big) if (bv.base == t) big = bv.view;
            if (big) fill_view_sparse(t, big, idx++); else fill_tensor(t, idx++);
        }
    }
    // the output may be a view of an input (SET_ROWS): nothing else to clear. Otherwise poison it,
    // so unwritten elements show up.
    const bool poisoned = o->view_src == nullptr && o->op != GGML_OP_NONE;
    if (poisoned) {
        std::vector<uint8_t> poison(ggml_nbytes(o), 0x7f);
        ggml_backend_tensor_set(o, poison.data(), 0, poison.size());
    }
    std::vector<uint8_t> g0(ggml_nbytes(guard), 0x5a), g1(ggml_nbytes(guard));
    ggml_backend_tensor_set(guard, g0.data(), 0, g0.size());
    ggml_status st = ggml_backend_graph_compute(be, gf);
    if (st != GGML_STATUS_SUCCESS) {
        r.status = 3; r.why = std::string("compute status ") + std::to_string((int) st);
        ggml_backend_buffer_free(buf); ggml_free(ctx); return r;
    }
    r.out = to_f32(o);
    const size_t ts = ggml_type_size(o->type);
    if (poisoned && ggml_blck_size(o->type) == 1 && ggml_is_contiguous(o) && (ts == 2 || ts == 4) && ggml_nbytes(o) <= ((size_t) 256 << 20)) {
        // a fresh contiguous output (a channels-last depthwise convolution writes a permuted
        // one): raw element k is r.out[k]
        std::vector<uint8_t> raw(ggml_nbytes(o));
        ggml_backend_tensor_get(o, raw.data(), 0, raw.size());
        r.poison.resize(raw.size() / ts);
        for (size_t k = 0; k < r.poison.size(); k++) {
            const uint8_t * p = raw.data() + k * ts;
            r.poison[k] = p[0] == 0x7f && p[1] == 0x7f && (ts == 2 || (p[2] == 0x7f && p[3] == 0x7f));
        }
    }
    for (int k = 0; k < 4; k++) r.ne[k] = o->ne[k];
    r.out_type = ggml_type_name(o->type);
    ggml_backend_tensor_get(guard, g1.data(), 0, g1.size());
    r.guard_bytes = g1.size();
    for (size_t k = 0; k < g1.size(); k++) r.guard_changed += g1[k] != g0[k];
    ggml_backend_buffer_free(buf);
    ggml_free(ctx);
    return r;
}

static bool isinf_or_max(float f) { return std::isinf(f) || f == FLT_MAX || f == -FLT_MAX; }

// test-backend-ops style comparison of b against the reference a; also the same per row with
// each row sorted (set comparisons, e.g. TOP_K)
static std::string compare_json(const std::vector<float> & a0, const std::vector<float> & b0, int64_t ne0, bool rowsort) {
    char out[512];
    if (a0.size() != b0.size()) {
        snprintf(out, sizeof out, "{\"size_mismatch\":[%zu,%zu]}", a0.size(), b0.size());
        return out;
    }
    std::vector<float> a = a0, b = b0;
    if (rowsort && ne0 > 0) {
        for (size_t k = 0; k + ne0 <= a.size(); k += ne0) {
            std::sort(a.begin() + k, a.begin() + k + ne0);
            std::sort(b.begin() + k, b.begin() + k + ne0);
        }
    }
    double num = 0, den = 0, maxabs = 0;
    size_t nan_mis = 0, inf_mis = 0, nan_both = 0, nbad = 0, exact_diff = 0, first = (size_t) -1;
    for (size_t i = 0; i < a.size(); i++) {
        const bool na = std::isnan(a[i]), nb = std::isnan(b[i]);
        if (na || nb) {
            if (na != nb) { nan_mis++; exact_diff++; if (first == (size_t) -1) first = i; } else nan_both++;
            continue;
        }
        if (isinf_or_max(a[i]) || isinf_or_max(b[i])) {
            if (!(isinf_or_max(a[i]) && isinf_or_max(b[i]) && std::signbit(a[i]) == std::signbit(b[i]))) {
                inf_mis++; exact_diff++; if (first == (size_t) -1) first = i;
            }
            continue;
        }
        const double d = (double) a[i] - (double) b[i];
        num += d * d; den += (double) a[i] * a[i];
        if (d != 0.0) { exact_diff++; if (first == (size_t) -1) first = i; }
        if (std::fabs(d) > maxabs) maxabs = std::fabs(d);
        if (std::fabs(d) > 1e-3 + 1e-2 * std::fabs(a[i])) { nbad++; }
    }
    const double nmse = den > 0 ? num / den : (num > 0 ? INFINITY : 0.0);
    std::string fv = "null", fa = "null", fb = "null";
    if (first != (size_t) -1) {
        char t[64];
        fv = std::to_string(first);
        snprintf(t, sizeof t, "%.9g", a[first]); fa = std::isfinite(a[first]) ? t : "\"" + std::string(t) + "\"";
        snprintf(t, sizeof t, "%.9g", b[first]); fb = std::isfinite(b[first]) ? t : "\"" + std::string(t) + "\"";
    }
    char nm[64];
    if (std::isfinite(nmse)) snprintf(nm, sizeof nm, "%.6g", nmse); else snprintf(nm, sizeof nm, "\"inf\"");
    snprintf(out, sizeof out,
             "{\"n\":%zu,\"nmse\":%s,\"maxabs\":%.6g,\"nbad\":%zu,\"exact_diff\":%zu,\"nan_mismatch\":%zu,\"inf_mismatch\":%zu,"
             "\"nan_both\":%zu,\"first\":%s,\"ref_at_first\":%s,\"val_at_first\":%s}",
             a.size(), nm, maxabs, nbad, exact_diff, nan_mis, inf_mis, nan_both, fv.c_str(), fa.c_str(), fb.c_str());
    return out;
}

// [n, sum, sum of squares] over the finite values: lets the driver compare results of reshaped
// sibling cases (the element order may differ)
static std::string stat_json(const std::vector<float> & v) {
    double sum = 0, sq = 0;
    for (float x : v) if (std::isfinite(x)) { sum += x; sq += (double) x * x; }
    char b[128];
    snprintf(b, sizeof b, "[%zu,%.12g,%.12g]", v.size(), sum, sq);
    return b;
}

static std::string json_str(const std::string & s) {
    std::string o = "\"";
    for (char ch : s) {
        if (ch == '"' || ch == '\\') { o += '\\'; o += ch; }
        else if ((unsigned char) ch < 0x20) { o += ' '; }
        else o += ch;
    }
    return o + "\"";
}

static bool any_noncontig(const CaseSpec & c) {
    for (const SrcSpec & s : c.srcs) if (!s.null && s.layout != "c") return true;
    return false;
}

static ggml_backend_t g_cpu = nullptr, g_mtl = nullptr;

static ggml_backend_t mtl_backend() {
    if (!g_mtl) {
        g_mtl = ggml_backend_init_by_name("MTL0", NULL);
        if (!g_mtl) { printf("NO_METAL\n"); fflush(stdout); exit(4); }
    }
    return g_mtl;
}

static void run_case(int i, const CaseSpec & c, bool verbose) {
    printf("BEGIN %d %s\n", i, c.text.c_str()); fflush(stdout);
    set_phase("build");
    std::string why_cpu, why_mtl;
    const int uc = check_support(g_cpu, c, why_cpu);
    const int um = check_support(mtl_backend(), c, why_mtl);
    if (verbose) {
        printf("supports_op: CPU=%d MTL0=%d%s%s\n", !uc, !um, um ? " (rejects " : "", um ? (why_mtl + ")").c_str() : "");
    }
    if (um) { printf("RESULT {\"i\":%d,\"status\":\"mtl_unsupported\",\"node\":%s}\n", i, json_str(why_mtl).c_str()); fflush(stdout); return; }
    if (uc) { printf("RESULT {\"i\":%d,\"status\":\"cpu_unsupported\",\"node\":%s}\n", i, json_str(why_cpu).c_str()); fflush(stdout); return; }
    set_phase("cpu");
    RunOut rc = exec(g_cpu, c, false);
    if (rc.status) { printf("RESULT {\"i\":%d,\"status\":\"cpu_fail\",\"why\":%s}\n", i, json_str(rc.why).c_str()); fflush(stdout); return; }
    RunOut rr;
    const bool has_ref = any_noncontig(c);
    if (has_ref) {
        set_phase("cpuref");
        rr = exec(g_cpu, c, true);
        if (rr.status) { printf("RESULT {\"i\":%d,\"status\":\"cpuref_fail\",\"why\":%s}\n", i, json_str(rr.why).c_str()); fflush(stdout); return; }
        // CPU self-consistency, printed before Metal runs (a Metal crash keeps it)
        printf("CPUCHECK {\"cpu_vs_cpuref\":%s,\"cpu_vs_cpuref_rowsorted\":%s,\"guard_cpu\":%zu,\"guard_cpuref\":%zu}\n",
               compare_json(rr.out, rc.out, rc.ne[0], false).c_str(), compare_json(rr.out, rc.out, rc.ne[0], true).c_str(),
               rc.guard_changed, rr.guard_changed);
        fflush(stdout);
    }
    set_phase("mtl");
    RunOut rm = exec(mtl_backend(), c, false);
    RunOut rmc;
    if (!rm.status && has_ref) {
        rmc = exec(mtl_backend(), c, true);
    }
    set_phase("compare");
    if (rm.status) {
        printf("RESULT {\"i\":%d,\"status\":\"mtl_fail\",\"why\":%s}\n", i, json_str(rm.why).c_str()); fflush(stdout);
        return;
    }
    // elements the CPU never wrote (still poison) that Metal wrote: the reference is incomplete
    size_t cpu_unwritten = 0;
    for (size_t k = 0; k < rc.poison.size() && rc.poison.size() == rm.out.size(); k++)
        cpu_unwritten += rc.poison[k] && !(rm.out[k] == rc.out[k] || (std::isnan(rm.out[k]) && std::isnan(rc.out[k])));
    const std::string cmp = compare_json(rc.out, rm.out, rc.ne[0], false);
    const std::string cmp_rs = compare_json(rc.out, rm.out, rc.ne[0], true);
    const std::string ref = has_ref ? compare_json(rr.out, rc.out, rc.ne[0], false) : "null";
    const std::string ref_rs = has_ref ? compare_json(rr.out, rc.out, rc.ne[0], true) : "null";
    const std::string mref = (has_ref && !rmc.status) ? compare_json(rmc.out, rm.out, rm.ne[0], false) : "null";
    printf("RESULT {\"i\":%d,\"status\":\"ran\",\"out_type\":\"%s\",\"out_ne\":[%lld,%lld,%lld,%lld],"
           "\"mtl_vs_cpu\":%s,\"mtl_vs_cpu_rowsorted\":%s,\"cpu_vs_cpuref\":%s,\"cpu_vs_cpuref_rowsorted\":%s,"
           "\"mtl_vs_mtlref\":%s,"
           "\"guard_bytes\":%zu,\"guard_cpu\":%zu,\"guard_cpuref\":%zu,\"guard_mtl\":%zu,\"cpu_unwritten\":%zu,"
           "\"cpu_stat\":%s,\"mtl_stat\":%s}\n",
           i, rc.out_type.c_str(), (long long) rc.ne[0], (long long) rc.ne[1], (long long) rc.ne[2], (long long) rc.ne[3],
           cmp.c_str(), cmp_rs.c_str(), ref.c_str(), ref_rs.c_str(), mref.c_str(),
           rm.guard_bytes, rc.guard_changed, has_ref ? rr.guard_changed : (size_t) 0, rm.guard_changed, cpu_unwritten,
           stat_json(rc.out).c_str(), stat_json(rm.out).c_str());
    if (verbose) {
        printf("output %s [%lld,%lld,%lld,%lld]; guard after the output: CPU %zu, Metal %zu of %zu bytes changed\n",
               rc.out_type.c_str(), (long long) rc.ne[0], (long long) rc.ne[1], (long long) rc.ne[2], (long long) rc.ne[3],
               rc.guard_changed, rm.guard_changed, rm.guard_bytes);
        printf("Metal vs CPU: %s\n", cmp.c_str());
        if (has_ref) printf("CPU vs CPU on ggml_cont() copies of the inputs: %s\n", ref.c_str());
        const size_t nd = getenv("AUDIT_DUMP") ? (size_t) atoi(getenv("AUDIT_DUMP")) : 0;
        for (size_t k = 0; k < nd && k < rc.out.size(); k++) printf("  [%zu] cpu=% .6g metal=% .6g\n", k, rc.out[k], rm.out[k]);
    }
    fflush(stdout);
}

// ------------------------------------------------------------------ crash reporting

static void on_abort(const char * msg) {
    printf("ABORT_MSG %s\n", msg);
    fflush(stdout);
}

static void on_signal(int sig) {
    char head[64];
    int n = snprintf(head, sizeof head, "CRASH_SIG %d\n", sig);
    if (write(1, head, n) < 0) {}
    void * frames[32];
    int nf = backtrace(frames, 32);
    char ** sym = backtrace_symbols(frames, nf);
    for (int k = 0; k < nf && sym; k++) {
        if (write(1, "CRASH_BT ", 9) < 0) {}
        if (write(1, sym[k], strlen(sym[k])) < 0) {}
        if (write(1, "\n", 1) < 0) {}
    }
    signal(sig, SIG_DFL);
    raise(sig);
}

static void on_log(ggml_log_level level, const char * text, void *) {
    if (level == GGML_LOG_LEVEL_DEBUG || level == GGML_LOG_LEVEL_INFO) return;
    std::string s(text);
    while (!s.empty() && (s.back() == '\n' || s.back() == '\r')) s.pop_back();
    if (s.empty()) return;
    for (char & ch : s) if (ch == '\n') ch = ' ';
    printf("LOG %s\n", s.c_str());
    fflush(stdout);
}

int main(int argc, char ** argv) {
    setvbuf(stdout, NULL, _IOLBF, 0);
    dup2(1, 2);
    if (argc < 3 || (strcmp(argv[1], "run") && strcmp(argv[1], "one"))) {
        fprintf(stderr, "usage: %s run <cases file> <from> <to> | one '<spec>'\n", argv[0]);
        return 2;
    }
    ggml_set_abort_callback(on_abort);
    ggml_log_set(on_log, nullptr);
    signal(SIGSEGV, on_signal);
    signal(SIGBUS, on_signal);
    signal(SIGILL, on_signal);
    signal(SIGFPE, on_signal);
    ggml_backend_load_all();
    g_cpu = ggml_backend_cpu_init();
    ggml_backend_cpu_set_n_threads(g_cpu, 1);
    if (!strcmp(argv[1], "one")) {
        run_case(0, parse_spec(argv[2]), true);
        printf("DONE\n");
        return 0;
    }
    std::ifstream in(argv[2]);
    std::vector<std::string> lines;
    for (std::string ln; std::getline(in, ln);) lines.push_back(ln);
    const int from = argc > 3 ? atoi(argv[3]) : 0;
    const int to = argc > 4 ? std::min<int>(atoi(argv[4]), (int) lines.size()) : (int) lines.size();
    for (int i = from; i < to; i++) {
        if (lines[i].empty()) continue;
        run_case(i, parse_spec(lines[i]), false);
    }
    printf("DONE\n");
    return 0;
}
