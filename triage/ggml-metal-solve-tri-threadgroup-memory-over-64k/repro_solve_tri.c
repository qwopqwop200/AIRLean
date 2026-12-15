// ggml Metal SOLVE_TRI with n > 2048 rows: the threadgroup buffer exceeds 64 KiB and the result is wrong.
//
// ggml_metal_library_get_pipeline_solve_tri always uses 8 simdgroups and asks for
// PAD(PAD(n, 32) * 8 * sizeof(float), 16) bytes of threadgroup memory (32 * n bytes), with no check
// against maxThreadgroupMemoryLength (32 KiB). On Apple M4 a launch with more than 64 KiB of
// threadgroup memory completes without error but the bytes past 64 KiB are not kept: n = 2049
// (66560 bytes) returns NaN/inf, n = 2048 (65536 bytes) and below are exact.
//
// The same graph runs on CPU and on MTL0; both are compared with a float64 forward substitution.
// usage: repro_solve_tri [n ...]   (default: controls 1024 2048, triggers 2049 2080 4096)
// prints BUG REPRODUCED and exits 1 when a trigger is wrong while the controls and the CPU are exact.
#include "ggml.h"
#include "ggml-alloc.h"
#include "ggml-backend.h"
#include "ggml-cpu.h"
#include <math.h>
#include <stdio.h>
#include <stdlib.h>

#define K 4   // right-hand sides

static float a_val(int row, int col, int n) {   // diagonally dominant lower-triangular A
    unsigned h = (unsigned) (row * 2654435761u) ^ (unsigned) (col * 40503u);
    float r = (float) (h % 1000) / 1000.0f;          // [0, 1)
    if (col == row) return 1.5f + 0.5f * r;
    if (col < row)  return (2.0f * r - 1.0f) / (float) n;
    return 0.0f;
}
static float b_val(int row, int col) { return (float) (((row * K + col) * 7919u) % 1000) / 1000.0f - 0.5f; }

// returns the solution X (n x K, row-major), NULL if the backend does not support the op
static float * solve(ggml_backend_t be, int n) {
    struct ggml_init_params ip = { 8 * ggml_tensor_overhead() + ggml_graph_overhead(), NULL, true };
    struct ggml_context * ctx = ggml_init(ip);
    struct ggml_tensor * a = ggml_new_tensor_2d(ctx, GGML_TYPE_F32, n, n);   // ne0 = column, ne1 = row
    struct ggml_tensor * b = ggml_new_tensor_2d(ctx, GGML_TYPE_F32, K, n);   // ne0 = rhs index, ne1 = row
    struct ggml_tensor * x = ggml_solve_tri(ctx, a, b, /*left*/ true, /*lower*/ true, /*uni*/ false);
    struct ggml_cgraph * gf = ggml_new_graph(ctx);
    ggml_build_forward_expand(gf, x);
    if (!ggml_backend_supports_op(be, x)) {
        printf("  %-5s supports_op(SOLVE_TRI) = 0 (a scheduler would use another backend)\n", ggml_backend_name(be));
        ggml_free(ctx);
        return NULL;
    }
    ggml_backend_buffer_t buf = ggml_backend_alloc_ctx_tensors(ctx, be);
    float * ha = malloc((size_t) n * n * sizeof(float));
    float * hb = malloc((size_t) n * K * sizeof(float));
    for (int r = 0; r < n; r++) for (int c = 0; c < n; c++) ha[(size_t) r * n + c] = a_val(r, c, n);
    for (int r = 0; r < n; r++) for (int c = 0; c < K; c++) hb[(size_t) r * K + c] = b_val(r, c);
    ggml_backend_tensor_set(a, ha, 0, ggml_nbytes(a));
    ggml_backend_tensor_set(b, hb, 0, ggml_nbytes(b));
    float * poison = malloc(ggml_nbytes(x));
    for (size_t i = 0; i < (size_t) n * K; i++) poison[i] = 12345.0f;   // unwritten outputs show up
    ggml_backend_tensor_set(x, poison, 0, ggml_nbytes(x));
    enum ggml_status st = ggml_backend_graph_compute(be, gf);
    if (st != GGML_STATUS_SUCCESS) { printf("  %s: compute failed (%d)\n", ggml_backend_name(be), (int) st); exit(3); }
    float * out = malloc(ggml_nbytes(x));
    ggml_backend_tensor_get(x, out, 0, ggml_nbytes(x));
    free(ha); free(hb); free(poison);
    ggml_backend_buffer_free(buf);
    ggml_free(ctx);
    return out;
}

static double * reference(int n) {   // float64 forward substitution
    double * x = malloc((size_t) n * K * sizeof(double));
    for (int c = 0; c < K; c++) {
        for (int r = 0; r < n; r++) {
            double s = b_val(r, c);
            for (int j = 0; j < r; j++) s -= (double) a_val(r, j, n) * x[(size_t) j * K + c];
            x[(size_t) r * K + c] = s / (double) a_val(r, r, n);
        }
    }
    return x;
}

// max abs error; NaN/inf count as wrong
static double maxerr(const float * got, const double * ref, int n, size_t * nbad) {
    double m = 0; *nbad = 0;
    for (size_t i = 0; i < (size_t) n * K; i++) {
        double e = fabs((double) got[i] - ref[i]);
        if (!isfinite(got[i]) || e > 1e-4) (*nbad)++;
        if (!isfinite(got[i])) e = INFINITY;
        if (e > m) m = e;
    }
    return m;
}

int main(int argc, char ** argv) {
    int def[] = { 1024, 2048, 2049, 2080, 4096 };
    int nn = argc > 1 ? argc - 1 : (int) (sizeof def / sizeof def[0]);
    ggml_backend_load_all();
    ggml_backend_t cpu = ggml_backend_cpu_init();
    ggml_backend_t mtl = ggml_backend_init_by_name("MTL0", NULL);
    if (!mtl) { fprintf(stderr, "no Metal backend\n"); return 2; }
    int controls_ok = 1, cpu_ok = 1, trigger_bad = 0;
    for (int t = 0; t < nn; t++) {
        const int n = argc > 1 ? atoi(argv[t + 1]) : def[t];
        const long smem = ((n + 31) / 32 * 32) * 8L * 4L;
        printf("== n = %d (K = %d): Metal threadgroup memory %ld bytes (%s 64 KiB)\n", n, K, smem, smem > 65536 ? ">" : "<=");
        double * ref = reference(n);
        float * xc = solve(cpu, n);
        float * xm = solve(mtl, n);
        size_t bc = 0, bm = 0;
        double ec = xc ? maxerr(xc, ref, n, &bc) : 0, em = xm ? maxerr(xm, ref, n, &bm) : 0;
        if (xc) printf("  CPU   max |x - float64| = %.3g (%zu of %d wrong)\n", ec, bc, n * K);
        if (xm) {
            printf("  MTL0  max |x - float64| = %.3g (%zu of %d wrong)\n", em, bm, n * K);
            printf("  first values: ");
            for (int i = 0; i < 3; i++) printf("ref=% .6f metal=% .6g  ", ref[i], xm[i]);
            printf("\n");
        }
        if (bc) cpu_ok = 0;
        if (xm && smem <= 65536 && bm) controls_ok = 0;
        if (xm && smem > 65536 && bm) trigger_bad = 1;
        free(ref); free(xc); free(xm);
    }
    if (trigger_bad && controls_ok && cpu_ok) {
        printf("BUG REPRODUCED: SOLVE_TRI on Metal is wrong once its threadgroup buffer exceeds 64 KiB (n > 2048); controls and CPU are exact\n");
        return 1;
    }
    printf("not reproduced (trigger wrong: %d, controls exact: %d, CPU exact: %d)\n", trigger_bad, controls_ok, cpu_ok);
    return 0;
}
