// Shared harness for the ggml Metal repros: build the same one-op graph on the CPU backend and
// on Metal (MTL0), print supports_op, compute, and compare. Each repro defines build().
#include "ggml.h"
#include "ggml-alloc.h"
#include "ggml-backend.h"
#include "ggml-cpu.h"
#include <math.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static struct ggml_tensor * build(struct ggml_context * ctx, int argc, char ** argv);
static struct ggml_tensor * g_guard = NULL;   // optional: a tensor allocated after the output; must stay unchanged
static int g_cont = 0;                        // set for the CPU reference run on contiguous copies of the inputs
static struct ggml_tensor * maybe_cont(struct ggml_context * ctx, struct ggml_tensor * t) { return g_cont ? ggml_cont(ctx, t) : t; }

static void fill(struct ggml_tensor * t, unsigned seed) {
    size_t n = ggml_nelements(t);
    float * f = malloc(n * sizeof(float));
    for (size_t i = 0; i < n; i++) f[i] = (float) (((i + seed) * 2654435761u) % 1000) / 1000.0f - 0.5f;
    if (t->type == GGML_TYPE_F32) {
        ggml_backend_tensor_set(t, f, 0, n * sizeof(float));
    } else if (t->type == GGML_TYPE_I32) {
        int32_t * v = malloc(n * sizeof(int32_t));
        for (size_t i = 0; i < n; i++) v[i] = (int32_t) (i % t->ne[0]);
        ggml_backend_tensor_set(t, v, 0, n * sizeof(int32_t));
        free(v);
    } else {
        void * q = malloc(ggml_nbytes(t));
        ggml_quantize_chunk(t->type, f, q, 0, n / t->ne[0], t->ne[0], NULL);   // F16 / BF16 too
        ggml_backend_tensor_set(t, q, 0, ggml_nbytes(t));
        free(q);
    }
    free(f);
}

static float * run(ggml_backend_t be, int argc, char ** argv, size_t * n_out) {
    struct ggml_init_params ip = { 64 * ggml_tensor_overhead() + ggml_graph_overhead(), NULL, true };
    struct ggml_context * ctx = ggml_init(ip);
    struct ggml_tensor * out = build(ctx, argc, argv);
    struct ggml_cgraph * gf = ggml_new_graph(ctx);
    ggml_build_forward_expand(gf, out);
    const bool supported = ggml_backend_supports_op(be, out);
    if (!g_cont) printf("%-5s supports_op(%s) = %d\n", ggml_backend_name(be), ggml_op_desc(out), supported);
    fflush(stdout);
    if (!supported) {   // a scheduler would run the op on another backend
        printf("%-5s skipped (not supported)\n", ggml_backend_name(be));
        ggml_free(ctx);
        return NULL;
    }
    ggml_backend_buffer_t buf = ggml_backend_alloc_ctx_tensors(ctx, be);
    unsigned seed = 1;
    for (struct ggml_tensor * t = ggml_get_first_tensor(ctx); t; t = ggml_get_next_tensor(ctx, t)) {
        if (t->op == GGML_OP_NONE && t->view_src == NULL) fill(t, seed++ * 7919u);
    }
    void * guard0 = NULL;
    if (g_guard) { guard0 = malloc(ggml_nbytes(g_guard)); ggml_backend_tensor_get(g_guard, guard0, 0, ggml_nbytes(g_guard)); }
    enum ggml_status st = ggml_backend_graph_compute(be, gf);
    if (st != GGML_STATUS_SUCCESS) { printf("%s: compute failed (%d)\n", ggml_backend_name(be), (int) st); exit(3); }
    *n_out = ggml_nelements(out);
    float * r = malloc(*n_out * sizeof(float));
    if (out->type == GGML_TYPE_F32) {
        ggml_backend_tensor_get(out, r, 0, *n_out * sizeof(float));
    } else {
        void * raw = malloc(ggml_nbytes(out));
        ggml_backend_tensor_get(out, raw, 0, ggml_nbytes(out));
        ggml_get_type_traits(out->type)->to_float(raw, r, (int64_t) *n_out);
        free(raw);
    }
    if (g_guard) {
        unsigned char * g1 = malloc(ggml_nbytes(g_guard));
        ggml_backend_tensor_get(g_guard, g1, 0, ggml_nbytes(g_guard));
        size_t nchg = 0;
        for (size_t i = 0; i < ggml_nbytes(g_guard); i++) nchg += g1[i] != ((unsigned char *) guard0)[i];
        printf("%-5s guard tensor after the output (%zu bytes): %zu bytes overwritten\n", ggml_backend_name(be), ggml_nbytes(g_guard), nchg);
        free(g1); free(guard0); g_guard = NULL;
    }
    ggml_backend_buffer_free(buf);
    ggml_free(ctx);
    return r;
}

int main(int argc, char ** argv) {
    ggml_backend_load_all();
    ggml_backend_t cpu = ggml_backend_cpu_init();
    ggml_backend_t mtl = ggml_backend_init_by_name("MTL0", NULL);
    if (!mtl) { fprintf(stderr, "no Metal backend\n"); return 2; }
    size_t nc = 0, nm = 0;
    float * rc = run(cpu, argc, argv, &nc);
    if (rc && getenv("REPRO_CONT_REF")) {   // CPU on ggml_cont() copies of the (strided) inputs
        size_t nr = 0;
        g_cont = 1;
        float * rr = run(cpu, argc, argv, &nr);
        g_cont = 0;
        double d = 0;
        for (size_t i = 0; i < nc; i++) d = fmax(d, fabs((double) rc[i] - rr[i]));
        printf("max |CPU - CPU on contiguous copies of the inputs| = %g\n", d);
        free(rr);
    }
    float * rm = run(mtl, argc, argv, &nm);
    if (!rc || !rm) return 0;
    double maxerr = 0, maxref = 0;
    for (size_t i = 0; i < nc; i++) {
        maxerr = fmax(maxerr, fabs((double) rc[i] - rm[i]));
        maxref = fmax(maxref, fabs((double) rc[i]));
    }
    printf("max |Metal - CPU| = %g (max |CPU| = %g, %zu values)\n", maxerr, maxref, nc);
    if (getenv("REPRO_DUMP")) for (size_t i = 0; i < nc && i < (size_t) atoi(getenv("REPRO_DUMP")); i++) printf("  [%zu] cpu=% .6f metal=% .6f\n", i, rc[i], rm[i]);
    return 0;
}
