// ggml DIAG on Metal with an input whose (size-1) dim 1 has a stride different from the output
// row stride, e.g. diag(permute(x, 0, 2, 1, 3)) of a [n, m] matrix x (one diagonal matrix per row
// of x). kernel_diag_f32 offsets the destination row by the *source* stride nb01, so it writes
// the rows to the wrong place, past the end of dst.
// usage: repro_diag [n=9] [m=3] [mode=perm|view|contig]
#include "common.h"

static struct ggml_tensor * build(struct ggml_context * ctx, int argc, char ** argv) {
    const int n = argc > 1 ? atoi(argv[1]) : 9;
    const int m = argc > 2 ? atoi(argv[2]) : 3;
    const char * mode = argc > 3 ? argv[3] : "perm";
    struct ggml_tensor * x;
    if (!strcmp(mode, "contig")) {
        x = ggml_new_tensor_3d(ctx, GGML_TYPE_F32, n, 1, m);
    } else if (!strcmp(mode, "view")) {           // [n, 1, m] view with a padded dim-1 stride
        struct ggml_tensor * b = ggml_new_tensor_3d(ctx, GGML_TYPE_F32, n + 2, 1, m);
        x = ggml_view_3d(ctx, b, n, 1, m, b->nb[1], b->nb[2], 0);
    } else {                                      // [n, m] -> [n, 1, m]: nb[1] = n*m*4
        struct ggml_tensor * b = ggml_new_tensor_2d(ctx, GGML_TYPE_F32, n, m);
        x = ggml_permute(ctx, b, 0, 2, 1, 3);
    }
    struct ggml_tensor * out = ggml_diag(ctx, maybe_cont(ctx, x));
    g_guard = ggml_new_tensor_1d(ctx, GGML_TYPE_F32, n * n * m);   // allocated right after out
    return out;
}
