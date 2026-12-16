// Small C++ probe compiled against a llama.cpp checkout + build for CPU (-ngl 0) vs Metal
// layer and per-op bisection (#62 / B13).
//
// Modes:
//   --model PATH --ngl N [--prompt TEXT] [--logits-out PATH]
//   --dump-dir DIR       dump every observed F32 graph node tensor + JSON manifest to stdout
//   --mark-node IDX      emit mtlrec_mark before/after node IDX so airlean.record brackets its dispatches
//   --corrupt-op OP      (optional self-test, ngl>0 only) perturb first Metal node matching OP

#include "ggml-backend.h"
#include "ggml.h"
#include "llama.h"

#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <dlfcn.h>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

namespace {

using MarkFn = void (*)(const char *);

MarkFn resolve_mark() {
    return reinterpret_cast<MarkFn>(dlsym(RTLD_DEFAULT, "mtlrec_mark"));
}

std::string json_escape(const char * s) {
    std::string out;
    if (!s) return out;
    for (const char * p = s; *p; ++p) {
        if (*p == '"' || *p == '\\') {
            out.push_back('\\');
            out.push_back(*p);
        } else if (static_cast<unsigned char>(*p) >= 0x20) {
            out.push_back(*p);
        }
    }
    return out;
}

struct EvalCtx {
    int node_idx = 0;
    int ngl = 0;
    std::string mark_name;
    std::string mark_op;
    bool mark_armed = false;
    bool mark_done = false;
    std::string dump_dir;
    std::string corrupt_op;
    bool corrupted = false;
    MarkFn mark = nullptr;
};

static bool is_observable(const ggml_tensor * t) {
    if (!t) return false;
    if (t->op == GGML_OP_NONE || t->op == GGML_OP_VIEW || t->op == GGML_OP_RESHAPE ||
        t->op == GGML_OP_PERMUTE || t->op == GGML_OP_TRANSPOSE) {
        return false;
    }
    return t->type == GGML_TYPE_F32 && ggml_nelements(t) > 0;
}

static bool matches_mark(const EvalCtx * ctx, const ggml_tensor * t) {
    if (ctx->mark_name.empty()) return false;
    if (ctx->mark_name != t->name) return false;
    if (!ctx->mark_op.empty() && ctx->mark_op != ggml_op_name(t->op)) return false;
    return true;
}

static bool eval_cb(struct ggml_tensor * t, bool ask, void * user_data) {
    auto * ctx = static_cast<EvalCtx *>(user_data);
    if (!is_observable(t)) {
        return ask ? false : true;
    }
    if (ask) {
        if (!ctx->mark_name.empty() && !ctx->mark_done && matches_mark(ctx, t)) {
            ctx->mark_armed = true;
            if (ctx->mark) {
                std::string tag = "airlean:ggml_node_begin " + std::string(ggml_op_name(t->op)) +
                                  " " + std::string(t->name);
                ctx->mark(tag.c_str());
            }
        }
        return true;
    }

    int idx = ctx->node_idx++;
    const char * op = ggml_op_name(t->op);

    if (!ctx->mark_name.empty()) {
        if (ctx->mark_armed && matches_mark(ctx, t)) {
            if (ctx->mark) {
                std::string tag = "airlean:ggml_node_end " + std::string(op) +
                                  " " + std::string(t->name);
                ctx->mark(tag.c_str());
            }
            ctx->mark_armed = false;
            ctx->mark_done = true;
        }
        return true;
    }

    int64_t n = ggml_nelements(t);
    size_t nbytes = ggml_nbytes(t);
    std::vector<float> host(static_cast<size_t>(n));
    ggml_backend_tensor_get(t, host.data(), 0, nbytes);

    if (ctx->ngl > 0 && !ctx->corrupt_op.empty() && !ctx->corrupted && ctx->corrupt_op == op) {
        for (float & v : host) {
            v += 5.0f;
        }
        ggml_backend_tensor_set(t, host.data(), 0, nbytes);
        ctx->corrupted = true;
    }

    if (!ctx->dump_dir.empty()) {
        std::string fpath = ctx->dump_dir + "/node_" + std::to_string(idx) + ".bin";
        std::ofstream ofs(fpath, std::ios::binary);
        ofs.write(reinterpret_cast<const char *>(host.data()), static_cast<std::streamsize>(nbytes));
        std::printf(
            "{\"type\":\"node\",\"idx\":%d,\"op\":\"%s\",\"name\":\"%s\",\"n\":%lld,"
            "\"ne\":[%lld,%lld,%lld,%lld],\"file\":\"%s\"}\n",
            idx, json_escape(op).c_str(), json_escape(t->name).c_str(),
            static_cast<long long>(n),
            static_cast<long long>(t->ne[0]), static_cast<long long>(t->ne[1]),
            static_cast<long long>(t->ne[2]), static_cast<long long>(t->ne[3]),
            json_escape(fpath.c_str()).c_str());
    }
    return true;
}

} // namespace

int main(int argc, char ** argv) {
    std::string model_path;
    std::string prompt = "Once upon a time";
    std::string logits_out;
    std::string dump_dir;
    std::string corrupt_op;
    std::string mark_name;
    std::string mark_op;
    int ngl = 0;

    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        auto need = [&]() -> std::string {
            if (i + 1 >= argc) {
                std::fprintf(stderr, "missing value for %s\n", a.c_str());
                std::exit(2);
            }
            return argv[++i];
        };
        if (a == "--model") model_path = need();
        else if (a == "--ngl") ngl = std::atoi(need().c_str());
        else if (a == "--prompt") prompt = need();
        else if (a == "--logits-out") logits_out = need();
        else if (a == "--dump-dir") dump_dir = need();
        else if (a == "--mark-name") mark_name = need();
        else if (a == "--mark-op") mark_op = need();
        else if (a == "--corrupt-op") corrupt_op = need();
        else {
            std::fprintf(stderr, "unknown arg: %s\n", a.c_str());
            return 2;
        }
    }
    if (model_path.empty()) {
        std::fprintf(stderr, "usage: ggml_bisect_probe --model PATH --ngl N ...\n");
        return 2;
    }

    llama_log_set([](ggml_log_level, const char *, void *) {}, nullptr);
    llama_backend_init();

    llama_model_params mparams = llama_model_default_params();
    mparams.n_gpu_layers = ngl;
    llama_model * model = llama_model_load_from_file(model_path.c_str(), mparams);
    if (!model) {
        std::fprintf(stderr, "failed to load model %s\n", model_path.c_str());
        return 1;
    }

    EvalCtx ectx;
    ectx.ngl = ngl;
    ectx.mark_name = mark_name;
    ectx.mark_op = mark_op;
    ectx.dump_dir = dump_dir;
    ectx.corrupt_op = corrupt_op;
    ectx.mark = resolve_mark();

    llama_context_params cparams = llama_context_default_params();
    cparams.n_ctx = 128;
    cparams.n_batch = 128;
    cparams.n_threads = 1;
    cparams.n_threads_batch = 1;
    if (!dump_dir.empty() || !mark_name.empty() || !corrupt_op.empty()) {
        cparams.cb_eval = eval_cb;
        cparams.cb_eval_user_data = &ectx;
    }

    llama_context * ctx = llama_init_from_model(model, cparams);
    if (!ctx) {
        std::fprintf(stderr, "failed to create context\n");
        llama_model_free(model);
        return 1;
    }

    const llama_vocab * vocab = llama_model_get_vocab(model);
    std::vector<llama_token> toks(64);
    int n_tok = llama_tokenize(vocab, prompt.c_str(), static_cast<int32_t>(prompt.size()),
                               toks.data(), static_cast<int32_t>(toks.size()), true, false);
    if (n_tok <= 0) {
        std::fprintf(stderr, "tokenize failed\n");
        llama_free(ctx);
        llama_model_free(model);
        return 1;
    }
    toks.resize(static_cast<size_t>(n_tok));

    llama_batch batch = llama_batch_get_one(toks.data(), n_tok);
    int rc = llama_decode(ctx, batch);
    if (rc != 0) {
        std::fprintf(stderr, "llama_decode failed rc=%d\n", rc);
        llama_free(ctx);
        llama_model_free(model);
        return 1;
    }

    int32_t n_vocab = llama_vocab_n_tokens(vocab);
    int32_t n_layer = llama_model_n_layer(model);
    const float * logits = llama_get_logits_ith(ctx, n_tok - 1);
    if (!logits_out.empty() && logits) {
        std::ofstream ofs(logits_out, std::ios::binary);
        ofs.write(reinterpret_cast<const char *>(logits),
                  static_cast<std::streamsize>(static_cast<size_t>(n_vocab) * sizeof(float)));
    }
    std::printf("{\"type\":\"summary\",\"n_layer\":%d,\"n_vocab\":%d,\"n_tokens\":%d,\"n_nodes\":%d}\n",
                n_layer, n_vocab, n_tok, ectx.node_idx);

    llama_free(ctx);
    llama_model_free(model);
    llama_backend_free();
    return 0;
}
