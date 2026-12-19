"""Model-level targets: small models run end to end,
each recorded and analysed by `airlean check` (scripts/model_targets.py runs them).

Four runtimes:

* llama: llama.cpp `llama-completion` (b13115, `airlean.paths.ggml_src()`) on a tiny GGUF. The
  GGUF is either downloaded from Hugging Face (`("hf", repo, file)`, ggml-org test models) or
  made here (`("make", kind)`): a random-weight Hugging Face checkpoint of `kind`, seed 0,
  converted with the checkout's own convert_hf_to_gguf.py. Made models use the tokenizer that
  ships with llama.cpp (gpt-neox) or a byte-level RWKV vocabulary, so nothing is downloaded.
* whisper: whisper.cpp `whisper-cli` (v1.9.6, its own copy of ggml) with ggml-tiny.en from
  ggerganov/whisper.cpp on the sample jfk.wav, flash attention on and off. The checkout is
  $AIRLEAN_WHISPER_SRC, default <OUT>/build/whisper.cpp-v1.9.6; it builds in about 20 s:

      git clone --branch v1.9.6 --depth 1 https://github.com/ggml-org/whisper.cpp $src
      cmake -S $src -B $src/build -G Ninja -DCMAKE_BUILD_TYPE=Release -DGGML_METAL=ON \
          -DGGML_METAL_EMBED_LIBRARY=ON -DWHISPER_SDL2=OFF
      cmake --build $src/build --target whisper-cli
* mlx: a Python program run in out/venvs/mlxlm0325 (MLX 0.32.5, mlx-lm 0.32.2): mlx-lm's
  model code with random weights, quantized to 4 bits as `mlx_lm.convert -q` does, then
  mlx-lm's generate_step with a compiled sampler.
* torch: a Python program run in out/venvs/hf215 (PyTorch 2.15.0, transformers 5.27.1):
  transformers models from tiny random configs, forward and backward on MPS, one AdamW step.

The venvs' package lists are scripts/venvs/mlxlm0325.txt and scripts/venvs/hf215.txt.
Every run is a control: a CONFIRMED or DEFINITE finding is a bug to adjudicate (a real bug
gets a BUGS.md row and its findings go into `bugdb/<ID>/model_known.py`; a false positive is
fixed in AIRLean).
"""
from __future__ import annotations

import shutil
import subprocess
from dataclasses import dataclass, replace
from pathlib import Path

from airlean.engine import bugdb

PROMPT = ("Once upon a time, there was a little girl named Lily. She loved to play outside "
          "with her dog, Max. One day, Lily and Max went to the park. ") * 4
LLAMA_ARGS = ["-ngl", "99", "-no-cnv", "--no-warmup", "-t", "1", "--seed", "1", "--temp", "0",
              "-p", PROMPT, "-n", "4"]
VENVS = {"mlx": "mlxlm0325", "torch": "hf215"}     # runtime -> out/venvs/<name>


@dataclass(frozen=True)
class Target:
    runtime: str        # "llama", "whisper", "mlx" or "torch"
    program: str        # llama / whisper: model file name; mlx / torch: Python source
    source: tuple = ()  # llama / whisper: ("hf", repo, file); llama: ("make", kind of MAKE)
    args: tuple = ()    # llama / whisper: extra command-line arguments
    known: tuple = ()   # "tier kind kernel" of findings adjudicated as real bugs (bugdb/<ID>/model_known.py)
    note: str = ""


# random-weight checkpoints converted to GGUF: kind -> (Python program run in the hf215 venv
# with the output folder as argv[1], convert_hf_to_gguf.py --outtype)
MAKE_HF = """
import sys, torch
from transformers import {cls}, {cfg}
torch.manual_seed(0)
{cls}({cfg}(**{kw})).save_pretrained(sys.argv[1])
"""

# RWKV7 is not in transformers: write fla-hub's tensor layout (rwkv7-0.1B-g1) at a small width
# and a byte-level vocabulary in rwkv_vocab_v20230424.txt format (what the converter reads)
MAKE_RWKV7 = """
import json, sys, torch
from pathlib import Path
from safetensors.torch import save_file
out = Path(sys.argv[1]); out.mkdir(parents=True, exist_ok=True)
torch.manual_seed(0)
H, L, V, R = 128, 2, 512, 32       # width (2 heads of 64), layers, vocabulary, LoRA ranks
cfg = dict(architectures=["RWKV7ForCausalLM"], model_type="rwkv7", hidden_size=H, head_dim=64,
           num_hidden_layers=L, intermediate_size=4 * H, vocab_size=V, norm_eps=1e-5,
           a_low_rank_dim=R, decay_low_rank_dim=R, v_low_rank_dim=R, gate_low_rank_dim=R,
           bos_token_id=0, eos_token_id=0, tie_word_embeddings=False)
(out / "config.json").write_text(json.dumps(cfg))
(out / "rwkv_vocab_v20230424.txt").write_text(
    "".join(f"{i + 1} {bytes([i])!r} 1\\n" for i in range(256)))
t = {"model.embeddings.weight": (V, H), "lm_head.weight": (V, H),
     "model.norm.weight": (H,), "model.norm.bias": (H,)}
for b in range(L):
    p = f"model.layers.{b}."
    lora = ["a", "w", "g"] + (["v"] if b else [])
    t.update({p + n: (H,) for n in ["attn_norm.weight", "attn_norm.bias", "ffn_norm.weight",
              "ffn_norm.bias", "attn.g_norm.weight", "attn.g_norm.bias", "attn.k_a", "attn.k_k",
              "ffn.x_k"] + (["pre_norm.weight", "pre_norm.bias"] if b == 0 else [])})
    t.update({p + f"attn.x_{x}": (1, 1, H) for x in "rwkvag"})
    t.update({p + f"attn.{x}_proj.weight": (H, H) for x in "rkvo"})
    t[p + "attn.r_k"] = (H // 64, 64)
    t[p + "ffn.key.weight"], t[p + "ffn.value.weight"] = (4 * H, H), (H, 4 * H)
    for x in lora:
        t[p + f"attn.{x}_lora.lora.0.weight"] = (R, H)
        t[p + f"attn.{x}_lora.lora.2.weight"] = (H, R)
        if x != "g":
            t[p + f"attn.{x}_lora.lora.2.bias"] = (H,)
save_file({k: (torch.randn(s) * 0.1).contiguous() for k, s in t.items()},
          str(out / "model.safetensors"))
"""

_MAMBA = dict(hidden_size=64, intermediate_size=128, num_hidden_layers=2, state_size=16,
              vocab_size=50432)
_MAMBA2 = dict(hidden_size=128, expand=2, head_dim=64, num_heads=4, n_groups=1, state_size=128,
               num_hidden_layers=2, vocab_size=50432)
MAKE = {
    "mamba": (MAKE_HF.format(cls="MambaForCausalLM", cfg="MambaConfig", kw=_MAMBA), "f16"),
    "mamba2": (MAKE_HF.format(cls="Mamba2ForCausalLM", cfg="Mamba2Config", kw=_MAMBA2), "f16"),
    "rwkv7": (MAKE_RWKV7, "f16"),
}

MLX_LM = """
import mlx.core as mx
import mlx.nn as nn
from mlx_lm.generate import generate_step
from mlx_lm.models import {module}
from mlx_lm.sample_utils import make_sampler
mx.random.seed(0)
model = {module}.Model({module}.ModelArgs(**{kw}))
nn.quantize(model, group_size=64, bits=4)      # what `mlx_lm.convert -q` stores
# 1100 prompt tokens: prefill in steps of 512, decode with a KV cache past 1024 keys
prompt = mx.random.randint(0, {vocab}, (1100,))
sampler = make_sampler(temp=0.8, top_p=0.9)    # mx.compile'd sampling
gen = generate_step(prompt, model, max_tokens=8, sampler=sampler, prefill_step_size=512)
toks = [int(tok) for tok, _ in gen]
print(toks)
"""
MLX_LM_DTYPE = """
import mlx.core as mx
from mlx_lm.generate import generate_step
from mlx_lm.models import {module}
from mlx_lm.sample_utils import make_sampler
mx.random.seed(0)
model = {module}.Model({module}.ModelArgs(**{kw}))
model.set_dtype(mx.{dtype})
prompt = mx.random.randint(0, {vocab}, (1100,))
sampler = make_sampler(temp=0.8, top_p=0.9)
gen = generate_step(prompt, model, max_tokens=8, sampler=sampler, prefill_step_size=512)
toks = [int(tok) for tok, _ in gen]
print(toks)
"""
MLX_VLM_VIT = """
import mlx.core as mx
import mlx.nn as nn

mx.random.seed(0)
dtype = mx.{dtype}

class TinyVLM(nn.Module):
    def __init__(self):
        super().__init__()
        self.patch = nn.Conv2d(3, 64, kernel_size=4, stride=4)
        self.vnorm = nn.LayerNorm(64)
        self.vq = nn.Linear(64, 64, bias=False)
        self.vk = nn.Linear(64, 64, bias=False)
        self.vv = nn.Linear(64, 64, bias=False)
        self.vo = nn.Linear(64, 64, bias=False)
        self.proj = nn.Linear(64, 128, bias=False)
        self.emb = nn.Embedding(256, 128)
        self.lnorm = nn.RMSNorm(128)
        self.lq = nn.Linear(128, 128, bias=False)
        self.lk = nn.Linear(128, 64, bias=False)
        self.lv = nn.Linear(128, 64, bias=False)
        self.lo = nn.Linear(128, 128, bias=False)
        self.head = nn.Linear(128, 256, bias=False)

    def __call__(self, img, ids):
        v = self.patch(img)
        b, h, w, c = v.shape
        v = self.vnorm(v.reshape(b, h * w, c))
        vq = self.vq(v).reshape(b, -1, 2, 32).transpose(0, 2, 1, 3)
        vk = self.vk(v).reshape(b, -1, 2, 32).transpose(0, 2, 1, 3)
        vv = self.vv(v).reshape(b, -1, 2, 32).transpose(0, 2, 1, 3)
        va = mx.fast.scaled_dot_product_attention(vq, vk, vv, scale=32 ** -0.5)
        v = v + self.vo(va.transpose(0, 2, 1, 3).reshape(b, h * w, c))
        vis_toks = self.proj(v)
        x = mx.concatenate([vis_toks, self.emb(ids)], axis=1)
        xn = self.lnorm(x)
        t = xn.shape[1]
        lq = self.lq(xn).reshape(b, t, 4, 32).transpose(0, 2, 1, 3)
        lk = self.lk(xn).reshape(b, t, 2, 32).transpose(0, 2, 1, 3)
        lv = self.lv(xn).reshape(b, t, 2, 32).transpose(0, 2, 1, 3)
        la = mx.fast.scaled_dot_product_attention(lq, lk, lv, scale=32 ** -0.5, mask="causal")
        x = x + self.lo(la.transpose(0, 2, 1, 3).reshape(b, t, 128))
        return self.head(x)

model = TinyVLM()
model.set_dtype(dtype)
if {quantize}:
    nn.quantize(model, group_size=64, bits=4,
                class_predicate=lambda _, m: isinstance(m, nn.Linear) and m.weight.shape[1] % 64 == 0)
img = mx.random.normal((1, 28, 28, 3)).astype(dtype)
ids = mx.random.randint(0, 256, (1, 17))
logits = model(img, ids)
mx.eval(logits)
print(logits.shape, round(float(mx.mean(logits.astype(mx.float32)).item()), 4))
"""
MLX_AUDIO_KOKORO = """
import mlx.core as mx
import mlx.nn as nn

mx.random.seed(0)
dtype = mx.{dtype}

class TinyKokoroAudio(nn.Module):
    def __init__(self):
        super().__init__()
        self.enc1 = nn.Conv1d(32, 64, kernel_size=5, padding=2)
        self.norm1 = nn.LayerNorm(64)
        self.style = nn.Linear(32, 128)
        self.res = nn.Conv1d(64, 64, kernel_size=3, padding=2, dilation=2)
        self.up = nn.ConvTranspose1d(64, 32, kernel_size=4, stride=2, padding=1)
        self.spec_proj = nn.Linear(32, 34)

    def __call__(self, mel, spk):
        h = nn.silu(self.enc1(mel))
        h = self.norm1(h)
        st = self.style(spk)[:, None, :]
        gamma, beta = st[:, :, :64], st[:, :, 64:]
        h = h * (1.0 + gamma) + beta
        h = h + nn.gelu(self.res(h))
        h = nn.silu(self.up(h))
        sp = self.spec_proj(h).astype(mx.float32)
        n_bins = 17
        mag = mx.exp(mx.clip(sp[:, :, :n_bins], -5.0, 5.0))
        phase = sp[:, :, n_bins:]
        cplx = mag * (mx.cos(phase) + 1j * mx.sin(phase))
        wav = mx.fft.irfft(cplx, axis=-1)
        return wav

model = TinyKokoroAudio()
model.set_dtype(dtype)
mel = mx.random.normal((1, 33, 32)).astype(dtype)
spk = mx.random.normal((1, 32)).astype(dtype)
wav = model(mel, spk)
mx.eval(wav)
print(wav.shape, round(float(mx.mean(wav).item()), 4))
"""
MLX_AUDIO_MEL_CONFORMER = """
import mlx.core as mx
import mlx.nn as nn

mx.random.seed(0)
dtype = mx.{dtype}

class TinyAudioConformer(nn.Module):
    def __init__(self):
        super().__init__()
        self.sub = nn.Conv1d(33, 64, kernel_size=3, stride=2, padding=1)
        self.norm1 = nn.RMSNorm(64)
        self.q = nn.Linear(64, 64, bias=False)
        self.k = nn.Linear(64, 64, bias=False)
        self.v = nn.Linear(64, 64, bias=False)
        self.o = nn.Linear(64, 64, bias=False)
        self.pw1 = nn.Linear(64, 128, bias=False)
        self.dw = nn.Conv1d(64, 64, kernel_size=5, padding=2, groups=64)
        self.pw2 = nn.Linear(64, 64, bias=False)

    def __call__(self, pcm):
        frames = mx.reshape(pcm, (1, 32, 64))
        spec = mx.abs(mx.fft.rfft(frames, axis=-1)).astype(dtype)
        x = nn.silu(self.sub(spec))
        h = self.norm1(x)
        b, t, c = h.shape
        q = self.q(h).reshape(b, t, 2, 32).transpose(0, 2, 1, 3)
        k = self.k(h).reshape(b, t, 2, 32).transpose(0, 2, 1, 3)
        v = self.v(h).reshape(b, t, 2, 32).transpose(0, 2, 1, 3)
        a = mx.fast.scaled_dot_product_attention(q, k, v, scale=32 ** -0.5)
        x = x + self.o(a.transpose(0, 2, 1, 3).reshape(b, t, c))
        g = self.pw1(x)
        g = g[:, :, :64] * nn.sigmoid(g[:, :, 64:])
        x = x + self.pw2(nn.silu(self.dw(g)))
        return x

model = TinyAudioConformer()
model.set_dtype(dtype)
pcm = mx.random.normal((1, 2048)).astype(mx.float32)
out = model(pcm)
mx.eval(out)
print(out.shape, round(float(mx.mean(out.astype(mx.float32)).item()), 4))
"""
_MLX_DENSE = dict(model_type="llama", hidden_size=256, num_hidden_layers=2, intermediate_size=512,
                  num_attention_heads=4, num_key_value_heads=2, rms_norm_eps=1e-5, vocab_size=1024,
                  rope_theta=10000.0, tie_word_embeddings=False)
_MLX_MOE = dict(model_type="mixtral", hidden_size=256, num_hidden_layers=2, intermediate_size=512,
                num_attention_heads=4, num_key_value_heads=2, rms_norm_eps=1e-5, vocab_size=1024,
                num_local_experts=8, num_experts_per_tok=2, rope_theta=10000.0)

TORCH_HF = """
import torch
from transformers import {cls}, {cfg}
torch.manual_seed(0)
model = {cls}({cfg}(**{kw})).to("mps", {dtype}).train()
opt = torch.optim.AdamW(model.parameters(), lr=1e-3, fused=True)
ids = torch.randint(0, {vocab}, (2, 96), device="mps")
for _ in range(2):
    loss = model(input_ids=ids, labels=ids).loss
    loss.backward()
    opt.step()
    opt.zero_grad()
print(round(loss.item(), 4))
"""
_HF_LLAMA = dict(hidden_size=128, intermediate_size=256, num_hidden_layers=2, num_attention_heads=4,
                 num_key_value_heads=2, vocab_size=1000, max_position_embeddings=256)
_HF_MIXTRAL = dict(hidden_size=128, intermediate_size=256, num_hidden_layers=2, num_attention_heads=4,
                   num_key_value_heads=2, vocab_size=1000, max_position_embeddings=256,
                   num_local_experts=4, num_experts_per_tok=2)

TARGETS = {
    "gguf_moe_q8_0": Target("llama", "stories15M_MOE-Q8_0.gguf",
                            ("hf", "ggml-org/stories15M_MOE", "stories15M_MOE-Q8_0.gguf"),
                            ("-b", "64"), note="MoE (mul_mat_id), q8_0"),
    "gguf_lfm2_q4_k": Target("llama", "LFM2-test-ci-80M-Q4_K_M.gguf",
                             ("hf", "ggml-org/LFM2-test-ci-80M", "model-Q4_K_M.gguf"),
                             note="hybrid short convolution (ssm_conv) and attention, q4_K"),
    "gguf_mamba": Target("llama", "mamba-tiny-f16.gguf", ("make", "mamba"), note="Mamba (ssm_scan)"),
    "gguf_mamba2": Target("llama", "mamba2-tiny-f16.gguf", ("make", "mamba2"),
                          note="Mamba2 (ssm_scan with groups)"),
    "gguf_rwkv7": Target("llama", "rwkv7-tiny-f16.gguf", ("make", "rwkv7"), note="RWKV7 (rwkv_wkv7)"),
    "whisper_tiny_en_fa": Target("whisper", "ggml-tiny.en.bin",
                                 ("hf", "ggerganov/whisper.cpp", "ggml-tiny.en.bin"), ("-fa",),
                                 note="encoder and decoder, flash attention"),
    "whisper_tiny_en_nofa": Target("whisper", "ggml-tiny.en.bin",
                                   ("hf", "ggerganov/whisper.cpp", "ggml-tiny.en.bin"), ("-nfa",),
                                   note="encoder and decoder, soft_max attention"),
    "mlx_lm_dense_q4": Target("mlx", MLX_LM.format(module="llama", kw=_MLX_DENSE, vocab=1024),
                              note="4-bit Llama: quantized_matmul, sdpa_vector_2pass"),
    "mlx_lm_dense_fp16": Target("mlx", MLX_LM_DTYPE.format(module="llama", kw=_MLX_DENSE, vocab=1024, dtype="float16"),
                                note="float16 dense Llama: fp16 gemm, sdpa, compiled sampler"),
    "mlx_lm_dense_bf16": Target("mlx", MLX_LM_DTYPE.format(module="llama", kw=_MLX_DENSE, vocab=1024, dtype="bfloat16"),
                                note="bfloat16 dense Llama: bf16 gemm, sdpa, compiled sampler"),
    "mlx_lm_moe_q4": Target("mlx", MLX_LM.format(module="mixtral", kw=_MLX_MOE, vocab=1024),
                            note="4-bit Mixtral: gather_qmm"),
    "mlx_vlm_vit_fp16": Target("mlx", MLX_VLM_VIT.format(dtype="float16", quantize=False),
                               note="float16 VLM: Conv2d patch embed, ViT SDPA, projector, causal LM"),
    "mlx_vlm_vit_bf16": Target("mlx", MLX_VLM_VIT.format(dtype="bfloat16", quantize=True),
                               note="bfloat16 VLM with 4-bit quantized projections"),
    "mlx_audio_kokoro_fp16": Target("mlx", MLX_AUDIO_KOKORO.format(dtype="float16"),
                                    note="float16 Kokoro-style TTS vocoder: Conv1d, AdaIN, ConvTranspose1d, irfft"),
    "mlx_audio_mel_bf16": Target("mlx", MLX_AUDIO_MEL_CONFORMER.format(dtype="bfloat16"),
                                 note="bfloat16 audio Conformer: rfft STFT, depthwise Conv1d, SDPA"),
    "hf_llama_train": Target("torch", TORCH_HF.format(cls="LlamaForCausalLM", cfg="LlamaConfig",
                                                      kw=_HF_LLAMA, dtype="torch.float32", vocab=1000),
                             note="float32 forward, backward, fused AdamW"),
    "hf_llama_train_fp16": Target("torch", TORCH_HF.format(cls="LlamaForCausalLM", cfg="LlamaConfig",
                                                           kw=_HF_LLAMA, dtype="torch.float16", vocab=1000),
                                  note="float16 forward, backward, fused AdamW"),
    "hf_llama_train_bf16": Target("torch", TORCH_HF.format(cls="LlamaForCausalLM", cfg="LlamaConfig",
                                                           kw=_HF_LLAMA, dtype="torch.bfloat16", vocab=1000),
                                  note="bfloat16 forward, backward, fused AdamW"),
    "hf_mixtral_train": Target("torch", TORCH_HF.format(cls="MixtralForCausalLM", cfg="MixtralConfig",
                                                        kw=_HF_MIXTRAL, dtype="torch.bfloat16", vocab=1000),
                               note="bfloat16 MoE forward, backward, fused AdamW"),
}
for _name, _finding in bugdb.items("model_known", "KNOWN"):     # (target, finding) of each bug
    TARGETS[_name] = replace(TARGETS[_name], known=TARGETS[_name].known + (_finding,))


def model_path(t: Target, models: Path) -> Path:
    return models / t.program


def fetch(t: Target, models: Path, llama_src: Path, venvs: Path) -> None:
    """Put the model file of target `t` into `models` (download or make it) unless it is there."""
    dst = model_path(t, models)
    if dst.exists():
        return
    models.mkdir(parents=True, exist_ok=True)
    if t.source[0] == "hf":
        _, repo, name = t.source
        tmp = models / f".{dst.name}.dl"        # a folder of its own: downloaded data only
        try:
            _run(["hf", "download", repo, name, "--local-dir", str(tmp)])
            (tmp / name).rename(dst)
        finally:
            shutil.rmtree(tmp, ignore_errors=True)
        return
    prog, outtype = MAKE[t.source[1]]
    python = str(venvs / VENVS["torch"] / "bin" / "python")
    hf = models / f".{dst.stem}.hf"
    try:
        _run([python, "-c", prog, str(hf)])
        _run([python, str(llama_src / "convert_hf_to_gguf.py"), str(hf), "--outfile", str(dst),
              "--outtype", outtype], env={"PATH": "/usr/bin:/bin", "PYTHONPATH": str(llama_src / "gguf-py")})
    finally:
        shutil.rmtree(hf, ignore_errors=True)


def _run(argv: list, env: dict | None = None) -> None:
    p = subprocess.run(argv, capture_output=True, text=True, errors="replace", env=env)
    if p.returncode:
        raise RuntimeError(f"{' '.join(argv[:2])[:200]}: exit {p.returncode}: {p.stderr[-800:]}")


def command(t: Target, models: Path, src: Path, venvs: Path) -> list:
    """The command `airlean check` records for target `t`; src: the llama.cpp or whisper.cpp
    checkout of a llama or whisper target."""
    if t.runtime == "llama":
        return ([str(src / "build" / "bin" / "llama-completion"), "-m", str(model_path(t, models))]
                + LLAMA_ARGS + list(t.args))
    if t.runtime == "whisper":
        return ([str(src / "build" / "bin" / "whisper-cli"), "-m", str(model_path(t, models)),
                 "-f", str(src / "samples" / "jfk.wav"), "-t", "1"] + list(t.args))
    return [str(venvs / VENVS[t.runtime] / "bin" / "python"), "-c", t.program]
