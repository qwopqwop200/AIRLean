"""Hyperparameter sweep generator for small random-weight models (B6).

Builds self-contained PyTorch MPS and MLX tiny-model programs whose layer shapes deliberately
hit GPU tile remainders:

* SIMD-group width remainders (``dim % 32 != 0``, e.g. 31, 33, 63, 65, 95, 97),
* vectorised load remainders (``dim % 4 != 0``, e.g. 13, 17, 19, 37, 45),
* quantization block boundaries (MLX ``nn.quantize`` with ``group_size`` 32/64, ``bits`` 4/8,
  non-power-of-two multiples of ``group_size`` for input dims and non-multiple output/seq dims).

Each generated :class:`SweepSpec` runs with the active Python interpreter (no Hugging Face
download or extra venv required) and converts cleanly to a :class:`airlean.targets.models.Target`.
"""
from __future__ import annotations

import json
import random
from collections.abc import Iterable
from dataclasses import dataclass
from pathlib import Path

from .models import Target

# Tile-boundary pools: SIMD-group (mod 32) and vector-load (mod 4) remainders.
MOD32_REMAINDERS: tuple[int, ...] = (31, 33, 63, 65, 95, 97, 127, 129)
MOD4_REMAINDERS: tuple[int, ...] = (5, 7, 11, 13, 17, 19, 23, 29, 37, 45)
QUANT_GROUP_SIZES: tuple[int, ...] = (32, 64)
QUANT_BITS: tuple[int, ...] = (4, 8)
QUANT_IN_MULTS: tuple[int, ...] = (1, 2, 3)      # 1*gs, 2*gs, 3*gs (odd block count)
BATCH_CHOICES: tuple[int, ...] = (1, 2, 3)
HEAD_DIMS: tuple[int, ...] = (16, 24, 32, 40, 48, 64)

_TORCH_TRANSFORMER = """\
import torch
import torch.nn as nn
import torch.nn.functional as F

torch.manual_seed({seed})
dev = torch.device("mps")
dtype = getattr(torch, {dtype!r})
B, T, H, FFN = {batch}, {seq_len}, {hidden}, {ffn}
NH, NKV, HD, V = {n_heads}, {n_kv_heads}, {head_dim}, {vocab}

class TinyBlock(nn.Module):
    def __init__(self):
        super().__init__()
        self.norm1 = nn.LayerNorm(H)
        self.q = nn.Linear(H, NH * HD, bias=False)
        self.k = nn.Linear(H, NKV * HD, bias=False)
        self.v = nn.Linear(H, NKV * HD, bias=False)
        self.o = nn.Linear(NH * HD, H, bias=False)
        self.norm2 = nn.LayerNorm(H)
        self.w1 = nn.Linear(H, FFN, bias=False)
        self.w2 = nn.Linear(FFN, H, bias=False)

    def forward(self, x):
        h = self.norm1(x)
        q = self.q(h).view(B, T, NH, HD).transpose(1, 2)
        k = self.k(h).view(B, T, NKV, HD).transpose(1, 2)
        v = self.v(h).view(B, T, NKV, HD).transpose(1, 2)
        if NKV != NH:
            rep = NH // NKV
            k = k.repeat_interleave(rep, dim=1)
            v = v.repeat_interleave(rep, dim=1)
        a = F.scaled_dot_product_attention(q, k, v, is_causal=True)
        a = a.transpose(1, 2).contiguous().view(B, T, NH * HD)
        x = x + self.o(a)
        x = x + self.w2(F.silu(self.w1(self.norm2(x))))
        return x

class TinyLM(nn.Module):
    def __init__(self):
        super().__init__()
        self.emb = nn.Embedding(V, H)
        self.blk = TinyBlock()
        self.head = nn.Linear(H, V, bias=False)

    def forward(self, ids):
        return self.head(self.blk(self.emb(ids)))

model = TinyLM().to(device=dev, dtype=dtype)
opt = torch.optim.AdamW(model.parameters(), lr=1e-3, fused=True)
ids = torch.randint(0, V, (B, T), device=dev)
logits = model(ids)
loss = F.cross_entropy(logits.float().reshape(-1, V), ids.reshape(-1))
loss.backward()
opt.step()
opt.zero_grad()
torch.mps.synchronize()
print(round(loss.item(), 4))
"""

_TORCH_CONV = """\
import torch
import torch.nn as nn
import torch.nn.functional as F

torch.manual_seed({seed})
dev = torch.device("mps")
dtype = getattr(torch, {dtype!r})
B, C_IN, C_MID, C_OUT = {batch}, {c_in}, {c_mid}, {c_out}
H, W, L, K = {height}, {width}, {length}, {kernel}

class TinyConvNet(nn.Module):
    def __init__(self):
        super().__init__()
        self.c2d = nn.Conv2d(C_IN, C_MID, kernel_size=K, padding=K // 2)
        self.c1d = nn.Conv1d(C_MID, C_OUT, kernel_size=3, padding=1)
        self.norm = nn.LayerNorm(C_OUT)
        self.fc = nn.Linear(C_OUT, {vocab})

    def forward(self, x2d, x1d):
        y2 = F.silu(self.c2d(x2d)).mean(dim=(2, 3))
        y1 = F.gelu(self.c1d(x1d)).mean(dim=2)
        h = self.norm(y1 + y2[:, :C_OUT] if C_MID >= C_OUT else y1)
        return self.fc(h)

model = TinyConvNet().to(device=dev, dtype=dtype)
x2d = torch.randn(B, C_IN, H, W, device=dev, dtype=dtype)
x1d = torch.randn(B, C_MID, L, device=dev, dtype=dtype)
out = model(x2d, x1d)
loss = out.float().square().mean()
loss.backward()
torch.mps.synchronize()
print(round(loss.item(), 4))
"""

_MLX_QUANT_TRANSFORMER = """\
import mlx.core as mx
import mlx.nn as nn

mx.random.seed({seed})
dtype = getattr(mx, {dtype!r})
B, T, H, FFN = {batch}, {seq_len}, {hidden}, {ffn}
NH, NKV, HD, V = {n_heads}, {n_kv_heads}, {head_dim}, {vocab}
GS, BITS = {group_size}, {bits}

class TinyQuantBlock(nn.Module):
    def __init__(self):
        super().__init__()
        self.norm1 = nn.RMSNorm(H)
        self.q = nn.Linear(H, NH * HD, bias=False)
        self.k = nn.Linear(H, NKV * HD, bias=False)
        self.v = nn.Linear(H, NKV * HD, bias=False)
        self.o = nn.Linear(NH * HD, H, bias=False)
        self.norm2 = nn.RMSNorm(H)
        self.gate = nn.Linear(H, FFN, bias=False)
        self.up = nn.Linear(H, FFN, bias=False)
        self.down = nn.Linear(FFN, H, bias=False)

    def __call__(self, x):
        h = self.norm1(x)
        q = self.q(h).reshape(B, T, NH, HD).transpose(0, 2, 1, 3)
        k = self.k(h).reshape(B, T, NKV, HD).transpose(0, 2, 1, 3)
        v = self.v(h).reshape(B, T, NKV, HD).transpose(0, 2, 1, 3)
        a = mx.fast.scaled_dot_product_attention(q, k, v, scale=HD ** -0.5, mask="causal")
        a = a.transpose(0, 2, 1, 3).reshape(B, T, NH * HD)
        x = x + self.o(a)
        u = self.norm2(x)
        x = x + self.down(nn.silu(self.gate(u)) * self.up(u))
        return x

class TinyQuantLM(nn.Module):
    def __init__(self):
        super().__init__()
        self.emb = nn.Embedding(V, H)
        self.blk = TinyQuantBlock()
        self.head = nn.Linear(H, V, bias=False)

    def __call__(self, ids):
        return self.head(self.blk(self.emb(ids)))

model = TinyQuantLM()
model.set_dtype(dtype)
# Quantize only layers whose input dim is a multiple of group_size so output/FFN/vocab can stay odd.
nn.quantize(
    model,
    group_size=GS,
    bits=BITS,
    class_predicate=lambda _, m: isinstance(m, nn.Linear) and m.weight.shape[1] % GS == 0,
)
ids = mx.random.randint(0, V, (B, T))
logits = model(ids)
mx.eval(logits)
print(logits.shape, round(float(mx.mean(logits.astype(mx.float32)).item()), 4))
"""

_MLX_CONV_MLP = """\
import mlx.core as mx
import mlx.nn as nn

mx.random.seed({seed})
dtype = getattr(mx, {dtype!r})
B, C_IN, C_MID, C_OUT = {batch}, {c_in}, {c_mid}, {c_out}
H, W, L, K = {height}, {width}, {length}, {kernel}

class TinyMLXConv(nn.Module):
    def __init__(self):
        super().__init__()
        self.c2d = nn.Conv2d(C_IN, C_MID, kernel_size=K, padding=K // 2)
        self.c1d = nn.Conv1d(C_MID, C_OUT, kernel_size=3, padding=1)
        self.norm = nn.LayerNorm(C_OUT)
        self.fc = nn.Linear(C_OUT, {vocab})

    def __call__(self, x2d, x1d):
        y2 = nn.silu(self.c2d(x2d)).mean(axis=(1, 2))
        y1 = nn.gelu(self.c1d(x1d)).mean(axis=1)
        h = self.norm(y1 + (y2[:, :C_OUT] if C_MID >= C_OUT else 0))
        return self.fc(h)

model = TinyMLXConv()
model.set_dtype(dtype)
x2d = mx.random.normal((B, H, W, C_IN)).astype(dtype)
x1d = mx.random.normal((B, L, C_MID)).astype(dtype)
out = model(x2d, x1d)
mx.eval(out)
print(out.shape, round(float(mx.mean(out.astype(mx.float32)).item()), 4))
"""


_MLX_VLM_SWEEP = """\
import mlx.core as mx
import mlx.nn as nn

mx.random.seed({seed})
dtype = getattr(mx, {dtype!r})
B, H_IMG, W_IMG, P = {batch}, {img_h}, {img_w}, {patch}
VD, LD, V = {vis_dim}, {lm_dim}, {vocab}
SEQ = {seq_len}

class TinySweepVLM(nn.Module):
    def __init__(self):
        super().__init__()
        self.patch = nn.Conv2d(3, VD, kernel_size=P, stride=P)
        self.vnorm = nn.LayerNorm(VD)
        self.proj = nn.Linear(VD, LD, bias=False)
        self.emb = nn.Embedding(V, LD)
        self.lnorm = nn.RMSNorm(LD)
        self.q = nn.Linear(LD, 64, bias=False)
        self.k = nn.Linear(LD, 32, bias=False)
        self.v = nn.Linear(LD, 32, bias=False)
        self.o = nn.Linear(64, LD, bias=False)
        self.head = nn.Linear(LD, V, bias=False)

    def __call__(self, img, ids):
        vis = self.patch(img)
        b, h, w, c = vis.shape
        vis = self.proj(self.vnorm(vis.reshape(b, h * w, c)))
        x = mx.concatenate([vis, self.emb(ids)], axis=1)
        xn = self.lnorm(x)
        t = xn.shape[1]
        q = self.q(xn).reshape(b, t, 2, 32).transpose(0, 2, 1, 3)
        k = self.k(xn).reshape(b, t, 1, 32).transpose(0, 2, 1, 3)
        v = self.v(xn).reshape(b, t, 1, 32).transpose(0, 2, 1, 3)
        a = mx.fast.scaled_dot_product_attention(q, k, v, scale=32 ** -0.5, mask="causal")
        x = x + self.o(a.transpose(0, 2, 1, 3).reshape(b, t, 64))
        return self.head(x)

model = TinySweepVLM()
model.set_dtype(dtype)
img = mx.random.normal((B, H_IMG, W_IMG, 3)).astype(dtype)
ids = mx.random.randint(0, V, (B, SEQ))
out = model(img, ids)
mx.eval(out)
print(out.shape, round(float(mx.mean(out.astype(mx.float32)).item()), 4))
"""

_MLX_AUDIO_SWEEP = """\
import mlx.core as mx
import mlx.nn as nn

mx.random.seed({seed})
dtype = getattr(mx, {dtype!r})
B, FRAMES, C_IN, C_MID, N_FFT = {batch}, {frames}, {c_in}, {c_mid}, {n_fft}

class TinySweepAudio(nn.Module):
    def __init__(self):
        super().__init__()
        self.enc = nn.Conv1d(C_IN, C_MID, kernel_size=5, padding=2)
        self.norm = nn.LayerNorm(C_MID)
        self.up = nn.ConvTranspose1d(C_MID, C_IN, kernel_size=4, stride=2, padding=1)
        self.proj = nn.Linear(C_IN, N_FFT + 2)

    def __call__(self, mel):
        h = self.norm(nn.silu(self.enc(mel)))
        h = nn.silu(self.up(h))
        sp = self.proj(h).astype(mx.float32)
        nb = N_FFT // 2 + 1
        mag = mx.exp(mx.clip(sp[:, :, :nb], -4.0, 4.0))
        phase = sp[:, :, nb:2 * nb]
        cplx = mag * (mx.cos(phase) + 1j * mx.sin(phase))
        return mx.fft.irfft(cplx, axis=-1)

model = TinySweepAudio()
model.set_dtype(dtype)
mel = mx.random.normal((B, FRAMES, C_IN)).astype(dtype)
wav = model(mel)
mx.eval(wav)
print(wav.shape, round(float(mx.mean(wav).item()), 4))
"""


@dataclass(frozen=True)
class SweepSpec:
    """One generated random-weight model configuration for tile-remainder sweeps."""

    name: str
    runtime: str            # "torch" or "mlx"
    family: str             # "transformer", "conv", "quant_transformer", "conv_mlp"
    dims: dict[str, int]
    dtype: str
    program: str
    group_size: int | None = None
    bits: int | None = None

    def hits_mod32(self) -> bool:
        return any(v % 32 != 0 for v in self.dims.values())

    def hits_mod4(self) -> bool:
        return any(v % 4 != 0 for v in self.dims.values())

    def hits_quant_boundary(self) -> bool:
        if self.group_size is None:
            return False
        return any(v % self.group_size != 0 for v in self.dims.values())

    def as_target(self) -> Target:
        qnote = f", q{self.bits}/g{self.group_size}" if self.group_size else ""
        return Target(
            runtime=self.runtime,
            program=self.program,
            note=f"sweep {self.family} ({self.dtype}{qnote}, {json.dumps(self.dims, sort_keys=True)})",
        )


def _pick_odd_head_config(rng: random.Random, head_dim: int | None = None) -> tuple[int, int, int]:
    """Return (n_heads, n_kv_heads, head_dim) including GQA ratios."""
    hd = head_dim if head_dim is not None else rng.choice(HEAD_DIMS)
    nh, nkv = rng.choice(((3, 1), (4, 2), (5, 1), (6, 2), (6, 3)))
    return nh, nkv, hd


def make_torch_transformer(name: str, rng: random.Random, *, dtype: str | None = None) -> SweepSpec:
    dt = dtype or rng.choice(("float32", "float16", "bfloat16"))
    nh, nkv, hd = _pick_odd_head_config(rng)
    dims = {
        "batch": rng.choice(BATCH_CHOICES),
        "seq_len": rng.choice(MOD32_REMAINDERS[:4] + MOD4_REMAINDERS[:6]),
        "hidden": rng.choice(MOD32_REMAINDERS[:4] + MOD4_REMAINDERS[4:]),
        "ffn": rng.choice(MOD32_REMAINDERS + MOD4_REMAINDERS[5:]),
        "n_heads": nh,
        "n_kv_heads": nkv,
        "head_dim": hd,
        "vocab": rng.choice((65, 97, 131, 257, 319)),
    }
    prog = _TORCH_TRANSFORMER.format(seed=rng.randint(0, 10_000), dtype=dt, **dims)
    return SweepSpec(name=name, runtime="torch", family="transformer", dims=dims, dtype=dt, program=prog)


def make_torch_conv(name: str, rng: random.Random, *, dtype: str | None = None) -> SweepSpec:
    dt = dtype or rng.choice(("float32", "float16", "bfloat16"))
    c_mid = rng.choice(MOD32_REMAINDERS[:4])
    c_out = rng.choice(tuple(v for v in MOD4_REMAINDERS if v <= c_mid) or (17,))
    dims = {
        "batch": rng.choice(BATCH_CHOICES),
        "c_in": rng.choice(MOD4_REMAINDERS[:6]),
        "c_mid": c_mid,
        "c_out": c_out,
        "height": rng.choice(MOD4_REMAINDERS[2:7]),
        "width": rng.choice(MOD4_REMAINDERS[2:7]),
        "length": rng.choice(MOD32_REMAINDERS[:4] + MOD4_REMAINDERS[4:]),
        "kernel": rng.choice((3, 5)),
        "vocab": rng.choice((33, 65, 97)),
    }
    prog = _TORCH_CONV.format(seed=rng.randint(0, 10_000), dtype=dt, **dims)
    return SweepSpec(name=name, runtime="torch", family="conv", dims=dims, dtype=dt, program=prog)


def make_mlx_quant_transformer(
    name: str,
    rng: random.Random,
    *,
    group_size: int | None = None,
    bits: int | None = None,
    dtype: str | None = None,
) -> SweepSpec:
    gs = group_size or rng.choice(QUANT_GROUP_SIZES)
    b = bits or rng.choice(QUANT_BITS)
    dt = dtype or rng.choice(("float16", "bfloat16", "float32"))
    hidden = gs * rng.choice(QUANT_IN_MULTS)
    # Keep head_dim standard (32 or 64) for MLX fast SDPA while hitting odd seq/ffn/vocab/batch.
    nh, nkv, hd = _pick_odd_head_config(rng, head_dim=rng.choice((32, 64)))
    dims = {
        "batch": rng.choice(BATCH_CHOICES),
        "seq_len": rng.choice(MOD32_REMAINDERS[:4] + MOD4_REMAINDERS[3:]),
        "hidden": hidden,
        "ffn": rng.choice(MOD32_REMAINDERS + (gs + 1, gs + 3, 2 * gs - 1)),
        "n_heads": nh,
        "n_kv_heads": nkv,
        "head_dim": hd,
        "vocab": rng.choice((65, 97, 129, 193, 257)),
    }
    prog = _MLX_QUANT_TRANSFORMER.format(
        seed=rng.randint(0, 10_000), dtype=dt, group_size=gs, bits=b, **dims,
    )
    return SweepSpec(
        name=name,
        runtime="mlx",
        family="quant_transformer",
        dims=dims,
        dtype=dt,
        program=prog,
        group_size=gs,
        bits=b,
    )


def make_mlx_conv_mlp(name: str, rng: random.Random, *, dtype: str | None = None) -> SweepSpec:
    dt = dtype or rng.choice(("float32", "float16", "bfloat16"))
    c_mid = rng.choice(MOD32_REMAINDERS[:4])
    c_out = rng.choice(tuple(v for v in MOD4_REMAINDERS if v <= c_mid) or (17,))
    dims = {
        "batch": rng.choice(BATCH_CHOICES),
        "c_in": rng.choice(MOD4_REMAINDERS[:6]),
        "c_mid": c_mid,
        "c_out": c_out,
        "height": rng.choice(MOD4_REMAINDERS[2:7]),
        "width": rng.choice(MOD4_REMAINDERS[2:7]),
        "length": rng.choice(MOD32_REMAINDERS[:4] + MOD4_REMAINDERS[4:]),
        "kernel": rng.choice((3, 5)),
        "vocab": rng.choice((33, 65, 97)),
    }
    prog = _MLX_CONV_MLP.format(seed=rng.randint(0, 10_000), dtype=dt, **dims)
    return SweepSpec(name=name, runtime="mlx", family="conv_mlp", dims=dims, dtype=dt, program=prog)


def make_mlx_vlm(name: str, rng: random.Random, *, dtype: str | None = None) -> SweepSpec:
    dt = dtype or rng.choice(("float16", "bfloat16"))
    patch = rng.choice((3, 4))
    dims = {
        "batch": rng.choice(BATCH_CHOICES),
        "img_h": patch * rng.choice((5, 7, 9)),
        "img_w": patch * rng.choice((5, 7, 9)),
        "patch": patch,
        "vis_dim": rng.choice(MOD32_REMAINDERS[:4]),
        "lm_dim": rng.choice(MOD32_REMAINDERS[:4] + MOD4_REMAINDERS[4:]),
        "seq_len": rng.choice(MOD4_REMAINDERS[:6]),
        "vocab": rng.choice((65, 97, 131, 193)),
    }
    prog = _MLX_VLM_SWEEP.format(seed=rng.randint(0, 10_000), dtype=dt, **dims)
    return SweepSpec(name=name, runtime="mlx", family="vlm", dims=dims, dtype=dt, program=prog)


def make_mlx_audio(name: str, rng: random.Random, *, dtype: str | None = None) -> SweepSpec:
    dt = dtype or rng.choice(("float16", "bfloat16"))
    dims = {
        "batch": rng.choice(BATCH_CHOICES),
        "frames": rng.choice(MOD32_REMAINDERS[:4] + MOD4_REMAINDERS[3:]),
        "c_in": rng.choice(MOD4_REMAINDERS[3:8]),
        "c_mid": rng.choice(MOD32_REMAINDERS[:4]),
        "n_fft": rng.choice((32, 64)),
    }
    prog = _MLX_AUDIO_SWEEP.format(seed=rng.randint(0, 10_000), dtype=dt, **dims)
    return SweepSpec(name=name, runtime="mlx", family="audio", dims=dims, dtype=dt, program=prog)


def generate_sweep(
    count: int = 8,
    *,
    seed: int = 0,
    runtimes: Iterable[str] = ("torch", "mlx"),
    dtypes: Iterable[str] | None = None,
    include_multimodal: bool = False,
) -> list[SweepSpec]:
    """Generate ``count`` deterministic random-weight models covering tile remainders.

    Cycles across the available model families so even small sweeps (e.g. ``count=4``)
    hit ``mod 32``, ``mod 4``, and quantization block boundaries on both runtimes.
    Pass ``dtypes=("float16", "bfloat16")`` for half-precision sweeps and
    ``include_multimodal=True`` to include MLX VLM and Kokoro-style audio models.
    """
    rts = tuple(runtimes)
    bad = [r for r in rts if r not in ("torch", "mlx")]
    if bad:
        raise ValueError(f"unsupported sweep runtime(s): {bad}")
    dt_pool = tuple(dtypes) if dtypes is not None else None
    makers = []
    if "torch" in rts:
        makers.extend([make_torch_transformer, make_torch_conv])
    if "mlx" in rts:
        makers.extend([make_mlx_quant_transformer, make_mlx_conv_mlp])
        if include_multimodal:
            makers.extend([make_mlx_vlm, make_mlx_audio])
    if not makers or count <= 0:
        return []

    rng = random.Random(seed)
    specs: list[SweepSpec] = []
    for i in range(count):
        maker = makers[i % len(makers)]
        dt = dt_pool[i % len(dt_pool)] if dt_pool else None
        specs.append(maker(f"sweep_{seed}_{i:02d}_{maker.__name__.removeprefix('make_')}", rng, dtype=dt))
    return specs


def generate_half_precision_sweep(
    count: int = 8,
    *,
    seed: int = 0,
    runtimes: Iterable[str] = ("torch", "mlx"),
    include_multimodal: bool = True,
) -> list[SweepSpec]:
    """Convenience helper generating strictly `float16` and `bfloat16` random-weight sweep targets."""
    return generate_sweep(
        count,
        seed=seed,
        runtimes=runtimes,
        dtypes=("float16", "bfloat16"),
        include_multimodal=include_multimodal,
    )


def recorded_shapes(recording: Path) -> set[tuple[str, tuple[int, ...], tuple[int, ...]]]:
    """Return ``(kernel, grid, threads_per_threadgroup)`` tuples seen in a recording."""
    from .. import recording as rec

    shapes: set[tuple[str, tuple[int, ...], tuple[int, ...]]] = set()
    for d in rec.iter_dispatches(recording):
        shapes.add((d.kernel, tuple(d.grid), tuple(d.threads_per_threadgroup)))
    return shapes
