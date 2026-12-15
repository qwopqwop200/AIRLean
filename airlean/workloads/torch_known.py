"""PyTorch MPS workloads that exercise hand-written Metal kernels with bugs fixed upstream in
2026 (after torch 2.9.1, which is installed here). As with mlx_known, the code only calls
PyTorch the way the issue/test does; it does not tell the analyser what is wrong.

Whether each kernel already existed in 2.9.1 is not guaranteed; a workload whose kernel is
missing (or dispatched through MPSGraph instead of a hand-written shader) is reported as
"not captured", not as a miss.
"""

PRELUDE = """
import torch
torch.manual_seed(0)
dev = "mps"
def ready(*a):
    torch.mps.synchronize()
"""

WORKLOADS = [
    # 4-byte atomic CAS emulation for 1-byte types on a misaligned view (#195081, #176009)
    ("bool_accumulate_misaligned_view", 195081, """
for offset in (1, 2, 3):
    idx = torch.tensor([1, 3, 3, 6], device=dev)
    base = torch.zeros(8 + offset, dtype=torch.bool, device=dev)
    view = base.narrow(0, offset, 8)
    view.index_add_(0, idx, torch.ones(4, dtype=torch.bool, device=dev)); ready()
    base2 = torch.zeros(8 + offset, dtype=torch.uint8, device=dev)
    base2.narrow(0, offset, 8).scatter_add_(0, idx, torch.ones(4, dtype=torch.uint8, device=dev)); ready()
"""),
    ("index_reduce_misaligned_half", 176009, """
for dt in (torch.half, torch.bfloat16, torch.int16, torch.int8):
    base = torch.ones(17, dtype=dt, device=dev)
    view = base[1:]
    idx = torch.tensor([0, 2, 2, 5], device=dev)
    src = torch.full((4,), 2, dtype=dt, device=dev)
    view.index_reduce_(0, idx, src, "prod"); ready()
"""),
    # fill_ on byte views with misaligned storage offset (#183790)
    ("fill_byte_misaligned_view", 183790, """
for h in range(4):
    for t in range(4):
        a = torch.zeros(64, dtype=torch.int8, device=dev)
        a[h:64 - t].fill_(7); ready()
"""),
    # bitonic sort padding leaks out-of-range indices (#184620)
    ("sort_padding_extremum", 184620, """
cases = [torch.tensor([True, False, True, False, True], device=dev),
         torch.tensor([1, torch.iinfo(torch.int32).max, 2], dtype=torch.int32, device=dev),
         torch.tensor([1.0, float('nan'), 2.0, float('nan'), 3.0], device=dev)]
for c in cases:
    v, i = torch.sort(c); ready()
"""),
    # ctc_loss backward with 2*L+1 > 1024 (#203360)
    ("ctc_loss_long_targets", 203360, """
T, C, N, L = 1100, 5, 1, 520
log_probs = torch.randn(T, N, C).log_softmax(2).to(dev).requires_grad_()
targets = torch.randint(1, C, (N, L), device=dev)
loss = torch.nn.functional.ctc_loss(log_probs, targets, torch.tensor([T]), torch.tensor([L]), reduction='sum')
loss.backward(); ready()
"""),
    # int8 weight-only mm large-M kernel missing barriers (#207900)
    ("int8pack_mm_large_m", 207900, """
M, K, N = 64, 256, 256
x = torch.randn(M, K, device=dev); w = torch.randint(-128, 127, (N, K), dtype=torch.int8, device=dev)
s = torch.rand(N, device=dev); ready()
y = torch._weight_int8pack_mm(x, w, s); ready()
"""),
    # expm1f argument reduction (#202897)
    ("expm1_accuracy", 202897, """
x = torch.linspace(-1, 1, 4097, device=dev)
y = torch.expm1(x); ready()
"""),
]

CONTROLS = [
    ("cumsum", 0, """
x = torch.randn(33, 1031, device=dev); y = torch.cumsum(x, 1); ready()
"""),
    ("index_add_aligned", 0, """
base = torch.zeros(16, device=dev); base.index_add_(0, torch.tensor([1, 3, 3], device=dev), torch.ones(3, device=dev)); ready()
"""),
]


def script(code: str) -> str:
    return PRELUDE + code
