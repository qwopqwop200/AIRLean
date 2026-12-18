# Cookbook: PyTorch MPS

Practical recipes for checking PyTorch MPS workloads, `torch.mps.compile_shader`,
`torch.compile` (Inductor), and upstream `test_mps.py`.

## 1. Check an unmodified PyTorch MPS script

```bash
airlean check -- .venv/bin/python train_mps.py
```

AIRLean attaches a lightweight Python hook (`airlean/record/pyhook/`) that records:

- Tensor storage extents on `aten` ops so reads past a tensor inside a rounded-up `MTLBuffer`
  are detected (`oob-tensor`), and
- Python call sites (`FILE:LINE`, `aten` op, and `nn.Module` path).

If a workload's behaviour changes under the PyTorch dispatch mode, pass `--no-torch-mode` to
disable tensor extents and call-site hooks while keeping Metal recording active.

## 2. Check custom `torch.mps.compile_shader` kernels

```bash
airlean check -- .venv/bin/python examples/torch_oob.py
```

For faster feedback on custom kernels without analysing Apple's MPSGraph kernels:

```bash
airlean check --kernel 'my_kernel*' -- .venv/bin/python model.py
```

## 3. Check `torch.compile` / Inductor on MPS

Inductor generates Metal kernels at run time (`generated_kernel_0`, `generated_kernel_1`, …).
Use the Inductor driver to sweep shapes across reductions, pointwise chains, and FlexAttention:

```bash
.venv/bin/python -m airlean.targets.driver inductor --python .venv/bin/python --chunks 8
```

## 4. Run upstream PyTorch `test_mps.py` with baseline diffing

```bash
.venv/bin/python scripts/upstream_suite.py \
  --suite torch-mps \
  --test-path /path/to/pytorch/test/test_mps.py \
  -k test_add \
  --baseline examples/upstream-suites/baselines/torch-mps.json
```

See [usage.md](../usage.md) and [custom-kernels.md](../custom-kernels.md).
