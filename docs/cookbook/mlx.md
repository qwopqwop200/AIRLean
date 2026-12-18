# Cookbook: MLX

Practical recipes for checking MLX scripts, custom `mx.fast.metal_kernel` kernels, `mx.compile`
graphs, and upstream MLX tests.

## 1. Check an unmodified MLX script

Always pass a non-SIP Python interpreter (uv, Homebrew, conda, or a `.venv` created from one):

```bash
airlean check -- .venv/bin/python train.py
```

For faster iteration on a large model, bound stage B per launch and save JSON + HTML:

```bash
airlean check --quick --json out/mlx.json --format html:out/mlx.html -- .venv/bin/python infer.py
```

## 2. Check custom `mx.fast.metal_kernel` kernels

AIRLean extracts the Metal source text automatically and analyses every threadgroup of your
own kernels (`--threadgroups all` is the default for `your kernel` launches):

```bash
airlean check -- .venv/bin/python examples/mlx_oob.py
airlean check -- .venv/bin/python examples/mlx_race.py
```

Filter to only your custom kernels when running inside a larger MLX model:

```bash
airlean check --kernel 'custom_kernel_*' -- .venv/bin/python model.py
```

## 3. Check `mx.compile` fused kernels

`mx.compile` compiles Metal source at run time; AIRLean captures that source and analyses it
in stage B. To sweep fused elementwise and JIT indexing kernels against a float64 reference:

```bash
.venv/bin/python -m airlean.targets.driver mlx_jit --python .venv/bin/python --chunks 4
```

## 4. Run the upstream MLX test suite with baseline diffing

```bash
.venv/bin/python scripts/upstream_suite.py \
  --suite mlx \
  --test-path /path/to/mlx/python/tests \
  -k test_fft \
  --baseline examples/upstream-suites/baselines/mlx.json
```

See [examples/upstream-suites/README.md](../../examples/upstream-suites/README.md) and
[custom-kernels.md](../custom-kernels.md).
