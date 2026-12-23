# Examples

Runnable custom-kernel pairs for `airlean check` / `airlean demo` and formal verification specs
for `airlean prove`.

## Buggy and fixed kernel pairs

Each buggy program has a fixed twin (`*_fixed.py`) and an `.expected` file listing the lines
`airlean check` must print (checked by [tests/targets/test_examples.py](../tests/targets/test_examples.py);
` ... ` matches variable spans such as AIR line numbers).

| Buggy | Fixed | Bug class & framework |
|---|---|---|
| [mlx_oob.py](mlx_oob.py) ([.expected](mlx_oob.expected)) | [mlx_oob_fixed.py](mlx_oob_fixed.py) ([.expected](mlx_oob_fixed.expected)) | Out-of-bounds read in a custom `mx.fast.metal_kernel` forward-difference kernel |
| [mlx_race.py](mlx_race.py) ([.expected](mlx_race.expected)) | [mlx_race_fixed.py](mlx_race_fixed.py) ([.expected](mlx_race_fixed.expected)) | Missing `threadgroup_barrier` data race on threadgroup memory in `mx.fast.metal_kernel` |
| [torch_oob.py](torch_oob.py) ([.expected](torch_oob.expected)) | [torch_oob_fixed.py](torch_oob_fixed.py) ([.expected](torch_oob_fixed.expected)) | Out-of-bounds read in a custom `torch.mps.compile_shader` kernel |

Run the guided demo (runs [mlx_oob.py](mlx_oob.py), or [torch_oob.py](torch_oob.py) when PyTorch
is installed without MLX, or the bundled PyObjC Metal fallback `airlean/examples/metal_oob.py`
when neither is installed):

```bash
airlean demo
```

Check any example directly (from a source checkout, using the interpreter in your venv;
macOS `/usr/bin/python3` cannot be recorded; from an installed wheel use `airlean demo` or run
your own script):

```bash
.venv/bin/airlean check -- .venv/bin/python examples/mlx_oob.py          # exits 1 (reports CONFIRMED / DEFINITE)
.venv/bin/airlean check -- .venv/bin/python examples/mlx_oob_fixed.py    # exits 0 (no findings)
.venv/bin/airlean check -- .venv/bin/python examples/mlx_race.py         # exits 1 (reports DEFINITE race)
.venv/bin/airlean check -- .venv/bin/python examples/mlx_race_fixed.py   # exits 0 (no findings)
.venv/bin/airlean check -- .venv/bin/python examples/torch_oob.py        # exits 1 (reports CONFIRMED / DEFINITE)
.venv/bin/airlean check -- .venv/bin/python examples/torch_oob_fixed.py  # exits 0 (no findings)
```

See [docs/custom-kernels.md](../docs/custom-kernels.md) for checking your own custom Metal kernels.

## Proof examples (`prove/`)

Complete `.metal` kernels and `.spec` specifications for `airlean prove`
(see [docs/analyses.md#prove-mode-airlean-prove](../docs/analyses.md#prove-mode-airlean-prove)):

| Kernel | Spec | Expected | Description |
|---|---|---|---|
| [prove/add.metal](prove/add.metal) | [prove/add.spec](prove/add.spec) | `PROVED` | Bounds-checked wrapping `u32` vector addition |
| [prove/axpy.metal](prove/axpy.metal) | [prove/axpy.spec](prove/axpy.spec) | `PROVED` | Bit-exact IEEE `f32` fused multiply-add (`fma`) |
| [prove/bits.metal](prove/bits.metal) | [prove/bits.spec](prove/bits.spec) | `PROVED` | Bitwise hash using shifts, rotates, and multiplies |
| [prove/gather.metal](prove/gather.metal) | [prove/gather.spec](prove/gather.spec) | `PROVED` | Bounds-checked gather from an index buffer |
| [prove/gather.metal](prove/gather.metal) | [prove/gather_unchecked.spec](prove/gather_unchecked.spec) | `REFUTED` | Unchecked gather reading past `src` |
| [prove/index.metal](prove/index.metal) | [prove/index_shift.spec](prove/index_shift.spec) | `PROVED` | Gather via shifted signed 32-bit index into an offset pointer |
| [prove/index.metal](prove/index.metal) | [prove/index_shift_wide.spec](prove/index_shift_wide.spec) | `REFUTED` | Shifted signed index exceeding a shorter buffer |
| [prove/index.metal](prove/index.metal) | [prove/index_u16.spec](prove/index_u16.spec) | `PROVED` | Gather via zero-extended 16-bit (`ushort`) index |
| [prove/reduce.metal](prove/reduce.metal) | [prove/reduce.spec](prove/reduce.spec) | `PROVED` | Threadgroup tree reduction with barriers and signed-overflow bounds |
| [prove/reduce.metal](prove/reduce.metal) | [prove/reduce_groups.spec](prove/reduce_groups.spec) | `PROVED` | Multi-threadgroup reduction (4 threadgroups of 32) |
| [prove/reduce.metal](prove/reduce.metal) | [prove/reduce_short.spec](prove/reduce_short.spec) | `REFUTED` | Reduction loop stopping one step early |
| [prove/scan.metal](prove/scan.metal) | [prove/scan.spec](prove/scan.spec) | `PROVED` | Threadgroup prefix scan with dynamic threadgroup memory |
| [prove/scatter.metal](prove/scatter.metal) | [prove/scatter.spec](prove/scatter.spec) | `REFUTED` | Unchecked scatter storing past `out` (caught by concrete runs) |

Run any pair with `airlean prove`:

```bash
airlean prove examples/prove/reduce.metal examples/prove/reduce.spec
airlean prove examples/prove/reduce.metal examples/prove/reduce_short.spec
```

## Multi-file shader project (`airlean kernel --spec`)

[examples/shader_project/stencil.metal](shader_project/stencil.metal) includes a local header
([include/tile_math.h](shader_project/include/tile_math.h)) and uses `-D`, function constants,
and threadgroup memory through JSON launch-spec files:

```bash
airlean kernel --spec examples/shader_project/launch_bug.json --no-gpu
airlean kernel --spec examples/shader_project/launch_fixed.json --no-gpu
```

## GitHub Action examples

- **In-repo composite action ([`action.yml`](../action.yml), [docs/ci.md](../docs/ci.md))**: drop-in `uses: qwopqwop200/AIRLean@v1` step for `airlean record` + `airlean analyze` + SARIF 2.1.0 upload and GitHub annotations.
- **Standalone PR-mode action ([qwopqwop200/airlean-action](https://github.com/qwopqwop200/airlean-action))**: adds `kernel`, `pytest`, and `osv` modes plus baseline caching (`uses: qwopqwop200/airlean-action@main`, see [examples/airlean-pr.yml](https://github.com/qwopqwop200/airlean-action/blob/main/examples/airlean-pr.yml)).

## Native project recipes (`native/`)

Examples for CMake/`ctest` + `.metallib` build phase ([native/cmake_metal/](native/cmake_metal/)),
SwiftPM ([native/swift_metal/](native/swift_metal/)), Rust `cargo test`
([native/cargo_metal/](native/cargo_metal/)), and Xcode Run Script build phases
([native/xcode_build_phase.sh](native/xcode_build_phase.sh)). See
[native/README.md](native/README.md) and
[docs/custom-kernels.md](../docs/custom-kernels.md#native-project-recipes).

## Upstream test suite recipes (`upstream-suites/`)

One-command recipes and starter baselines for MLX, PyTorch `test_mps.py`, and llama.cpp
`test-backend-ops` ([upstream-suites/README.md](upstream-suites/README.md)).
