# Examples

Runnable examples for the built-in Lean demo, recorded MLX/PyTorch/Metal workloads, and standalone kernel proofs.

## Built-in zero-dependency demo

Runs a compiled Lean 4 buggy/fixed Metal pair without MLX or PyTorch:

```bash
airlean demo
```

Expected output (exits `0`):

```text
AIRLean Native Demo (100% Lean 4, zero Python)
1. Buggy kernel (`airlean_demo_buggy`): 1 finding(s) [PASS: oob-write DEFINITE proved]
2. Fixed kernel (`airlean_demo_fixed`): 0 finding(s) [PASS: 0 findings]
```

## Recorded framework demos (`demo.py`)

[demo.py](demo.py) ships 4 buggy/fixed GPU kernel pairs (8 cases):

```bash
airlean check -- python docs/examples/demo.py mlx-oob          # DEFINITE oob-read (exit 1)
airlean check -- python docs/examples/demo.py mlx-oob-fixed    # clean (exit 0)
airlean check -- python docs/examples/demo.py mlx-race         # DEFINITE race (exit 1)
airlean check -- python docs/examples/demo.py mlx-race-fixed   # clean (exit 0)
airlean check -- python docs/examples/demo.py torch-oob        # DEFINITE oob-read (exit 1)
airlean check -- python docs/examples/demo.py torch-oob-fixed  # clean (exit 0)
airlean check -- python docs/examples/demo.py metal-oob        # DEFINITE oob-read (needs pyobjc-framework-Metal + numpy)
airlean check -- python docs/examples/demo.py metal-oob-fixed  # clean (exit 0)
```

## Standalone kernel & proof (`add.metal`, `add.spec`)

Check and prove `add_u32` from [add.metal](add.metal) and [add.spec](add.spec) without a host program:

```bash
airlean prove docs/examples/add.metal docs/examples/add.spec
airlean kernel docs/examples/add.metal --kernel add_u32 --grid 256 --threadgroup 64
```

`airlean prove` proves `add_u32` (`"status":"proved"`, `0` obligations) within the spec bounds. For CMake, Swift, Rust, and Xcode recipes, see [docs/usage.md](../usage.md).
