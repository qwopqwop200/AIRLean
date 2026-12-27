# Examples

Runnable examples covering recorded MLX, PyTorch MPS, standalone Metal, and bounded specification proofs.

## Built-in zero-dependency demo

Run the compiled Lean 4 native demo (tests a built-in buggy/fixed Metal pair without MLX or PyTorch):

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

[demo.py](demo.py) provides 4 buggy/fixed GPU kernel pairs (8 cases total):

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

## Standalone kernel check & specification proof (`add.metal`, `add.spec`)

[add.metal](add.metal) and [add.spec](add.spec) check and prove `add_u32` directly without a host program:

```bash
airlean prove docs/examples/add.metal docs/examples/add.spec
airlean kernel docs/examples/add.metal --kernel add_u32 --grid 256 --threadgroup 64
```

`airlean prove` proves `add_u32` (`"status":"proved"`, `0` obligations) within the spec bounds.

For CMake, Swift, Rust, and Xcode build integration recipes, see [docs/usage.md](../usage.md).
