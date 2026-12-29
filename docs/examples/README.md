# Examples

Runnable examples for the built-in Lean 4 demo and recorded MLX/PyTorch/Metal workloads.

## Built-in Lean 4 demo

Runs a built-in Lean 4 demo (no Python target required) over a buggy/fixed Metal pair.

```bash
airlean demo
```

Reports `oob-write` at `DEFINITE` on `airlean_demo_buggy`, `0` findings on `airlean_demo_fixed`, and exits `0`.

## Recorded framework demos (`demo.py`)

[demo.py](demo.py) ships 4 buggy/fixed GPU kernel pairs (8 cases).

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

For MLX/PyTorch/`llama.cpp`, SwiftPM, Xcode, standalone `airlean kernel`, `airlean metallib-audit`, and `airlean fuzz` recipes, see [docs/usage.md](../usage.md).
