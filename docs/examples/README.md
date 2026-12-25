# Examples

Minimal runnable examples for AIRLean:

- **[demo.py](demo.py)** — 8 buggy/fixed GPU kernel pairs (MLX OOB, MLX threadgroup race, PyTorch MPS OOB, and standalone PyObjC Metal OOB):
  ```bash
  airlean check -- python docs/examples/demo.py mlx-oob          # DEFINITE oob-read
  airlean check -- python docs/examples/demo.py mlx-oob-fixed    # clean
  airlean check -- python docs/examples/demo.py mlx-race         # DEFINITE tg-race
  airlean check -- python docs/examples/demo.py mlx-race-fixed   # clean
  airlean check -- python docs/examples/demo.py torch-oob        # DEFINITE oob-read
  airlean check -- python docs/examples/demo.py torch-oob-fixed  # clean
  airlean check -- python docs/examples/demo.py metal-oob        # DEFINITE oob-read (needs pyobjc-framework-Metal + numpy)
  airlean check -- python docs/examples/demo.py metal-oob-fixed  # clean
  ```
- **[add.metal](add.metal)** & **[add.spec](add.spec)** — standalone functional-correctness proof example:
  ```bash
  airlean prove docs/examples/add.metal docs/examples/add.spec
  ```

For zero-dependency built-in demos without MLX or PyTorch, run `airlean demo` (and `airlean demo --fixed`).
For CMake/Swift/Rust/Xcode build integration recipes, see [docs/usage.md](../usage.md).
