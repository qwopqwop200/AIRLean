# Cookbook: Custom Metal shaders and native projects

Practical recipes for standalone `.metal` / `.metallib` development, live watch mode, and
native CMake, SwiftPM, Xcode, and Rust projects.

## 1. Check one `.metal` file or multi-file shader project

Use `airlean kernel` with explicit flags or a reusable JSON launch-spec (`--spec`):

```bash
airlean kernel examples/shader_project/stencil.metal \
  -I examples/shader_project/include \
  -D STENCIL_RADIUS=2 \
  --kernel stencil_1d \
  --grid 64 --threadgroup 32 \
  --buf inp=64:float32:arange --buf out=64:float32:0 --buf n=1:uint32:64 \
  --fc 0=bool:false --tgmem 0=128

# Or via launch spec (launch_fixed.json uses --fc 0=bool:true):
airlean kernel --spec examples/shader_project/launch_bug.json
```

## 2. Live edit-save-check loop (`--watch`)

Re-run automatically whenever the `.metal` file, any local `#include "..."` header, or `--spec`
changes, printing only added (`+`) or resolved (`-`) findings:

```bash
airlean kernel --spec examples/shader_project/launch_bug.json --watch
```

## 3. Diff two shader revisions

```bash
airlean kernel --spec launch_v1.json --json v1.json
airlean kernel --spec launch_v2.json --json v2.json
airlean diff v1.json v2.json
```

## 4. Native build systems and signed `.app` bundles

- **CMake / `ctest`**, **SwiftPM**, **Xcode**, **Cargo**, and **`.metallib` build phases**:
  see [native-projects.md](../native-projects.md) and [examples/native/](../../examples/native/).
- **Hardened-runtime binaries and `.app` bundles**: pass `--resign-copy` to `airlean record`
  or `airlean check` to record a temporary ad-hoc re-signed copy without modifying the original
  app.

See [custom-kernels.md](../custom-kernels.md) and [prove.md](../prove.md).
