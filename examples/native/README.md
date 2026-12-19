# Native project examples

Runnable templates accompanying [docs/custom-kernels.md](../../docs/custom-kernels.md#native-project-recipes):

- [cmake_metal/](cmake_metal/): CMake + `ctest` + `.metallib` build phase (`CMakeLists.txt`, `kernel.metal`, `main.mm`)
- [swift_metal/](swift_metal/): Swift Package Manager executable dispatching a Metal compute kernel (`Package.swift`, `Sources/MetalCheck/main.swift`)
- [cargo_metal/](cargo_metal/): Rust `cargo test` Metal test recipe (`Cargo.toml`, `src/lib.rs`)
- [xcode_build_phase.sh](xcode_build_phase.sh): Xcode Run Script build phase for checking a compiled `.metallib` with `airlean kernel`
