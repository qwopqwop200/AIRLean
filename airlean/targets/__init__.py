"""Per-target workload generators and drivers.

Case-list modules (`inductor`: PyTorch Inductor on MPS, `mlx_jit`: MLX JIT kernels) define a
list of cases and a `main()` that runs one chunk of them in the current process (the process
that gets recorded), checking every result against a float64 CPU reference and writing one JSON
line per case. `airlean.targets.driver` records the chunks
of `inductor` and `mlx_jit` under the recorder, analyses the recorded dispatches with both
stages and writes the results to `out/targets/<target>/`:

    python -m airlean.targets.driver inductor --python out/venvs/torch215/bin/python --chunks 8
    python -m airlean.targets.driver mlx_jit  --python out/venvs/mlx0325/bin/python --chunks 4

`ggml` records llama.cpp runs and runs the ggml Metal supports_op audit (`ggml_audit/`);
`sdcpp` reuses `ggml` for stable-diffusion.cpp diffusion kernels (conv, GROUP_NORM, UPSCALE);
`executorch` records and analyses ExecuTorch Metal tests (`run_metal_test.sh`) reusing the Inductor target utilities;
`candle` discovers and records Rust `candle` Metal test/harness binaries (`cargo test --no-run` or `--bin`);
`tinygrad` runs tinygrad Metal/CPU elementwise, reduction, and in-place assign workloads via `driver`;
`ollama_mlx` records and analyses Ollama's `mlxrunner` binary / Go tests, focusing stage B on its custom Metal kernels;
`openmm` records and analyses OpenMM Metal (`openmm-metal`) Python MD workloads and `TestMetal*` binaries (atomics-focused);
`cubecl` discovers and records Rust CubeCL/Burn Metal test binaries (`cargo test --features metal`);
`webgpu` compiles/records WebGPU compute shaders (`wgpu`/Naga, Dawn/Tint, ONNX Runtime WebGPU EP) on Metal;
`mlx_swift` builds and records native `mlx-swift` SwiftPM/Xcode Metal compute targets;
`slang` compiles and analyses Slang (`slangc -target metal`) compute kernels on Metal;
`moltenvk` translates SPIR-V/GLSL via `spirv-cross --msl` and records MoltenVK compute executables on Metal;
`mnn` discovers and records Alibaba MNN Metal (`-DMNN_METAL=ON`) test and benchmark binaries;
`core_ai` records and analyses Core AI / custom Apple Silicon Metal kernel harnesses, separating custom kernels from Apple framework dispatches;
`mojo_max` provides local-only AIR capture for user-installed Mojo/MAX Metal workloads (no proprietary compiler artifacts are bundled);
`models` defines the model-level targets (including fp16/bf16 and MLX VLM/audio) that scripts/model_targets.py checks;
`mlx_multimodal` records and analyses MLX vision-language (`mlx-vlm`) and audio/Kokoro (`mlx-audio`) workloads.
"""
