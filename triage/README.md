# Triage repros and archived investigations

This directory holds standalone reproduction scripts and notes for:

1. **Public upstream bugs** listed in [BUGS.md](../BUGS.md) (never unreleased or private bugs;
   see [CONTRIBUTING.md](../CONTRIBUTING.md)).
2. **Archived non-bug / convention / false-positive investigations** kept as regression evidence
   for why AIRLean does not report those cases as bugs:

| Folder | Classification | Summary |
|---|---|---|
| `ggml-tbo-get-set-rows-recorded-failures/` | Not reproduced | Transient GPU command-buffer error; did not reproduce on rerun. |
| `mlx-logsumexp-nan-with-inf/` | Convention | Backend-independent MLX NaN/±inf algorithm choice (shared by CPU). |
| `mlx-nvfp4-cpu-quantize-odd-word-count/` | CPU-stream limit | MLX CPU `quantize` requires `rows * K % 32 == 0` (documented in `ops_mlx_extra.py`). |
| `torch-argmax-subnormal-ftz/` | Fuzzer FP (MPS FTZ) | Subnormal flush-to-zero (`pytorch/pytorch#125051`), not tie-breaking. |
| `torch-conv2d-extremal-winograd-overflow/` | Convention | Extremal near-overflow inputs in Winograd conv2d. |
| `torch-layer_norm-constant-row-eps0/` | Fuzzer FP | Constant rows with `eps=0` (`0/0` ill-posed reference). |
