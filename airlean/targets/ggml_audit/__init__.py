"""ggml Metal supports_op audit: ops x dtypes x layouts x sizes that MTL0 `supports_op` accepts,
run crash-isolated on CPU and Metal, classified (crash / abort / wrong output / stray write),
deduplicated and labelled with known-bug signatures. Entry point:
`python -m airlean.targets.ggml audit --src <llama.cpp checkout> --build <build dir>`
(see airlean/targets/ggml_audit/runner.py)."""
