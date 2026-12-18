# Cookbook: llama.cpp and ggml

Practical recipes for checking `test-backend-ops` (or `llama-completion`), long-running
`llama-server` requests, and diffusion kernels (`stable-diffusion.cpp`).

## 1. Check `test-backend-ops` or `llama-completion`

Build llama.cpp with `-DGGML_METAL=ON` (local builds are ad-hoc signed and directly
recordable; if a release binary uses hardened runtime, add `--resign-copy`):

```bash
airlean check --quick -- out/build/llama.cpp-b13115/build/bin/test-backend-ops test -b MTL0 -o GROUP_NORM
# Or a single prompt with llama-completion:
airlean check --quick -- out/build/llama.cpp-b13115/build/bin/llama-completion -m model.gguf -p "Hello" -n 8
```

For baseline comparison across releases:

```bash
.venv/bin/python scripts/upstream_suite.py \
  --suite llama-tbo \
  --bin out/build/llama.cpp-b13115/build/bin \
  --ops GROUP_NORM,UPSCALE \
  --baseline examples/upstream-suites/baselines/llama-tbo.json
```

## 2. Record a single request of a long-running `llama-server`

Use `airlean env` to start the server under the recorder and `airlean rec rotate PID` to
bracket a single HTTP request without stopping the server:

```bash
eval "$(airlean env --out out/recordings/server.jsonl)"
out/build/llama.cpp-b13115/build/bin/llama-server -m model.gguf -ngl 99 --port 8080 &
PID=$!

# Start a fresh segment for request 1
airlean rec rotate "$PID" --recording out/recordings/server.jsonl --to out/recordings/req1.jsonl
curl -s http://127.0.0.1:8080/completion -d '{"prompt":"Hello","n_predict":8}' >/dev/null
# Close req1.jsonl cleanly while server keeps running
airlean rec rotate "$PID" --recording out/recordings/server.jsonl --to out/recordings/idle.jsonl

airlean analyze out/recordings/req1.jsonl
```

## 3. Run the ggml `supports_op` audit and diffusion op suite

```bash
.venv/bin/python -m airlean.targets.ggml audit --src out/build/llama.cpp-b13115 --ops MUL_MAT,DIAG
.venv/bin/python -m airlean.targets.sdcpp --runs sd_conv,sd_group_norm,sd_upscale --max-per-kernel 2
```

See [usage.md](../usage.md#airlean-record--airlean-analyze).
