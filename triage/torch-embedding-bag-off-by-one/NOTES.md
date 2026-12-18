# embedding_bag off-by-one bounds check

Classification: KNOWN, UNFIXED (PyTorch 2.15.0 and main). Fix PR pytorch/pytorch#189973 (also duplicate #190183) was closed as stale, not merged.

Found by: manual reading of EmbeddingBag.metal while triaging a SUSPECT same-value race (benign) from the spatial-op hunt; not detected by the tool itself (the row past the tensor is inside the MTLBuffer, so neither shader validation nor the interpreter flags it).

Evidence: repro.py — index 37 for a 37-row weight returns the row after the tensor (1000.0) with no error; index 38 raises; CPU raises for 37. 2.9.1 has no MPS embedding_bag.

Tool follow-up (implemented): logical tensor extents from host-side shapes are now modelled, and
stage B catches K1 automatically as `sem oob-tensor` (`DEFINITE`, see `BUGS.md` / `airlean/bench.py`).
