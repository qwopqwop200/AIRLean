# bugdb

One folder per known bug (`<ID>/`, the id used in [BUGS.md](../BUGS.md)) holding that bug's
code-level material: bench cases, fuzz signatures, Lean guard entries, snapshot cases and tests.
`airlean/bugdb.py` loads every folder here, plus the folders of a private root
(`AIRLEAN_PRIVATE_BUGS`, default `upstream/bugdb/`) that holds bugs not yet reported upstream.
Publishing such a bug is moving its folder here; no registry changes.

Bugs added before this folder existed still live inline in their registries.
