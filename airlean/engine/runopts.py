"""Options and result of one launch's semantic run (stage B, the access sets, stage D's
reference, the NaN and precision searches). Plain data: no rule or semantics lives here, so the
Python side can pass options to Lean and read its answers without the interpreter, which
is only the tests' reference now (tests/sem_ref)."""
from __future__ import annotations

from airlean.dispatch import DEFINITE

# Other fills of the generated (unrecorded) bytes that every DEFINITE of a launch that read
# such bytes must survive (run_dispatch): all-zero bytes, all-one bytes (-1, NaN) and
# the largest positive value of each element type
FILLS = ("zero", "ones", "max")

# Bound buffers are modelled densely (contents plus one state byte per byte), except a store
# (MTLBuffer span) of SPARSE_FROM bytes or more: it is sparse (class Sparse), its PAGE-byte
# pages filled on first access. A launch whose dense bound buffers and filled sparse pages
# need more than SemOptions.max_buffer_bytes is refused
BUFFER_MAX = 1 << 30
SPARSE_FROM = 256 << 20
PAGE = 1 << 16

# Addresses of the semantic run are (allocation id << PTR_SHIFT) + PTR_CENTER + offset (tests/sem_ref/state.py;
# Lean: Sem/Mem.lean); a null pointer's offset o is the address o + PTR_CENTER in messages
PTR_SHIFT = 40
PTR_CENTER = 1 << 39


class SemOptions:
    """Interpreter options.

    Threadgroup sampling (tg_sample="auto"): grids with at most `max_auto_threadgroups`
    threadgroups run completely. Larger grids run
      1. the "shape" threadgroups (`shape_threadgroups`): every corner of the grid (partial
         edge groups in each dimension), then up to `max_shape_threadgroups` additional groups in
         priority order: those crossing 2^31/2^32/2^16/2^15/2^24, the penultimate and 2D/3D
         midpoint groups, and the power-of-two boundaries (2^j - 1 and 2^j);
      2. `random_threadgroups` seeded random groups;
      3. then more seeded random groups while the extra time stays below
         min(`tg_extra_time`, `tg_extra_factor` x the time spent so far), at most
         `max_extra_threadgroups` (adaptive budget; tg_extra_time=0 disables it).
    They run in that order (Machine.tg_list), and so does tg_sample="all": corners and shape
    groups first, then the rest of the grid, so a time limit cuts the interior, not the
    boundary tiles.
    """

    def __init__(self, strict_memflags=False, report_suspect=True, races=True,
                 max_total_steps=None, max_auto_threadgroups=64, random_threadgroups=4,
                 ftz=None, max_records_per_word=256, time_limit=None,
                 shape_threadgroups=True, max_shape_threadgroups=24, tg_extra_time=5.0,
                 tg_extra_factor=0.5, max_extra_threadgroups=64, exit_before_barrier=True,
                 fills=FILLS, max_buffer_bytes=BUFFER_MAX, tg_threads=None, nax=None,
                 nax_coop_verified=None, nax_conv2d_verified=None):
        self.strict_memflags = strict_memflags
        # report threads that returned while others of their threadgroup still reach a
        # threadgroup_barrier (UB per the Metal spec, completes on Apple GPUs; always SUSPECT).
        # Measured: fires on 0 of 965 MLX test_ops kernels, 2 of 207 PyTorch 2.15 kernels
        self.exit_before_barrier = exit_before_barrier
        self.report_suspect = report_suspect
        self.races = races
        self.max_total_steps = max_total_steps
        self.max_auto_threadgroups = max_auto_threadgroups
        self.random_threadgroups = random_threadgroups
        self.ftz = ftz                      # None: from hardware profile / module compile options
        self.nax = nax                      # None: from hardware profile (True on Apple10+/M6)
        self.nax_coop_verified = nax_coop_verified      # None: from profile when nax is None
        self.nax_conv2d_verified = nax_conv2d_verified  # None: from profile when nax is None
        self.max_records_per_word = max_records_per_word
        self.time_limit = time_limit        # seconds (None = unlimited), setup included
        self.max_buffer_bytes = max_buffer_bytes   # dense bound buffers + filled sparse pages
        self.shape_threadgroups = shape_threadgroups
        self.max_shape_threadgroups = max_shape_threadgroups
        self.tg_extra_time = tg_extra_time
        self.tg_extra_factor = tg_extra_factor
        self.max_extra_threadgroups = max_extra_threadgroups
        # generated-data fills a DEFINITE must survive (run_dispatch); () disables
        self.fills = tuple(fills)
        self.tg_threads = tg_threads


class SemResult:
    def __init__(self):
        self.findings = []
        self.buffers_out = {}
        self.resources_out = {}   # buffer_id -> final bytes of buffers reached only by pointer
        self.threadgroups_run = []
        self.steps = 0
        self.unsupported = None
        self.elapsed = 0.0
        self.notes = []
        self.taint_fallback = 0   # allocation-wide may-write taints (Machine.taint_writes)
        self.cut_threadgroup = None   # the threadgroup the time limit stopped part-way (Machine.run)

    def definite(self):
        return [f for f in self.findings if f.tier == DEFINITE]

    def __repr__(self):
        return (f"SemResult(findings={len(self.findings)}, steps={self.steps}, "
                f"tgs={len(self.threadgroups_run)}, unsupported={self.unsupported!r})")
