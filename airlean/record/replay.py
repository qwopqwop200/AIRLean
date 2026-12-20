"""Replay recorded dispatches on the GPU and compare with what the library itself produced.

Oracle: the buffer contents when the dispatch's command buffer completed (record(after=True)),
for buffers no later recorded dispatch in the same command buffer binds (oracle_buffers).

Inputs: the encode-time snapshot when `data_valid`; with chain=True, a buffer whose snapshot
is invalid because an earlier *recorded* dispatch of the same command buffer bound it takes the
bytes our own replay of that earlier dispatch produced ('match-chained'), with the blit copies
and fills recorded between them applied (or the buffer forgotten when they cannot be). CPU
writes between encodes are not modelled. Chaining needs the events file and never crosses a
missing `seq` or event line (a gap in the recording, airlean.record.reader.gaps).

Relation to airlean.gpu.check (stage A), which has its own chained replay: this module is the
recorder's self-test -- it answers "does replaying a recording reproduce the bytes the library
produced?" against the completed-command-buffer oracle, and it refuses to run a dispatch whose
inputs cannot be reconstructed (and forgets everything that dispatch writes), so a 'match' is
never built on guessed data. gpucheck instead always runs the dispatch (to get validation-layer
reports even with partial inputs), tracks exactness only per dispatch, adds validation and
nondeterminism runs, and deduplicates by launch signature. The two loops share run_on_gpu and
the (command_buffer, buffer_id) state model; their policies differ on purpose, so both stay.
"""
from __future__ import annotations

from dataclasses import dataclass, field

from airlean.dispatch import Dispatch
from airlean.gpu.check import Chained, blits_before, chain_to
from airlean.record.recorder import oracle_buffers, runnable


@dataclass
class ReplayOutcome:
    key: tuple    # Dispatch.key()
    kernel: str
    status: str   # 'match' | 'match-chained' | 'mismatch' | 'no-oracle' | 'not-replayable' |
                  # 'unsupported' | GpuResult.status ('error', 'timeout', 'validation')
    compared: list = field(default_factory=list)    # buffer indices compared
    mismatched: dict = field(default_factory=dict)  # index -> number of differing bytes
    chained: list = field(default_factory=list)     # indices fed from earlier replays
    error: str = ""

    @property
    def seq(self) -> int:
        return self.key[2]


def replay_and_compare(dispatches: list[Dispatch], after: dict, *, chain: bool = True,
                       isolate: bool = False, timeout_s: float = 30,
                       events: dict | None = None) -> list[ReplayOutcome]:
    """events: the recording's ordering trace (hazard.load_traces); None: nothing is chained."""
    from airlean.gpu.runner import run_on_gpu  # at call time, so a patched runner is never kept
    oracle = oracle_buffers(dispatches, after)
    state: dict = {}   # (pid, epoch, command_buffer, buffer_id) -> gpucheck.Chained
    before = blits_before(events) if chain else {}
    res = []
    prev = None
    for d in sorted(dispatches, key=lambda x: x.key()):
        chain_to(state, d, prev, before, events)
        prev = d.key()
        inputs, chained, ok = {}, [], runnable(d)
        for r in d.resources:   # pointer-only buffers: whole allocation, keyed by buffer_id
            if r.exact():
                continue
            st = state.get((d.pid, d.epoch, d.command_buffer, r.buffer_id))
            v = st.read(r.offset, r.offset + r.length) if st is not None else None
            if v is None:
                ok = False
                break
            inputs[r.buffer_id] = v
            chained.append(r.buffer_id)
        for b in d.buffers if ok else []:
            if b.exact():
                continue
            st = state.get((d.pid, d.epoch, d.command_buffer, b.buffer_id))
            v = st.read(b.offset, b.offset + b.length) if st is not None else None
            if v is None:
                ok = False
                break
            inputs[b.index] = v
            chained.append(b.index)
        if not ok:
            for b in d.buffers:   # whatever it wrote is now unknown
                state.pop((d.pid, d.epoch, d.command_buffer, b.buffer_id), None)
            res.append(ReplayOutcome(d.key(), d.kernel, "not-replayable"))
            continue
        if "(unsupported)" in d.origin:   # e.g. pipelines with linked visible functions (MPS)
            for b in d.buffers:
                state.pop((d.pid, d.epoch, d.command_buffer, b.buffer_id), None)
            res.append(ReplayOutcome(d.key(), d.kernel, "unsupported",
                                     error=" ".join(w for w in d.origin.split() if "(unsupported)" in w)))
            continue
        r = run_on_gpu(d, isolate=isolate, timeout_s=timeout_s, inputs=inputs)
        if r.status != "ok":
            for b in d.buffers:
                state.pop((d.pid, d.epoch, d.command_buffer, b.buffer_id), None)
            res.append(ReplayOutcome(d.key(), d.kernel, r.status, error=r.error[:500]))
            continue
        for b in d.buffers:   # (resources are assumed read-only: not tracked)
            key = (d.pid, d.epoch, d.command_buffer, b.buffer_id)
            size = max(b.alloc_length or 0, b.offset + b.length)
            st, new = state.get(key), False
            if st is None or len(st.data) < size:
                st, new = Chained(size), True
                state[key] = st
            if not st.write(b.offset, r.buffers_out[b.index]):
                del state[key]
            elif (new and b.offset > 0 and b.data_before is not None
                  and len(b.data_before) == b.offset and b.data_valid):   # bytes below the offset
                st.write(0, b.data_before)
        exp = oracle.get(d.key(), {})
        if not exp:
            res.append(ReplayOutcome(d.key(), d.kernel, "no-oracle", chained=chained))
            continue
        mism = {}
        for idx, want in exp.items():
            got = r.buffers_out.get(idx, b"")
            n = min(len(got), len(want))
            diff = sum(1 for i in range(n) if got[i] != want[i]) + abs(len(got) - len(want))
            if diff:
                mism[idx] = diff
        status = "mismatch" if mism else ("match-chained" if chained else "match")
        res.append(ReplayOutcome(d.key(), d.kernel, status, compared=sorted(exp),
                                 mismatched=mism, chained=chained))
    return res
