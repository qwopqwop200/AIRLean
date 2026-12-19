"""Proven non-termination (tests/sem_ref/loops.py) on handwritten AIR."""
from __future__ import annotations

import numpy as np

from test_sem_ir import kinds, run

# for (i = gid; i < 4; i += in[0]) out[i] = in[i];
STRIDE = """entry:
  %sp = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 0
  %stride = load i32, i32 addrspace(1)* %sp, align 4
  br label %loop
loop:
  %i = phi i32 [%gid, %entry], [%i1, %loop]
  %q = getelementptr inbounds i32, i32 addrspace(1)* %in, i32 %i
  %x = load i32, i32 addrspace(1)* %q, align 4
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %i
  store i32 %x, i32 addrspace(1)* %p, align 4
  %i1 = add i32 %i, %stride
  %c = icmp ult i32 %i1, 4
  br i1 %c, label %loop, label %done
done:
  ret void"""

# while (out[0] == 0) {} -- out is written by the kernel: the loop may see another thread's store
POLL = """entry:
  br label %loop
loop:
  %x = load i32, i32 addrspace(1)* %out, align 4
  %c = icmp eq i32 %x, 0
  br i1 %c, label %loop, label %done
done:
  %p = getelementptr inbounds i32, i32 addrspace(1)* %out, i32 %gid
  store i32 1, i32 addrspace(1)* %p, align 4
  ret void"""

# for (j = 0;; j = (j + 1) & 1023) if (j == 1000) out[j] = 1; -- out holds 4 ints
LATE_OOB = """entry:
  br label %loop
loop:
  %j = phi i32 [0, %entry], [%j1, %next]
  %c = icmp eq i32 %j, 1000
  br i1 %c, label %bad, label %next
bad:
  %p = getelementptr i32, i32 addrspace(1)* %out, i32 %j
  store i32 1, i32 addrspace(1)* %p, align 4
  br label %next
next:
  %j0 = add i32 %j, 1
  %j1 = and i32 %j0, 1023
  br label %loop"""


def test_zero_stride_is_a_proven_infinite_loop():
    r = run(STRIDE, inp=np.array([0, 1, 2, 3], np.int32), max_steps_per_thread=2000)
    assert kinds(r) == ["infinite-loop"]
    f = r.findings[0]
    assert f.details["rule"] == "infinite-loop" and f.details["period"] == 1


def test_grid_stride_terminates():
    assert run(STRIDE, inp=np.array([4, 1, 2, 3], np.int32), max_steps_per_thread=2000).findings == []


def test_stride_from_generated_data_is_not_proven():
    r = run(STRIDE, inp=False, max_steps_per_thread=2000)
    assert "infinite-loop" not in kinds(r) + kinds(r, "suspect")


def test_poll_of_written_memory_stays_suspect():
    r = run(POLL, max_steps_per_thread=2000)
    assert kinds(r) == [] and kinds(r, "suspect") == ["nonterminating"]


def test_oob_write_during_the_proof_blocks_it():
    """The step budget runs out before j reaches 1000; the cycle detection runs on and makes
    the out-of-bounds write (on the GPU it may land in memory the loop reads)."""
    r = run(LATE_OOB, max_steps_per_thread=2000)
    assert kinds(r) == ["oob-write"] and kinds(r, "suspect") == ["nonterminating"]
