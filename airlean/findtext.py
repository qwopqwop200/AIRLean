"""The texts of stage B's finding messages that the Lean finder's (airlean/leanstageb.py) and the
tests' reference interpreter (tests/sem_ref) share, so both write the same message for the same finding. Plain
text: no rule lives here."""
from __future__ import annotations

# the calls the interpreter handles as tensor operations (`tensorops`; Lean: `Sem.Tensor.prefixes`)
TENSOR_PREFIXES = ("__tensorops_impl_matmul2d_op_", "__tensorops_impl_convolution2d_op_",
                   "__tensorops_impl_conv2d_cooperative_destination_",
                   "air.get_descriptor_size_tensor", "air.init_strided_private_tensor",
                   "air.get_extent_private_tensor", "air.get_stride_private_tensor",
                   "air.get_stride_bytes_private_tensor", "air.is_null_private_tensor",
                   "air.slice_private_tensor_private_tensor",
                   "air.get_data_pointer_private_tensor", "air.load_private_tensor",
                   "air.store_private_tensor", "air.pack.f.pn", "air.unpack.f.pn")

# garbage times an exact zero (`state.mul_shadow`)
ZERO_NOTE = ("; it is multiplied by an exact zero, so it can change the result only if it is "
             "inf or NaN (or by the sign of a zero)")

# race templates and notes (`Machine._race`): {what} and {name} are filled in
HB_WEAK = ("{what} on {name}: ordered only by synchronisation the Metal memory model does not "
           "guarantee for device memory (atomics or fences without device scope / mem_device, "
           "threadgroup_barrier as a fence, or LLVM fences)")
UNUSED_READ_NOTE = ("; SUSPECT: the value this read returned reached no observable use (a store "
                    "to device memory, an address, a branch or a divisor), so in this run the "
                    "race cannot change any output")
SYNC_TAINT_NOTE = ("; a barrier, fence or atomic on a branch that depends on unknown input data "
                   "ran or not, and with other data it may order these accesses")
SAME_AREAD = (" (identical values in this run, but an atomic returned a value from shared "
              "memory: another schedule may give other values)")
WW_FULL = (" (the recorded writers' last values agree, but more threads wrote the word than "
           "max_records_per_word keeps: the others were not compared)")


def same_sg_msg(divergent: bool) -> str:
    """C3: convergent vs divergent same-simdgroup conflicts (a race template); `divergent`: the
    two lines are in different arms of a branch (`Machine.divergent_lines`)."""
    if divergent:
        return ("{what} in the same simdgroup without simdgroup_barrier, in different "
                "arms of a divergent branch: the GPU runs the two arms one after the other "
                "in an order its compiler chooses (MEASURED on M4: reader side first), "
                "which can differ from the interpreter's sequential order")
    return ("{what} in the same simdgroup without simdgroup_barrier (relies on lock-step "
            "execution; convergent accesses: MEASURED never stale on Apple M4, 0 of 5.2e8)")


def texture_oob(name: str, size, mips: int, slices: int, what: str, coord, sl, lod) -> str:
    """A `what` ("read" / "write") of the texture `name` (width, height, depth `size`, `mips` mip
    levels, `slices` array slices) out of range at `coord`, slice `sl`, mip level `lod`."""
    ext = tuple(max(1, s >> lod) for s in size)
    msg = (f"texture {what} of {name} out of range: coordinate {list(coord)} (size "
           f"{list(ext[:len(coord)])})")
    if lod:
        msg += f", mip level {lod} of {mips}"
    if sl:
        msg += f", slice {sl} of {slices}"
    return msg + ("; defined since MSL 2.2 (the write is ignored)" if what == "write" else
                  "; defined since MSL 2.2 (the read returns 0)")
