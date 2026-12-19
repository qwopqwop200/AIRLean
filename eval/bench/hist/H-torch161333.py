# https://github.com/pytorch/pytorch/pull/161333 : index_copy_ with a non-contiguous (strided) index tensor on MPS must match CPU (PR's test_index_copy)
import itertools
import sys

import torch

torch.manual_seed(0)


def make(shape, contig):
    """Same values on CPU and MPS; the non-contiguous variant is a stride-2 view on both devices."""
    if contig:
        t = torch.randn(shape)
        return t, t.to("mps")
    big = torch.randn(*shape[:-1], 2 * shape[-1])
    return big[..., ::2], big.to("mps")[..., ::2]


bad = []
try:
    num_copy, num_dest = 3, 20
    for dest_contig, src_contig, index_contig in itertools.product([True, False], repeat=3):
        for other in ((), (4, 5)):
            for dim in range(len(other) + 1):
                dshape = other[:dim] + (num_dest,) + other[dim:]
                sshape = other[:dim] + (num_copy,) + other[dim:]
                dest_c, dest_m = make(dshape, dest_contig)
                src_c, src_m = make(sshape, src_contig)
                idx_c = torch.randperm(num_dest, dtype=torch.int64)[:num_copy]
                idx_m = idx_c.to("mps")
                if not index_contig:
                    idx_c = torch.repeat_interleave(idx_c, 2, dim=-1)[..., ::2]
                    idx_m = torch.repeat_interleave(idx_m, 2, dim=-1)[..., ::2]
                ref = dest_c.clone().index_copy_(dim, idx_c, src_c)
                out = dest_m.clone() if dest_contig else dest_m
                out.index_copy_(dim, idx_m, src_m)
                if not torch.equal(out.cpu(), ref):
                    bad.append(f"dest_contig={dest_contig} src_contig={src_contig} index_contig={index_contig} "
                               f"shape={dshape} dim={dim}")
except Exception as e:
    print(f"BUG: exception {type(e).__name__}: {(str(e).strip().splitlines() or [''])[0][:200]}")
    sys.exit(1)
if bad:
    print(f"BUG: index_copy_ wrong on MPS in {len(bad)} cases, e.g. " + "; ".join(bad[:2]))
    sys.exit(1)
print("OK: index_copy_ matches CPU for strided indices")
