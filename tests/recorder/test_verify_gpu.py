"""The former Python re-check of certificates (tests/verify_ref.py) on recordings of real Metal
programs."""
import pytest
import verify_ref
from test_gpu_snapshots import _rec

from airlean.engine import verify
from airlean.hazard.bindings import untaint

pytestmark = pytest.mark.gpu


def test_verify_reads_the_inputs_analyze_gave_the_interpreter():
    """analyze_dispatches first makes GPU copies read "unordered" valid where no unordered
    dispatch may write them (hazard.bindings.untaint); the interpreter then runs on exact
    inputs and the certificate records them as "snapshot". verify must read the same bytes:
    without that step the binding is not exact, the re-run gets tainted bytes and a DEFINITE
    finding whose address depends on them would come back REFUTED although it is right."""
    body = '''
x, y, z = buf(1), buf(0), buf(0)
cb = q.commandBuffer()
enc = cb.computeCommandEncoderWithDispatchType_(Metal.MTLDispatchTypeConcurrent)
launch(cb, "put", x, v=7, enc=enc)
enc.memoryBarrierWithScope_(Metal.MTLBarrierScopeBuffers)
launch(cb, "inc", x, enc=enc)
enc.memoryBarrierWithScope_(Metal.MTLBarrierScopeBuffers)
launch(cb, "copy", x, y, enc=enc)
launch(cb, "copy", x, z, enc=enc)
enc.endEncoding()
cb.commit()
cb.waitUntilCompleted()
'''
    ds, out = _rec("verify_unordered", body)
    d = ds[2]
    assert not d.buffer(0).exact()
    assert untaint(ds, out) == 2       # what analyze_dispatches does
    assert d.buffer(0).exact()                                  # the interpreter's input
    cert = {"dispatch": {"pid": d.pid, "epoch": d.epoch, "seq": d.seq}}
    got, bare, full = verify_ref._load(cert, out)
    assert got.buffer(0).exact() and verify.input_hashes(got) == verify.input_hashes(d)
    again = full(next(x for x in bare if x.key() == d.key()))  # the bare list is left as read
    assert "unordered" in again.buffer(0).extra and not again.buffer(0).exact()
