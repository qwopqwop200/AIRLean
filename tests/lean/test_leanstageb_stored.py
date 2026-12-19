"""The Lean finder on pointers stored in memory (argument buffers, setBytes blobs: resources
and pointer fixups) and on views of one MTLBuffer (two bindings, logical lengths, sparse
stores): the tests of tests/sem/test_sem_pointers.py, test_sem_sparse.py and the alias tests of
test_sem_ir.py run here with every launch also given to the Lean engine, which must decide it
with the interpreter's findings, messages and details included. Needs `lake` (marker lean)."""
from __future__ import annotations

import pytest
import test_sem_ir
import test_sem_pointers
import test_sem_sparse
from air_ref import air_file
from test_leanstageb import _view
from test_sem_ir import (  # noqa: F401 - run here with both engines
    test_nan_stored_through_one_view_is_seen_through_an_alias,
    test_taint_written_through_one_view_is_seen_through_an_alias,
)
from test_sem_pointers import (  # noqa: F401
    ll,
    test_buffer_bound_to_nil_is_a_null_pointer,
    test_bytes_after_the_window_are_unknown,
    test_bytes_inside_the_window_are_exact,
    test_fixup_in_a_byte_buffer_is_applied_but_tainted,
    test_fixup_in_numeric_data_is_not_applied,
    test_index_read_through_a_raw_address_is_exact,
    test_indexing_through_a_resolved_pointer_is_still_checked,
    test_pointer_into_a_buffer_not_made_resident,
    test_pointer_into_the_middle_of_a_buffer,
    test_pointer_that_leaves_its_array_and_comes_back,
    test_pointer_to_a_bound_buffer_shares_its_allocation,
    test_raw_pointer_into_a_recorded_binding_is_translated,
    test_resolved_pointers_are_followed,
    test_unknown_target_contents_make_it_suspect,
    test_unresolved_pointer_is_never_definite,
    test_window_of_another_binding_of_the_same_buffer_stays_exact,
)
from test_sem_sparse import (  # noqa: F401
    test_sparse_findings_equal_dense,
    test_wrapped_offset_past_2_31_in_a_5_gib_buffer,
)

from airlean.lean import stageb as leanstageb

pytestmark = [pytest.mark.lean, pytest.mark.toolchain]


@pytest.fixture(autouse=True)
def both_engines(monkeypatch):
    leanstageb.ready()
    seen = []

    def check(run):
        def both(m, d, **kw):
            want = run(m, d, **kw)
            got = leanstageb.run_dispatch(air_file(m), d, **kw)
            assert not (got.unsupported or "").startswith(leanstageb.NOT_TAKEN), got.unsupported
            assert _view(got) == _view(want)
            seen.append(got)
            return want
        return both

    for mod in (test_sem_pointers, test_sem_sparse):
        monkeypatch.setattr(mod, "run_dispatch", check(mod.run_dispatch))
    from sem_ref import run_dispatch as ref_run_dispatch
    monkeypatch.setattr(test_sem_ir, "_exec", check(ref_run_dispatch))
    yield
    assert seen, "no launch ran"


def test_huge_pointer_target_is_not_materialised_by_either(ll):  # noqa: F811
    """test_sem_pointers' test with a target over the interpreter's RESOURCE_MAX itself (Lean's
    setup has its own limit, `Rec.Case.resourceMax`, which a patch of the interpreter's does not
    reach): neither engine makes it an allocation, its pointers are unresolved."""
    from sem_ref import machine

    from airlean.dispatch import SUSPECT
    d = test_sem_pointers._dispatch("ptr_gather_bytes", list(range(test_sem_pointers.N)))
    src = next(r for r in d.resources if r.buffer_id == "src")
    src.alloc_length, src.data, src.data_valid = machine.RESOURCE_MAX + 1, None, False
    r = test_sem_pointers._run(ll, d)
    assert {f.kind for f in r.findings} == {"unresolved-pointer"}
    assert all(f.tier == SUSPECT for f in r.findings)
