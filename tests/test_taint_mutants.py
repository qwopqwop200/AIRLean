"""Every taint mutant of tests/taint_mutants.py makes the taint tests fail."""
from __future__ import annotations

import pytest

import taint_mutants as T


def test_every_mutant_patches_an_existing_site():
    from sem_ref.compile import FnCompiler
    from sem_ref.machine import Machine
    names = ("c_add c_fadd c_fneg c_icmp c_fcmp c_select c_zext c_sext c_trunc c_bitcast "
             "c_ptrtoint c_inttoptr c_fptosi c_fptoui c_sitofp c_uitofp c_fpext c_fptrunc "
             "c_getelementptr c_load c_extractelement c_insertelement c_shufflevector "
             "c_extractvalue c_insertvalue c_call make_jump edge").split()
    assert [n for n in names if not hasattr(FnCompiler, n)] == []
    assert [n for n in ("make_store", "do_ret", "do_call", "branch_shadow", "taint_region",
                        "taint_line_writes") if not hasattr(Machine, n)] == []
    import sem_ref.machine as m
    assert callable(m._multi_fill)


@pytest.mark.slow
def test_no_mutant_survives():
    assert T.survivors(list(T.MUTANTS)) == []
