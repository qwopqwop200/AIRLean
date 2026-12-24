"""Wave 2A regression tests for extended `KnownBits` transfers and `Symb.Simp` known-bits folding:
- `AIRLean.KnownBits`: `extract`, `concat`, `concatW`, `sext`, `sub`, `mulPow2`, `disjoint_or_eq_add`,
  and `and_redundant_right` / `and_mask_eq_self`;
- `AIRLean.Symb.KnownBits`: `Node.kb` and `Prog.holds_of_knownBits` over `.sub`, `.mul`-by-pow2,
  `.sext`, `.extract`, and `.concat`;
- `AIRLean.Symb.Simp`: disjoint-bit `.or` -> `.add` normalization (unifying `(a << 8) | (b & 0xFF)`
  and `(a << 8) + (b & 0xFF)` via `Poly` + CSE), redundant AND mask elimination
  (`((x & 0xF) & 0xFF) == (x & 0xF)`), and constant folding via `KnownBits.isConst` without SAT.
"""
from __future__ import annotations

import subprocess
from pathlib import Path

import pytest
from conftest import lean_bin

LEAN_DIR = Path(__file__).resolve().parents[2] / "lean"

pytestmark = pytest.mark.lean


def _run_lean_stdin(snippet: str) -> str:
    lean_bin("AIRLean")
    r = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=snippet,
        cwd=LEAN_DIR,
        capture_output=True,
        text=True,
        timeout=300,
    )
    assert r.returncode == 0, r.stdout + "\n" + r.stderr
    return r.stdout


def test_knownbits_extended_transfers_and_prog_holds():
    """Verify `KnownBits` transfer precision for `extract`, `concat`/`concatW`, `sext`, `sub`, and
    `mulPow2`, plus a kernel-checked `Prog.holds_of_knownBits` certificate combining all five."""
    snippet = """
import AIRLean.Overflow.KnownBits
import AIRLean.Symb.KnownBits

open AIRLean AIRLean.KnownBits AIRLean.Symb

#eval do
  -- extract
  let kbShl := KnownBits.shl (KnownBits.top 32) 8
  let kbExt := KnownBits.extract kbShl 4 8
  assert! kbExt.zeroMask == 0x0F#8 && kbExt.oneMask == 0#8
  let kbExtOver := KnownBits.extract (KnownBits.top 8) 4 8
  assert! kbExtOver.zeroMask == 0xF0#8 && kbExtOver.oneMask == 0#8

  -- concat & concatW
  let kbCat := KnownBits.concat (KnownBits.const 0xAB#8) (KnownBits.top 8)
  assert! kbCat.zeroMask == 0x5400#16 && kbCat.oneMask == 0xAB00#16
  let kbCatW := KnownBits.concatW 8 16 (KnownBits.const 0xAB#8) (KnownBits.const 0xCD#8)
  assert! kbCatW.isConst && kbCatW.oneMask == 0xABCD#16

  -- sext (known-0 sign bit, known-1 sign bit, unknown sign bit, 0-width edge case)
  let kbPos8 := KnownBits.and (KnownBits.top 8) (KnownBits.const 0x7F#8)
  let kbSextPos := KnownBits.sext kbPos8 16
  assert! kbSextPos.zeroMask == 0xFF80#16 && kbSextPos.oneMask == 0#16
  let kbNeg8 := KnownBits.or (KnownBits.top 8) (KnownBits.const 0x80#8)
  let kbSextNeg := KnownBits.sext kbNeg8 16
  assert! kbSextNeg.zeroMask == 0#16 && kbSextNeg.oneMask == 0xFF80#16
  let kbSextUnk := KnownBits.sext (KnownBits.top 8) 16
  assert! kbSextUnk.zeroMask == 0#16 && kbSextUnk.oneMask == 0#16
  let kbSextZero := KnownBits.sext (KnownBits.top 0) 8
  assert! kbSextZero.isConst && kbSextZero.oneMask == 0#8

  -- sub
  let kbSub := KnownBits.sub (KnownBits.shl (KnownBits.top 32) 3) (KnownBits.shl (KnownBits.top 32) 3)
  assert! kbSub.zeroMask == 0x7#32 && kbSub.oneMask == 0#32
  let kbSubConst := KnownBits.sub (KnownBits.const 42#8) (KnownBits.const 15#8)
  assert! kbSubConst.isConst && kbSubConst.oneMask == 27#8

  -- mulPow2
  let kbMul := KnownBits.mulPow2 (KnownBits.top 32) 4
  assert! kbMul.zeroMask == 0xF#32 && kbMul.oneMask == 0#32
  let kbMulConst := KnownBits.mulPow2 (KnownBits.const 3#8) 4
  assert! kbMulConst.isConst && kbMulConst.oneMask == 48#8

  IO.println "KB_TRANSFERS_OK"

def pKB : Prog := {
  nodes := #[
    { op := .var, w := 32 },                                          -- 0: x
    { op := .var, w := 32 },                                          -- 1: y
    { op := .var, w := 8 },                                           -- 2: z
    { op := .mul, w := 32, a := .node 0, b := .imm 16 },              -- 3: x * 16 (low 4 bits 0)
    { op := .mul, w := 32, a := .imm 16, b := .node 1 },              -- 4: 16 * y (low 4 bits 0)
    { op := .sub, w := 32, a := .node 3, b := .node 4 },              -- 5: (x * 16) - (16 * y) (low 4 bits 0)
    { op := .and, w := 8, a := .node 2, b := .imm 0x7F },             -- 6: z & 0x7F (sign bit 0)
    { op := .sext, w := 16, aw := 8, a := .node 6 },                  -- 7: sext 16 (z & 0x7F) (top 9 bits 0)
    { op := .extract 0, w := 16, aw := 32, a := .node 5 },            -- 8: low 16 bits of sub (low 4 bits 0)
    { op := .concat, w := 32, aw := 16, a := .node 7, b := .node 8 }, -- 9: top 9 bits 0, low 4 bits 0
    { op := .extract 1, w := 1, aw := 32, a := .node 9 },             -- 10: bit 1 -> known 0
    { op := .extract 31, w := 1, aw := 32, a := .node 9 },            -- 11: bit 31 -> known 0
    { op := .or, w := 1, a := .node 10, b := .node 11 },              -- 12: 0 | 0 -> known 0
    { op := .not, w := 1, a := .node 12 }                             -- 13: ~0 -> known 1
  ]
  goal := .node 13
}

theorem pKB_holds : ∀ env, pKB.holds env :=
  Prog.holds_of_knownBits pKB (by decide) (by decide)

#eval do
  assert! pKB.wf == true
  let gkb := pKB.goal.kb (getKB pKB.knownBits) 1
  assert! gkb.oneMask == 1#1
  IO.println "PROG_KB_OK"
"""
    out = _run_lean_stdin(snippet)
    assert "KB_TRANSFERS_OK" in out, out
    assert "PROG_KB_OK" in out, out


def test_simp_knownbits_disjoint_or_and_redundant_mask():
    """Verify `Symb.Simp` proves disjoint `(a << 8) | (b & 0xFF) == (a << 8) + (b & 0xFF)`,
    associative/commuted variants, power-of-2 mul packing, redundant AND mask elimination
    `((x & 0xF) & 0xFF) == (x & 0xF)`, and known-constant folding purely to `Arg.imm 1`
    without SAT, while refusing to fold unsound overlapping or tighter-mask variants."""
    snippet = """
import AIRLean.Symb.Simp

open AIRLean.Symb

def pDisjOr : Prog := {
  nodes := #[
    { op := .var, w := 32 },                                    -- 0: a
    { op := .var, w := 32 },                                    -- 1: b
    { op := .shl, w := 32, a := .node 0, b := .imm 8 },         -- 2: a << 8
    { op := .and, w := 32, a := .node 1, b := .imm 0xFF },      -- 3: b & 0xFF
    { op := .or,  w := 32, a := .node 2, b := .node 3 },        -- 4: (a << 8) | (b & 0xFF)
    { op := .add, w := 32, a := .node 2, b := .node 3 },        -- 5: (a << 8) + (b & 0xFF)
    { op := .eq,  w := 1, aw := 32, a := .node 4, b := .node 5 } -- 6: eq
  ]
  goal := .node 6
}

def pDisjOrPoly : Prog := {
  nodes := #[
    { op := .var, w := 32 },                                    -- 0: a
    { op := .var, w := 32 },                                    -- 1: b
    { op := .var, w := 32 },                                    -- 2: c
    { op := .shl, w := 32, a := .node 0, b := .imm 8 },         -- 3: a << 8
    { op := .and, w := 32, a := .node 1, b := .imm 0xFF },      -- 4: b & 0xFF
    { op := .or,  w := 32, a := .node 3, b := .node 4 },        -- 5: (a << 8) | (b & 0xFF)
    { op := .add, w := 32, a := .node 5, b := .node 2 },        -- 6: ((a << 8) | (b & 0xFF)) + c
    { op := .add, w := 32, a := .node 2, b := .node 3 },        -- 7: c + (a << 8)
    { op := .add, w := 32, a := .node 4, b := .node 7 },        -- 8: (b & 0xFF) + (c + (a << 8))
    { op := .eq,  w := 1, aw := 32, a := .node 6, b := .node 8 } -- 9: eq
  ]
  goal := .node 9
}

def pDisjMulOr : Prog := {
  nodes := #[
    { op := .var, w := 32 },                                    -- 0: a
    { op := .var, w := 32 },                                    -- 1: b
    { op := .mul, w := 32, a := .node 0, b := .imm 256 },       -- 2: a * 256
    { op := .and, w := 32, a := .node 1, b := .imm 0xFF },      -- 3: b & 0xFF
    { op := .or,  w := 32, a := .node 2, b := .node 3 },        -- 4: (a * 256) | (b & 0xFF)
    { op := .add, w := 32, a := .node 2, b := .node 3 },        -- 5: (a * 256) + (b & 0xFF)
    { op := .eq,  w := 1, aw := 32, a := .node 4, b := .node 5 } -- 6: eq
  ]
  goal := .node 6
}

def pRedundantMask : Prog := {
  nodes := #[
    { op := .var, w := 32 },                                    -- 0: x
    { op := .and, w := 32, a := .node 0, b := .imm 0xF },       -- 1: x & 0xF
    { op := .and, w := 32, a := .node 1, b := .imm 0xFF },      -- 2: (x & 0xF) & 0xFF
    { op := .eq,  w := 1, aw := 32, a := .node 2, b := .node 1 } -- 3: eq
  ]
  goal := .node 3
}

def pConstFoldKB : Prog := {
  nodes := #[
    { op := .var, w := 32 },                                    -- 0: x
    { op := .and, w := 32, a := .node 0, b := .imm 0xF },       -- 1: x & 0xF
    { op := .lshr, w := 32, a := .node 1, b := .imm 4 },        -- 2: (x & 0xF) >> 4 (known 0)
    { op := .eq,  w := 1, aw := 32, a := .node 2, b := .imm 0 } -- 3: eq
  ]
  goal := .node 3
}

def pOverlapOrBad : Prog := {
  nodes := #[
    { op := .var, w := 32 },                                    -- 0: a
    { op := .var, w := 32 },                                    -- 1: b
    { op := .shl, w := 32, a := .node 0, b := .imm 4 },         -- 2: a << 4 (overlaps bits 4..7)
    { op := .and, w := 32, a := .node 1, b := .imm 0xFF },      -- 3: b & 0xFF
    { op := .or,  w := 32, a := .node 2, b := .node 3 },        -- 4: (a << 4) | (b & 0xFF)
    { op := .add, w := 32, a := .node 2, b := .node 3 },        -- 5: (a << 4) + (b & 0xFF)
    { op := .eq,  w := 1, aw := 32, a := .node 4, b := .node 5 } -- 6: eq
  ]
  goal := .node 6
}

def pTighterMaskBad : Prog := {
  nodes := #[
    { op := .var, w := 32 },                                    -- 0: x
    { op := .and, w := 32, a := .node 0, b := .imm 0xFF },      -- 1: x & 0xFF
    { op := .and, w := 32, a := .node 1, b := .imm 0xF },       -- 2: (x & 0xFF) & 0xF
    { op := .eq,  w := 1, aw := 32, a := .node 2, b := .node 1 } -- 3: eq
  ]
  goal := .node 3
}

#eval do
  assert! pDisjOr.wf && pDisjOr.goal.rep pDisjOr.simp.reps == Arg.imm 1
  assert! pDisjOrPoly.wf && pDisjOrPoly.goal.rep pDisjOrPoly.simp.reps == Arg.imm 1
  assert! pDisjMulOr.wf && pDisjMulOr.goal.rep pDisjMulOr.simp.reps == Arg.imm 1
  assert! pRedundantMask.wf && pRedundantMask.goal.rep pRedundantMask.simp.reps == Arg.imm 1
  assert! pConstFoldKB.wf && pConstFoldKB.goal.rep pConstFoldKB.simp.reps == Arg.imm 1
  assert! pOverlapOrBad.wf && pOverlapOrBad.goal.rep pOverlapOrBad.simp.reps != Arg.imm 1
  assert! pTighterMaskBad.wf && pTighterMaskBad.goal.rep pTighterMaskBad.simp.reps != Arg.imm 1
  IO.println "SIMP_KB_OK"
"""
    out = _run_lean_stdin(snippet)
    assert "SIMP_KB_OK" in out, out
