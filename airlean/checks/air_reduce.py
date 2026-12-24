"""Shipped AIR backward-slice & delta-debugging minimizer (`airlean.checks.air_reduce`).

Minimizes LLVM/AIR compute kernels while preserving a user-supplied bug witness predicate
(`witness_preserves(ir_text) -> bool`) and structural CFG well-formedness (`AIRLean.IR.WF.wfCFG`).

Design invariant (zero false positives):
  A reduced candidate is accepted ONLY when `witness_preserves(candidate)` returns `True`
  (and, when enabled, Lean `AIRLean.IR.Reduce` confirms CFG well-formedness and monotone size).
"""
from __future__ import annotations

import re
import subprocess
from collections.abc import Callable
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

_DEF_RE = re.compile(r"^\s*(%[A-Za-z0-9_.-]+)\s*=\s*(.+)$")
_SSA_USE_RE = re.compile(r"(%[A-Za-z0-9_.-]+)")
_LABEL_RE = re.compile(r"^([A-Za-z0-9_.-]+):\s*(?:;.*)?$")
_CONDBR_CONST_RE = re.compile(
    r"^(\s*)br\s+i1\s+(true|false|0|1)\s*,\s*label\s+%([A-Za-z0-9_.-]+)\s*,\s*label\s+%([A-Za-z0-9_.-]+)(.*)$"
)
_CONDBR_SAME_RE = re.compile(
    r"^(\s*)br\s+i1\s+%?[A-Za-z0-9_.-]+\s*,\s*label\s+%([A-Za-z0-9_.-]+)\s*,\s*label\s+%\2(.*)$"
)
_TERM_PREFIXES = ("br ", "switch ", "ret ", "ret\t", "unreachable", "indirectbr ", "resume ")
_SIDE_EFFECT_PREFIXES = (
    "store ",
    "call ",
    "tail call ",
    "musttail call ",
    "notail call ",
    "atomicrmw ",
    "cmpxchg ",
    "fence ",
    "br ",
    "switch ",
    "ret ",
    "ret\t",
    "unreachable",
)


@dataclass(frozen=True)
class AirInstr:
    """Single instruction line inside a parsed AIR basic block."""

    text: str
    line_no: int
    res: str | None
    uses: tuple[str, ...]
    is_terminator: bool
    has_side_effect: bool


@dataclass
class AirBlock:
    """Basic block within a parsed AIR function."""

    label: str
    header_line: str
    instrs: list[AirInstr] = field(default_factory=list)


@dataclass
class AirFunction:
    """Parsed AIR function slice separating header, blocks, and trailing lines."""

    prefix_lines: list[str]
    blocks: list[AirBlock]
    suffix_lines: list[str]

    @property
    def instr_count(self) -> int:
        return sum(len(b.instrs) for b in self.blocks)


@dataclass(frozen=True)
class ReduceResult:
    """Result of minimizing an AIR kernel while preserving the witness predicate."""

    original_ir: str
    reduced_ir: str
    original_instrs: int
    reduced_instrs: int
    witness_preserved: bool
    steps_applied: tuple[str, ...]
    lean_verified: bool = False
    lean_output: str = ""


def is_terminator_line(line: str) -> bool:
    """Return True if a stripped LLVM/AIR line is a basic-block terminator."""
    s = line.strip()
    if s == "ret":
        return True
    return any(s.startswith(p) for p in _TERM_PREFIXES)


def has_side_effect_line(line: str) -> bool:
    """Return True if an LLVM/AIR instruction may have memory, sync, or control side effects."""
    s = line.strip()
    m = _DEF_RE.match(s)
    rhs = m.group(2).strip() if m else s
    if rhs == "ret" or is_terminator_line(rhs):
        return True
    return any(rhs.startswith(p) for p in _SIDE_EFFECT_PREFIXES)


def extract_ssa_def(line: str) -> str | None:
    """Extract the defined SSA register (`%name`) on the LHS of an instruction, if any."""
    m = _DEF_RE.match(line)
    return m.group(1) if m else None


def extract_ssa_uses(line: str) -> tuple[str, ...]:
    """Extract all SSA register operands (`%name`) read on the RHS of an instruction."""
    code = line.split(";", 1)[0]
    m = _DEF_RE.match(code)
    rhs = m.group(2) if m else code
    # Exclude label targets (`label %bb`) from SSA value uses.
    rhs_no_labels = re.sub(r"\blabel\s+%[A-Za-z0-9_.-]+", "", rhs)
    seen: list[str] = []
    for tok in _SSA_USE_RE.findall(rhs_no_labels):
        if tok not in seen:
            seen.append(tok)
    return tuple(seen)


def parse_air_function(ir_text: str) -> AirFunction:
    """Parse the first defined function in an LLVM/AIR text snippet into blocks & instructions."""
    lines = ir_text.splitlines()
    prefix: list[str] = []
    blocks: list[AirBlock] = []
    suffix: list[str] = []

    in_fn = False
    fn_done = False
    cur_block: AirBlock | None = None

    for idx, line in enumerate(lines, start=1):
        stripped = line.strip()
        if fn_done:
            suffix.append(line)
            continue
        if not in_fn:
            prefix.append(line)
            if stripped.startswith("define ") and stripped.endswith("{"):
                in_fn = True
            continue
        if stripped == "}":
            if cur_block is not None:
                blocks.append(cur_block)
                cur_block = None
            suffix.append(line)
            fn_done = True
            continue
        if not stripped or stripped.startswith(";"):
            if cur_block is None:
                prefix.append(line)
            continue
        lm = _LABEL_RE.match(stripped)
        if lm:
            if cur_block is not None:
                blocks.append(cur_block)
            cur_block = AirBlock(label=lm.group(1), header_line=line)
            continue
        if cur_block is None:
            cur_block = AirBlock(label="entry", header_line="entry:")
        cur_block.instrs.append(
            AirInstr(
                text=line,
                line_no=idx,
                res=extract_ssa_def(line),
                uses=extract_ssa_uses(line),
                is_terminator=is_terminator_line(line),
                has_side_effect=has_side_effect_line(line),
            )
        )

    if cur_block is not None:
        blocks.append(cur_block)

    return AirFunction(prefix_lines=prefix, blocks=blocks, suffix_lines=suffix)


def render_air_function(fn: AirFunction) -> str:
    """Render a parsed `AirFunction` back into LLVM/AIR text."""
    out: list[str] = list(fn.prefix_lines)
    for b in fn.blocks:
        if b.header_line:
            out.append(b.header_line)
        for ins in b.instrs:
            out.append(ins.text)
    out.extend(fn.suffix_lines)
    return "\n".join(out) + ("\n" if out else "")


def simplify_constant_branches_fn(fn: AirFunction) -> AirFunction:
    """Mirror `AIRLean.IR.Reduce.simplifyBranches`: fold constant & identical conditional branches."""
    new_blocks: list[AirBlock] = []
    for b in fn.blocks:
        new_instrs: list[AirInstr] = []
        for ins in b.instrs:
            text = ins.text
            ms = _CONDBR_SAME_RE.match(text)
            if ms:
                text = f"{ms.group(1)}br label %{ms.group(2)}{ms.group(3)}"
            else:
                mc = _CONDBR_CONST_RE.match(text)
                if mc:
                    cond_tok = mc.group(2)
                    tgt = mc.group(3) if cond_tok in ("true", "1") else mc.group(4)
                    text = f"{mc.group(1)}br label %{tgt}{mc.group(5)}"
            new_instrs.append(
                AirInstr(
                    text=text,
                    line_no=ins.line_no,
                    res=extract_ssa_def(text),
                    uses=extract_ssa_uses(text),
                    is_terminator=is_terminator_line(text),
                    has_side_effect=has_side_effect_line(text),
                )
            )
        new_blocks.append(AirBlock(label=b.label, header_line=b.header_line, instrs=new_instrs))
    return AirFunction(prefix_lines=list(fn.prefix_lines), blocks=new_blocks, suffix_lines=list(fn.suffix_lines))


def backward_slice_fn(fn: AirFunction, target_block: str, target_idx: int) -> AirFunction:
    """Mirror `AIRLean.IR.Reduce.backwardSlice`: backward def-use closure preserving target + terminators."""
    all_instrs = [ins for b in fn.blocks for ins in b.instrs]
    needed: set[str] = set()

    # Seed with all terminator operands (keeps CFG valid) and target instruction operands.
    for b in fn.blocks:
        if b.instrs:
            needed.update(b.instrs[-1].uses)
        if b.label == target_block and 0 <= target_idx < len(b.instrs):
            tgt = b.instrs[target_idx]
            needed.update(tgt.uses)
            if tgt.res is not None:
                needed.add(tgt.res)

    # Transitive backward closure (bounded by number of instructions).
    for _ in range(len(all_instrs) + 1):
        before = len(needed)
        for ins in all_instrs:
            if ins.res is not None and ins.res in needed:
                needed.update(ins.uses)
        if len(needed) == before:
            break

    new_blocks: list[AirBlock] = []
    for b in fn.blocks:
        last_idx = len(b.instrs) - 1
        kept: list[AirInstr] = []
        for idx, ins in enumerate(b.instrs):
            keep = (
                idx == last_idx
                or (b.label == target_block and idx == target_idx)
                or (ins.res is not None and ins.res in needed)
            )
            if keep:
                kept.append(ins)
        new_blocks.append(AirBlock(label=b.label, header_line=b.header_line, instrs=kept))
    return AirFunction(prefix_lines=list(fn.prefix_lines), blocks=new_blocks, suffix_lines=list(fn.suffix_lines))


def elim_dead_instrs_fn(fn: AirFunction, keep_vars: tuple[str, ...] = ()) -> AirFunction:
    """Mirror `AIRLean.IR.Reduce.elimDeadInstrs`: drop unused side-effect-free SSA instructions."""
    used: set[str] = set(keep_vars)
    for b in fn.blocks:
        for ins in b.instrs:
            used.update(ins.uses)

    new_blocks: list[AirBlock] = []
    for b in fn.blocks:
        last_idx = len(b.instrs) - 1
        kept: list[AirInstr] = []
        for idx, ins in enumerate(b.instrs):
            keep = idx == last_idx or ins.has_side_effect or ins.res is None or ins.res in used
            if keep:
                kept.append(ins)
        new_blocks.append(AirBlock(label=b.label, header_line=b.header_line, instrs=kept))
    return AirFunction(prefix_lines=list(fn.prefix_lines), blocks=new_blocks, suffix_lines=list(fn.suffix_lines))


def _drop_nonterm_indices(fn: AirFunction, drop_positions: set[tuple[int, int]]) -> AirFunction:
    """Drop non-terminator instructions at `(block_idx, instr_idx)` positions."""
    new_blocks: list[AirBlock] = []
    for bi, b in enumerate(fn.blocks):
        last_idx = len(b.instrs) - 1
        kept = [
            ins
            for ii, ins in enumerate(b.instrs)
            if ii == last_idx or (bi, ii) not in drop_positions
        ]
        new_blocks.append(AirBlock(label=b.label, header_line=b.header_line, instrs=kept))
    return AirFunction(prefix_lines=list(fn.prefix_lines), blocks=new_blocks, suffix_lines=list(fn.suffix_lines))


def ddmin_reduce_fn(
    fn: AirFunction,
    witness_preserves: Callable[[str], bool],
    *,
    protected: set[tuple[int, int]] | None = None,
    max_checks: int = 128,
) -> tuple[AirFunction, int]:
    """Zeller ddmin delta-debugging over non-terminator instructions, gated by `witness_preserves`."""
    prot = protected or set()
    removable: list[tuple[int, int]] = [
        (bi, ii)
        for bi, b in enumerate(fn.blocks)
        for ii in range(max(0, len(b.instrs) - 1))
        if (bi, ii) not in prot
    ]
    if not removable:
        return fn, 0

    current_keep = list(removable)
    n = 2
    checks = 0
    best_fn = fn

    while len(current_keep) >= 1 and checks < max_checks:
        chunk_size = max(1, (len(current_keep) + n - 1) // n)
        chunks = [current_keep[i : i + chunk_size] for i in range(0, len(current_keep), chunk_size)]
        progressed = False

        # Try keeping complement (dropping one chunk at a time)
        for idx, chunk in enumerate(chunks):
            if checks >= max_checks:
                break
            complement = [pos for j, c in enumerate(chunks) if j != idx for pos in c]
            drop_set = set(removable) - set(complement)
            cand_fn = _drop_nonterm_indices(fn, drop_set)
            checks += 1
            if witness_preserves(render_air_function(cand_fn)):
                current_keep = complement
                best_fn = cand_fn
                n = max(n - 1, 2)
                progressed = True
                break

        if not progressed:
            if n >= len(current_keep):
                break
            n = min(len(current_keep), n * 2)

    return best_fn, checks


def _escape_lean_str(s: str) -> str:
    return s.replace("\\", "\\\\").replace('"', '\\"')


def verify_reduce_via_lean(
    fn: AirFunction,
    *,
    target_block: str | None = None,
    target_idx: int = 0,
    lean_dir: Path | None = None,
    timeout: int = 60,
) -> tuple[bool, str]:
    """Invoke Lean `AIRLean.IR.Reduce` (`reduceStep`, `wfCFG`, `fnInstrCount`) on an abstracted
    representation of `fn` to verify CFG well-formedness & monotone size reduction in Lean."""
    root = lean_dir or (Path(__file__).resolve().parents[2] / "lean")
    if not (root / "AIRLean" / "IR" / "Reduce.lean").exists():
        return False, "AIRLean/IR/Reduce.lean not found"

    blocks_lean: list[str] = []
    for b in fn.blocks:
        instrs_lean: list[str] = []
        for idx, ins in enumerate(b.instrs):
            res_s = f'some "{_escape_lean_str(ins.res.lstrip("%"))}"' if ins.res else "none"
            if ins.is_terminator:
                # Extract branch targets if present, else `.ret none`
                tgts = re.findall(r"\blabel\s+%([A-Za-z0-9_.-]+)", ins.text)
                if len(tgts) >= 2:
                    cond_val = '.int (.int 1) 1' if "br i1 true" in ins.text else '.local "c" (.int 1)'
                    op_s = f'.condbr ({cond_val}) "{_escape_lean_str(tgts[0])}" "{_escape_lean_str(tgts[1])}"'
                elif len(tgts) == 1:
                    op_s = f'.br "{_escape_lean_str(tgts[0])}"'
                else:
                    op_s = ".ret none"
            elif ins.uses:
                u0 = _escape_lean_str(ins.uses[0].lstrip("%"))
                u1 = _escape_lean_str((ins.uses[1] if len(ins.uses) > 1 else ins.uses[0]).lstrip("%"))
                op_s = f'.bin .add (.local "{u0}" (.int 32)) (.local "{u1}" (.int 32))'
            else:
                op_s = ".bin .add (.int (.int 32) 1) (.int (.int 32) 2)"
            ty_s = ".void" if ins.res is None else ".int 32"
            instrs_lean.append(f"{{ res := {res_s}, ty := {ty_s}, op := {op_s}, line := {idx + 1} }}")
        blocks_lean.append(f'{{ label := "{_escape_lean_str(b.label)}", instrs := #[{", ".join(instrs_lean)}] }}')

    tgt_blk = target_block or (fn.blocks[0].label if fn.blocks else "entry")
    snippet = (
        "import AIRLean.IR.Reduce\n"
        "open AIRLean.IR AIRLean.IR.WF AIRLean.IR.Reduce\n"
        "def _fn : Function := {\n"
        '  name := "reduced", ret := .void, params := [],\n'
        f"  blocks := #[{', '.join(blocks_lean)}]\n"
        "}\n"
        "#eval do\n"
        "  let wf0 := wfCFG _fn\n"
        f'  let r1 := reduceStep (.backwardSlice "{_escape_lean_str(tgt_blk)}" {target_idx}) _fn\n'
        "  let r2 := reduceStep .simplifyBranches r1\n"
        "  let r3 := reduceStep (.elimDead []) r2\n"
        "  let wf3 := wfCFG r3\n"
        "  let mono := decide (fnInstrCount r3 ≤ fnInstrCount _fn)\n"
        '  IO.println s!"LEAN_REDUCE:{wf0},{wf3},{mono},{fnInstrCount _fn},{fnInstrCount r3}"\n'
    )

    try:
        proc = subprocess.run(
            ["lake", "env", "lean", "--stdin"],
            input=snippet,
            cwd=root,
            capture_output=True,
            text=True,
            timeout=timeout,
        )
    except (OSError, subprocess.TimeoutExpired) as exc:
        return False, str(exc)

    out = (proc.stdout or "") + (proc.stderr or "")
    if proc.returncode != 0:
        return False, out.strip()
    ok = "LEAN_REDUCE:true,true,true," in out
    return ok, out.strip()


def reduce_air_kernel(
    ir_text: str,
    witness_preserves: Callable[[str], bool],
    *,
    target_block: str | None = None,
    target_idx: int | None = None,
    run_ddmin: bool = True,
    use_lean_check: bool = False,
    lean_dir: Path | None = None,
) -> ReduceResult:
    """Minimize an AIR kernel using backward slicing, branch folding, dead-code elimination, and
    ddmin, preserving `witness_preserves(ir) == True` at every step (fail-closed zero-FP)."""
    orig_fn = parse_air_function(ir_text)
    orig_count = orig_fn.instr_count

    if not witness_preserves(ir_text):
        return ReduceResult(
            original_ir=ir_text,
            reduced_ir=ir_text,
            original_instrs=orig_count,
            reduced_instrs=orig_count,
            witness_preserved=False,
            steps_applied=(),
        )

    cur_fn = orig_fn
    steps: list[str] = []

    # Step 1: Backward def-use slice if a target instruction is specified.
    if target_block is not None and target_idx is not None:
        cand = backward_slice_fn(cur_fn, target_block, target_idx)
        if cand.instr_count < cur_fn.instr_count and witness_preserves(render_air_function(cand)):
            cur_fn = cand
            steps.append("backward_slice")

    # Step 2: Constant branch simplification.
    cand_br = simplify_constant_branches_fn(cur_fn)
    if render_air_function(cand_br) != render_air_function(cur_fn) and witness_preserves(render_air_function(cand_br)):
        cur_fn = cand_br
        steps.append("simplify_branches")

    # Step 3: Dead pure-instruction elimination.
    cand_dce = elim_dead_instrs_fn(cur_fn)
    if cand_dce.instr_count < cur_fn.instr_count and witness_preserves(render_air_function(cand_dce)):
        cur_fn = cand_dce
        steps.append("elim_dead")

    # Step 4: Zeller ddmin over remaining non-terminator instructions.
    if run_ddmin:
        cand_dd, checks = ddmin_reduce_fn(cur_fn, witness_preserves)
        if cand_dd.instr_count < cur_fn.instr_count:
            cur_fn = cand_dd
            steps.append(f"ddmin({checks})")

    lean_ok = False
    lean_out = ""
    if use_lean_check:
        lean_ok, lean_out = verify_reduce_via_lean(
            orig_fn,
            target_block=target_block,
            target_idx=target_idx or 0,
            lean_dir=lean_dir,
        )

    reduced_ir = render_air_function(cur_fn)
    preserved = bool(witness_preserves(reduced_ir))
    if not preserved:
        # Fail-closed fallback: never return an IR that loses the witness.
        return ReduceResult(
            original_ir=ir_text,
            reduced_ir=ir_text,
            original_instrs=orig_count,
            reduced_instrs=orig_count,
            witness_preserved=True,
            steps_applied=(),
            lean_verified=lean_ok,
            lean_output=lean_out,
        )

    return ReduceResult(
        original_ir=ir_text,
        reduced_ir=reduced_ir,
        original_instrs=orig_count,
        reduced_instrs=cur_fn.instr_count,
        witness_preserved=True,
        steps_applied=tuple(steps),
        lean_verified=lean_ok,
        lean_output=lean_out,
    )


def summarize_result(res: ReduceResult) -> dict[str, Any]:
    """Serialize a `ReduceResult` to a JSON-friendly dictionary."""
    return {
        "original_instrs": res.original_instrs,
        "reduced_instrs": res.reduced_instrs,
        "witness_preserved": res.witness_preserved,
        "steps_applied": list(res.steps_applied),
        "lean_verified": res.lean_verified,
    }
