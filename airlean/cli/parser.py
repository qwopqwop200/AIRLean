"""Argument parser, option validators, typo suggestions, and shell completions for `airlean.cli`."""
from __future__ import annotations

import argparse
import re
import sys

from ..dispatch import CONFIRMED, DEFINITE, SUSPECT
from ..errors import FAIL_ON, UsageError


def _cli():
    from . import __name__ as _pkg
    return sys.modules[_pkg]


def _rec_parser(sub) -> None:
    rc = sub.add_parser("rec", allow_abbrev=False, description="describe, check, rotate, pack, or unpack a recording (docs/recording-format.md)")
    rsub = rc.add_subparsers(dest="rec_cmd", required=True, metavar="ACTION")
    for name, htxt, desc in (
        ("info", "summarise a recording's metadata, dispatches, and kernels",
         "what a recording holds: format, size, processes, dispatches, kernels, "
         "snapshot validity, libraries, notes"),
        ("validate", "validate every file and line of a recording",
         "check every line of every file of a recording; exit 0 valid, "
         "4 corrupt, 3 incomplete (lines or processes missing)"),
    ):
        q = rsub.add_parser(name, allow_abbrev=False, help=htxt, description=desc)
        q.add_argument("input", metavar="REC.jsonl")
        q.set_defaults(fn=_cli().cmd_rec)
    rot = rsub.add_parser("rotate", allow_abbrev=False, help="rotate a running recorded server's output file via SIGUSR1",
                          description="trigger mtlrec_rotate in a running recorded server via SIGUSR1 "
                                      "(captures one request interval without stopping the server)")
    rot.add_argument("pid", type=int, metavar="PID", help="PID of the recorded server process")
    rot.add_argument("--recording", metavar="BASE.jsonl",
                     help="the server's initial MTLREC_OUT path (required with --to)")
    rot.add_argument("--to", metavar="NEXT.jsonl",
                     help="path for the next recording segment (default: auto-numbered BASE.segN.jsonl)")
    rot.set_defaults(fn=_cli().cmd_rec)

    pk = rsub.add_parser("pack", allow_abbrev=False, help="pack a recording into a portable, redacted .tar.gz archive",
                         description="pack a recording and its metallibs into a portable, "
                                     "path-redacted .tar.gz archive for `analyze --untrusted`")
    pk.add_argument("input", metavar="REC.jsonl")
    pk.add_argument("--out", metavar="PACK.tar.gz",
                    help="output archive path (default: REC.jsonl.pack.tar.gz)")
    pk.add_argument("--redact-weights", action="store_true",
                    help="strip buffer snapshots of at least --weight-min-bytes and mark them inexact")
    pk.add_argument("--weight-min-bytes", type=_count, default=65536, metavar="BYTES",
                    help="minimum buffer size redacted by --redact-weights (default: 65536)")
    pk.set_defaults(fn=_cli().cmd_rec)

    upk = rsub.add_parser("unpack", allow_abbrev=False, help="safely extract a packed recording archive",
                          description="safely extract a packed recording archive")
    upk.add_argument("archive", metavar="PACK.tar.gz")
    upk.add_argument("--out", required=True, metavar="DIR", help="destination folder")
    upk.set_defaults(fn=_cli().cmd_rec)




# --------------------------------------------------------------------------- parser

def _common(p):
    p.add_argument("--no-gpu", action="store_true", help="skip stage A (GPU validation replay)")
    p.add_argument("--no-sem", action="store_true", help="skip stage B (the Lean evaluator)")
    p.add_argument("--repeats", type=_count, default=3, metavar="N",
                   help="identical GPU replays used to detect nondeterminism (default 3; 0 = off)")
    p.add_argument("--workers", type=_count, default=8, metavar="N",
                   help="parallel stage B processes (default 8)")


def _incremental(p):
    p.add_argument("--no-cache", action="store_true",
                   help="analyse every launch again instead of using the result cache "
                        "(docs/usage.md#result-cache)")
    p.add_argument("--changed-since", metavar="REF",
                   help="analyse only launches of kernels whose code is not in the baseline REF: a "
                        "findings document or a git commit `check` ran at (docs/usage.md#pr-mode)")
    p.add_argument("--new-since", metavar="REF",
                   help="report findings that are in the baseline REF (same fingerprint and tier) as "
                        "suppressed: they do not count for the exit status")


def _stage_opts(p):
    p.add_argument("--symbolic", action="store_true",
                   help="also run the symbolic all-threads stage (airlean.symb) on launches "
                        "stage B did not run whole; needs `leaneval` (airlean setup --lean) "
                        "and CaDiCaL (from the wheel, elan toolchain, AIRLEAN_CADICAL, or PATH)")
    p.add_argument("--no-hazard", action="store_true",
                   help="skip the inter-dispatch checks (airlean.hazard: dispatch-race, launch "
                        "limits, failed command buffers)")
    p.add_argument("--triage", action="store_true",
                   help="auto-triage SUSPECT findings (promote with exact inputs / GPU "
                        "validation, drop benign races)")
    p.add_argument("--apple-air", action="store_true",
                   help="also disassemble and analyse Apple code (metallibs under /System/); "
                        "its findings stay SUSPECT")


def _time_opts(p):
    p.add_argument("--sem-time-limit", type=_seconds, metavar="S",
                   help="stage B time limit per launch signature (default 60; 10 with --quick)")
    p.add_argument("--budget", type=parse_duration, metavar="DURATION",
                   help="whole-run wall-clock budget (e.g. 30s, 10m, 1h); prioritises changed code "
                        "and cached truncated launches, marks unreached launches 'not analysed: budget'")
    p.add_argument("--max-per-kernel", type=_count, metavar="N",
                   help="run stage B on at most N launch signatures per kernel: the first, the last and "
                        "evenly spaced ones between (default: all; 2 with --quick)")
    p.add_argument("--threadgroups", choices=("all", "auto"),
                   help="all: every threadgroup, boundary tiles first, until the time limit; auto: "
                        "corners, shape boundaries and a sample (default: all for your own kernels, "
                        "auto for the others)")
    p.add_argument("--quick", action="store_true",
                   help="a faster, partial run: --sem-time-limit 10 --max-per-kernel 2 unless given, "
                        "and disables the default stage D sample")


def _filter_opts(p):
    p.add_argument("--kernel", action="append", dest="kernels", metavar="GLOB",
                   help="validate and report only launches of kernels matching GLOB (repeatable); "
                        "chaining and the inter-dispatch checks still see every launch")
    p.add_argument("--skip-kernel", action="append", dest="skip_kernels", metavar="GLOB",
                   help="leave out launches of kernels matching GLOB (repeatable)")
    p.add_argument("--after-mark", metavar="LABEL",
                   help="only launches after mtlrec_mark(LABEL), in the process that set it")
    p.add_argument("--before-mark", metavar="LABEL",
                   help="only launches before mtlrec_mark(LABEL), in the process that set it")


def _preview(p):
    p.add_argument("--preview", action="store_true",
                   help="let new checkers that are still in preview report above SUSPECT "
                        "(docs/findings.md, Preview gate)")


def _diffexec_opts(p):
    p.add_argument("--diffexec", action="store_true",
                   help="also run stage D on up to --diffexec-max launches: compare the GPU result "
                        "with the AIR interpreter's on launches with exact inputs (finds "
                        "compiler/driver miscompiles)")
    p.add_argument("--no-diffexec", action="store_true",
                   help="disable the default budget-limited stage D sample on risk-ordered launches "
                        "(bfloat conversions, SIMD-group ops, emulated 64-bit ops)")
    p.add_argument("--diffexec-max", type=_count, default=50, metavar="N",
                   help="launches compared by stage D with --diffexec (one per kernel and code; default 50)")
    p.add_argument("--diffexec-time-limit", type=_seconds, default=60.0, metavar="S",
                   help="interpreter time limit per launch in stage D")


def _count(s: str) -> int:
    x = int(s)
    if x < 0:
        raise argparse.ArgumentTypeError(f"{s} is not a count (0 or more)")
    return x


def _pos_int(s: str) -> int:
    x = int(s)
    if x < 1:
        raise argparse.ArgumentTypeError(f"{s} must be a positive integer (1 or more)")
    return x


def _nonneg_seconds(s: str) -> float:
    import math
    x = float(s)
    if not math.isfinite(x) or x < 0:
        raise argparse.ArgumentTypeError(f"{s} is not a non-negative number of seconds")
    return x


def _days(s: str) -> float:
    x = float(s)
    if not x >= 0:
        raise argparse.ArgumentTypeError(f"{s} is not a number of days (0 or more)")
    return x


def _fraction(s: str) -> float:
    x = float(s)
    if not 0 <= x <= 1:
        raise argparse.ArgumentTypeError(f"{s} is not between 0 and 1")
    return x


def _seconds(s: str) -> float:
    import math
    x = float(s)
    if not math.isfinite(x) or not x > 0:
        raise argparse.ArgumentTypeError(f"{s} is not a positive number of seconds")
    return x


_DUR_PART = re.compile(r"(\d+(?:\.\d+)?)\s*(h|m|s)?")
_DUR_UNIT = {None: 1.0, "s": 1.0, "m": 60.0, "h": 3600.0}


def parse_duration(s: str) -> float:
    """Parse a positive duration like '30', '45s', '10m', '1h', '1m30s' into seconds."""
    text = s.strip().lower()
    if not text:
        raise argparse.ArgumentTypeError("duration must not be empty")
    pos, total = 0, 0.0
    for m in _DUR_PART.finditer(text):
        if m.start() != pos:
            raise argparse.ArgumentTypeError(f"invalid duration {s!r} (expected e.g. 30s, 10m, 1h)")
        total += float(m.group(1)) * _DUR_UNIT[m.group(2)]
        pos = m.end()
    if pos != len(text) or not total > 0:
        raise argparse.ArgumentTypeError(f"invalid duration {s!r} (expected a positive duration like 30s, 10m, 1h)")
    return total


def _untrusted(p):
    p.add_argument("--untrusted", action="store_true",
                   help="the recording comes from someone else: validate it first, run the Metal "
                        "toolchain in a sandbox, read libraries only from its libs/ folder, cap "
                        "sizes, and do not run its code on the GPU (.github/SECURITY.md)")
    p.add_argument("--allow-gpu", action="store_true",
                   help="with --untrusted, still run stage A: the recorded kernels then run on "
                        "this Mac's GPU, where a crafted one can hang or fault it")


def _allow_empty(p):
    p.add_argument("--allow-empty", action="store_true",
                   help="a recording without launches is not an error (exit 0, not 3)")


def _timeout(p):
    p.add_argument("--timeout", type=_seconds, metavar="SECONDS",
                   help="stop the program after SECONDS (SIGTERM, then SIGKILL, to its process "
                        "group) and keep what it recorded until then; exit 3 (default: no limit)")


def _tiers(s: str) -> frozenset:
    tiers = frozenset(t.strip().lower() for t in s.split(","))
    bad = sorted(tiers - {CONFIRMED, DEFINITE, SUSPECT})
    if bad:
        raise argparse.ArgumentTypeError(f"unknown tier {', '.join(bad)} (tiers: confirmed, definite, suspect)")
    return tiers


def _report_opts(p):
    _allow_empty(p)
    p.add_argument("--fail-on", type=_tiers, default=FAIL_ON, metavar="TIERS",
                   help="exit 1 when a finding has one of these comma-separated tiers "
                        "(default: confirmed,definite)")
    p.add_argument("--report", metavar="FILE.md", help="write a Markdown report")
    p.add_argument("--json", nargs="?", const="-", default=None, metavar="FILE",
                   help="write the findings document (JSON, docs/schema/findings-v1.json) to FILE, "
                        "or stdout when omitted or '-' (other lines go to stderr)")
    p.add_argument("--all", action="store_true", help="also print SUSPECT findings")
    p.add_argument("--witness", metavar="DIR",
                   help="write a witness certificate for each DEFINITE finding (and CONFIRMED "
                        "findings promoted from DEFINITE) into DIR (`airlean verify` re-checks one)")
    _format(p)
    p.add_argument("--suppress", metavar="FILE",
                   help="suppression file: matching findings are listed as suppressed and do not count "
                        "for the exit status (default: .airlean-suppress.toml in the current folder, if any)")
    p.add_argument("--require-coverage", type=_fraction, metavar="FRACTION",
                   help="exit 3 when fewer than this fraction of the recorded launches had every "
                        "threadgroup analysed with exact inputs")
    p.add_argument("--strict-complete", action="store_true",
                   help="exit 3 (UNTRUSTED) whenever any active analysis stage is incomplete or not_run")
    p.add_argument("--compare-assumptions", metavar="BASELINE.json",
                   help="compare per-target trust assumption footprints against BASELINE.json; "
                        "exit non-zero and write BASELINE.json.actual if new triggered or "
                        "violated assumptions appear")


def _output_format(s: str) -> tuple:
    from airlean.report.output import FORMATS
    fmt, _, file = s.partition(":")
    if fmt not in FORMATS:
        raise argparse.ArgumentTypeError(f"unknown format {fmt} (formats: {', '.join(FORMATS)})")
    return fmt, file or None


def _format(p):
    p.add_argument("--format", action="append", type=_output_format, metavar="FMT[:FILE]",
                   help="also write the findings as sarif, junit, github, suppress, markdown, html, "
                        "or xcode to FILE, or to stdout without one, with every other line on "
                        "stderr (repeatable)")


def _quiet(p):
    p.add_argument("-q", "--quiet", action="store_true",
                   help="do not show the program's output (the end of its stderr is still kept "
                        "for the status report)")


def _torch_mode(p):
    p.add_argument("--no-torch-mode", action="store_true",
                   help="disable the recorder's PyTorch dispatch mode (the mode itself alters a few "
                        "PyTorch results; disabling it omits tensor extents for oob-tensor and "
                        "Python call sites)")


def _record_opts(p):
    p.add_argument("-c", "--code", default=None, help="Python code to run")
    _quiet(p)
    p.add_argument("--no-snapshot", action="store_true",
                   help="do not record the buffers' contents: a smaller recording, whose launches "
                        "have no exact inputs to analyse with")
    _torch_mode(p)
    p.add_argument("--resign-copy", action="store_true",
                   help="copy a hardened-runtime binary or .app bundle to a temporary folder, "
                        "ad-hoc re-sign the copy without hardened runtime, and record that copy "
                        "(original untouched; never applies to SIP system binaries)")
    _timeout(p)
    _allow_empty(p)
    p.add_argument("cmd", nargs=argparse.REMAINDER, metavar="-- COMMAND ...",
                   help="the program to run (a .py script uses this non-SIP Python automatically, "
                        "or pass `-- .venv/bin/python script.py ARGS`)")


def _options_after_out(a) -> None:
    """`record OUT -c CODE`: argparse gives everything after OUT to the command; the options
    that come before the command's first word are record's own."""
    if a.cmd and a.cmd[0].startswith("-") and a.cmd[0] != "--":
        import difflib
        q = argparse.ArgumentParser(prog="airlean record", allow_abbrev=False)
        _record_opts(q)
        q.add_argument("--debug", action="store_true", default=argparse.SUPPRESS)
        _, extra = q.parse_known_args(a.cmd, namespace=a)    # sets only the options given; cmd is the rest
        if extra:
            near = difflib.get_close_matches(
                extra[0].split("=")[0],
                [o for x in q._actions for o in x.option_strings],
                n=1,
            )
            q.error(
                f"unrecognized arguments: {' '.join(extra)}"
                + (f"; did you mean {near[0]}?" if near else "")
            )




def _config_opts(p: argparse.ArgumentParser) -> None:
    p.add_argument("--config", metavar="FILE", default=None,
                   help="use FILE as the configuration file instead of auto-discovering .airlean.toml")
    p.add_argument("--no-config", action="store_true",
                   help="ignore .airlean.toml / airlean.toml / pyproject.toml configuration")


def generate_completion(shell: str, parser: argparse.ArgumentParser | None = None) -> str:
    """Generate shell completion script (`bash`, `zsh`, or `fish`) from `build_parser()`."""
    p = parser or build_parser()
    sub_action = next(x for x in p._actions if isinstance(x, argparse._SubParsersAction))
    sub_names = sorted(k for k in sub_action.choices if k not in ("analyse", "dev"))
    sub_nested: dict[str, list[str]] = {}
    sub_flags: dict[str, list[str]] = {}
    sub_choices: dict[str, dict[str, list[str]]] = {}
    for name in sub_names:
        sp = sub_action.choices[name]
        nested = next((x for x in sp._actions if isinstance(x, argparse._SubParsersAction)), None)
        nested_names = sorted(nested.choices) if nested else []
        all_acts = list(sp._actions)
        if nested:
            for nsp in nested.choices.values():
                all_acts.extend(nsp._actions)
        opts = sorted({
            opt for act in all_acts for opt in act.option_strings
            if opt.startswith("--") and opt != "--help"
        })
        choices_map: dict[str, list[str]] = {}
        for act in all_acts:
            if act.choices and act.option_strings:
                vals = [str(c) for c in act.choices if str(c)]
                if vals:
                    for opt in act.option_strings:
                        if opt.startswith("--"):
                            choices_map[opt] = vals
        sub_nested[name] = nested_names
        sub_flags[name] = opts
        sub_choices[name] = choices_map
    top_opts = sorted({
        opt for act in p._actions for opt in act.option_strings
        if opt.startswith("--")
    })
    top_value_opts = sorted({
        opt for act in p._actions for opt in act.option_strings
        if opt.startswith("--") and act.nargs != 0
    })

    if shell == "bash":
        skip_pat = "|".join(top_value_opts) or "--config"
        cases = []
        for name in sub_names:
            opts_str = " ".join(sub_nested[name] + sub_flags[name])
            choice_cases = []
            for opt, vals in sorted(sub_choices[name].items()):
                choice_cases.append(
                    f'        {opt})\n'
                    f'          COMPREPLY=( $(compgen -W "{" ".join(vals)}" -- "$cur") )\n'
                    f'          return 0\n'
                    f'          ;;'
                )
            body = []
            if choice_cases:
                body.append('      case "$prev" in')
                body.extend(choice_cases)
                body.append('      esac')
            body.append(f'      COMPREPLY=( $(compgen -W "{opts_str}" -- "$cur") )')
            body.append('      return 0')
            cases.append(f'    {name})\n' + "\n".join(body) + '\n      ;;')
        return "\n".join([
            "# bash completion for airlean (generated by `airlean completion bash`)",
            "_airlean_complete() {",
            '  local cur="${COMP_WORDS[COMP_CWORD]}"',
            '  local prev="${COMP_WORDS[COMP_CWORD-1]}"',
            '  local cmd=""',
            "  local i=1",
            '  while (( i < COMP_CWORD )); do',
            '    local w="${COMP_WORDS[i]}"',
            '    case "$w" in',
            f'      {skip_pat}) (( i += 2 )); continue ;;',
            '      -*) (( i++ )); continue ;;',
            '      *) cmd="$w"; break ;;',
            "    esac",
            "  done",
            '  if [[ -z "$cmd" ]]; then',
            f'    COMPREPLY=( $(compgen -W "{" ".join(sub_names + top_opts)}" -- "$cur") )',
            "    return 0",
            "  fi",
            '  case "$cmd" in',
            *cases,
            "  esac",
            "}",
            "complete -o default -F _airlean_complete airlean",
            "",
        ])

    if shell == "zsh":
        sub_list = " ".join(f"'{n}'" for n in sub_names + top_opts)
        skip_pat = "|".join(top_value_opts) or "--config"
        cases = []
        for name in sub_names:
            specs = [f"'{n}'" for n in sub_nested[name]]
            for opt in sub_flags[name]:
                if opt in sub_choices[name]:
                    vals = " ".join(sub_choices[name][opt])
                    specs.append(f"'{opt}:value:({vals})'")
                else:
                    specs.append(f"'{opt}'")
            cases.append(f"    {name})\n      _arguments {' '.join(specs)} '*:file:_files'\n      ;;")
        return "\n".join([
            "#compdef airlean",
            "# zsh completion for airlean (generated by `airlean completion zsh`)",
            "_airlean() {",
            "  local -a commands",
            f"  commands=({sub_list})",
            '  local cmd=""',
            "  local i=2",
            "  while (( i < CURRENT )); do",
            '    local w="$words[i]"',
            '    case "$w" in',
            f'      {skip_pat}) (( i += 2 )); continue ;;',
            '      -*) (( i++ )); continue ;;',
            '      *) cmd="$w"; break ;;',
            "    esac",
            "  done",
            '  if [[ -z "$cmd" ]]; then',
            "    _describe 'command' commands",
            "    return",
            "  fi",
            '  case "$cmd" in',
            *cases,
            "  esac",
            "}",
            "compdef _airlean airlean",
            "",
        ])

    if shell == "fish":
        lines = [
            "# fish completion for airlean (generated by `airlean completion fish`)",
            f'set -l __airlean_cmds {" ".join(sub_names)}',
        ]
        for opt in top_opts:
            lines.append(
                f'complete -c airlean -n "not __fish_seen_subcommand_from $__airlean_cmds" -l "{opt.lstrip("-")}"'
            )
        for name in sub_names:
            lines.append(f'complete -c airlean -n "not __fish_seen_subcommand_from $__airlean_cmds" -a "{name}"')
        for name in sub_names:
            nested = sub_nested[name]
            if nested:
                nested_str = " ".join(nested)
                for act_name in nested:
                    lines.append(
                        f'complete -c airlean -n "__fish_seen_subcommand_from {name}; '
                        f'and not __fish_seen_subcommand_from {nested_str}" -a "{act_name}"'
                    )
            for opt in sub_flags[name]:
                long_name = opt.lstrip("-")
                if opt in sub_choices[name]:
                    vals = " ".join(sub_choices[name][opt])
                    lines.append(
                        f'complete -c airlean -n "__fish_seen_subcommand_from {name}" '
                        f'-l "{long_name}" -x -a "{vals}"'
                    )
                else:
                    lines.append(f'complete -c airlean -n "__fish_seen_subcommand_from {name}" -l "{long_name}"')
        return "\n".join(lines) + "\n"

    raise UsageError(f"unsupported shell {shell!r}: expected bash, zsh, or fish")




def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(prog="airlean", description=_cli().__doc__,
                                formatter_class=argparse.RawDescriptionHelpFormatter,
                                allow_abbrev=False)
    p.add_argument("--version", action=_cli()._Version)
    _config_opts(p)
    # no help per command: the description above lists them in two groups
    sub = p.add_subparsers(dest="sub", required=True, metavar="COMMAND",
                           help="one of the commands above")

    r = sub.add_parser("record", allow_abbrev=False, description="record the compute launches of a program into a "
                                             "recording (docs/recording-format.md)")
    r.add_argument("out", metavar="OUT.jsonl")
    _record_opts(r)
    r.set_defaults(fn=_cli().cmd_record)

    an = sub.add_parser("analyze", aliases=["analyse"], allow_abbrev=False, description="analyse a recording")
    an.add_argument("input")
    _config_opts(an)
    an_stages = an.add_argument_group("Analysis stages")
    _common(an_stages)
    _stage_opts(an_stages)
    _diffexec_opts(an_stages)
    an_stages.add_argument("--precision", action="store_true",
                           help="[preview] also run the shadow-precision mode on launches with exact inputs: "
                                "SUSPECT precision-loss findings (docs/findings.md)")
    an_stages.add_argument("--perf", action="store_true",
                           help="then run the performance channel (as `airlean perf`): facts, not "
                                "findings, never in the exit status")
    an_stages.add_argument("--diagnostics", action="store_true",
                           help="then run non-tiered operational diagnostics (as `airlean diagnose`): "
                                "never affects findings or exit status")
    an_stages.add_argument("--target-profile", metavar="SLUG", default=None,
                           help="check cross-GPU portability via Lean wavecheck against SLUG or 'all'")
    an_scope = an.add_argument_group("Scope, caching, and budgets")
    _incremental(an_scope)
    _time_opts(an_scope)
    an_scope.add_argument("--resume", nargs="?", const=True, default=None, metavar="JOURNAL.jsonl",
                          help="write completed launch results incrementally to a per-run journal and "
                               "resume from it after an interruption (default path under out/cache/journals/)")
    an_scope.add_argument("--shard", metavar="I/N", default=None,
                          help="analyse deterministic shard I of N (1-based, e.g. 1/4); merge with `airlean merge`")
    _filter_opts(an_scope)
    an_out = an.add_argument_group("Output, policy, and safety")
    _preview(an_out)
    _report_opts(an_out)
    _untrusted(an_out)
    an.set_defaults(fn=_cli().cmd_analyze)

    dg = sub.add_parser("diagnose", allow_abbrev=False, description="non-tiered operational diagnostics on a recording "
                                                "(GPU timeouts, resource growth, kernel selection); exit 0")
    dg.add_argument("input", metavar="REC.jsonl")
    dg.add_argument("--compare", metavar="REC2.jsonl", default=None,
                    help="second recording to compare kernel selection against")
    dg.add_argument("--json", nargs="?", const="-", default=None, metavar="FILE",
                    help="emit JSON output to FILE (or stdout when omitted or '-')")
    dg.set_defaults(fn=_cli().cmd_diagnose)

    pf = sub.add_parser("perf", allow_abbrev=False, description="performance facts of a recording, or `perf diff OLD NEW`, "
                                            "apart from findings (docs/usage.md#performance-channel); exit 0")
    pf.add_argument("input", metavar="REC.jsonl | diff")
    pf.add_argument("rest", nargs="*", metavar="ARG")
    pf.add_argument("--no-gpu", action="store_true", help="no timing replay on the GPU")
    pf.add_argument("--json", nargs="?", const="-", default=None, metavar="FILE",
                    help="emit JSON output for `perf diff` to FILE (or stdout when omitted or '-')")
    pf.set_defaults(fn=_cli().cmd_perf)

    mg = sub.add_parser("merge", allow_abbrev=False, description="merge JSON reports from `airlean analyze --shard I/N --json`")
    mg.add_argument("inputs", nargs="+", metavar="SHARD.json")
    mg.add_argument("-o", "--out", "--output", dest="output", metavar="MERGED.json", default=None,
                    help="write merged JSON report to file (default: stdout)")
    mg.add_argument("--fail-on", type=_tiers, default=FAIL_ON, metavar="TIERS",
                    help="exit 1 when a non-suppressed finding has one of these comma-separated tiers "
                         "(default: confirmed,definite)")
    mg.set_defaults(fn=_cli().cmd_merge)

    st = sub.add_parser("stream", allow_abbrev=False, description="incrementally analyse rotated recording segments in a directory")
    st.add_argument("directory", metavar="DIR")
    _config_opts(st)
    st.add_argument("--pattern", default="*.jsonl", help="segment filename glob (default: *.jsonl)")
    st.add_argument("--max-pending", type=_pos_int, default=8,
                    help="max queued closed segments before dropping oldest as not analysed (default: 8)")
    st.add_argument("--settle", type=_nonneg_seconds, default=0.25,
                    help="seconds a segment without an exit meta line must be idle before analysis")
    st.add_argument("--poll-interval", type=_seconds, default=0.1,
                    help="seconds between directory polls when streaming continuously (default: 0.1)")
    st.add_argument("--duration", type=_seconds, default=None, help="stop polling after N seconds")
    st.add_argument("--once", action="store_true", help="analyse currently present segments and exit")
    st.add_argument("--json", nargs="?", const="-", default=None, metavar="FILE",
                    help="write JSON summary to FILE (or stdout when omitted or '-')")
    st.add_argument("--fail-on", type=_tiers, default=FAIL_ON, metavar="TIERS",
                    help="exit 1 when a finding has one of these comma-separated tiers "
                         "(default: confirmed,definite)")
    _common(st)
    _stage_opts(st)
    _time_opts(st)
    st.set_defaults(fn=_cli().cmd_stream)

    vf = sub.add_parser("verify", allow_abbrev=False, description="re-check witness certificates written by --witness: "
                                              "verified (exit 0), refuted (1), cannot check (3)")
    vf.add_argument("certs", nargs="+", metavar="CERT.json")
    vf.add_argument("--recording", metavar="REC.jsonl",
                    help="the recording (default: the path the certificate names)")
    vf.add_argument("--max-bytes", type=int, default=None, metavar="N",
                    help="override airlean-check's memory limit in bytes (default 256 MiB)")
    vf.add_argument("--max-steps", type=_pos_int, default=None, metavar="N",
                    help="override airlean-check's per-thread step budget (default 2000000)")
    vf.add_argument("--max-moves", type=int, default=None, metavar="N",
                    help="override airlean-check's threadgroup move budget (default 2^28)")
    vf.add_argument("--max-trace", type=int, default=None, metavar="N",
                    help="override airlean-check's race trace event cap (default 2^20)")
    vf.add_argument("--max-releases", type=int, default=None, metavar="N",
                    help="override airlean-check's spin-wait release threadgroup cap (default 1024)")
    vf.set_defaults(fn=_cli().cmd_verify)

    ck = sub.add_parser("check", allow_abbrev=False, description="record a program and analyse it")
    _config_opts(ck)
    ck_rec = ck.add_argument_group("Recording options")
    ck_rec.add_argument("-c", "--code", default=None, help="Python code to run")
    ck_rec.add_argument("--out", metavar="REC.jsonl",
                        help="where to write the recording (default: a new folder under "
                             "out/recordings/check/<program>-<time>-<pid>/, or ~/.cache/airlean "
                             "for installed packages)")
    ck_rec.add_argument("--keep", action="store_true",
                        help="keep the recording after the analysis (default: delete it; the "
                             "findings are always saved under out/results/check/, or "
                             "~/.cache/airlean for installed packages)")
    _quiet(ck_rec)
    _torch_mode(ck_rec)
    ck_rec.add_argument("--resign-copy", action="store_true",
                        help="copy a hardened-runtime binary or .app bundle to a temporary folder, "
                             "ad-hoc re-sign the copy without hardened runtime, and record that copy "
                             "(original untouched; never applies to SIP system binaries)")
    _timeout(ck_rec)
    ck_stages = ck.add_argument_group("Analysis stages")
    _common(ck_stages)
    _stage_opts(ck_stages)
    _diffexec_opts(ck_stages)
    ck_stages.add_argument("--live-validation", action="store_true",
                           help="[preview] run the program a second time under Metal's shader and API validation, "
                                "which also checks launches stage A cannot replay (MPS, MPSGraph, Core ML); "
                                "slower, and its findings stay gated under --preview (docs/findings.md)")
    ck_stages.add_argument("--target-profile", metavar="SLUG", default=None,
                           help="check cross-GPU portability via Lean wavecheck against SLUG or 'all'")
    ck_scope = ck.add_argument_group("Scope, caching, and budgets")
    _incremental(ck_scope)
    _time_opts(ck_scope)
    _filter_opts(ck_scope)
    ck_out = ck.add_argument_group("Output and policy")
    _preview(ck_out)
    _report_opts(ck_out)
    ck.add_argument("cmd", nargs=argparse.REMAINDER, metavar="-- COMMAND ...",
                    help="the program to run (a .py script uses this non-SIP Python automatically, "
                         "or pass `-- .venv/bin/python script.py ARGS`)")
    ck.set_defaults(fn=_cli().cmd_check)

    kn = sub.add_parser("kernel", allow_abbrev=False, description="check one kernel (one launch built from the grid, buffers, "
                                              "and options given, through stages A and B) or run --batch "
                                              "JSONL, --list-kernels, --msl-matrix, or --watch on a Metal "
                                              "source file or .metallib (docs/custom-kernels.md)")
    _config_opts(kn)
    kn.add_argument("file", nargs="?", metavar="FILE.metal|FILE.metallib",
                    help="Metal source file or compiled .metallib (optional when set in --spec)")
    kn_launch = kn.add_argument_group("Launch specification")
    kn_launch.add_argument("--spec", metavar="LAUNCH.json",
                           help="JSON launch-spec file (CLI flags override spec values)")
    kn_launch.add_argument("--auto", action="store_true",
                           help="synthesize grid, threadgroup, and buffers from AIR ABI (makes --grid/--threadgroup/--buf optional)")
    kn_launch.add_argument("--abi-schema", metavar="FILE", default=None,
                           help="host struct ABI schema (.json or C/C++ header) to check via Lean wavecheck abi_layout")
    kn_launch.add_argument("--tg-sweep", action="store_true",
                           help="sweep legal threadgroup sizes {1, 7, 16, 32, 64, 256, 1024} in Stage B")
    kn_launch.add_argument("--batch", metavar="SPECS.jsonl",
                           help="check a JSONL stream of launch specs (inline 'source' or 'file') in one run")
    kn_launch.add_argument("--findings-v1", action="store_true",
                           help="with --batch, emit a standard findings-v1 JSON document (docs/schema/findings-v1.json)")
    kn_launch.add_argument("--list-kernels", action="store_true",
                           help="list compute kernels and argument slots in FILE.metal or FILE.metallib and exit")
    kn_launch.add_argument("--kernel", dest="name", metavar="NAME", help="the kernel function")
    kn_launch.add_argument("--grid", metavar="X[,Y,Z]",
                           help="threads in the grid (or threadgroups with --dispatch-kind threadgroups)")
    kn_launch.add_argument("--threadgroup", metavar="X[,Y,Z]", help="threads per threadgroup")
    kn_launch.add_argument("--dispatch-kind", choices=("threads", "threadgroups"), default=None,
                           help="whether --grid counts threads (default) or threadgroups")
    kn_launch.add_argument("--buf", action="append", dest="bufs", metavar="NAME=SHAPE:DTYPE[:FILL]",
                           help="a buffer argument, by name or [[buffer(i)]] number: SHAPE like 64x64, "
                                "DTYPE like float32, FILL a number (default 0), arange or rand; or "
                                "NAME=FILE.npy (repeat for every buffer argument)")
    kn_launch.add_argument("--fc", action="append", dest="fcs", metavar="INDEX=TYPE:VALUE",
                           help="function constant binding, e.g. 0=bool:true or 1=uint32:16 (repeatable)")
    kn_launch.add_argument("--tgmem", action="append", dest="tgmems", metavar="INDEX=BYTES",
                           help="threadgroup memory binding length in bytes, e.g. 0=1024 (repeatable)")
    kn_launch.add_argument("--tex", action="append", dest="textures", metavar="INDEX=WxH[xD][:FMT[:TYPE]]",
                           help="texture argument descriptor, e.g. 0=64x64:rgba32float:2d (repeatable)")
    kn_comp = kn.add_argument_group("Compilation and MSL matrix")
    kn_comp.add_argument("--msl-matrix", action="store_true",
                         help="compile FILE.metal across local MSL standards/fast-math targets (airlean.air.matrix)")
    kn_comp.add_argument("--matrix-stds", default="", metavar="STD,...",
                         help="comma-separated MSL standards for --msl-matrix (default: all locally supported)")
    kn_comp.add_argument("--matrix-fast-math", action="store_true",
                         help="compile both strict and fast-math cells in --msl-matrix")
    kn_comp.add_argument("--matrix-verify", action="store_true",
                         help="run AIR IR verification on each compiled --msl-matrix cell")
    kn_comp.add_argument("--matrix-lean-parse", action="store_true",
                         help="check Lean AIR parsing on each compiled --msl-matrix cell")
    kn_comp.add_argument("-I", "--include", action="append", dest="includes", metavar="DIR",
                         help="header search directory for #include (repeatable)")
    kn_comp.add_argument("-D", "--define", action="append", dest="defines", metavar="NAME[=VALUE]",
                         help="preprocessor macro definition (repeatable)")
    kn_comp.add_argument("--std", metavar="VER", help="Metal language version, e.g. metal3.2 or 4.0")
    kn_comp.add_argument("--math-mode", choices=("safe", "relaxed", "fast"), default=None,
                         help="Metal math mode (default: fast)")
    kn_comp.add_argument("--fp32-math", choices=("fast", "precise"), default=None,
                         help="Metal fp32 math function precision")
    kn_comp.add_argument("--compile-flag", action="append", dest="compile_flags", metavar="FLAG",
                         help="extra flag passed to the Metal compiler (repeatable)")
    kn_comp.add_argument("--compile-commands", metavar="FILE|DIR", default=None,
                         help="path to compile_commands.json (or build dir); auto-discovered upward by default")
    kn_comp.add_argument("--xcconfig", action="append", dest="xcconfigs", metavar="FILE.xcconfig",
                         help="Xcode .xcconfig file to extract Metal -I/-D/std/math flags from (repeatable)")
    kn_run = kn.add_argument_group("Analysis, watch, and output")
    kn_run.add_argument("--watch", action="store_true",
                        help="re-run whenever the shader, its local #include headers, --spec, or "
                             "--watch-include paths change")
    kn_run.add_argument("--watch-interval", type=_seconds, default=0.5, metavar="SEC",
                        help="poll interval in seconds for --watch (default: 0.5)")
    kn_run.add_argument("--watch-include", action="append", dest="watch_includes", metavar="PATH",
                        help="extra file or directory to watch for changes with --watch (repeatable)")
    _common(kn_run)
    _time_opts(kn_run)
    _preview(kn_run)
    _report_opts(kn_run)
    kn.set_defaults(fn=_cli().cmd_kernel, no_hazard=True, symbolic=False, triage=False, diffexec=False,
                    no_diffexec=True, diffexec_max=0, diffexec_time_limit=0.0, kernels=None,
                    skip_kernels=None, after_mark=None, before_mark=None)

    ex = sub.add_parser("export", allow_abbrev=False, description="write a standalone, redacted repro bundle of one recorded "
                                              "launch: its code, launch and only the input bytes its "
                                              "findings need, with a run.py that replays it with PyObjC "
                                              "alone (docs/usage.md#repro-bundles)")
    ex.add_argument("input", metavar="REC.jsonl")
    ex.add_argument("--seq", type=int, metavar="N", help="the launch's sequence number")
    ex.add_argument("--seq-b", type=int, metavar="M",
                    help="second launch sequence number for a 2-launch inter-dispatch repro bundle")
    ex.add_argument("--relation", choices=("concurrent-encoder", "same-encoder", "cross-cb"),
                    default="concurrent-encoder",
                    help="encoder relation for --seq-b pair bundles (default: concurrent-encoder)")
    ex.add_argument("--fingerprint", metavar="ID",
                    help="select the launch by a finding's fingerprint (or unique hex prefix)")
    ex.add_argument("--pid", type=int, metavar="PID",
                    help="the launch's process, when several recorded processes have launch N")
    ex.add_argument("--out", metavar="DIR", help="bundle folder (default: out/results/bundles/<kernel>-<seq>)")
    ex.add_argument("--air", metavar="FILE.ll",
                    help="the kernel's AIR, instead of the code the recording names")
    ex.add_argument("--no-minimise", action="store_true", help="keep the recorded grid")
    ex.add_argument("--gputrace", action="store_true",
                    help="instead of a bundle, replay the launch inside a Metal GPU capture and write "
                         "a .gputrace for Xcode (--out FILE.gputrace; default "
                         "out/results/gputrace/<kernel>-<seq>.gputrace)")
    ex.set_defaults(fn=_cli().cmd_export)

    st = sub.add_parser("setup", allow_abbrev=False, description="build the recorder, check the toolchain, fetch/compile MLX AIR")
    st.add_argument("--mlx-air", action="append", metavar="VERSION",
                    help="fetch MLX kernel sources at VERSION (e.g. 0.32.4) or 'head' and compile "
                         "them to out/cache/air/mlx-<VERSION>/ll (repeatable)")
    st.add_argument("--lean", action="store_true", help="also build the Lean executables that decide every verdict, and the proofs (lean/)")
    st.add_argument("--python", action="append", metavar="PY",
                    help="also check that this interpreter can be recorded (repeatable)")
    st.add_argument("--rebuild", action="store_true", help="rebuild the recorder dylib")
    st.add_argument("--force", action="store_true", help="recompile MLX AIR even if present")
    st.add_argument("--jobs", type=int, default=8, help="parallel compiler processes")
    st.set_defaults(fn=_cli().cmd_setup)

    dr = sub.add_parser("doctor", allow_abbrev=False, description="check the Metal toolchain, the GPU, the Lean executables, "
                                              "whether this build was tested, and the recorder build; "
                                              "exit 0, or 4 when a check failed")
    dr.add_argument("--probes", action="store_true",
                    help="also run the per-run canaries: GPU validation and the ordering checker "
                         "must find planted bugs (a few seconds)")
    dr.add_argument("--json", nargs="?", const="-", metavar="FILE",
                    help="write the check results as JSON (docs/schema/doctor-v1.json); default stdout (-)")
    dr.set_defaults(fn=_cli().cmd_doctor)

    en = sub.add_parser("env", allow_abbrev=False, description="print shell `export` lines that make the programs this shell "
                                           "starts next record into one recording, without the check / "
                                           "record wrapper: eval \"$(airlean env)\" (docs/api.md)")
    en.add_argument("--out", metavar="REC.jsonl", help="the recording (default: a new one under out/recordings/env)")
    en.set_defaults(fn=_cli().cmd_env)

    dm = sub.add_parser("demo", allow_abbrev=False, description="run `check` on a bundled kernel with an out-of-bounds read "
                                             "(examples/) and explain the output; exit status as check")
    dm.set_defaults(fn=_cli().cmd_demo)

    stt = sub.add_parser("selftest", allow_abbrev=False, description="run the GPU gate (scripts/gpu_gate.py: known bugs must "
                                                 "be found and controls must give no finding, matching "
                                                 "the verdicts committed in tests/golden/gpu/; exit 0, 1 "
                                                 "when a verdict differs, 4 when a case could not run). "
                                                 "In an installed wheel, runs doctor --probes and bundled "
                                                 "examples instead. With --conformance, runs the "
                                                 "conformance suite (source checkout only, exit 0/1)")
    stt.add_argument("--full", action="store_true",
                     help="all gate cases; most need the interpreters under out/venvs/ "
                          "(default: the MLX 0.32.4 cases)")
    stt.add_argument("--share", action="store_true",
                     help="end with a summary to paste into a platform report: chip, macOS, "
                          "versions, outcome per case; no paths or user names")
    stt.add_argument("--conformance", action="store_true",
                     help="run the MSL/WGSL conformance suite (airlean.fuzz.conformance)")
    stt.add_argument("--no-gpu", action="store_true",
                     help="with --conformance, run Lean evaluator checks without GPU replay")
    stt.set_defaults(fn=_cli().cmd_selftest)

    cl = sub.add_parser("clean", allow_abbrev=False, description="list disposable data under out/ (or ~/.cache/airlean "
                                             "for installed packages, or $AIRLEAN_OUT; recordings "
                                             "and caches by default); --yes deletes it")
    cl.add_argument("--recordings", action="store_true", help="raw recordings (out/recordings)")
    cl.add_argument("--cache", action="store_true", help="derived caches (out/cache)")
    cl.add_argument("--results", action="store_true", help="findings and reports (out/results)")
    cl.add_argument("--older-than", type=_days, metavar="DAYS",
                    help="only entries not modified for DAYS days")
    cl.add_argument("--yes", action="store_true", help="really delete")
    cl.set_defaults(fn=_cli().cmd_clean)

    _rec_parser(sub)

    rp = sub.add_parser("report", allow_abbrev=False, description="convert a findings document (--json FILE, or the one "
                                              "`check` saves under out/results/check/) to other formats")
    rp.add_argument("input", metavar="FINDINGS.json")
    rp.add_argument("--diagnostics", metavar="DIAG.json | REC.jsonl", default=None,
                    help="attach non-tiered operational diagnostics to markdown/html reports")
    rp.add_argument("--perf", metavar="REC.perf.jsonl", default=None,
                    help="attach non-tiered performance facts to markdown/html reports")
    _format(rp)
    rp.set_defaults(fn=_cli().cmd_report)

    df = sub.add_parser("diff", allow_abbrev=False, description="compare two saved findings documents: added findings, "
                                            "resolved findings, tier moves, and coverage changes "
                                            "(docs/usage.md#airlean-diff)")
    df.add_argument("old", metavar="A.json", help="baseline findings document (schema v1)")
    df.add_argument("new", metavar="B.json", help="newer findings document (schema v1)")
    df.add_argument("--fail-on", type=_tiers, default=FAIL_ON, metavar="TIERS",
                    help="exit 1 when an added finding or upward tier move lands in these tiers "
                         "(default: confirmed,definite)")
    df.add_argument("--fail-on-coverage-drop", action="store_true",
                    help="exit 3 when full coverage ratio drops, a new recording gap appears, or "
                         "B crashed while A did not")
    df.add_argument("--include-suppressed", action="store_true",
                    help="include suppressed findings in the comparison")
    df.add_argument("--format", dest="diff_format", choices=("text", "markdown"), default="text",
                    help="stdout format: plain text (default) or PR-comment Markdown")
    df.add_argument("--markdown", metavar="FILE",
                    help="also write a PR-comment Markdown summary to FILE")
    df.add_argument("--max-baseline-age", type=_count, default=30, metavar="DAYS",
                    help="warn when A.json is older than DAYS days (default 30; 0 disables)")
    df.add_argument("--json", nargs="?", const="-", default=None, metavar="FILE",
                    help="write the diff as JSON to FILE (or stdout when omitted or '-')")
    df.set_defaults(fn=_cli().cmd_diff)

    ov = sub.add_parser("osv", allow_abbrev=False, description="public known-bug feed in OSV 1.6.0 schema and offline version check")
    ovsub = ov.add_subparsers(dest="osv_cmd", required=True, metavar="ACTION")
    ove = ovsub.add_parser("export", allow_abbrev=False, help="export public known bugs in OSV 1.6.0 JSON format",
                           description="export public known bugs in OSV 1.6.0 JSON format")
    ove.add_argument("-o", "--out", metavar="PATH",
                     help="output file (JSON bundle) or directory (with --dir); default stdout")
    ove.add_argument("--dir", action="store_true",
                     help="write one <ID>.json advisory file per bug into --out directory")
    ove.set_defaults(fn=_cli().cmd_osv_export)
    ovc = ovsub.add_parser("check", allow_abbrev=False, help="check library versions offline against public known bugs",
                           description="check installed (or specified) library versions against "
                                       "public known bugs without running GPU workloads")
    ovc.add_argument("--version", action="append", metavar="LIB=VER",
                     help="library version to check (repeatable, e.g. --version mlx=0.32.4); "
                          "default: inspect installed packages")
    ovc.add_argument("--json", nargs="?", const="-", metavar="FILE",
                     help="write check results as JSON (- for stdout)")
    ovc.add_argument("--fail-on-match", action="store_true",
                     help="exit 1 when any checked version matches a known bug")
    ovc.set_defaults(fn=_cli().cmd_osv_check)

    rfp = sub.add_parser("report-fp", allow_abbrev=False, description="write an attachable false-positive report folder: "
                                                  "redacted `export` bundle, path-free environment "
                                                  "summary, and pre-filled issue template (ISSUE.md)")
    rfp.add_argument("input", metavar="REC.jsonl")
    rfp.add_argument("--seq", type=int, metavar="N", help="the launch's sequence number")
    rfp.add_argument("--fingerprint", metavar="ID",
                     help="select the launch by a finding's fingerprint (or unique hex prefix)")
    rfp.add_argument("--pid", type=int, metavar="PID",
                     help="the launch's process, when several recorded processes have launch N")
    rfp.add_argument("--out", metavar="DIR",
                     help="output folder (default: out/results/fp-reports/<kernel>-<seq>)")
    rfp.add_argument("--air", metavar="FILE.ll",
                     help="the kernel's AIR, instead of the code the recording names")
    rfp.add_argument("--no-minimise", action="store_true", help="keep the recorded grid")
    rfp.add_argument("--archive", nargs="?", const=True, default=None, metavar="FILE",
                     help="pack the bundle, ISSUE.md, environment.txt, and suppress.toml into one "
                          "attachable .tar.gz (default: <out>.tar.gz) or .zip archive")
    rfp.set_defaults(fn=_cli().cmd_report_fp)

    no = sub.add_parser("nan-origin", allow_abbrev=False, description="the first launch that made NaN or Inf from exact, "
                        "finite inputs, in a recording or a program it records (a lead, not a finding; "
                        "docs/usage.md#airlean-nan-origin)")
    no.add_argument("-c", "--code", default=None, help="Python code to run")
    no.add_argument("--instr", action="store_true",
                    help="also run the origin launch in the interpreter and name the instructions "
                         "that made NaN or Inf from finite operands")
    no.add_argument("--keep", action="store_true", help="keep the recording of a program")
    _quiet(no)
    _timeout(no)
    no.add_argument("input", nargs="?", help="a recording (REC.jsonl), or the program after --")
    no.add_argument("cmd", nargs=argparse.REMAINDER)
    no.set_defaults(fn=_cli()._nan_origin)

    pv = sub.add_parser("prove", allow_abbrev=False, description="prove that a kernel meets a specification within its "
                        "model bounds (--max-unroll, deterministic SIMD/quad schedules), or refute it "
                        "with a counterexample (docs/analyses.md#prove-mode-airlean-prove); "
                        "exit 0 proved, 1 refuted, 3 unknown")
    pv.add_argument("source", metavar="FILE.metal", help="the kernel's Metal source (or AIR .ll)")
    pv.add_argument("spec", metavar="SPEC", help="the specification file")
    pv.add_argument("-D", "--define", action="append", dest="defines", default=[], metavar="NAME[=VAL]",
                    help="preprocessor macro for compiling .metal (repeatable)")
    pv.add_argument("--fc", action="append", dest="fcs", default=[], metavar="INDEX=TYPE:VAL",
                    help="Metal function constant value, e.g. 0=bool:true or 1=uint32:16 (repeatable)")
    pv.add_argument("--jobs", type=int, default=None, metavar="N",
                    help="parallel CaDiCaL workers for sliced goals (default: min(4, CPU count))")
    pv.add_argument("--slice", action="store_true",
                    help="force per-goal sliced solving (and sliced certificate layout with --cert)")
    pv.add_argument("--no-slice", action="store_true",
                    help="disable per-goal slicing and solve as one monolithic SAT formula")
    pv.add_argument("--no-cache", action="store_true",
                    help="disable the local untrusted LRAT proof cache (always re-runs CaDiCaL)")
    pv.add_argument("--cert", metavar="DIR",
                    help="save the checked certificate (DIR/formula.cnf, proof.lrat, manifest.json)")
    pv.add_argument("--check-cert", metavar="DIR", help="check a saved certificate instead of solving")
    pv.add_argument("--gpu", action="store_true", help="replay a counterexample on the GPU")
    pv.add_argument("--timeout", type=_pos_int, default=60, metavar="S", help="SAT time limit (default 60)")
    pv.add_argument("--conflicts", type=int, default=None, metavar="N",
                    help="CaDiCaL conflict limit per goal/slice (`-c N`)")
    pv.add_argument("--only", action="append", default=[], metavar="PATTERN",
                    help="check only slices whose label matches PATTERN (repeatable; partial result, never PROVED)")
    pv.add_argument("--max-unroll", type=int, default=None, metavar="K",
                    help="symbolic loop unroll bound per branch PC before emitting an exit obligation (default 32)")
    pv.add_argument("--equiv", default=None, metavar="FILE2.metal",
                    help="prove equivalence against a second kernel source (or AIR .ll)")
    pv.add_argument("--equiv-tier", choices=("bit-exact", "ideal-real"), default="bit-exact",
                    help="equivalence tier for --equiv: bit-exact (default, IEEE-754 bit-exact) "
                         "or ideal-real (opt-in algebraic + exponential equivalence over reals with PrecisionGate)")
    pv.add_argument("--kernel2", default=None, metavar="NAME",
                    help="kernel entry point name in --equiv (defaults to the spec's kernel name)")
    pv.add_argument("--uncompared", action="append", default=[], metavar="NAME",
                    help="buffer name excluded from --equiv output comparison (repeatable; e.g. scratch buffers)")
    pv.add_argument("--samples", type=int, default=16, metavar="N",
                    help="random inputs run before solving (default 16)")
    pv.add_argument("--seed", type=int, default=1, help="seed of the random inputs")
    pv.add_argument("--json", nargs="?", const="-", default=None, metavar="FILE",
                    help="also write the result as JSON to FILE (or stdout when omitted or '-')")
    pv.set_defaults(fn=_cli()._prove)

    vo = sub.add_parser("verify-opt", allow_abbrev=False,
                        description="verify an optimized candidate Metal/AIR kernel against a baseline "
                        "kernel for AI auto-optimization loops (Tier 0 lint -> Tier 1 Stage B safety -> "
                        "Tier 2 concrete diff -> Tier 3 Lean formal equivalence proof); "
                        "exit 0 accept, 1 reject, 3 unverified")
    vo.add_argument("baseline", metavar="BASELINE.metal", help="baseline Metal source (or AIR .ll)")
    vo.add_argument("candidate", metavar="CANDIDATE.metal", help="candidate optimized Metal source (or AIR .ll)")
    vo.add_argument("--kernel", required=True, metavar="NAME", help="baseline kernel entry point name")
    vo.add_argument("--kernel2", default=None, metavar="NAME",
                    help="candidate kernel entry point name (defaults to --kernel)")
    vo.add_argument("--grid", required=True, metavar="X[,Y[,Z]]", help="grid dimensions (threads)")
    vo.add_argument("--threadgroup", required=True, metavar="X[,Y[,Z]]", help="threadgroup dimensions")
    vo.add_argument("--buf", action="append", required=True, default=[], metavar="NAME=SHAPE:DTYPE[:FILL]",
                    help="buffer binding specification (repeatable)")
    vo.add_argument("--extra-shape", action="append", default=[], metavar="GRID/THREADGROUP",
                    help="additional edge/tail launch shape to test in Tiers 1-2 (repeatable, e.g. 63/32)")
    vo.add_argument("--uncompared", action="append", default=[], metavar="NAME",
                    help="scratch buffer excluded from output comparison (repeatable)")
    vo.add_argument("--spec", default=None, metavar="FILE",
                    help="optional explicit .spec file (auto-generated from AIR buffer metadata when omitted)")
    vo.add_argument("--spec-sha256", default=None, metavar="HEX",
                    help="pin expected effective spec SHA-256 hex digest (fail closed on mismatch; overrides AIRLEAN_OPT_SPEC_SHA256)")
    vo.add_argument("--mode", choices=("strict", "fast"), default="strict",
                    help="strict (default, requires Lean proof for accept) or fast (returns unverified if unproved)")
    vo.add_argument("--equiv-tier", choices=("bit-exact", "ideal-real", "bounded-error"), default="bit-exact",
                    help="equivalence tier: bit-exact (default), opt-in ideal-real, or opt-in bounded-error")
    vo.add_argument("-D", "--define", action="append", dest="defines", default=[], metavar="NAME[=VAL]",
                    help="preprocessor macro for baseline (and candidate unless --define2 is given)")
    vo.add_argument("--define2", action="append", dest="defines2", default=None, metavar="NAME[=VAL]",
                    help="preprocessor macro for candidate only (repeatable)")
    vo.add_argument("--fc", action="append", dest="fcs", default=[], metavar="INDEX=TYPE:VAL",
                    help="Metal function constant value (repeatable)")
    vo.add_argument("--tgmem", action="append", default=[], metavar="INDEX=BYTES",
                    help="threadgroup memory allocation size in bytes (repeatable)")
    vo.add_argument("-I", "--include", action="append", dest="include_dirs", default=[], metavar="DIR",
                    help="include directory for .metal compilation (repeatable)")
    vo.add_argument("--no-fast-math", action="store_true", help="compile with -fno-fast-math")
    vo.add_argument("--timeout", type=_pos_int, default=60, metavar="S", help="per-stage timeout in seconds (default 60)")
    vo.add_argument("--samples", type=int, default=16, metavar="N", help="random pre-SAT samples (default 16)")
    vo.add_argument("--seed", type=int, default=1, help="random seed (default 1)")
    vo.add_argument("--max-unroll", type=int, default=None, metavar="K", help="symbolic loop unroll bound")
    vo.add_argument("--reject-suspect", action="store_true", help="also reject on SUSPECT safety findings")
    vo.add_argument("--reject-precision-risk", action="store_true", help="also reject on PrecisionLint risks")
    vo.add_argument("--allow-noop", action="store_true", help="allow kernels with no output writes in prove spec")
    vo.add_argument("--skip-prove", action="store_true", help="skip Tier 3 formal proof (useful with --mode fast)")
    vo.add_argument("--atol", type=float, default=1e-4, help="abs tolerance for non-bit-exact concrete diff")
    vo.add_argument("--rtol", type=float, default=1e-3, help="rel tolerance for non-bit-exact concrete diff")
    vo.add_argument("--report-bound", action="store_true",
                    help="emit diagnostic tightest observed float error bound (unproved until re-checked under that declared bound)")
    vo.add_argument("--trace", metavar="DIR", default=None,
                    help="validate candidate harness trace directory/JSON via Lean opt_trace_gate (rejects unawaited CBs / phantom kernels)")
    vo.add_argument("--cpu-ref", metavar="PATH", default=None,
                    help="sandboxed CPU reference CLI or .dylib for differential verification via Lean cpu_ref_gate")
    vo.add_argument("--cpu-ref-symbol", metavar="SYM", default=None,
                    help="exported C symbol name when --cpu-ref points to a .dylib (default: --kernel)")
    vo.add_argument("--dual-ad", action="store_true",
                    help="check forward/adjoint derivative consistency via Lean wavecheck dual_ad")
    vo.add_argument("--fp-cert", metavar="FILE", default=None,
                    help="optional explicit FP error certificate for --equiv-tier bounded-error (auto-extracted via wavecheck fp_extract when omitted)")
    vo.add_argument("--json", nargs="?", const="-", default=None, metavar="FILE",
                    help="write structured JSON verdict to FILE (or stdout when omitted or '-')")
    vo.set_defaults(fn=_cli()._verify_opt)

    ma = sub.add_parser("metallib-audit", allow_abbrev=False,
                        description="whole-archive .metallib integrity & static AIR lint audit via Lean wavecheck")
    ma.add_argument("metallib", metavar="FILE.metallib", help="compiled Metal library (.metallib)")
    ma.add_argument("-k", "--kernel", default=None, metavar="REGEX", help="regex filter on function names")
    ma.add_argument("--kind", action="append", dest="kinds", default=None, metavar="KIND",
                    help="filter by shader kind (kernel, vertex, fragment, mesh, ...)")
    ma.add_argument("--no-lints", action="store_true", help="skip static AIR lints (container integrity only)")
    ma.add_argument("--json", nargs="?", const="-", default=None, metavar="FILE",
                    help="write findings-v1 JSON to FILE (or stdout when omitted or '-')")
    ma.set_defaults(fn=_cli().cmd_metallib_audit)

    hl = sub.add_parser("hw-litmus", allow_abbrev=False,
                        description="Apple Silicon Metal weak-memory litmus suite decided by Lean wavecheck")
    hl.add_argument("--from-histogram", type=str, default=None, metavar="FILE",
                    help="evaluate recorded JSON litmus histogram(s) without running GPU")
    hl.add_argument("--profile", default=None, metavar="SLUG", help="hardware profile slug (default: auto-detect host)")
    hl.add_argument("--iterations", "--trials", dest="iterations", type=_pos_int, default=4096, metavar="N",
                    help="litmus trials per GPU dispatch (default: 4096)")
    hl.add_argument("--runs", type=_pos_int, default=3, metavar="N", help="independent GPU runs (default: 3)")
    hl.add_argument("--kinds", default="MP,SB,LB,IRIW,CoRR,WRC,RWC", help="comma-separated litmus kinds")
    hl.add_argument("--scopes", default="threadgroup,device", help="comma-separated memory scopes")
    hl.add_argument("--orders", default="relaxed,acq_rel,seq_cst", help="comma-separated memory orders")
    hl.add_argument("--fences", default="none,tg_barrier,device_barrier", help="comma-separated fence kinds")
    hl.add_argument("--no-cache-thrash", action="store_true", help="disable cache-line thrashing scratchpad")
    hl.add_argument("--json", nargs="?", const="-", default=None, metavar="FILE",
                    help="write JSON verdicts to FILE (or stdout when omitted or '-')")
    hl.set_defaults(fn=_cli().cmd_hw_litmus)

    vd = sub.add_parser("verify-det", allow_abbrev=False,
                        description="verify bit-exact or bounded-drift float-atomic kernel determinism via Lean wavecheck")
    vd.add_argument("input", metavar="FILE.ll", help="AIR .ll file (or .metal / JSON determinism spec)")
    vd.add_argument("--mode", choices=("strict", "bounded"), default="strict",
                    help="strict (bit-exact DRF) or bounded (bounded-drift float atomics)")
    vd.add_argument("--json", nargs="?", const="-", default=None, metavar="FILE",
                    help="write JSON report to FILE (or stdout when omitted or '-')")
    vd.set_defaults(fn=_cli().cmd_verify_det)

    wg = sub.add_parser("webgpu-gate", allow_abbrev=False,
                        description="WebGPU / Vulkan translated-AIR robustness & termination admission gate via Lean wavecheck")
    wg.add_argument("input", metavar="FILE.ll", help="AIR .ll file (or .metal / JSON admission request)")
    wg.add_argument("--json", nargs="?", const="-", default=None, metavar="FILE",
                    help="write JSON verdict to FILE (or stdout when omitted or '-')")
    wg.set_defaults(fn=_cli().cmd_webgpu_gate)

    ct = sub.add_parser("const-time", allow_abbrev=False,
                        description="check constant-time secret non-interference via Lean wavecheck")
    ct.add_argument("input", metavar="FILE.ll", help="AIR .ll file (or .metal / JSON two-run witness)")
    ct.add_argument("--secret-buf", action="append", default=[], metavar="NAME",
                    help="secret buffer name or index (repeatable)")
    ct.add_argument("--json", nargs="?", const="-", default=None, metavar="FILE",
                    help="write JSON findings to FILE (or stdout when omitted or '-')")
    ct.set_defaults(fn=_cli().cmd_const_time)

    ar = sub.add_parser("air-reduce", allow_abbrev=False,
                        description="minimize an AIR .ll kernel around a target line via Lean wavecheck air_reduce")
    ar.add_argument("input", metavar="FILE.ll", help="input AIR .ll file")
    ar.add_argument("--target-line", required=True, type=_pos_int, metavar="N",
                    help="1-based target instruction line to preserve via backward slicing")
    ar.add_argument("-o", "--out", default=None, metavar="OUT.ll", help="write reduced AIR to OUT.ll")
    ar.add_argument("--function", default=None, metavar="NAME", help="target function name in FILE.ll")
    ar.add_argument("--json", nargs="?", const="-", default=None, metavar="FILE",
                    help="write reduction summary JSON to FILE (or stdout when omitted or '-')")
    ar.set_defaults(fn=_cli().cmd_air_reduce)

    bi = sub.add_parser("check-batch-invariant", allow_abbrev=False,
                        description="check batch-size invariance across B=1 and B=K recordings via Lean wavecheck")
    bi.add_argument("b1", metavar="B1.jsonl", help="recording for batch size 1")
    bi.add_argument("bk", metavar="BK.jsonl", help="recording for batch size K")
    bi.add_argument("--batch-size", type=_pos_int, default=4, metavar="K", help="batch size K (default: 4)")
    bi.add_argument("--json", nargs="?", const="-", default=None, metavar="FILE",
                    help="write JSON diff to FILE (or stdout when omitted or '-')")
    bi.set_defaults(fn=_cli().cmd_check_batch_invariant)

    ex = sub.add_parser("explain", allow_abbrev=False, description="the instructions a finding's witness thread ran "
                        "before the finding (docs/usage.md#airlean-explain)")
    ex.add_argument("input", help="a recording (REC.jsonl)")
    ex.add_argument("--seq", type=int, help="the launch (its seq in the recording)")
    ex.add_argument("--fingerprint", metavar="ID",
                    help="select the finding (and launch, without --seq) by its fingerprint or unique hex prefix")
    ex.add_argument("--pid", type=int, help="its process, when the recording holds several")
    ex.add_argument("--finding", type=int, default=1, metavar="K",
                    help="the K-th interpreter finding of the launch that names a thread (default 1)")
    ex.add_argument("--last", type=int, default=30, metavar="N", help="instructions shown (default 30)")
    ex.add_argument("--patch", action="store_true",
                    help="also try an advisory AIR patch (a barrier for a race, a bounds guard for "
                         "an out-of-bounds access) and show it if the finding is gone when the "
                         "patched kernel is checked again; advice only")
    ex.add_argument("--causal-slice", action="store_true",
                    help="highlight the minimal backward SSA/sync causal chain leading to the finding")
    ex.add_argument("--json", nargs="?", const="-", metavar="FILE",
                    help="write the explanation as JSON (docs/schema/explain-v1.json); default stdout (-)")
    _preview(ex)
    ex.set_defaults(fn=_cli()._explain)

    dv = sub.add_parser("dev", allow_abbrev=False, description="developer and bug-hunting commands (source checkout only)")
    dvsub = dv.add_subparsers(dest="dev_cmd", required=True, metavar="COMMAND")

    su = dvsub.add_parser("suite", allow_abbrev=False, help="record or analyse a library's own test suite",
                          description="record / analyse a library's own test suite")
    ssub = su.add_subparsers(dest="suite_cmd", required=True, metavar="ACTION")
    sr = ssub.add_parser("record", allow_abbrev=False, help="record test files (one process each)",
                         description="record test files (one process each)")
    sr.add_argument("lib", choices=["mlx", "torch"])
    sr.add_argument("tests", nargs="+", help="test file names, e.g. test_fft test_fast")
    sr.add_argument("--python", help="interpreter of the library under test (default: this one)")
    sr.add_argument("--tests-dir", help="test folder (default: corpus/mlx/python/tests or "
                                        "corpus/torch-tests)")
    sr.add_argument("--tag", default="", help="output sub-folder suffix, e.g. 0.32.5")
    sr.add_argument("-k", default=None, help="pytest -k expression")
    sr.add_argument("--snapshot-max", type=int, default=8 << 20,
                    help="max bytes snapshotted per buffer (default 8 MiB)")
    sr.add_argument("--timeout", type=_seconds, default=3600)
    sr.set_defaults(fn=_cli().cmd_suite_record)
    sa = ssub.add_parser("analyze", allow_abbrev=False, help="analyse suite recordings",
                         description="analyse recorded library test-suite runs")
    sa.add_argument("files", nargs="+")
    _common(sa)
    _stage_opts(sa)
    sa.add_argument("--sem-time-limit", type=float, default=60)
    sa.set_defaults(fn=_cli().cmd_suite_analyze)

    rg = dvsub.add_parser("regress", allow_abbrev=False, help="run known-bug regression workloads",
                          description="known-bug regression: record and analyse workloads with "
                                      "bugs fixed upstream")
    rg.add_argument("--lib", default="all", choices=["mlx", "torch", "all"])
    rg.add_argument("--only", action="append", metavar="NAME", help="workload name (repeatable)")
    rg.add_argument("--no-controls", action="store_true", help="skip the negative controls")
    rg.add_argument("--reuse", action="store_true", help="reuse existing recordings")
    rg.add_argument("--fixed-air", metavar="DIR|VERSION",
                    help="also analyse with a fixed MLX build's AIR (e.g. 'head')")
    rg.add_argument("--python", help="interpreter to record with (default: this one)")
    _common(rg)
    rg.add_argument("--sem-time-limit", type=float, default=180)
    rg.set_defaults(fn=_cli().cmd_regress)

    fz = dvsub.add_parser("fuzz", allow_abbrev=False, help="API-level differential fuzzer (GPU vs float64 reference)",
                          description="API-level differential fuzzer (GPU vs float64 reference)")
    fz.add_argument("--lib", required=False, default=None, choices=["mlx", "torch", "candle"])
    fz.add_argument("--ops", default="", help="comma-separated op names or families")
    fz.add_argument("--budget-minutes", type=float, default=10)
    fz.add_argument("--seed", type=int, default=0)
    fz.add_argument("--out", default=None, help="output folder (default out/results/fuzz)")
    fz.add_argument("--tag", default=None, help="file suffix (default: _<lib>)")
    fz.add_argument("--python", default=None, help="interpreter of the library under test")
    fz.add_argument("--directed-shapes", metavar="REC.jsonl", default=None,
                    help="synthesize boundary shapes from a recording's AIR constants (airlean.fuzz.shapes)")
    fz.add_argument("--directed-cmd", nargs="+", metavar="ARG", default=None,
                    help="command template (with optional {shape} placeholder) to record each directed shape")
    fz.add_argument("--oracle", default="diff",
                    choices=["diff", "metamorphic", "large-stride", "boundary", "special",
                             "determinism", "views", "exhaustive", "call-order",
                             "fused-optim", "random-ops", "layout-mismatch", "cross-framework"],
                    help="diff: GPU vs float64 reference and CPU backend (default); metamorphic: GPU vs GPU "
                         "relations (layout / batch / dtype widening / identities), default tag _<lib>_meta; "
                         "large-stride: MLX / PyTorch MPS 32-bit index-overflow probes (views of 2-4 GiB buffers; --ops "
                         "selects families / probes; runs every probe once, ignores the budget), tag "
                         "_<lib>_largestride; boundary: the boundary engine (sizes pinned to powers of two "
                         "+-1 under the diff oracle, then the row-replication oracle up to 2^31 / 2^32 "
                         "elements), tag _<lib>_boundary; special: diff with one NaN / inf / -0 / subnormal at "
                         "a structural position (reductions, scans, sorts, softmax, pooling, norms); "
                         "determinism: 3 GPU runs per case compared bit for bit (SUSPECT only); "
                         "views: extended composed views and zero-size inputs under the diff oracle; "
                         "exhaustive: full 16-bit float (float16 / bfloat16) sweep of unary bit patterns and "
                         "curated binary pairs; call-order: compare sequential op(pA) then op(pB) against a "
                         "fresh op(pB) to detect state dependence; fused-optim: compare fused vs unfused "
                         "PyTorch MPS optimizers (adam, adamw, sgd); random-ops: check exact "
                         "non-statistical invariants (range, permutation, zero-support, same-seed) "
                         "on GPU RNG ops; layout-mismatch: check outside-view "
                         "non-interference and contiguous-copy equivalence on strided GPU views; "
                         "cross-framework: 3-way MLX GPU vs PyTorch MPS vs Lean fuzzcheck differential check")
    fz.add_argument("--max-gb", type=float, default=None,
                    help="large-stride: skip probes needing more device memory than this (default 4.5); "
                         "boundary: memory budget per case (default: half of the free memory)")
    _preview(fz)
    fz.set_defaults(fn=_cli().cmd_fuzz)

    fm = dvsub.add_parser("fuzz-model", allow_abbrev=False, help="test mutated SafeTensors / GGUF headers against a loader",
                          description="generate and test mutated SafeTensors / GGUF model "
                                      "headers against a loader (airlean.fuzz.model_mutate)")
    fm.add_argument("--format", dest="model_format", choices=("safetensors", "gguf", "both"), default="both")
    fm.add_argument("--out", default=None, help="output directory for mutated models and recordings")
    fm.add_argument("--timeout", type=_seconds, default=60.0, help="per-case loader timeout (s)")
    fm.add_argument("--json", action="store_true", help="emit JSON summary")
    fm.add_argument("cmd", nargs=argparse.REMAINDER, metavar="-- LOADER_CMD ...",
                    help="optional loader command (uses {model} placeholder or appends model path)")
    fm.set_defaults(fn=_cli().cmd_fuzz_model)

    fs = dvsub.add_parser("fuzzsan", allow_abbrev=False, help="record and analyse fuzzer edge cases",
                          description="fuzzer edge cases recorded and analysed by both stages")
    fs.add_argument("--lib", required=True, choices=["mlx", "torch"])
    fs.add_argument("--python", default=None)
    fs.add_argument("--ops", default="")
    fs.add_argument("--cases", type=int, default=12)
    fs.add_argument("--seed", type=int, default=0)
    fs.add_argument("--no-gpu", action="store_true")
    fs.add_argument("--workers", type=int, default=8)
    _stage_opts(fs)
    fs.set_defaults(fn=_cli().cmd_fuzzsan)

    uc = dvsub.add_parser("upstream-check", allow_abbrev=False, help="compare installed vs HEAD MLX kernels on a snippet",
                          description="replay a snippet's MLX dispatches with the installed "
                                      "and HEAD kernels and compare outputs")
    uc.add_argument("snippet")
    uc.add_argument("--head-air", default=None, help="HEAD AIR folder (default out/cache/air/mlx-head/ll)")
    uc.add_argument("--python", default=None)
    uc.set_defaults(fn=_cli().cmd_upstream_check)

    rp = dvsub.add_parser("repro", allow_abbrev=False, help="run user-level reproductions of known/candidate bugs",
                          description="user-level reproductions of found bugs (fresh processes)")
    rp.add_argument("which", choices=["known", "candidates"],
                    help="known: BUGS.md section B; candidates: section A (--mlx PY --torch PY)")
    rp.add_argument("args", nargs=argparse.REMAINDER)
    rp.set_defaults(fn=_cli().cmd_repro)

    vr = dvsub.add_parser("versions", allow_abbrev=False, help="run a triage repro across multiple venvs",
                          description="run a triage repro under several venvs, one at a time, "
                                      "and print whether each reproduced the bug, did not or "
                                      "could not run; exit 4 when a run timed out or exited "
                                      "outside the repro contract, else 0")
    vr.add_argument("repro", help="a repro.py path, its folder (e.g. under AIRLEAN_BUGS_REPO), or a BUGS.md id such as N80")
    vr.add_argument("--venvs", nargs="+", metavar="DIR",
                    help="venv folders (default: .venv and out/venvs/*)")
    vr.add_argument("--timeout", type=_seconds, default=1800.0, metavar="SECONDS",
                    help="stop a run after SECONDS (default 1800)")
    vr.set_defaults(fn=_cli().cmd_versions)

    fa = dvsub.add_parser("facts", allow_abbrev=False, help="write a Markdown facts sheet for BUGS.md ids",
                          description="write a facts sheet for one report group of BUGS.md rows: "
                                      "the machine, each row's fields, its repro and the runs saved "
                                      "by `airlean dev versions` (Markdown, facts only)")
    fa.add_argument("ids", nargs="+", metavar="ID", help="BUGS.md ids of the group, such as N80 N81")
    fa.add_argument("--out", metavar="FILE", help="write the sheet to FILE (default: stdout)")
    fa.set_defaults(fn=_cli().cmd_facts)

    hu = dvsub.add_parser("hunt", allow_abbrev=False, help="fetch builds, verify fixes, bisect, and diff releases",
                          description="AIRLean on new library releases (docs/developer.md): "
                                      "immutable builds, fix verification, bisection, version differential")
    hsub = hu.add_subparsers(dest="hunt_cmd", required=True, metavar="ACTION")
    h = hsub.add_parser("fetch", allow_abbrev=False, help="install an immutable venv or ggml build under out/venvs/hunt/",
                        description="install one immutable venv (or native ggml build) per "
                                    "(library, version, commit) under out/venvs/hunt/, within $AIRLEAN_HUNT_GB")
    h.add_argument("lib", choices=["mlx", "torch", "tinygrad", "ggml"])
    h.add_argument("version", help="a release (e.g. 0.32.5, b13115), 'latest', 'nightly' (PyTorch), "
                                   "a git commit (MLX/tinygrad/ggml), or a local ggml build directory")
    h.add_argument("--python", default=None, help="base interpreter of the venv (default: this one)")
    hsub.add_parser("list", allow_abbrev=False, help="list fetched builds and check integrity",
                    description="the fetched builds, their size and whether they are intact")
    h = hsub.add_parser("verify", allow_abbrev=False, help="run BUGS.md section A repros against builds",
                        description="run the repro of every BUGS.md section A row of LIB on each build")
    h.add_argument("lib", choices=["mlx", "torch", "tinygrad", "ggml"])
    h.add_argument("--builds", nargs="+", metavar="ID", help="build ids (default: every build of LIB)")
    h.add_argument("--ids", nargs="+", metavar="ID", help="BUGS.md ids (default: every section A row of LIB)")
    h.add_argument("--timeout", type=_seconds, default=1800.0, metavar="SECONDS")
    h = hsub.add_parser("bisect", allow_abbrev=False, help="bisect a repro between two nightlies or git commits",
                        description="find the adjacent nightlies (PyTorch) or git commits "
                                    "(MLX/tinygrad/ggml with --repo) between which a repro changes")
    h.add_argument("repro", help="a repro.py path, its folder, or a BUGS.md id")
    h.add_argument("good", help="older nightly version or git ref")
    h.add_argument("bad", help="newer nightly version or git ref")
    h.add_argument("--lib", default="torch", choices=["torch", "mlx", "tinygrad", "ggml"])
    h.add_argument("--repo", default=None, metavar="DIR", help="local git checkout for git-commit bisection")
    h.add_argument("--repeat", type=int, default=1, help="runs per build (any reproduced counts)")
    h.add_argument("--timeout", type=_seconds, default=1800.0, metavar="SECONDS")
    h = hsub.add_parser("diff", allow_abbrev=False, help="replay fuzz corpus or target harness across two builds",
                        description="replay the fuzz corpus (or a target harness via --target) on two builds; "
                                    "report load failures, verdict changes and value regressions")
    h.add_argument("old", help="a hunt build id, a bench venv name (mlx0325), a venv folder, or a ggml build dir")
    h.add_argument("new")
    h.add_argument("--lib", choices=["mlx", "torch", "tinygrad", "ggml"], default=None)
    h.add_argument("--target", default="", choices=["", "inductor", "mlx_jit", "tinygrad", "ggml"],
                   help="diff via a target harness instead of the fuzz corpus")
    h.add_argument("--only", default="", help="case filter (or comma-separated ggml tbo runs) for --target")
    h.add_argument("--chunks", type=int, default=1, help="chunk count for --target")
    h.add_argument("--ops", nargs="+", default=None, help="fuzz ops or families (default: all)")
    h.add_argument("--seeds", type=int, default=2, help="seeds 0..N-1 per op (default 2)")
    h.add_argument("--findings", nargs="+", metavar="JSONL", help="also replay the cases of these findings files")
    h.add_argument("--bench", default="", metavar="PATTERN", help="also run the bench cases matching PATTERN")
    h = hsub.add_parser("run", allow_abbrev=False, help="run one time-boxed fetch, verify, diff, and report pass",
                        description="one time-boxed pass: fetch the newest builds, verify, diff, report")
    h.add_argument("--libs", nargs="+", default=["mlx"], choices=["mlx", "torch", "tinygrad", "ggml"])
    h.add_argument("--nightly", action="store_true", help="also the newest PyTorch nightly")
    h.add_argument("--dry-run", action="store_true", help="print planned hunt actions without fetching or running GPU jobs")
    h.add_argument("--hours", type=float, default=8.0, help="start no step after this many hours")
    h.add_argument("--timeout", type=_seconds, default=1800.0, metavar="SECONDS", help="per repro run")
    h.add_argument("--seeds", type=int, default=2)
    hsub.add_parser("report", allow_abbrev=False, help="write the hunt HTML report",
                    description="write the private HTML report out/results/hunt/index.html")
    hu.set_defaults(fn=_cli().cmd_hunt)
    comp = sub.add_parser("completion", allow_abbrev=False, description="print shell completion script for bash, zsh, or fish")
    comp.add_argument("shell", choices=("bash", "zsh", "fish"), help="target shell")
    comp.set_defaults(fn=_cli().cmd_completion)

    ini = sub.add_parser("init", allow_abbrev=False, description="detect project type and generate .airlean.toml "
                                             "(and optional GitHub Actions CI with --ci)")
    ini.add_argument("--ci", action="store_true",
                     help="also generate .github/workflows/airlean.yml using qwopqwop200/AIRLean@v1")
    ini.add_argument("--force", action="store_true",
                     help="overwrite existing .airlean.toml or .github/workflows/airlean.yml")
    ini.add_argument("--dir", default=".", metavar="DIR",
                     help="target project directory (default: current directory)")
    ini.set_defaults(fn=_cli().cmd_init)

    seen_parsers: dict[int, argparse.ArgumentParser] = {}

    def _walk_parsers(q: argparse.ArgumentParser) -> None:
        if id(q) in seen_parsers:
            return
        seen_parsers[id(q)] = q
        for act in q._actions:
            if isinstance(act, argparse._SubParsersAction):
                for child in act.choices.values():
                    _walk_parsers(child)

    _walk_parsers(p)
    for q in seen_parsers.values():
        q.allow_abbrev = False
        # accepted before or after the command; SUPPRESS keeps a subcommand from resetting it
        if "--debug" not in q._option_string_actions:
            q.add_argument("--debug", action="store_true", default=argparse.SUPPRESS,
                           help="print the traceback of an AIRLean error")
        q.set_defaults(usage_parser=q)      # the innermost wins: its usage for an unknown option
    p.commands = list(sub.choices)
    return p


def _typos(p, argv: list) -> argparse.Namespace:
    """Parse `argv`; a mistyped command or option is a usage error (exit 2) that names the
    closest valid one, and an unknown option shows the usage of its command, not airlean's."""
    import difflib
    word = None
    i = 0
    while i < len(argv):
        tok = argv[i]
        if tok == "--":
            break
        if tok == "--config":
            i += 2
            continue
        if tok.startswith("-"):
            i += 1
            continue
        word = tok
        break
    if word is not None and word not in p.commands:
        near = difflib.get_close_matches(word, p.commands, n=1)
        p.error(f"unknown command '{word}'" + (f"; did you mean '{near[0]}'?" if near else "")
                + " (`airlean --help` lists the commands)")
    a, extra = p.parse_known_args(argv)
    if extra:
        q = a.usage_parser
        near = difflib.get_close_matches(extra[0].split("=")[0],
                                         [o for x in q._actions for o in x.option_strings], n=1)
        q.error(f"unrecognized arguments: {' '.join(extra)}"
                + (f"; did you mean {near[0]}?" if near else ""))
    return a


