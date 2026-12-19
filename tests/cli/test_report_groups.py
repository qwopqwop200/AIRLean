"""Grouped, readable findings. Findings of one root cause
are one report entry that says where the others are; each entry has one line of what to do;
`--json` keeps every finding and adds its group number. GPU-free.

The acceptance check is the golden report text of three bench cases (tests/golden/report/,
built by tests/golden_cases.report_text). If a change is intended, refresh it with
`python scripts/golden_update.py --reports` and read the diff."""
import golden_cases as G
import pytest

from airlean import analyze, cli
from airlean.dispatch import DEFINITE, KINDS, SUSPECT, Finding
from airlean.engine.findings import ADVICE, INVARIANT, advice, group_findings


@pytest.mark.parametrize("name", G.REPORT_CASES)
def test_golden_report_text(name):
    want = (G.REPORT / f"{name}.txt").read_text()
    got = G.report_text(name)
    assert got == want, (f"report text of {name} changed; if intended: python "
                         f"scripts/golden_update.py --reports\n{got}")


def _race(line, other_line, thread=((0, 0, 0), (0, 0, 0)), other=((0, 0, 0), (64, 0, 0)), tier=DEFINITE):
    return Finding("race", tier, "k", f"write at line {line} vs read at line {other_line}", line=line,
                   thread=thread, other_thread=other, witness=(1, 0, 4),
                   details={"other_line": other_line, "code": "lib:k.metallib"})


def test_groups():
    a, b, c = _race(289, 192), _race(292, 192, other=((0, 0, 0), (66, 0, 0))), _race(280, 325)
    suspect = _race(299, 192, tier=SUSPECT)
    # same-line write/write races: grouped by their pair of witness threads
    w1, w2 = _race(3182, 3182), _race(6192, 6192)
    w3 = _race(3207, 3207, thread=((0, 0, 0), (5, 0, 0)))
    # out-of-bounds accesses at different lines stay apart
    o1 = Finding("oob-read", DEFINITE, "k", "m", line=94, thread=((0, 3, 0), (4, 0, 0)))
    o2 = Finding("oob-read", DEFINITE, "k", "m", line=112, thread=((0, 3, 0), (4, 0, 0)))
    hz = [Finding("dispatch-race", SUSPECT, k, "m", details={"buffer": buf, "pid": 7, "seq_a": a, "seq_b": b})
          for k, buf, a, b in (("x", "0x1", 0, 6), ("y", "0x1", 1, 6), ("x", "0x2", 0, 6))]
    gs = group_findings([a, b, c, suspect, w1, w2, w3, o1, o2, *hz])
    assert gs == [[a, b], [c], [suspect], [w1, w2], [w3], [o1], [o2], hz[:2], hz[2:]]
    assert cli.format_group(gs[0])[1] == "  2 findings against the access at AIR line 192: AIR lines 289, 292"
    assert cli.format_group(gs[3])[1] == "  2 findings with the same witness threads: AIR lines 3182, 6192"
    assert cli.format_group(gs[7])[1] == "  2 findings on buffer 0x1: seq 0->6, 1->6"
    assert len(cli.format_group(gs[1])) == 2         # one finding: no count line


def test_json_keeps_every_finding_with_its_group():
    fs = [_race(289, 192), _race(292, 192), _race(280, 325)]
    res = analyze.Analysis(findings=fs)
    doc = cli.findings_document(res, [], 1)
    assert [x["group"] for x in doc["findings"]] == [1, 1, 2]


def test_readable_finding_line():
    f = Finding("race", DEFINITE, "k", "write on threadgroup global @_ZZ9rader_fftILi256EDv2_fS0_EvPU9"
                "MTLdeviceKT0_RU11MTLconstantKiSG_Dv3_jSH_E9shared_in (size 2048)", line=7,
                thread=((0, 0, 0), (0, 0, 1)), other_thread=((0, 1, 0), (0, 0, 0)))
    assert cli.format_finding(f) == (
        "[DEFINITE] race in k (AIR line 7) thread (0, 0, 1) of threadgroup (0, 0, 0) and thread "
        "(0, 0, 0) of threadgroup (0, 1, 0): write on threadgroup global 'shared_in' (size 2048) "
        "[id 573cfdbc1da37a87]")
    assert cli.demangle("@_ZZ3fooE9notthis") == "@_ZZ3fooE9notthis"   # length does not match
    f.witness = (1, 0, 5)
    assert "[seq 5, id 573cfdbc1da37a87]" in cli.format_finding(f)
    lines = cli.format_group([f], rec="r.jsonl")
    assert lines[-1].startswith("  next: ") and " explain ./r.jsonl --fingerprint 573cfdbc1da37a87" in lines[-1]
    no_thread = Finding("oob-read", DEFINITE, "k", "m", line=7, witness=(1, 0, 5))
    lines2 = cli.format_group([no_thread], rec="r.jsonl")
    assert lines2[-1].startswith("  next: ") and " export ./r.jsonl --fingerprint " in lines2[-1]


def test_suspect_family_grouping():
    """Template-instantiated SUSPECT findings (e.g. gep-roundtrip) collapse into one report entry
    while JSON keeps every individual finding and DEFINITE findings stay separate."""
    g1 = Finding("oob-read", SUSPECT, "radix_sort_float_4", "m", line=42, witness=(1, 0, 1),
                 details={"rule": "gep-roundtrip", "owner": "library torch 2.15.0"})
    g2 = Finding("oob-read", SUSPECT, "radix_sort_half_8", "m", line=48, witness=(1, 0, 2),
                 details={"rule": "gep-roundtrip", "owner": "library torch 2.15.0"})
    g3 = Finding("oob-read", SUSPECT, "radix_sort_int64_t_16", "m", line=55, witness=(1, 0, 3),
                 details={"rule": "gep-roundtrip", "owner": "library torch 2.15.0"})
    other_rule = Finding("oob-read", SUSPECT, "radix_sort_float_4", "m", line=60, witness=(1, 0, 4),
                         details={"rule": "oob", "owner": "library torch 2.15.0"})
    other_fam = Finding("oob-read", SUSPECT, "merge_path_float_4", "m", line=70, witness=(1, 0, 5),
                        details={"rule": "gep-roundtrip", "owner": "library torch 2.15.0"})
    d1 = Finding("oob-read", DEFINITE, "radix_sort_float_4", "m", line=42, witness=(1, 0, 1))
    d2 = Finding("oob-read", DEFINITE, "radix_sort_half_8", "m", line=48, witness=(1, 0, 2))
    gs = group_findings([g1, g2, g3, other_rule, other_fam, d1, d2])
    assert gs == [[g1, g2, g3], [other_rule], [other_fam], [d1], [d2]]
    lines = cli.format_group(gs[0])
    assert lines[1] == ("  3 findings in family radix_sort (gep-roundtrip): "
                        "radix_sort_float_4 (AIR line 42) (seq 1), "
                        "radix_sort_half_8 (AIR line 48) (seq 2), "
                        "radix_sort_int64_t_16 (AIR line 55) (seq 3)")
    doc = cli.findings_document(analyze.Analysis(findings=[g1, g2, g3, other_fam]), [], 0)
    assert len(doc["findings"]) == 4
    assert [x["group"] for x in doc["findings"]] == [1, 1, 1, 2]


def test_every_kind_has_advice():
    assert set(ADVICE) == KINDS - {"unsupported"} | {INVARIANT}
    assert advice(Finding("race", DEFINITE, "k", "m")) == ADVICE["race"]
    assert "--triage" in advice(Finding("race", SUSPECT, "k", "m"))
    assert "--triage" not in advice(Finding("dispatch-race", SUSPECT, "k", "m", details={"source": "hazard"}))
