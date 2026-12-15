#!/usr/bin/env python3
"""Re-triage every finding of a fuzz run with the current code (regenerating each case from its
seed): applies later false-positive controls (fresh-process repro, generator fixes) to all
earlier findings.  Writes findings<tag>_final.jsonl and summary<tag>_final.md.

  python scripts/fuzz_recheck.py --lib mlx
"""
import argparse
import json
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lib", required=True)
    from airlean.paths import results
    ap.add_argument("--out", default=str(results("fuzz")))
    ap.add_argument("--tag", default=None)
    a = ap.parse_args()
    tag = a.tag if a.tag is not None else f"_{a.lib}"
    from airlean.fuzz.core import evaluate
    from airlean.fuzz.ops import registry
    from airlean.fuzz.runner import make_case
    from airlean.fuzz.summary import write_summary
    from airlean.fuzz.triage import Triage
    reg = registry()
    src = os.path.join(a.out, f"findings{tag}.jsonl")
    dst_tag = tag + "_final"
    dst = os.path.join(a.out, f"findings{dst_tag}.jsonl")
    if os.path.exists(dst):
        os.remove(dst)
    tri = Triage(a.out, log=print)
    for line in open(src):
        r = json.loads(line)
        if r.get("mismatch", {}).get("kind") == "crash" and "original_seed" not in r:
            continue
        spec = reg.get((r["lib"], r["op"]))
        if spec is None or "original_seed" not in r:
            continue
        case = make_case(spec, int(r["original_seed"]), r["lib"])
        res = evaluate(spec, case)
        rec = tri.run(spec, case, res)
        if rec is None:
            print(f"DROPPED {r['id']} (no longer a candidate with the current checks)")
            rec = {"id": r["id"], "tier": "dropped", "lib": r["lib"], "op": r["op"], "dtype": r.get("dtype"),
                   "mismatch": r.get("mismatch"), "reason": "not a candidate under the current checks (re-triage)",
                   "message": r.get("message"), "hits": r.get("hits", 1)}
        elif rec.get("tier") == "agree":
            rec["tier"] = "dropped"
            rec["reason"] = "GPU == CPU on re-triage: " + rec.get("reason", "")
        rec["previous_id"] = r["id"]
        rec["hits"] = r.get("hits", 1)
        print(f"[{rec['tier']}] {rec['id']} <- {r['id']}: {rec.get('reason', '')[:160]}", flush=True)
        with open(dst, "a") as f:
            f.write(json.dumps(rec, default=str) + "\n")
    # carry the progress stats over for the summary
    pp = os.path.join(a.out, f"progress{tag}.json")
    if os.path.exists(pp):
        json.dump(json.load(open(pp)), open(os.path.join(a.out, f"progress{dst_tag}.json"), "w"))
    print("summary:", write_summary(a.out, dst_tag, a.lib))


if __name__ == "__main__":
    main()
