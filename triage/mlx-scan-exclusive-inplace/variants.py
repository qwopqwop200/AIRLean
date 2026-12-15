"""For each MLX scan fuzz repro: GPU vs MLX CPU backend for the original case and variants.
usage: python scan_variants.py findings.jsonl [more.jsonl]  -> one line per finding"""
import json, re, sys, types
import numpy as np
import mlx.core as mx

SCANS = ("cumsum", "cumprod", "cummax", "cummin", "logcumsumexp")


def load(repro):
    src = open(repro).read()
    src = src.split("if __name__ == '__main__':")[0]
    return src


def make_run(src, variant):
    s = src
    m = re.search(r"\n(\s+)r = mx\.(\w+)\(x,", s)
    ind = m.group(1)
    if variant == "contig_kept":       # contiguous, evaluated, referenced -> not donated, separate out
        s = s.replace(m.group(0), f"\n{ind}x = mx.contiguous(x); mx.eval(x)\n{ind}r = mx.{m.group(2)}(x,", 1)
    elif variant == "contig_donated":  # contiguous temporary -> donated -> scanned in place
        s = s.replace(m.group(0), f"\n{ind}r = mx.{m.group(2)}(mx.contiguous(x),", 1)
    ns = {}
    exec(compile(s, "repro", "exec"), ns)
    return ns


def compare(g, c, op, dt):
    g = g.astype(np.float64) if g.dtype.kind == "f" else g
    c = c.astype(np.float64) if c.dtype.kind == "f" else c
    if g.dtype.kind != "f" or op in ("cummax", "cummin"):
        bad = ~((g == c) | (np.isnan(g) & np.isnan(c)) if g.dtype.kind == "f" else (g == c))
    else:
        fin = np.isfinite(g) & np.isfinite(c)
        same_special = (np.isnan(g) & np.isnan(c)) | (np.isinf(g) & (g == c))
        rtol = {"float32": 1e-3, "float16": 3e-2, "bfloat16": 1e-1}[dt]
        if op == "logcumsumexp":
            close = np.abs(g - c) <= rtol * (1 + np.abs(c))
        else:
            close = np.abs(g - c) <= rtol * (np.abs(c) + 1) * 4
        bad = ~(same_special | (fin & close))
    return int(bad.sum()), bad.size


def main():
    rows = []
    for f in sys.argv[1:]:
        for l in open(f):
            d = json.loads(l)
            if d["op"] not in SCANS or "repro" not in d:
                continue
            src = load(d["repro"])
            res = {}
            for variant in ("orig", "inclusive", "contig_kept", "contig_donated", "contig_kept_incl"):
                ns = make_run(src, "contig_kept" if variant == "contig_kept_incl" else variant)
                if variant in ("inclusive", "contig_kept_incl"):
                    ns["p"]["inclusive"] = True
                gpu = ns["run"]("gpu")[0]
                cpu = ns["run"]("cpu")[0]
                res[variant] = compare(gpu, cpu, d["op"], d["dtype"])
            p = make_run(src, "orig")["p"]
            m = re.search(r"\n\s+x = (mx\.broadcast_to|x\[|mx\.transpose)?(.*)\n\s+r = mx", src)
            view = re.findall(r"\n        x = (.*)\n", src)[1:]  # view lines after the astype
            print(f"{d['id']:45s} {d['tier']:9s} excl={not p['inclusive']} rev={p['reverse']} "
                  f"view={';'.join(view)[:40]:40s} "
                  + " ".join(f"{k}={v[0]}/{v[1]}" for k, v in res.items()), flush=True)


main()
