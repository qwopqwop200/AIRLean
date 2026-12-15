"""BUGS.md N11: float32 scatter_reduce / index_reduce on MPS lose updates at signed zeros.

index_reduce shows it on every run; scatter_reduce only intermittently (more under GPU load).
Exit status (airlean/repro/contract.py): 1 if a case is wrong while the controls are exact; 2 if
index_reduce (the case that shows it every run) is not implemented on MPS.
"""
import pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2]))
try:
    from airlean.repro.contract import cannot_run, need, reproduced
except ImportError as e:   # not run from an AIRLean checkout: exit 2, never 1
    print(f"CANNOT RUN: {e}", flush=True)
    sys.exit(2)

torch = need("torch")
print("torch", torch.__version__)
n = 1 << 16
def go(name, f, reps=30):
    try:
        f("mps")
    except NotImplementedError:
        print(f"{name}: not implemented on MPS in this version"); return None
    cpu = f("cpu"); bad = 0; ex = None
    for _ in range(reps):
        g = f("mps").cpu()
        w = (g.view(torch.int32) != cpu.view(torch.int32))
        if w.any(): bad += 1; ex = (int(w.sum()), g[w][:3].tolist(), cpu[w][:3].tolist())
    print(f"{name}: wrong in {bad}/{reps} runs {ex or ''}")
    res[name] = (bad, reps, ex)
    return bad
res = {}
def sr(x0, a, b, red):
    def f(dev):
        x = torch.full((1, n), x0, device=dev)
        i = torch.zeros(2, n, dtype=torch.long, device=dev)
        v = torch.stack([torch.full((n,), a), torch.full((n,), b)]).to(dev)
        return torch.scatter_reduce(x, 0, i, v, red)
    return f
def ir(x0, a, b, red):
    def f(dev):
        x = torch.full((n, 1), x0, device=dev)
        v = torch.stack([torch.full((n,), a), torch.full((n,), b)], 1).reshape(2 * n, 1).to(dev)
        idx = torch.arange(n, device=dev).repeat_interleave(2)
        return x.index_reduce(0, idx, v, red)
    return f
go("scatter_reduce amin  x=+0, src {-0.0, -1}", sr(0.0, -0.0, -1.0, "amin"))
go("scatter_reduce amin  x=+0, src {-1, -0.0}", sr(0.0, -1.0, -0.0, "amin"))
go("scatter_reduce amax  x=-0, src {+0.0, 1}", sr(-0.0, 0.0, 1.0, "amax"))
go("scatter_reduce amin  x=+0, src {0.5, -1} (control)", sr(0.0, 0.5, -1.0, "amin"))
go("index_reduce   amin  x=+0, src {-0.0, -1}", ir(0.0, -0.0, -1.0, "amin"))
go("index_reduce   amax  x=-0, src {+0.0, 1}", ir(-0.0, 0.0, 1.0, "amax"))
go("index_reduce   prod  x=-0, src {-1, 7} (control: exact)", ir(-0.0, -1.0, 7.0, "prod"))
controls = [k for k in res if "control" in k]
wrong = {k: v for k, v in res.items() if v[0] and k not in controls}
if any(res[k][0] for k in controls):
    cannot_run(f"a control case is wrong: {[k for k in controls if res[k][0]]}")
if not wrong and not any(k.startswith("index_reduce") for k in res):
    cannot_run("index_reduce is not implemented on MPS here; scatter_reduce alone shows the bug only intermittently")
reproduced(bool(wrong), observed="; ".join(f"{k}: wrong in {b}/{n} runs, e.g. {ex[1]} vs cpu {ex[2]}"
                                           for k, (b, n, ex) in wrong.items()) or "0 wrong runs in every case",
           expected="bit-identical to the cpu result in every run")
