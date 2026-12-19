"""API-level differential fuzzing of Metal (GPU) implementations against float64 references.

Entry points:
  airlean.fuzz.ops.registry()          -> {(lib, op): OpSpec}
  airlean.fuzz.core.evaluate(spec, case, dev='gpu'|'cpu') -> EvalResult (mismatches)
  airlean.fuzz.triage.Triage(outdir).run(spec, case, res) -> finding dict (CONFIRMED/SUSPECT)
  airlean.fuzz.runner.run(lib, ops, budget_s, seed, outdir)
CLI: `airlean dev fuzz` (airlean.fuzz.driver), `airlean dev fuzzsan` (airlean.fuzz.sanitize)
"""
