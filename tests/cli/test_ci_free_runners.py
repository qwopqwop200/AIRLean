"""Contract tests ensuring CI/CD workflows use only free GitHub-hosted runners."""
from __future__ import annotations

import re

from airlean.paths import REPO

ALLOWED_FREE_RUNNERS = {"ubuntu-latest", "macos-latest", "macos-15", "macos-26"}


def _load_yaml_strict(yaml_mod, raw: str, name: str):
    class _StrictLoader(yaml_mod.SafeLoader):
        pass

    def _construct_mapping(loader, node, deep=False):
        mapping = {}
        for key_node, value_node in node.value:
            key = loader.construct_object(key_node, deep=deep)
            if key in mapping:
                raise ValueError(f"{name}: duplicate YAML mapping key {key!r} at line {key_node.start_mark.line + 1}")
            mapping[key] = loader.construct_object(value_node, deep=deep)
        return mapping

    _StrictLoader.add_constructor(yaml_mod.resolver.BaseResolver.DEFAULT_MAPPING_TAG, _construct_mapping)
    return yaml_mod.load(raw, Loader=_StrictLoader)


def test_all_workflows_use_only_free_hosted_runners():
    import yaml
    wf_dir = REPO / ".github" / "workflows"
    files = sorted(list(wf_dir.glob("*.yml")) + list(wf_dir.glob("*.yaml")))
    assert files, "expected at least one workflow under .github/workflows"

    for wf_path in files:
        raw = wf_path.read_text(encoding="utf-8")
        assert "self-hosted" not in raw, f"{wf_path.name} must not require a self-hosted runner"
        assert "macos-14" not in raw, f"{wf_path.name} must not use retired macos-14 runner"
        assert not re.search(r"\bsecrets\.", raw), f"{wf_path.name} must not require paid/external secrets"

        wf = _load_yaml_strict(yaml, raw, wf_path.name)
        jobs = wf.get("jobs", {})
        assert jobs, f"{wf_path.name} has no jobs"
        for job_id, job in jobs.items():
            runs_on = job.get("runs-on")
            assert isinstance(runs_on, str), f"{wf_path.name}:{job_id} must target a single free hosted runner"
            if runs_on == "${{ needs.route.outputs.runner }}" and "route" in jobs:
                route_run = "\n".join(str(s.get("run", "")) for s in jobs["route"].get("steps", []))
                m = re.search(r'runner\s*=\s*"([^"]+)"\s+if\s+.+\s+else\s+"([^"]+)"', route_run)
                assert m is not None, f"{wf_path.name}:{job_id} dynamic runner must be statically bounded in route"
                for target in m.groups():
                    assert target in ALLOWED_FREE_RUNNERS, (
                        f"{wf_path.name}:{job_id} dynamic target {target!r} not in {sorted(ALLOWED_FREE_RUNNERS)}"
                    )
                    assert "-large" not in target and "-xlarge" not in target
                continue
            assert runs_on in ALLOWED_FREE_RUNNERS, (
                f"{wf_path.name}:{job_id} uses {runs_on!r}; allowed free runners: {sorted(ALLOWED_FREE_RUNNERS)}"
            )
            assert "-large" not in runs_on and "-xlarge" not in runs_on
