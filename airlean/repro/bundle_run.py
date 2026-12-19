"""Compatibility alias for `airlean.bundle_run` (moved to core `airlean/` for wheel slimming)."""
import sys

from .. import bundle_run as _bundle_run

sys.modules[__name__] = _bundle_run
