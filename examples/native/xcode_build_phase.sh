#!/usr/bin/env bash
# Drop-in Xcode Run Script build phase for checking a compiled .metallib with AIRLean.
#
# Usage inside Xcode (Run Script phase after "Compile Metal Sources"):
#   export PATH="/opt/homebrew/bin:/usr/local/bin:${HOME}/.local/bin:${PATH}"
#   AIRLEAN="${SRCROOT}/.venv/bin/airlean" \
#   AIRLEAN_SPEC="${SRCROOT}/shaders/launch.json" \
#   METALLIB="${TARGET_BUILD_DIR}/${UNLOCALIZED_RESOURCES_FOLDER_PATH}/default.metallib" \
#     bash path/to/xcode_build_phase.sh
set -euo pipefail

AIRLEAN="${AIRLEAN:-airlean}"
METALLIB="${METALLIB:-${1:-}}"
SPEC="${AIRLEAN_SPEC:-${2:-}}"

if [ -z "$METALLIB" ] || [ ! -f "$METALLIB" ]; then
  echo "error: METALLIB not found: ${METALLIB:-<unset>}" >&2
  exit 2
fi

if [ -n "$SPEC" ]; then
  exec "$AIRLEAN" kernel "$METALLIB" --spec "$SPEC" --no-gpu --format xcode
fi

echo "error: set AIRLEAN_SPEC (or pass a launch-spec JSON as \$2)" >&2
exit 2
