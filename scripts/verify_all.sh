#!/usr/bin/env bash
# Delegates to the repository root verify_all.sh so both ./verify_all.sh and
# ./scripts/verify_all.sh invoke the exact same verification pipeline.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
exec "$ROOT/verify_all.sh" "$@"
