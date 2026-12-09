#!/usr/bin/env bash
set -euo pipefail

export PATH="$HOME/.elan/bin:/opt/homebrew/bin:/usr/local/bin:$PATH"
export PYTHONHASHSEED=0
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

echo "=== CLEAN-ROOM LEAN 4 KERNEL BUILD (lake clean && lake build) ==="
cd "$ROOT/lean"
lake clean
lake build

echo "=== ZERO-TRUST EXTERNAL VERIFICATION SUITE ==="
cd "$ROOT"
PYTHON_BIN="${PYTHON_BIN:-$ROOT/.venv/bin/python}"
if [ ! -x "$PYTHON_BIN" ]; then
  PYTHON_BIN="$(command -v python3)"
fi
"$PYTHON_BIN" "$ROOT/scripts/verify_all.py"
