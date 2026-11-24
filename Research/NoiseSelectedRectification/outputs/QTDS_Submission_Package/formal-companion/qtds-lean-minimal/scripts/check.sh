#!/usr/bin/env bash
set -euo pipefail

python3 - <<'PY'
from pathlib import Path
source = Path("QTDSLeanCore.lean").read_text()
imports = [line.strip() for line in source.splitlines() if line.startswith("import ")]
expected = [
    "import Mathlib.Analysis.Calculus.Deriv.Basic",
    "import Mathlib.Analysis.Calculus.ContDiff.Defs",
]
if imports != expected:
    raise SystemExit(f"unexpected imports: {imports!r}")
for forbidden in ("sorry", "sorryAx", "axiom ", "opaque "):
    if forbidden in source:
        raise SystemExit(f"forbidden proof escape marker found: {forbidden}")
print("QTDSLeanCore: imports and proof-marker scan passed")
PY

lake build QTDSLeanCore
lake env lean scripts/QTDSCoreTrustedBoundary.lean
