#!/usr/bin/env bash
set -euo pipefail

project_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
research_dir="$project_root/Research/NoiseSelectedRectification"
report_path="${TMPDIR:-/tmp}/noise_selected_rectification_axioms.log"

cd "$project_root"

if rg -n '^\s*(axiom|opaque)\b|\bsorry\b' "$research_dir" -g '*.lean'; then
  echo "Rejected: project axiom, opaque declaration, or sorry token found." >&2
  exit 1
fi

while IFS= read -r lean_file; do
  module_name="${lean_file#"$project_root/"}"
  module_name="${module_name%.lean}"
  module_name="${module_name//\//.}"
  if ! rg -Fxq "import $module_name" "$project_root/scripts/NSRTrustedBoundary.lean"; then
    echo "Rejected: $module_name is missing from the transitive trusted-boundary audit." >&2
    exit 1
  fi
done < <(find "$research_dir" -maxdepth 1 -type f -name '*.lean' | sort)

: >"$report_path"
while IFS= read -r lean_file; do
  lake env lean "$lean_file" >>"$report_path" 2>&1
done < <(find "$research_dir" -maxdepth 1 -type f -name '*.lean' | sort)

# Independently traverse every loaded VPSP declaration.  This closes the gap
# where an unprinted helper theorem could depend on a project axiom while the
# selected public `#print axioms` declarations remained clean.
lake env lean "$project_root/scripts/NSRTrustedBoundary.lean" >>"$report_path" 2>&1

python3 - "$report_path" <<'PY'
from pathlib import Path
import re
import sys

text = Path(sys.argv[1]).read_text(encoding="utf-8")
if "sorryAx" in text:
    raise SystemExit("Rejected: sorryAx appears in Lean axiom output.")

allowed = {"propext", "Classical.choice", "Quot.sound"}
unknown: set[str] = set()
for block in re.findall(r"depends on axioms:\s*\[(.*?)\]", text, flags=re.S):
    names = {name.strip() for name in block.replace("\n", " ").split(",") if name.strip()}
    unknown.update(names - allowed)

if unknown:
    formatted = ", ".join(sorted(unknown))
    raise SystemExit(f"Rejected: non-whitelisted axioms in exported theorem checks: {formatted}")

print("NSR trusted-boundary check passed: no sorry/custom axiom/opaque source; "
      "reported axioms are standard Lean foundations only.")
print("Scope warning: this is a proof-term trust check, not a semantic validation "
      "of theorem hypotheses or intended-object instantiation; see "
      "Research/NoiseSelectedRectification/ASSUMPTION_TRUST_AUDIT.md.")
PY
