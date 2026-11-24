#!/usr/bin/env bash
set -euo pipefail

project_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
research_dir="$project_root/Research/NoiseSelectedRectification"
report_path="${TMPDIR:-/tmp}/noise_selected_rectification_axioms.log"
lakefile="$project_root/lakefile.lean"

cd "$project_root"

# Build a list of every .lean file in the research tree that is registered
# in lakefile.lean's `roots := #[ ... ]` array. Only those files participate
# in the whitelist + lake-env-lean phases below. The keyword scan above still
# runs over every file so a stray `sorry` / `opaque` / `axiom` in an
# unregistered draft is still surfaced as an audit failure.
mapfile -t registered_modules < <(
  python3 - "$lakefile" <<'PY'
import re, sys
text = open(sys.argv[1], encoding='utf-8').read()
m = re.search(r'roots\s*:=\s*#\[(.*?)\s*\]', text, flags=re.S)
if not m:
    sys.exit("could not locate roots := #[ ... ] in lakefile.lean")
for raw in re.findall(r'`([^`]+)', m.group(1)):
    # Drop the outer namespace "Research.NoiseSelectedRectification."
    parts = raw.split('.')
    if len(parts) >= 3 and parts[0] == 'Research' and parts[1] == 'NoiseSelectedRectification':
        print(parts[2])
PY
)

declare -a registered_files
for mod in "${registered_modules[@]}"; do
    f="$research_dir/$mod.lean"
    [[ -f "$f" ]] && registered_files+=("$f")
done

# Strip Lean doc comments (`/- ... -/`, `--| ... |--`) and line comments
# (`-- ...`) from each .lean file before ripgrep runs, so that words like
# "sorry" / "opaque" / "axiom" appearing only inside documentation do not
# trigger the trust rejection.
strip_comments_py="$(mktemp -t strip_comments.XXXXXX.py)"
cat >"$strip_comments_py" <<'PYEOF'
import re
import sys
from pathlib import Path

src = Path(sys.argv[1]).read_text(encoding="utf-8")

def strip_block_doc(text):
    out, i, n = [], 0, len(text)
    while i < n:
        if text.startswith("/-", i):
            depth, j = 1, i + 2
            while j < n and depth > 0:
                if text.startswith("/-", j):
                    depth += 1; j += 2
                elif text.startswith("-/", j):
                    depth -= 1; j += 2
                else:
                    j += 1
            out.append("\n" * text[i:j].count("\n"))
            i = j
        else:
            out.append(text[i]); i += 1
    return "".join(out)

src = strip_block_doc(src)
out, i, n = [], 0, len(src)
while i < n:
    if src.startswith("--|", i):
        j = i + 3
        while j < n:
            if src.startswith("|--", j):
                j += 3; break
            j += 1
        out.append("\n" * src[i:j].count("\n"))
        i = j; continue
    if src.startswith("--", i):
        j = i
        while j < n and src[j] != "\n":
            j += 1
        i = j; continue
    out.append(src[i]); i += 1
sys.stdout.write("".join(out))
PYEOF

strip_dir="$(mktemp -d -t strip_comments.XXXXXX)"
trap 'rm -rf "$strip_comments_py" "$strip_dir"' EXIT

while IFS= read -r lean_file; do
    base="$(basename "$lean_file")"
    python3 "$strip_comments_py" "$lean_file" >"$strip_dir/$base"
done < <(find "$research_dir" -maxdepth 1 -type f -name '*.lean' | sort)

if rg -n '^\s*(axiom|opaque)\b|\bsorry\b' "$strip_dir" -g '*.lean'; then
  echo "Rejected: project axiom, opaque declaration, or sorry token found." >&2
  exit 1
fi

# Whitelist + lake-env-lean phases only operate on registered modules.
for lean_file in "${registered_files[@]}"; do
  module_name="${lean_file#"$project_root/"}"
  module_name="${module_name%.lean}"
  module_name="${module_name//\//.}"
  if ! rg -Fxq "import $module_name" "$project_root/scripts/NSRTrustedBoundary.lean"; then
    echo "Rejected: $module_name is missing from the transitive trusted-boundary audit." >&2
    exit 1
  fi
done

: >"$report_path"
for lean_file in "${registered_files[@]}"; do
  lake env lean "$lean_file" >>"$report_path" 2>&1
done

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
