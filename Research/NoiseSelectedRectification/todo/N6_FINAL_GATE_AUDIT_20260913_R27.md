# N6 final-gate coverage audit R27 (2026-09-13)

## Scope and findings

Read all six named Phase 0–5 plans, the authoritative execution ledger,
`FINAL_GATE_CHECKLIST_20260912.md`, and `../todo.json` against their stated
acceptance conditions. This is a documentation/coverage audit, not a new
proof or a whole-project Lean replay.

Unlike a status-only recheck, this audit found and repaired current-language
conflicts and acceptance clauses omitted from the short checklist:

- The ledger described an old failed distortion-factor search as still open,
  despite the later scalar proofs. It now explicitly labels that failure
  historical and names `../P2ENNRealDistortionScalarLimit.lean` as the current
  scalar result. The normal-tube application remains open; the exact local
  inverse-slice area identity is not reclassified as open.
- The checklist now distinguishes the retired fixed physical pointwise
  majorant from the open rescaled/cell-integral budget comparison.
- The checklist records existing local COV/measurability without inferring
  global fibre/coarea or ownership/energy control.
- Phase 3's uniqueness-or-path-dependence and literature conditions, and
  Phase 4's solution theory/operator comparison and conditional Brenier
  requirements, are now visible in the checklist rather than omitted.
- Old build counts are explicitly historical, not described as the current
  transitive declaration count.

## Acceptance coverage

| Phase | Acceptance requirements retained | Current disposition |
|---|---|---|
| 0 | Archive/source commit, reproducible builds, submitted result distinguished from later claims | G0-1/G0-2 passed in the ledger with historical build evidence; this audit does not re-run or enlarge those checks |
| 1 | Exact hypotheses/sharpness, theorem-number implication table, non-equivalence, promote/narrow/retire decision | G1-1/G1-2 in_progress; fixed physical pointwise route retired; literal intrinsic-budget comparison unresolved |
| 2 | Statement/blueprint first, F-derived fields and bounds, common cells for scalar/test integrals, sharpness, successful comparator audit | Local/witness/conditional subnodes exist; general area/budget/posterior and G1 survival remain required; G2-1/G2-2/G2-3 in_progress |
| 3 | Continuous probability curve, finite identified distributional equation, compact-time uniform limit, uniqueness or path dependence, literature comparison | G3-1/G3-2 blocked; checklist now includes all five requirement groups |
| 4 | Closed operator/domain, solution theory, distinct stationarity and dissipation, uniqueness/quantitative convergence for any Brenier claim, operator comparison | G4-1 blocked; finite-scale OU and abstract Hodge atoms do not discharge these groups |
| 5 | Evidence-linked task rows, permitted status values, explicit blockers, no promotion from examples | Gate order/status/reference checks below pass; N6 remains pending on N3/N4 |

## Reproducible index checks

Run the following from `Research/NoiseSelectedRectification`. File resolution
checks document-relative, project-relative, and repository-relative paths.
Only literal backtick file tokens are counted; declarations, prose, wildcard
expressions, shell commands and bare status names are not file references.
This scope is explicit because earlier audit counts used different scans.

```python
from pathlib import Path
import json, re
root = Path.cwd()
repo = root.parents[1]
plans = ["00_baseline_and_claim_ledger.md",
         "01_post_submission_literature_audit.md",
         "02_geometry_generalisation.md", "03_stratified_posterior_pde.md",
         "04_ou_rectification_ode.md", "05_execution_ledger.md"]
files = [root / "todo" / name for name in plans]
files += [root / "todo/FINAL_GATE_CHECKLIST_20260912.md"]
for path in files:
    tokens = re.findall(r"`([^`\n]+)`", path.read_text())
    refs = [x for x in tokens if re.fullmatch(r"[\w./-]+\.(?:md|lean|log|json)", x)]
    missing = [x for x in refs if not any((base / x).is_file()
               for base in (path.parent, root, repo))]
    assert not missing, (path.name, missing)
    print(path.name, len(refs), len(set(refs)), "missing", len(missing))
def rows(path):
    cells = [[x.strip() for x in line.split("|")[1:-1]]
             for line in path.read_text().splitlines() if line.startswith("|")]
    return [r for r in cells if r and re.fullmatch(r"G\d-\d", r[0])]
ledger = rows(files[-2])
checklist = rows(files[-1])
order = ["G0-1", "G0-2", "G1-1", "G1-2", "G2-1", "G2-2", "G2-3",
         "G3-1", "G3-2", "G4-1"]
assert [r[0] for r in ledger] == [r[0] for r in checklist] == order
assert [r[3] for r in ledger] == [r[2] for r in checklist]
assert [r[3] for r in ledger] == ["passed"] * 2 + ["in_progress"] * 5 + ["blocked"] * 3
tasks = json.loads((root / "todo.json").read_text())["active_tasks"]
assert [(t["id"], t["status"]) for t in tasks] == [
    ("N0", "completed"), ("N1", "in_progress"), ("N2", "in_progress"),
    ("N3", "pending"), ("N4", "completed"), ("N5", "completed"), ("N6", "pending")]
assert {t["id"]: t["depends_on"] for t in tasks} == {
    "N0": [], "N1": ["N0"], "N2": ["N0", "N1"], "N3": ["N1", "N2"],
    "N4": ["N0"], "N5": [], "N6": ["N3", "N4"]}
for task in tasks:
    if "proof_map" in task:
        assert (root / task["proof_map"]).is_file()
print("gate order, statuses, task dependencies and proof-map references: PASS")
```

## Result

At the recorded snapshot the ledger has 156 literal file references (130
unique), the checklist has 10 (10 unique), and Phase 0 has 3 (3 unique);
Phases 1–4 have no literal backtick file tokens. All 169 scanned references
resolve. These counts exclude this audit itself. The ten gates remain in the
exact required order. The corrected ledger/checklist and `todo.json` agree. No missing
acceptance condition is treated as proved. The research goal and N6 remain
incomplete; this audit cannot certify a general NSR-S, weak-PDE or OU theorem.
