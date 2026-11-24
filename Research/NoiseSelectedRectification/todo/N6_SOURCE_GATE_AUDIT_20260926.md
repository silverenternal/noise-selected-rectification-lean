# N6 final theorem/source gate audit (2026-09-26)

N6 remains `pending` because its declared dependencies include the still-open
N3 physical cell assembly and the final same-allocation posterior composition.
The current source gate is checked against the active second-stage evidence:

- `lake build` currently replays all registered modules successfully.
- `scripts/NSRTrustedBoundary.lean` checks the transitive VPSP boundary.
- `scripts/NSRAuditCoverage.py` reports cited-source and import-closure
  coverage with no missing or uncovered sources.
- N1/N2/N3 conditional middleware keeps its caller hypotheses explicit; no
  generic physical transport or final posterior theorem is promoted.

The specialized fixed-slice and local finite-noise atoms are therefore usable
source nodes, but they do not satisfy the N6 acceptance condition. The
remaining gate is: close N3 physical image/gap transport and common-tail
reassembly, then perform the final dependency/comparator audit. Until that
happens, N6 is pending rather than completed.

Current replay evidence (2026-09-26): `lake env lean scripts/NSRTrustedBoundary.lean`
reports 18,428 VPSP declarations; `python3 scripts/NSRAuditCoverage.py` reports
667 cited sources and 1,567 import-closure sources with 0 missing and 0
uncovered; `jq empty todo.json` and `git diff --check` pass. These checks
validate registration and dependency coverage, while the blocked composition
conditions above remain unresolved.
