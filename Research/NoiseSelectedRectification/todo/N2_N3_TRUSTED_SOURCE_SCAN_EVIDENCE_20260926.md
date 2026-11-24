# N2/N3 trusted-source scan (2026-09-26)

The active second-stage modules were scanned for executable `sorry`/`axiom`
constructs and replayed through the transitive trusted-boundary checker.  The
matches in source text are only `#print axioms` commands and explanatory
comments; no executable `sorryAx` or user axiom is reachable.

Checked modules include the promoted-cell COV/base files, the physical `Spec`
adapter, the disjointification countermodel, and the N3 finite-head/Spec-tail
callers.  The authoritative replay reports 18,338 VPSP declarations and only
`propext`, `Classical.choice`, and `Quot.sound` at the accepted logical
boundary.
