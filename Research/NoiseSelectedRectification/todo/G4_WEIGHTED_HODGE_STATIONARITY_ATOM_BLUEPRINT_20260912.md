# G4 weighted-Hodge stationarity atom blueprint (2026-09-12)

This atom isolates the abstract real inner-product orthogonality calculation used by a
future stationarity argument. Given a subspace `G`, the vector must both
belong to `G` and be orthogonal to every vector of `G`. These two independent
hypotheses imply that it vanishes (or is bounded by the approximate
orthogonality defect). Orthogonality alone is insufficient.  The node is
strictly local and does not assume an OU operator, a closed quotient domain, or
a nonlinear Brenier graph limit.

Promotion gate: accept only after the named declarations compile and their
axioms are checked.  Retirement gate: do not use this atom as evidence for a
global stationarity or dissipation theorem without the missing domain and
integrability hypotheses.
