# R7 branch and automation registration (2026-09-18)

Two final R7 modules independently compile without `sorryAx` and are now
registered:

* `R7BranchFixedMatrixPolynomialPhaseLeanAtoms.lean` proves branch-weight sum,
  fairness iff equal weights, and the doubled-identity non-fairness witness;
* `R7LeanAutomationTailDiscovery.lean` records replayable automation probes
  that rediscover the uniform-tail bound and normalize the shifted-tail
  exponent.

The second file is an automation/discovery artifact, not a new global theorem.
Neither module closes the moving-head limit or the full NSR-S matrix theorem;
R7 remains `priority_unverified`.
