# Fixed-noise compact-time evidence floor

Inputs: a probability prior on a measurable space, an energy measurable in
space, nonnegative everywhere, and continuous in time at every spatial
point. Use the actual likelihood and normalizedWeight from
`P3FiniteNoiseProbabilityCurve`.

First derive continuity of the evidence integral using domination by one.
Then take the attained minimum on a nonempty compact time set and use the
already-proved strict positivity of the actual evidence. For the empty set,
return any positive bound since the universal statement is vacuous. No
evidence-floor hypothesis is permitted.

Finally derive a finite uniform upper bound for normalizedWeight on that
compact time set from likelihood ≤ 1 and the positive evidence floor. The
constant may depend on the fixed noise scale and on the time set. This
does not yield uniformity as noise tends to zero, a derivative, or a PDE.

Acceptance: focused source build and printed axioms, all limited to the
standard three axioms; no edits to the predecessor curve or integration
files, lake configuration, execution ledger, or audits.
