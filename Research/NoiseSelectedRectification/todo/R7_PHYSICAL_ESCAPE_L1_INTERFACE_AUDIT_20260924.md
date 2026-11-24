# R7 physical-to-escape `L1` interface semantic audit

`R7PhysicalEscapeL1Interface20260924` uses one literal chain throughout.
Its physical space is `ℝ × ℝ` with `scalarPhysicalReferenceMeasure`; its
tagged space is `(ℝ × ℝ) × ℝ` with `r7TaggedTargetReference`; and its escape
space is `EscapeSign × ℝ` with the weighted reference
`escapePositiveReference.withDensity (escapeSquareLogDensity A)`.

The compared source densities are precisely the normalized full posterior and
the separately normalized selected-head candidate.  Their tagged densities
are precisely `D L beta` and `Q L beta T n`; their escape densities are
precisely the a.e.-inverse densities of the corresponding normal marginals.
The assumptions `A > 0` and positive raw head mass are consumed by the real
CoV and candidate normalization respectively.

The first theorem proves an inequality.  This direction is forced by normal
marginalisation: the escape coordinate forgets the normal variable, so an
exact physical/escape `L1` equality would be false without an additional
same-sign or fibre-sufficiency hypothesis.

The successor theorem permits the reference and both escape densities to move
with `A_n = log (1 + T(n+1))`.  Positivity of this exact scale is obtained from
the supplied nonnegative critical-root sequence.  The upper bound uses the
same successor index `n+1`, the same `T`, and the same `beta = 1/2` as the
physical endpoint.

This closes the named density-`L1` transport interface.  It does not identify
the half-`L1` functional with supremum-over-events total variation, prove a
uniform target limit, or prove priority.

The final exported convergence theorem now instantiates the formerly external
root and nonnegativity hypotheses with `criticalRootSequence`.  Root selection
itself is proved, canonical, and audited separately in
`R7_CRITICAL_ROOT_SELECTION_AUDIT_20260924.md`.
