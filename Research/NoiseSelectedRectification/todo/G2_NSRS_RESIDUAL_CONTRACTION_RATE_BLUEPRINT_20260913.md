# Actual NSR-S residual contraction rate blueprint

The probabilistic mechanism is the classical exponential/Chernoff bound
combined with a Laplace evidence lower bound, not a claim of mathematical
first discovery. Existing project `P1EnergyGapPosteriorTail` proves the
generic likelihood/evidence inequality and `P1RadialTwoScaleComplement`
already uses an epsilon-sqrt-log threshold for a specific radial witness.
The new atom instantiates a shrinking threshold for the general actual NSR-S
posterior using its F-derived local evidence; no global tail/coarea bridge
is needed and no new probabilistic principle is asserted.

Use `exists_minimumRank_fullEvidence_floor` to obtain an attained minimum
rank q and c>0, epsilon0>0 with `Z_epsilon >= c * epsilon^q` on the small-noise
window. For a>0 define

`delta(q,a,epsilon) = epsilon * sqrt(2*(q+a)*log(1/epsilon))`.

At `0<epsilon<=1`, delta is nonnegative and on the measurable region
`delta <= norm residual`, the actual likelihood is at most
`exp(-delta^2/(2epsilon^2)) = epsilon^(q+a)`. Probability prior mass is at
most one. Divide by the *derived* evidence floor to obtain
`posterior(region).toReal <= c^-1 * epsilon^a`.

Keep minimum-rank attainment and minimality in the public conclusion. The
constant and small-noise window are independent of a. Derive posterior tail
convergence from the positive real-power limit. Verify delta itself tends to
zero using the classical power-times-log limit.

This controls residual norm, including for nonproper maps. It does not prove
spatial tightness, distance-to-fibre control, a Hausdorff posterior limit, an
optimal contraction rate or countable `G_q` tail domination. Final theorem
must accept actual NSR-S geometry/prior rather than a supplied evidence
floor. Focused compile and standard-three axiom checks are required.
