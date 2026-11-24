# Compact-cell Gaussian scaling blueprint

Parameters for the analytic statement: finite-dimensional real inner-product
spaces E, A, T with Borel volume; a fixed continuous linear equivalence
`e : E ≃L[ℝ] A×T`; a compact set S⊆E; and a∗∈A. Prove existence of K≥0,
independent of positive epsilon, such that

`integral_S exp(-norm((e w).fst-a∗)^2/(2 epsilon^2)) dw ≤ K epsilon^finrank(A)`.

Use the actual pushforward Haar scalar of e, the compact tangent projection
of e(S), product integration, translation invariance, and normal-only scalar
change of variables. Then instantiate e with the actual NSR-S product
derivative followed by WithLp.ofLp, S with its preimage of the compact chart
cell, and consume the previously proved actual physical-cell estimate.

No arbitrary Gaussian budget or analytic convergence premise is introduced.
The resulting K remains local to the compact chart. General intrinsic G_q
comparison and countable summability remain separate obligations.

Finally derive a positive-radius actual cell at any declared stratum point
from `HasCleanStratumCompatibility` and `HasLocalStratumOwnership`. Construct
the raw target-to-ambient equivalence internally as the inverse of the
existing product derivative equivalence. This discharges all compact-cell,
target containment, inverse agreement and C1 premises in the local
epsilon-power theorem; only the F-side and Gaussian-prior certificates
remain inputs.
