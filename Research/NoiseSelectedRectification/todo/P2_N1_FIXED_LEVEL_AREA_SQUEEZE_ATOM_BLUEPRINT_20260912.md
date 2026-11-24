# Blueprint: fixed-level area-squeeze and Jacobian integral atoms

The existing `P2NSRSFixedLevelHausdorffBounds.lean` contains an independently
checkable package on one compact owned tangent cell.  The target atom is the
same-cell conjunction of compactness/Borel ownership, injectivity, a positive
continuous metric-Jacobian window, two-sided secant bounds, and normalized
Hausdorff mass inequalities.  A second atom gives the corresponding upper and
lower set-Lintegral squeeze for the Jacobian window.

These are inequalities and measurability certificates only.  They do not state
the missing nonlinear injective area formula, coarea disintegration, or a
global physical-cell `G_q` estimate.

## Current boundary check (2026-09-13)

The remaining A3 obligation is now recorded as an explicit library boundary:
Mathlib exposes the Lipschitz Hausdorff image inequalities used below, but no
theorem identifying `μH[k] (f '' K)` with the integral of the rectangular
metric Jacobian for an injective nonlinear `f : K → E`.  The project therefore
must not add a local axiom or a theorem with an analytic hypothesis hidden in
its name.  The next admissible implementation is an externally cited Simon
area-formula lemma, connected to these Lean atoms by an explicit hypothesis or
an independently formalized proof.  Until that bridge exists, this atom stays
`in_progress` and the certificates below remain the strongest verified result.
