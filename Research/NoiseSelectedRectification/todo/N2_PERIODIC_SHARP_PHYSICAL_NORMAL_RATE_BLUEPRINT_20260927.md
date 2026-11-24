# Periodic physical normal rate: sharp obstruction blueprint (2026-09-27)

## Same physical object

Use the actual second-stage periodic map `F(s,h) = (h sin(πs), h(h-1))`,
its literal sheet tube `|h| ≤ 1/2`, and its actual residual energy
`‖F(s,h)‖²`.  No chart reallocation or substitute likelihood is involved.

## Atomic target

The existing global lower bound is `‖F(s,h)‖² ≥ h²/4` on the tube.
At `(s,h)=(0,1/2)` equality holds.  Consequently, for every
`c > 1/4`, an actual tube point violates `c h² ≤ ‖F(s,h)‖²`.
Prove both statements in Lean.  The first certifies the optimal uniform
normal Gaussian rate; the second rules out promoting a stronger frozen
zero-section rate to the whole physical tube.

## Relation to the open generic interfaces

The selected inverse COV has an exact live tangent/live normal Gram
factorization in `N2SelectedCellActualTangentGqBridge20260926`.  Comparison
with the zero-section `G_q` still requires
`HasActualInverseSameCellDistortion`, and physical transport also needs
the selected chart image, area/COV identity, and countable weighted budget.
This sharp rate obstruction does not disprove a weaker envelope with a
proved distortion constant, and it does not show that a specific canonical
selected cell reaches the endpoint.  It proves that the literal whole sheet
tube cannot inherit the frozen normal rate merely from intrinsic `G_q`.

## Verification gate

Compile the dedicated Lean module and inspect `#print axioms`; the result
may be registered as a passed obstruction atom, while both generic N2
physical transport and common `G_q` majorant remain open.
