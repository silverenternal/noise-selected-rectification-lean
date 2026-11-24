# N2 F-derived local physical image domination (2026-09-26)

`N2ActualSliceLocalFiniteDomination20260926.lean` proves
`exists_actualZeroSlice_local_finite_image_integral_bound`. For every actual
clean-stratum base point and owner, it produces a positive radius `r` and a
finite constant `C` from the tangent Jacobian on the F-derived closed ball.
For every measurable subcell of that ball and every nonnegative measurable
physical observable `w`, it proves

```text
∫⁻ z in actualZeroSlice '' cell, w z ∂H^k
  ≤ C * ∫⁻ t in cell, w (actualZeroSlice t) ∂H^k.
```

This is a genuine physical Hausdorff producer. Its inputs are the existing
actual zero-slice weighted area theorem and continuity of the actual tangent
Jacobian; compactness of the closed tangent ball produces the finite bound.
The orientation is physical image integral bounded by source pullback. No
abstract physical transport certificate or majorant inequality is assumed.

The theorem is local: `C` and `r` depend on the base point and owner. The
source cell is a tangent subcell of the actual zero slice, not a proved image
of a promoted disjointified allocation cell. Its `H^k` measure is not the
ambient square-COV volume. Consequently it does **not** supply Route-A's
single constant `C` over all countably many cells, nor the epsilon-dependent
likelihood bound by the intrinsic `G_q` integrand, nor the cell image/gap
identification required for the actual posterior. These are the earliest
remaining typed boundaries after this local producer.

Verification from the repository root:

```sh
lake env lean Research/NoiseSelectedRectification/N2ActualSliceLocalFiniteDomination20260926.lean
lake build
lake env lean scripts/NSRTrustedBoundary.lean
python3 scripts/NSRAuditCoverage.py
python3 scripts/NSRSecondStageAudit.py
```

The declaration reports only `propext`, `Classical.choice`, and `Quot.sound`.
