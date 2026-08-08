# O2-2 derivative-linked `J_perp` atlas specialization

## Strengthened result

`P1DerivativeLinkedEnergyAtlasCertificate.lean` closes the precision gap
between a generic tube-envelope scale list and a true nonlinear residual
derivative.  It specializes an
`IntrinsicEnergyAtlasGeometryCertificate` with a real map

```text
f : R^d → R^m,
```

a `C¹` certificate, and one real chart basepoint per atlas index.  Every
basepoint is required to satisfy the actual derivative-surjectivity condition
on `Df`; the module then derives its canonical normal restriction, normal
restriction surjectivity, and membership in Mathlib's strict-IFT local product
chart.

The crucial scale link is coordinatewise, not a detached scalar assertion:

```text
normalScale(i,k) = singularScale((Df(basepoint_i))*, k).
```

The generic normal-coordinate count is written as the finite rank of `R^m`
(and proved equal to `m`), so this coordinate list has exactly the index type
used by Mathlib's singular-value theorem.  Lean then derives

```text
prod_k normalScale(i,k) = sqrt(det(Df(basepoint_i) Df(basepoint_i)*)),
```

which is the actual residual `J_perp` Gram factor.  Positivity follows from
the real submersion hypothesis.  The final theorem pairs this derived
derivative identity with the pre-existing intrinsic, uniform allocated-atlas
tail theorem; it does not add a second tail proof.

## Remaining boundary

This establishes local basepoint-level identification of every tail-budget
normal-scale product with a real `Df` Gram factor.  It does not yet construct
the full countable atlas, its chart maps, or its singular-scale coordinates
from an arbitrary `f`; those are still the nonlinear chart/normal-bundle
construction problem.  Nor does it prove nonlinear coarea or identify the
generic coordinate-chart Jacobian with a full fibrewise Hausdorff density.

## Verification

From `docs/formal_architecture_lean4`:

```bash
lake env lean Research/NoiseSelectedRectification/P1DerivativeLinkedEnergyAtlasCertificate.lean
rg -n '\\b(sorry|axiom|opaque)\\b' Research/NoiseSelectedRectification/P1DerivativeLinkedEnergyAtlasCertificate.lean
```

The printed dependency reports contain no `sorryAx`.
