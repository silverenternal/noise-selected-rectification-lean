# N2 affine normalized physical `Spec` obstruction (2026-09-27)

`N2AffineNormalizedPhysicalSpecObstruction20260927.lean` specializes the
fixed-envelope obstruction to the literal affine common-frame normal factor.
It defines

```text
affineNormalizedNormalKernel ε t
  = ofReal(exp(-t²/ε²)) / ofReal ε
```

and proves that no finite ENNReal majorant on any interval `(0,b)` can bound
this kernel for all positive rational noise levels below `epsilonMax`.  It
then proves that a `P2NSRSPhysicalMajorant.Spec` whose cell contains such a
one-sided normal interval is impossible: `Spec.dominates` would produce the
forbidden majorant, while `Spec.summable` supplies its finite integral.

This is a scoped obstruction to the **pointwise fixed physical-majorant route**
for the affine witness.  It does not obstruct the already-proved integrated
common-frame budget (`N2AffineGlobalPhysicalProductDensity20260926`) or a
rescaled-normal envelope/cell-integral route.  It does not identify affine
global-coordinate cells with generic canonical physical cells, and it does
not promote the generic `N2_NORMAL_TO_PHYSICAL_SPEC` task to complete.

Focused validation:

```text
lake env lean Research/NoiseSelectedRectification/N2AffineNormalizedPhysicalSpecObstruction20260927.lean
```

The focused build succeeds.  Printed axioms are only `propext`,
`Classical.choice`, and `Quot.sound`; no `sorryAx` or user axiom is reachable.
