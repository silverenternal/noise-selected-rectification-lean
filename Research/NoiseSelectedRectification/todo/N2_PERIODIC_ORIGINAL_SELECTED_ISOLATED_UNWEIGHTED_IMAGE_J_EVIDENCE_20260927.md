# Original selected isolated unweighted image (J)

`N2PeriodicOriginalSelectedIsolatedUnweightedImageJ20260927.lean` uses the
literal original selected cells, their actual nonlinear selected chart images,
the actual selected physical inverse, and its reciprocal forward determinant.
`originalSelected_gaussianJacobian_image_eq_priorCell` proves exactly that the
chart integral of inverse Jacobian times normalized physical Gaussian equals
the same cell's standard Gaussian prior mass. The proof instantiates the
already-proved selected-cell COV theorem with residual-likelihood parameter
zero, for which the total-field likelihood is identically one. This is an
algebraic way to extract the unweighted Gaussian COV identity; zero is not
used as a posterior noise level.

For every original isolated-labelled selected cell,
`originalSelected_isolatedRootGq_imageJ_eq_priorCell` inserts the literal live
intrinsic `closedGridDerivedIntrinsicGqIntegrand` at its selected root and
proves that its unweighted image integral is this root value times the same
cell's prior mass. `originalSelected_isolatedRootGq_imageJ_ofReal_eq_charge`
identifies the real image integral with the `ENNReal` charge used for the
countable sum. Actual source-cell disjointness and the prior's probability
normalization give

```
sum_i J_i <= (1 + 924^q + 462^q + 3234^q) / pi.
```

This is a finite **unweighted** image (J) budget conditional on the existing
`hnonescape` premise. The original selected allocation, its chart images, and
this (J) contain no epsilon parameter, so this theorem gives no
`O(epsilon^2)` bound. The separate
`N2PeriodicOriginalSelectedIsolatedRootWeightedCharge20260927` charges live
root `G_q` against true physical-source residual likelihood and does have an
`O(epsilon^2)` bound. The conditional mixed-charge theorem still requires a
uniform comparison of its isolated (J) to that likelihood to obtain the
desired two-scale bound; the exact unweighted COV identity does not supply it.
No generic intrinsic Hausdorff-owner/coarea theorem is claimed.

Focused validation: `lake env lean
Research/NoiseSelectedRectification/N2PeriodicOriginalSelectedIsolatedUnweightedImageJ20260927.lean`
passes. The four printed theorem axiom lists contain only `propext`,
`Classical.choice`, and `Quot.sound`; no `sorry` or project axiom occurs.
