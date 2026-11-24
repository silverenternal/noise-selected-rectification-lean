# Original selected isolated root-weighted charge

`N2PeriodicOriginalSelectedIsolatedRootWeightedCharge20260927.lean` constructs
`originalSelectedIsolatedRootWeightedCharge` for the literal original
disjointified isolated-labelled cells. Its intrinsic factor is the live
`closedGridDerivedIntrinsicGqIntegrand` at each actual selected base; its other
factor is the true residual-Gaussian likelihood of that same physical cell.
No replacement atlas or per-cell assumed budget is used.

The selected base is the corresponding isolated root, so the existing live
root envelope gives a uniform multiplier. Disjointness of the original cells
and `lintegral_iUnion` yield

```
sum_i J_i <= C_q * likelihood(original selected isolated-label union)
        <= C_q * selectedIsolatedLikelihoodConstant * epsilon^2.
```

`originalSelected_allLabel_rootWeightedCharge_le` instantiates the existing
conditional all-label mixed theorem with this concrete `J`, alongside the
original sheet projected-`G_q` charges. `lake env lean
Research/NoiseSelectedRectification/N2PeriodicOriginalSelectedIsolatedRootWeightedCharge20260927.lean`
passes; the four printed theorem axiom lists contain only `propext`,
`Classical.choice`, and `Quot.sound`.

This `J` is a likelihood-weighted **physical-source** intrinsic root charge.
It differs from the unweighted intrinsic `G_q` integral on the actual chosen
isolated chart image. That image integral now has an exact same-cell
Gaussian/Jacobian transfer and a finite countable prior-mass budget in
`N2PeriodicOriginalSelectedIsolatedUnweightedImageJ20260927.lean`. Its
allocation is independent of epsilon, so the transfer does not give this
likelihood-weighted charge's `O(epsilon^2)` estimate. A uniform pointwise
comparison on fixed-radius replacement charts is false by the existing
Gaussian transfer obstruction.
