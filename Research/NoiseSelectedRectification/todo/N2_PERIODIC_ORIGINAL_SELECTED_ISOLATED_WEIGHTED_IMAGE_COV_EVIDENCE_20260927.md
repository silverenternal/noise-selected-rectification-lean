# Original selected isolated likelihood-weighted image COV

`N2PeriodicOriginalSelectedIsolatedWeightedImageCOV20260927.lean` uses the
original disjointified selected cells and their actual canonical selected
charts. It does not substitute the explicit isolated-root atlas. The image
integrand evaluates the live intrinsic root `G_q` at the selected base and
multiplies the actual selected inverse Jacobian by the normalized physical
Gaussian density and residual Gaussian likelihood evaluated at that same
selected physical inverse.

`isolatedRootGq_weighted_image_eq_owner` proves an exact real integral
identity: for each original isolated-labelled index, this likelihood-weighted
chart-image integral equals the root `G_q` value times the residual-likelihood
integral over that very same original physical owner cell. The proof applies
`selectedCell_gaussianLikelihood_inverseCOV` and does not posit an image
occupancy constant or a second allocation.

`weighted_image_sum_le_quadratic` converts each real integral to `ENNReal` and
uses the established root-weighted same-owner physical charge theorem. For
every `epsilon > 0`, its countable sum is at most

```
((1 + 924^q + 462^q + 3234^q) / pi)
  * (selectedIsolatedLikelihoodConstant * epsilon^2).
```

The original selected allocation's `hnonescape` premise remains. The
likelihood factor is part of the integrand and is essential to the quadratic
bound. The separate unweighted image `J` is independent of `epsilon`, equals
root `G_q` times original owner-cell prior mass, and is only known to have a
finite constant budget. Thus these theorems do not discharge the conditional
isolated `J` comparison or the generic intrinsic Hausdorff-owner/coarea node;
N2 remains `in_progress`.

Focused Lean compilation passes. Both printed theorem axiom lists contain
only `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx` or
project axiom. The full `scripts/check_nsr_trusted_boundary.sh` audit passes.
