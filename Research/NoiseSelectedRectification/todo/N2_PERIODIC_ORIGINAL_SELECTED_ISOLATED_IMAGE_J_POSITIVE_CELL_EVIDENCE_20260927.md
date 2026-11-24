# Positive original isolated image charge

`N2PeriodicOriginalSelectedIsolatedImageJPositiveCell20260927.lean` closes the
positive-cell question for the **actual chosen disjointified** near-level
allocation, conditional on its existing `HasCanonicalNearLevelNonescape`
premise and nonempty zero fibre.

Every original sheet-centred reciprocal-grid source is a ball of radius at
most one about height zero, so every point in it has height strictly below
one. The near-level set contains a nonempty open patch immediately above the
isolated root `(0,1)`. All allocated points in that patch therefore have
isolated labels. The literal standard Gaussian prior is positive on every
nonempty open set; countable subadditivity then forces at least one original
isolated-labelled owner cell to have strictly positive prior mass.

At each isolated root the live `closedGridDerivedIntrinsicGqIntegrand q` is
strictly positive. The existing exact same-cell unweighted COV identity
therefore makes that owner's unweighted chart-image charge `J_i` strictly
positive for every `q`. Since `J_i` is independent of noise, the theorem
`no_uniform_quadratic_originalSelected_isolated_imageJ_sum` proves, for every
finite real `C`, that the countable original isolated image-charge sum cannot
satisfy `sum J_i ≤ ofReal (C * epsilon²)` for all `epsilon>0`.

The separate **likelihood-weighted** original selected chart-image integral
does satisfy an `O(epsilon²)` bound. This result proves that its quadratic
bound cannot be transferred to the fixed unweighted `J` with a finite
noise-independent factor. The conditional `hnonescape` premise is not proved
here, and no generic Hausdorff-owner/coarea theorem is asserted.

Validation: focused `lake env lean` passes. The printed axiom lists for
positive isolated-union mass, positive owner-cell existence, and the
no-uniform-quadratic theorem contain only `propext`, `Classical.choice`, and
`Quot.sound`.
