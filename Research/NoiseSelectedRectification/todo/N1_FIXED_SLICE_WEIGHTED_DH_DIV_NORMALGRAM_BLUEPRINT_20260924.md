# N1 fixed-slice weighted `dH / J` interface

## Atomic target

Use the already checked compact Borel actual-zero-slice weighted area theorem on a single returned radius.  Specialize its arbitrary nonnegative target weight to

\[ z \mapsto \operatorname{ofReal}(w(z)/\operatorname{normalGram}(z)). \]

The output is an exact restricted integral identity: the physical `dH / J` integral over the literal slice image equals the tangent Hausdorff integral with the actual slice metric Jacobian multiplied by the pulled-back live reciprocal normal Gram.

## Inputs and semantic boundary

Inputs are only the actual NSR-S skeleton, clean compatibility, local stratum ownership, a literal stratum point, a Borel tangent subcell, and measurable `w`.  The numerator `w` need not be nonnegative because `ENNReal.ofReal` defines the nonnegative measure density.  The denominator is evaluated at the physical image point, so it is not frozen at the chart base.

This is not a nonlinear normal-tube COV, a full coarea theorem, a `sliceCharge` bridge, or countable assembly.  It only exposes the already proved fixed-slice area result in the exact `dH / J` form required by downstream local consumers.
