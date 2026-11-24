# Actual posterior rare bound for original isolated-labelled selected cells

`N2PeriodicOriginalSelectedIsolatedPosteriorRate20260927.lean` gives a
finite-noise Bayes bound for the original disjointified canonical allocation's
isolated-label subunion.  The event is exactly
`originalSelectedIsolatedLabelUnion hnonescape hne`, and the measure is
`explicitGaussianPosterior epsilon`, the actual full-evidence-normalized
`residualPosteriorMeasure` for the periodic Gaussian-prior witness.  The
checked ratio theorem identifies the event probability with its genuine
residual-likelihood integral divided by `explicitFullGaussianEvidence`.

The numerator is bounded by `selectedIsolatedLikelihoodConstant * epsilon²`
from the full original least-grid source charge.  The denominator has the
explicit sheet-box floor

`periodicFullEvidenceFloorConstant * epsilon`, where
`periodicFullEvidenceFloorConstant = 2 * standardGaussianNormalizingConstant 2 * exp(-15/8)`.

For every `0 < epsilon ≤ 1/2`, the checked theorem therefore gives

`originalSelectedIsolatedPosteriorMass hnonescape hne epsilon ≤
  selectedIsolatedPosteriorRateConstant * epsilon`,

with `selectedIsolatedPosteriorRateConstant =
selectedIsolatedLikelihoodConstant / periodicFullEvidenceFloorConstant`.
The floor coefficient and displayed rate constant are strictly positive.
Thus the threshold `epsilon₀ = 1/2` and rate constant are
concrete expressions, with no asymptotic `exists` choice.

`hnonescape` and zero-fibre nonemptiness remain parameters only because the
original selected allocation requires them.  The result concerns neither
sheet-labelled selected cells nor the complete selected allocation.  It does
not use or assert a generic `G_q` identification.
