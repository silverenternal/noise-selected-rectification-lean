# Original periodic canonical complement: weak posterior suppression

Atomic dependency: `periodicOriginalCanonicalRegion_open` and
`zeroFibre_subset_canonicalPhysicalRegion` are the geometric producers;
`residualPosteriorMeasure_periodic_boundedLipschitzConverges` is the true
full-posterior weak-law predecessor; the positive periodic evidence limit
converts posterior probability to an `o(ε)` likelihood integral. The
Portmanteau step fails if the region is not open around the limit support,
and the unnormalised `o(ε)` conclusion cannot be inferred from posterior
concentration without the finite positive first-order evidence scale.

`N1PeriodicCanonicalComplementPosteriorVanishing20260927.lean` proves the
following for the **original** `canonicalPhysicalRegion` of
`periodicNSRSSkeleton`, with the true standard-Gaussian-prior
`residualPosteriorMeasure`:

```text
posterior_ε(canonicalPhysicalRegionᶜ).toReal → 0,

(1/ε) ∫_{canonicalPhysicalRegionᶜ}
  residualGaussianLikelihood(periodicNSRSSkeleton, ε, x)
  d(periodicStandardGaussianPrior)(x) → 0.
```

The proof uses no `HasCanonicalNearLevelNonescape` premise. The already
proved periodic bounded-Lipschitz posterior law gives weak convergence of
the actual full posterior. Its limit is the pushforward of the rescaled
sheet law through `(s,u) ↦ (s,0)` and `pairToPlane`. Every point of this
image belongs to the actual zero fibre, which is contained in the open
original canonical region. Therefore the limit measure assigns zero to its
closed complement. The complement's frontier is a subset of that closed
set; Mathlib's Portmanteau continuity-set theorem gives convergence of the
full posterior complement mass to zero.

The full Gaussian evidence divided by `ε` has a finite **strictly positive**
limit. This follows from the existing periodic sheet rescaled-evidence
theorem and the exact Gaussian-normalizer identity. The exact posterior
mass ratio then gives the unnormalised `o(ε)` statement. The Lean file also
records the equivalence of the two zero-limit formulations.

This argument supplies no uniform residual lower bound on the noncompact
complement. It gives no `o(ε²)` estimate. In particular, it is compatible
with complement points whose residual tends to zero at spatial infinity.

Focused verification from the repository root:

```text
lake env lean Research/NoiseSelectedRectification/N1PeriodicCanonicalComplementPosteriorVanishing20260927.lean
```

The check passes. Printed theorem axiom lists contain only `propext`,
`Classical.choice`, and `Quot.sound`, with no `sorryAx`.
