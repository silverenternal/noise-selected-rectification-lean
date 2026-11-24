# G2-2 normalized posterior tail envelope bridge (2026-09-18)

`P2G2NormalizedPosteriorTailFromEnvelope20260918.lean` registers the theorem
`tendsto_normalized_physicalTail_mass_zero_of_smallRadius_envelope`.  It
composes the cellwise small-radius Gaussian envelope from
`P2LocalGaussianEnvelopeCellBound` with the exact shifted physical-tail
transport from `P2NSRSNormalizedPosteriorTailTransport`.

Given measurable pairwise-disjoint literal cells, one integrable nonnegative
intrinsic field `gq`, radius containment, the pointwise bound
`g0 ≤ rho^q * gq`, and the explicit density/normalization and reassembly
identities, it proves that normalized posterior mass on the shifted physical
tail tends to zero.  The coefficient is derived as `(c * epsilonMax)^q`; no
independent branchwise summability assumption is used.

This is a conditional G2-2/G2-3 bridge.  General NSR-S still must supply the
allocated-piece-to-actual-image realization, measurable physical allocation,
literal disjointness/reassembly, and the normal-chart envelope hypotheses.
Consequently the parent G2-2 and G2-3 gates remain `in_progress`.

Validation:

```text
cd /home/hugo/codes/noise-selected-rectification-lean
lake env lean Research/NoiseSelectedRectification/P2G2NormalizedPosteriorTailFromEnvelope20260918.lean
```

`#print axioms` reports only `propext`, `Classical.choice`, and `Quot.sound`;
there is no `sorryAx`.
