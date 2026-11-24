# N1 affine complete-posterior tangent-tail evidence (2026-09-24)

Scope: active second-stage N1/G2 only.

`N1AffineCompletePosteriorTangentTailMiddleware20260924.lean` defines literal
global tangent heads/tails and proves:

- every finite compatible prior has vanishing expanding tangent tails;
- the complete physical numerator tail is bounded by the same prior tail,
  uniformly before normalization;
- for each fixed positive noise, complete numerator and genuine posterior
  tangent tails vanish;
- candidate-complement mass is bounded by compact-tube-complement mass plus
  tangent-tail mass whenever the compact head tube lies in the candidate.

The normalized uniform-in-noise bound is still open: likelihood domination
alone leaves the inverse full evidence.  It requires exact factorization of
the genuine affine posterior or an evidence-scaled tail estimate.

Focused and registered aggregate replay passed.  Trusted declarations use
only `propext`, `Classical.choice`, and `Quot.sound`.
