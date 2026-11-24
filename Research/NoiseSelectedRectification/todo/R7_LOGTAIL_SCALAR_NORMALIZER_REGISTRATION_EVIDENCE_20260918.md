# R7 log-tail scalar-normalizer registration (2026-09-18)

Eight additional modules independently compile without `sorryAx` and are now
registered:

* `R7LogTailCriticalLogCorrectionAtom.lean` proves logarithmic root-correction
  bounds;
* `R7LogTailCriticalSecondHalfAtom.lean` controls the second-half weighted
  deficit by an integrable exponential;
* `R7LogTailCriticalSoftCutoffAtom.lean` proves phase-sign and soft-cutoff
  deficit bounds;
* `R7LogTailCriticalTruncatedHeadEstimate.lean` bounds the truncated head loss;
* `R7LogTailCriticalUniformHeadKernelAtom.lean` and
  `R7LogTailCriticalUniformHeadKernelIntegrableAtom.lean` provide a uniform
  head kernel and its integrability;
* `R7LogTailScalarEquation49Normalizer.lean` identifies the scalar iterated
  Gaussian normalizer with equation (49);
* `R7LogTailScalarGaussianNormalizer.lean` supplies the scalar Gaussian
  integral identity.

These results strengthen the scalar normalizer and head estimates but do not
prove that the moving head deficit vanishes or identify the full additive
constant. R7 remains `priority_unverified`.
