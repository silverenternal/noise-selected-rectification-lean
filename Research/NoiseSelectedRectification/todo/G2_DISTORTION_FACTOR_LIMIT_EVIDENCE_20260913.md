# Distortion factor limit theorem discovery

A focused experiment `P2DistortionFactorLimit.lean` attempted to prove the
factors used by local area comparison tend to one as δ→0. `fun_prop` can
handle the scalar affine/ofReal pieces but does not discharge continuity of
ENNReal `rpow` composed with `Real.toNNReal`, nor infer the nonzero domain for
inversion. The experiment is therefore explicitly `in_progress`, not passed.

The draft source was removed after a focused build exposed unresolved typeclass
and nonzero-domain errors (including missing `ContinuousInv₀ ℝ≥0∞`); no
declaration with `sorryAx` is retained in the tree. The check log remains the
authoritative failure evidence for this experiment.

The exact remaining Lean obligations are to invoke the ENNReal rpow continuity
lemma with exponent `(k : ℝ)`, prove continuity of `Real.toNNReal`, and supply
nonzero/finite hypotheses for `(ofReal (1-δ))⁻¹`; then use
`Continuous.continuousAt` at zero. No area theorem is affected.
