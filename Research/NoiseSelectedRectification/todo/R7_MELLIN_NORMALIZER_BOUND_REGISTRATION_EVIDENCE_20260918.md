# R7 Mellin/normalizer bound registration (2026-09-18)

The following six scalar modules independently compile without `sorryAx` and
are now registered:

* `R7CriticalMellinInitialSegmentAtom.lean`: finite initial-segment bound;
* `R7CriticalMellinTruncationUpperAtom.lean`: logarithmic truncated-Mellin
  upper bound and head decomposition;
* `R7CriticalMellinSharpLowerAtom.lean`: sharp logarithmic lower bound;
* `R7CriticalNormalizerLogBoundsAtom.lean`: two-sided normalizer log bounds and
  sharpened upper estimates;
* `R7LogTailCriticalRootGrowthAtom.lean`: root growth and natural-cutoff
  convergence;
* `R7CriticalUniformTailMassAtom.lean`: uniform tail and coarse normalizer
  comparison bounds.

Together these tighten the scalar (K)-versus-Mellin inequalities. They do
not prove that the moving head deficit tends to zero or identify the full
additive constant, so R7 remains `priority_unverified`.
