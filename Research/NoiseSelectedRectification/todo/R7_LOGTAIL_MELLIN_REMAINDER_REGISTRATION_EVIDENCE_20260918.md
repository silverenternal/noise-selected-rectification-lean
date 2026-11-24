# R7 log-tail/Mellin remainder registration (2026-09-18)

Eight scalar modules independently compile without `sorryAx` and are now
registered:

* `R7CriticalMellinRemainderTailAtom.lean` proves integrability and the
  vanishing logarithmic Mellin remainder;
* `R7CriticalMellinUpperAtom.lean` compares critical Mellin mass with the
  truncation upper bound;
* `R7CriticalTruncatedMellinMassDivergenceAtom.lean` proves logarithmic
  divergence of truncated mass;
* `R7LogTailCriticalFullHeadAtom.lean` bounds the full critical head deficit;
* `R7LogTailCriticalHeadComparisonAtom.lean` compares root head deficit with
  the critical kernel;
* `R7LogTailCriticalHeadIntegralAtom.lean` supplies derivative-factor bounds;
* `R7LogTailCriticalIntegralComparison.lean` supplies phase-tail and soft-cutoff
  comparisons;
* `R7LogTailCriticalLinearUpperAtom.lean` proves linear root upper bounds.

These sharpen the scalar tail/head analysis but still do not establish the
moving-head limit or full normalizer constant. R7 remains
`priority_unverified`.
