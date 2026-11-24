# N1 full-posterior / candidate-union middleware evidence (2026-09-24)

Scope: second-stage N1/G2 only.

`N1AffineFullPosteriorCandidateUnionMiddleware20260924.lean` proves the typed
handoff from the genuine finite-noise physical posterior to the refined
candidate family:

1. the literal Bayesian numerator has total mass equal to the `ENNReal` form
   of the full residual evidence;
2. the genuine `residualPosteriorMeasure` is exactly
   `affineNormalizeMeasure` of that numerator;
3. Gaussian-prior compatibility rewrites it as normalization of the single
   complete ambient-volume numerator used by all refined cells;
4. the refined owned source normalizes the restriction of that same complete
   numerator to `affineC1LivePhysicalCandidateUnion`;
5. the genuine posterior mass of the omitted complement is exactly inverse
   full numerator mass times raw complement mass, while the normalized refined
   source assigns that complement mass zero.

This does not assert candidate-union coverage or complement decay.  It makes
the remaining geometric obligation literal: control the displayed raw
complete-numerator complement relative to the full evidence.

Focused verification passed:

```text
lake env lean \
  Research/NoiseSelectedRectification/N1AffineFullPosteriorCandidateUnionMiddleware20260924.lean
```

All six printed declarations depend only on `propext`, `Classical.choice`, and
`Quot.sound`; none depends on `sorryAx`.

Registration, aggregate build, and trusted-boundary replay are intentionally
left to the root integration owner.
