# Fixed-normal Gram continuity source audit

A continuity theorem does exist in `P2NSRSFixedNormalGram.lean`, but only for
an explicitly **fixed base normal space**:

- `continuous_fixedNormalGramDet` and
  `continuous_fixedNormalGramFactor` prove continuity of the determinant and
  square-root factor built from `submersionNormalSpace f x` held fixed while
  z varies, under `ContDiff ℝ 1 f`.
- `fixedNormalGramFactor_eq_liveNormalGram_of_fderiv_ker_eq` identifies this
  fixed factor with the live intrinsic normal Gram only when the derivative
  kernels at x and z are actually equal.
- `P2NSRSFrozenSliceKernel.lean` supplies an owned-ball constant-rank/range
  dimension result and transversality, but the available interface does not
  directly export equality of `ker Df(x)` and `ker Df(z)` for every z.

Therefore the existing theorem cannot yet instantiate continuity of
`data.normalGram` on an NSR-S stratum. The exact missing bridge is a local
kernel equality (or an equivalent continuous fixed-rank normal trivialization),
not generic differentiability. The fixed-factor continuity result is usable
once that bridge is added.
