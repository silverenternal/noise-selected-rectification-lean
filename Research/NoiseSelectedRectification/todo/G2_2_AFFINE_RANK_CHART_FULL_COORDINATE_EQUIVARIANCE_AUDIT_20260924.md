# Affine rank-chart full coordinate equivariance audit (2026-09-24)

`rankSelectedChart_snd_horizontalTranslation` compares the two tangent
coordinates only after coercing their dependent kernel subtypes to the same
ambient plane.  Both derivative-residual kernels are proved equal to the
literal horizontal span via `ker_fderiv_derivativeRangeResidual_eq` and
`affineSheet_fderiv_ker`; the vector arguments agree by exact translation
cancellation.  Hence the two ambient orthogonal projections are identical.

Together with `rankSelectedChart_fst_horizontalTranslation`, both displayed
coordinate components are now invariant.  The theorem says nothing about the
`OpenPartialHomeomorph.source`, whose opaque selection is a separate and still
open naturality boundary.  It therefore does not imply a uniform reciprocal
grid or canonical nonescape.
