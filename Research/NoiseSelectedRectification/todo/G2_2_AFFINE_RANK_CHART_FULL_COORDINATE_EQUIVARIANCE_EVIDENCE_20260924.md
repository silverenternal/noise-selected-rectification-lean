# Affine rank-chart full coordinate equivariance evidence (2026-09-24)

Updated source:
`G2_2AffineSheetRankChartCoordinateEquivariance20260923.lean`.

Focused Lake build and direct Lean replay both pass.  The new theorem
`rankSelectedChart_snd_horizontalTranslation` reports only `propext`,
`Classical.choice`, and `Quot.sound`; no `sorryAx` or custom axiom occurs.
The source-set naturality claim is deliberately absent.
