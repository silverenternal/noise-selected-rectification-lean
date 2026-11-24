# Actual selected zero section: local Hausdorff area (2026-09-26)

`N2SelectedCellLocalTangentArea20260926.lean` first proves that the selected
physical inverse written in Euclidean product coordinates, when its normal
coordinate is frozen at the actual base value, is **exactly** the existing
IFT `inverseTangentSlice`. On a derived positive tangent radius, it agrees
with `actualZeroSlice`, so every measurable tangent subcell inside that
closed ball has the existing fixed-level Hausdorff area formula with the
literal `normalGramFactor (actualTangentMap ...)` density.

The final theorem chooses the **actual selected image's** tangent section
`T = {t | (p0.fst,t) ∈ e '' selectedCellChartImage} ∩ closedBall(p0.snd,r)`.
It proves `T` measurable, gives the Hausdorff area identity for the selected
inverse image of `T`, and proves that physical image is contained in the
original promoted cell intersected with the literal zero fibre. The
restriction to `T` is essential: no new rectangle or substitute allocation
is used.

This is a local positive-radius area theorem. It does not show that the
entire selected zero-normal section lies in that radius, does not identify
the full N2 promoted-cell Hausdorff charge with N1 cross-cell `G_q`, and
does not control off-fibre Jacobian distortion or weighted countable tails.

Focused `lake env lean Research/NoiseSelectedRectification/N2SelectedCellLocalTangentArea20260926.lean`
exited 0. All three printed theorems use only `propext`, `Classical.choice`,
and `Quot.sound`.
