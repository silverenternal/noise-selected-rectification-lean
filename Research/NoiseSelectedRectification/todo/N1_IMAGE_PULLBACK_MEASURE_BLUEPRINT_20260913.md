# N1 image pullback measure blueprint (2026-09-13)

## Objective
For a fixed measurable embedding `f : X → Y`, define the image measure on the source by `νf := Measure.comap f μH[n]`. This is a genuine measure construction, not an assumed area formula.

## Exact interface
For every measurable source subcell `C`, prove
`νf C = μH[n] (f '' C)` using `Measure.comap_apply` and the measurable-embedding image theorem. This lets local image bounds and `withDensity J μ` live on one source measurable space and therefore be assembled by the existing countable-cover gluing lemma.

## Scope boundary
The construction does not assert `νf = withDensity J μ`; that equality is precisely the missing nonlinear area theorem. The resulting theorem is therefore a valid N1 infrastructure atom and cannot promote N1 to complete.

## Verification
`P2N1ImagePullbackMeasure.lean` is checked with `lake env lean`; axiom audit permits only `propext`, `Classical.choice`, and `Quot.sound`.

## Ambient-domain bridge
For Borel `s ⊆ X`, continuous `f` on `s`, and `InjOn f s`, Mathlib's `ContinuousOn.measurableEmbedding` gives `MeasurableEmbedding (s.restrict f)` under Polish/Borel instances. Define `ambientImageMeasure f s μ := Measure.map Subtype.val (Measure.comap (s.restrict f) μ)`. For measurable ambient `B ⊆ s`, the checked eval theorem gives `ambientImageMeasure f s μ B = μ (f '' B)`. This places image measure and source density measures on the same ambient source space for countable gluing.
