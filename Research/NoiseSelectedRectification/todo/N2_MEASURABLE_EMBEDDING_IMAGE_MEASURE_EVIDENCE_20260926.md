# N2 measurable-embedding image measure certificate (2026-09-26)

## Lean artifact

`Research/NoiseSelectedRectification/N2MeasurableEmbeddingImageMeasure20260926.lean`

## Certified statements

* `map_image_eq_measure_of_measurableEmbedding`: for a measurable embedding
  `f` and measurable source cell `s`,
  `Measure.map f μ (f '' s) = μ s`.
* `map_image_eq_zero_of_measurableEmbedding`: source-null measurable cells
  have null images under the pushforward map.

The proof uses Mathlib's `Measure.map_apply`, image measurability supplied by
`MeasurableEmbedding`, and `preimage_image` from injectivity. The focused Lean
replay uses only `propext`, `Classical.choice`, and `Quot.sound`.

## Scope boundary

This is a generic image-side transport producer. It does not identify a
physical Hausdorff measure with `Measure.map f μ`, prove a nonlinear area or
coarea identity, or provide the NSR physical density/Jacobian certificate.
Those remain explicit N2 blocked interfaces. It is therefore a sufficient
adapter only when a caller separately proves that its physical measure is the
indicated pushforward (or is dominated by it).

## Verification

From the repository root:

```text
lake env lean Research/NoiseSelectedRectification/N2MeasurableEmbeddingImageMeasure20260926.lean
```

Expected result: successful typecheck and the standard three trusted axioms.
