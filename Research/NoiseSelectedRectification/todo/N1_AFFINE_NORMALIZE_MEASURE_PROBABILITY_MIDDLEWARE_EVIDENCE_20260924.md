# N1 affine normalize-measure probability middleware evidence (2026-09-24)

## Artifacts

```text
Research/NoiseSelectedRectification/N1AffineNormalizeMeasureProbabilityMiddleware20260924.lean
Research/NoiseSelectedRectification/todo/N1_AFFINE_NORMALIZE_MEASURE_PROBABILITY_MIDDLEWARE_BLUEPRINT_20260924.md
Research/NoiseSelectedRectification/todo/N1_AFFINE_NORMALIZE_MEASURE_PROBABILITY_MIDDLEWARE_SEMANTIC_AUDIT_20260924.md
```

## Kernel-checked declarations

1. `affineNormalizeMeasure_isProbability`: if `0 < mu univ` and
   `mu univ ≠ ∞`, then the project's literal `affineNormalizeMeasure mu`
   carries an `IsProbabilityMeasure` witness.
2. `map_affineNormalizeMeasure`: measurable pushforward commutes exactly with
   the same algebraic normalization.
3. `map_affineNormalizeMeasure_isProbability`: the mapped normalized law is a
   probability measure under the source mass certificates.
4. `affineNormalizeMeasure_probability_COV_package`: an exact COV identity
   transports the mass certificates and supplies probability witnesses for
   both normalized measures together with the normalized pushforward identity.

## Focused verification

The root agent serially ran

```text
lake env lean \
  Research/NoiseSelectedRectification/N1AffineNormalizeMeasureProbabilityMiddleware20260924.lean
```

and it completed with exit code `0`. All four exported `#print axioms` checks
reported exactly

```text
[propext, Classical.choice, Quot.sound]
```

with no `sorryAx`.

## Refined live connection

The middleware is ready for a refined live exact-COV theorem. Its remaining
inputs are literal source numerator certificates

```text
0 < sourceMeasure univ,
sourceMeasure univ ≠ ∞.
```

Exact COV then transfers both facts to the live target. This evidence does not
claim those source certificates have already been produced.

## Scope

The result is generic measure theory around the existing project definition.
It introduces no new density, normalizer, or live-posterior identification.
Registration and aggregate replay remain pending in the root workflow.
## Registered aggregate replay

Registered and replayed in the 10,012-job build.  Status:
`passed_scoped; registered`.
