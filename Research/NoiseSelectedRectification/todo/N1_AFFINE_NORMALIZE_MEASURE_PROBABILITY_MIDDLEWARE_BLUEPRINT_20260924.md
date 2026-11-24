# N1 affine normalize-measure probability middleware blueprint (2026-09-24)

## Objective

Turn the project's algebraic normalization

```text
affineNormalizeMeasure mu := (mu univ)⁻¹ • mu
```

into a probability measure whenever the same measure has strictly positive,
finite total mass. Also prove that measurable pushforwards preserve this
normalization and its probability status.

## Generic theorem chain

For arbitrary measurable spaces and `mu : Measure X`:

1. From `0 < mu univ` and `mu univ ≠ ∞`, compute the normalized total mass
   by `ENNReal.inv_mul_cancel` and construct
   `IsProbabilityMeasure (affineNormalizeMeasure mu)`.
2. For measurable `f : X → Y`, prove the exact algebraic identity

   ```text
   map f (affineNormalizeMeasure mu)
     = affineNormalizeMeasure (map f mu).
   ```

3. Deduce probability status for the mapped normalized law.
4. Given an exact COV identity `map f mu = nu`, transport the source positive
   and finite mass certificates to `nu`, and conclude probability status for
   both normalized laws.

## Refined live COV connection

The refined live closure already aims to produce a measurable map and an exact
measure identity between the corrected physical numerator and the live
selected numerator. Once either side supplies literal `0 < mass` and
`mass ≠ ∞` certificates, this middleware provides the probability
instances without adding a new density or changing the normalizer.

## Boundary

No positivity or finiteness of a live density is assumed automatically. This
module only consumes explicit certificates. It does not assert that any
current refined live COV hypotheses already provide them.
