# N1 affine normalize-measure probability middleware semantic audit (2026-09-24)

## Status

`passed_scoped` by focused kernel replay; registration and aggregate replay
are pending.

## Literal normalization

The module uses the existing definition

```text
affineNormalizeMeasure mu = (mu univ)⁻¹ • mu.
```

It introduces no alternative normalization and no density substitution.

## Hypothesis audit

The probability theorem requires both

```text
0 < mu univ,
mu univ ≠ ∞.
```

The first excludes zero mass; the second excludes infinite mass. These are
exactly the hypotheses needed for `ENNReal.inv_mul_cancel`. Neither is inferred
from the name of a live or corrected measure.

## Pushforward audit

For measurable `f`, `map_smul` and the exact identity
`map f mu univ = mu univ` prove that normalization commutes with pushforward.
Under an exact COV equality `map f mu = nu`, the same equality transports both
mass certificates to `nu`.

## Refined live boundary

The final package is ready to consume a refined live measure-COV theorem and
source mass certificates. It does not itself prove positivity or finiteness
of the corrected physical or live selected numerator. Those remain literal
producer obligations.
