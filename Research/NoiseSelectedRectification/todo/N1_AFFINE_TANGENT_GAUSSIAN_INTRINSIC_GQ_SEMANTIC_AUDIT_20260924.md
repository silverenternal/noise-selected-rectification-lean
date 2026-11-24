# N1 affine tangent Gaussian to intrinsic G_q semantic audit (2026-09-24)

## Verdict

`passed_scoped`; registered.  Focused and full-tree replay passed; the
trusted boundary uses only `propext`, `Classical.choice`, and `Quot.sound`.

## Literal-object audit

The left side is the existing tangent function

```text
affineTangentGaussianEnvelope t = ENNReal.ofReal (exp (-t^2)).
```

The right side is defined without an intermediate charge:

```text
ENNReal.ofReal
  (closedGridDerivedIntrinsicGqIntegrand q affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility.1
    (affineSheetHorizontalParam t)).
```

Thus the comparison is at the same horizontal point and uses the complete
closed-grid bracket.  It does not replace that density by `sliceCharge`, a
constant floor coefficient, a frozen density, or a translated raw density.

## Pointwise proof audit

At the literal point `affineSheetHorizontalParam t`, the proof uses only:

1. `exp (-t^2) <= exp (-t^2 / 2)`, from `0 <= t^2`;
2. `affineSheet_gaussianWeight_horizontalParam`, which identifies the latter
   expression with the skeleton Gaussian at the same point;
3. `affineSheetNSRSSkeleton_normalGram_eq_one` at that same point;
4. `gaussian_div_normalGram_le_closedGridDerivedIntrinsicGqIntegrand`, whose
   right side is the full literal intrinsic integrand for the same `q`;
5. monotonicity of `ENNReal.ofReal`.

No membership assumption is used to prove the global pointwise theorem.  The
pair, pair-disjointified, encoded-base, and encoded-owner theorems are exact
restrictions of that global statement, so none changes the point, index, or
density.

## Integrated consumer audit

The encoded-owner integral theorem applies `setLIntegral_mono` to the same
owner set on both sides.  Its right integrand remains
`affineHorizontalIntrinsicGqWeight q`; it is not collapsed to a scalar area
charge.  Measurability is obtained by composing the existing measurable
closed-grid integrand with the continuous horizontal isometry and applying
`ENNReal.ofReal`.

## Scope

This atom supplies a lower bound on the literal intrinsic density by an
integrable positive tangent Gaussian.  It does not by itself prove an upper
integrability bound for `G_q`, identify a physical-coordinate density, or
establish any canonical nonescape hypothesis.
