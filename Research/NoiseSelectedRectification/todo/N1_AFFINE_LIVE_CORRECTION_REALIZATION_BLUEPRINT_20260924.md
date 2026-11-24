# N1 affine live-correction realisation blueprint (2026-09-24)

## Literal objects

- Cell: `P.cell` from one `AffineAlignedFirstNormalTubeCell`.
- Aligned physical numerator: `affineAlignedPhysicalWeight P prior epsilon`.
- Explicit translated raw weight: `affineExplicitFibrewisePhysicalWeight
  (affineAnchoredStratumCenter P.R.A 0)`.
- Correction: their exact quotient
  `affineAlignedPhysicalCorrection P prior epsilon`.

No global raw seed, different centre, different cell, or posterior normalizer
is substituted.

## Atomic target

Expose the correction as the `ENNReal.ofReal` image of a continuous strictly
positive real quotient, then prove:

1. the correction is everywhere positive;
2. the correction is everywhere finite;
3. the correction is measurable;
4. equality and cellwise constancy are equivalent to equality and constancy
   of the real quotient;
5. the real quotient is the positive prior constant times the exponential of
   one displayed logarithmic quadratic mismatch, and constancy reduces
   losslessly to constancy of that mismatch.

## Mathematical content

The denominator is

```text
exp (-(((chart q z).1 + (chart q z).2)^2 + (chart q z).2^2)),
```

so it is strictly positive.  The numerator is a positive prior constant times
two exponential factors.  Division therefore loses no information, and
`ENNReal.ofReal_div_of_pos` removes the extended-real quotient exactly.
Writing the two numerator exponential exponents as `A,B` and the denominator
exponent as `C`, `exp (A+B-C) = exp A * exp B / exp C` gives the exact
log-mismatch representation.

## Boundary

This atom does **not** prove the correction constant.  It reduces that claim
to a real continuous quadratic/exponential identity on the exact same cell.
In particular it does not identify the explicit translated-raw law with the
live selected inverse-COV law unconditionally.
