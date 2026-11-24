# R4 compact positive-separation normalizer floor semantic audit

Date: 2026-09-24

`R4CompactPositiveSeparationHLowerBound20260924.lean` defines
`compactHFloor n = exp (-(2:Real)^(2*n)/2)` and proves

```text
compactHFloor n <= H m n L
```

under exactly `m>0`, `n>0`, and `0<=L<=2`.  The pointwise comparison is made
only on `volume.restrict (Icc 0 1)`.  The final passage to `H` uses the
already proved literal-kernel integrability and `Measure.restrict_le_self`.

The statement has no nearest-contact weight or numerator, no division, no
change of variables, and no reflection.  It supplies neither a compact
weighted envelope nor a compact normalized-moment bound, so display (13),
display (14), normalized laws, limits, priority, and submission status stay
open.
