# R4 fixed-L normalized weighted-moment envelope blueprint

Date: 2026-09-24

For `0 < m`, `0 < n`, `L >= 2`, and `α >= 0`, retain one literal kernel,
one literal normalizer `H m n L`, and the two exact branch scales.  Define
the explicit floor

```text
D = exp(-(3/2)^(2n)/2) * (2 * leftRootRadius m n L)
  + exp(-(3/2)^(2m)/2) * (2 * rightRootRadius m n L).
```

The proof order is fixed:

1. prove `0 < D` from positivity of the two radii and exponential factors;
2. obtain `D <= H m n L` from `twoRoot_H_lower`, hence `0 < H m n L`;
3. enlarge the two transported profile restrictions to their unevaluated
   full-line moments, preserving the exact scales;
4. divide first by the strictly positive `H`, then use `D <= H` with the
   nonnegative full-profile envelope.

The target is solely the resulting fixed-`L` ratio inequality.  It is not
display (13) or display (14), a uniform rate, an asymptotic statement, a
probability assertion, or a priority claim.
