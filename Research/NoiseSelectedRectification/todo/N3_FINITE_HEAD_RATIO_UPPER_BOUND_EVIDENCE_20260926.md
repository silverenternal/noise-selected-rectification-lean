# N3 finite-head ratio upper-bound evidence (2026-09-26)

`N3FiniteHeadRatioUpperBound20260926.lean` proves the scalar finite-head
reassembly estimate `ratio_le_of_finite_head_termwise_bound`.  Under exact
eventual numerator/denominator decompositions, a common constant `C` bounding
each finite-head cell numerator by `C` times its denominator, the analogous
cemetery bound, and eventual positivity of the assembled denominator, the full
ratio is eventually at most `C`.  The proof is finite-sum monotonicity followed
by the positive-denominator division inequality.

The cellwise bound is intentionally a pointwise caller hypothesis, which
avoids inventing an unproved common physical majorant.  This is analytic
middleware only: no allocation/image, coarea, Hausdorff transport, or generic
NSR-S posterior conclusion is inferred.

Focused check:

```text
lake env lean Research/NoiseSelectedRectification/N3FiniteHeadRatioUpperBound20260926.lean
```

Trusted dependencies are only `propext`, `Classical.choice`, and `Quot.sound`.
