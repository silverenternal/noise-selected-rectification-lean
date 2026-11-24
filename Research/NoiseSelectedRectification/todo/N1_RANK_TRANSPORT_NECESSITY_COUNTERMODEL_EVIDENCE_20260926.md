# N1 rank-transport necessity countermodel (2026-09-26)

## Formal source

`N1RankTransportNecessityCountermodel20260926.lean` is imported by the root
lake manifest and by `scripts/NSRTrustedBoundary.lean`.

## Result

In the one-dimensional source and target `ℝ`, the zero continuous-linear map
and the identity continuous-linear map have different derivative range ranks
and different kernel dimensions:

* `zero_and_id_have_different_kernel_dimensions` proves
  `finrank ker(0) ≠ finrank ker(id)`;
* `range_ranks_differ_in_same_source` proves
  `finrank range(0) ≠ finrank range(id)`.

The proof reduces the kernels/ranges to `⊤` and `⊥` and uses
`finrank_self = 1`, `finrank_bot = 0`, and finite-dimensional rank-nullity.
The focused command

```text
lake env lean Research/NoiseSelectedRectification/N1RankTransportNecessityCountermodel20260926.lean
```

passes.  The transitive proof boundary uses only `propext`,
`Classical.choice`, and `Quot.sound`.

## Interpretation and limit

This is a necessity countermodel for the common-rank premise in variable
zero-slice/Hausdorff-dimension assembly: a common source ambient does not by
itself determine a common tangent dimension.  It is a finite-dimensional
linear countermodel only.  It does not construct an NSR physical image,
Hausdorff/coarea transport, or a small-noise limit, and it does not weaken the
three existing N1 blocked interfaces.
