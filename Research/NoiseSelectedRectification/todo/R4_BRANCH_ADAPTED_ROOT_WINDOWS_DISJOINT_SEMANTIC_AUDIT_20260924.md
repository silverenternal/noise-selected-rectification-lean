# R4 disjoint shrinking root windows semantic audit

Date: 2026-09-24

`R4BranchAdaptedRootWindowsDisjointAtom20260924.lean` imports the two
already-defined root-window geometries and proves only their separation.

| Declaration group | Verified statement |
| --- | --- |
| strict individual radii | With `0<m`, `0<n`, and `L≥2`, both `r_L` and `r_R` are strictly below one. |
| exact radius budget | `r_L+r_R<L`; its weak corollary is `r_L+r_R≤L`. |
| endpoint separation | `r_L < L-r_R`. |
| set geometry | `Disjoint W_L W_R` for the literal closed intervals. |

The positivity of both orders is essential for strictness.  Merely knowing
each radius is at most one would give only `r_L+r_R≤2≤L`, which can allow two
closed endpoints to meet at `L=2`.  No integral, kernel mass, normalizer,
moment, `H` bound, or root-window union is asserted.
