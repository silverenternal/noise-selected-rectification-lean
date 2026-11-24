# R4 branch-adapted right-halfline majorant semantic audit

Date: 2026-09-24

`R4BranchAdaptedRightHalflineMajorantAtom20260924.lean` has two declarations.

| Declaration | Verified statement |
| --- | --- |
| `h_midpoint_reflect_swap` | `h m n L y = h n m L (L-y)`; the proof translates the pair and invokes the literal R4 simultaneous sign reflection. |
| `h_le_right_halfline_majorant` | for `0<L` and `L/2≤y`, `h m n L y ≤ exp(-((y-L)^(2n)*(L/2)^(2m)/2))`. |

The left theorem is used only after replacing its coordinate by `L-y` and its
orders by `(n,m)`. The final even-power rewrite is from `L-y` to `-(y-L)`, so
the displayed right displacement has the exact sign `y-L`.

Both declarations are pointwise. The file has no measure-preserving map,
`IntegrableOn`, integral, restricted-halfline estimate, normalizer lower
bound, or display-(13) conclusion.
