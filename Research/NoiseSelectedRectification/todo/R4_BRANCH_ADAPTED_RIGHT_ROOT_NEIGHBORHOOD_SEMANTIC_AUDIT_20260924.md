# R4 right-root neighbourhood lower-bound semantic audit

Date: 2026-09-24

`R4BranchAdaptedRightRootNeighborhoodAtom20260924.lean` is an independent
right-contact atom.  It defines `rightRootWindow m n L` as
`Icc (L-L^(-m/n)) (L+L^(-m/n))`; the centre is literally `L`.

| Declaration group | Verified statement |
| --- | --- |
| radius and geometry | For `0<n`, `L≥2`, the radius is positive and at most one; window points satisfy `|y-L|≤r_R` and `|y|≤3L/2`. |
| scale identity | `r_R^(2n)=L^(-2m)`, with the order `n` on the local right displacement. |
| phase and kernel | The phase is at most `(3/2)^(2m)` and `h m n L y ≥ exp (-(3/2)^(2m)/2)` on the window. |
| measure | The closed right-root window has strictly positive Lebesgue measure for `L>0`. |

The order exchange is explicit: the right local factor is `(y-L)^(2n)`, so
the radius uses `m/n`, while the remote factor gives the floor exponent
`2m`.  This module imports only the literal algebraic-kernel prelude.  It has
no left-root theorem, union of root windows, integral, normalizer, moment,
display-(13), or probability conclusion.
