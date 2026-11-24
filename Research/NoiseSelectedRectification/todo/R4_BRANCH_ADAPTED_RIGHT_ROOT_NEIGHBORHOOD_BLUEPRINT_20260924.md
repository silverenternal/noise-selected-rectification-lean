# R4 right-root neighbourhood lower-bound blueprint

Date: 2026-09-24

For `0 < n`, `L ≥ 2`, define the right-root radius
`r_R = L^(-m/n)` and the window `Icc (L-r_R) (L+r_R)`, explicitly centred at
the second contact `L`.  The local displacement `y-L` has order `n`; this is
why the radius swaps `m,n` relative to the left-root construction.

The module proves `r_R > 0`, hence positive Lebesgue measure, and `r_R ≤ 1`.
Thus `|y-L| ≤ r_R` and `|y| ≤ 3L/2` on the window.  The exact scale identity
`r_R^(2n)=L^(-2m)` yields
`y^(2m) (y-L)^(2n) ≤ (3/2)^(2m)`, hence
`exp (-(3/2)^(2m)/2) ≤ h m n L y`.

This is one right-root pointwise/measure producer only.  It does not import
or combine the left-root neighbourhood, integrate the pointwise floor, state
a lower bound for a restricted integral or total normalizer, or assemble
display (13).
