# R4 compact pointwise domination blueprint

Date: 2026-09-24

For the literal kernel

```text
h m n L y = exp (-(y^(2m) (y-L)^(2n))/2),
```

record three separate pointwise estimates in the compact positive-separation
window.  The centre is `-1 <= y <= 3`, where `|y| <= 3` and the exponential
is at most one.  The left tail `y < -1` uses `L >= 0` to obtain
`|y| <= |y-L|`.  The right tail `y > 3` uses `L <= 2` to obtain
`y/3 <= y-L`.

The three interfaces should retain only assumptions used by their estimates:
the central weight comparison needs `alpha >= 0`; the left and right tails
need respectively `L >= 0` and `L <= 2`.  Natural orders remain parameters,
because even powers provide nonnegativity without positive-order hypotheses.

This atom neither joins the regions into a single global majorant nor proves
integrability, a normalizer bound, a ratio, a normalized law, or an
asymptotic statement.
