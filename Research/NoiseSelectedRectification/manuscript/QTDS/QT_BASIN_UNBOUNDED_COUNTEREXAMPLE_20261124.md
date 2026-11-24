# Exact basin: necessity of the bounded-profile restriction

2026-11-24. This is a model-assisted elementary check of the current
`working-review-draft/main.tex`, SHA-256
`83c24c608c5ae7b89bc17df60c4dd6e34bfe6720397ee56d0cecd69cfa256c71`,
not an independent human proof review or a claim of external novelty. It does
not alter the manuscript. Proposition `prop:global-basin-strip` already
assumes global boundedness, so the example below does **not** contradict its
statement; it shows that the hypothesis cannot simply be dropped even within
the paper's map-side profile class.

## An admissible unbounded profile with escaping fibres

Set `g(x)=x²+x` and `p(y)=y(y−1)`. This `C∞` profile has precisely the two
simple roots `−1` and `0`, separated by 1. Choose `rho=1/8`, `d=1`,
`c=7/8` and `eta=rho²`. For each root `z`, `|g(z+u)|=|u| |1±u| >= c|u|`
when `|u|<=rho`. If `dist(x,{-1,0})>=rho` then both `|x|` and `|x+1|`
are at least `rho`, so `|g(x)|>=rho²`. Thus the separation, common local
coercivity and exterior residual-gap hypotheses used for global selection
hold. The profile is unbounded.

Take any initial point `(x_0,y_0)` in the **open** rectangle
`(64,infinity) × (1/12,1/8)`. Since `p²(y)=y(1−2y²+y³)` is positive and
strictly less than `y` for `0<y<=1/8`, even base iterates decrease to zero.
Odd iterates are negative and have absolute value at most the preceding even
iterate. Consequently `y_n→0` and `|y_n|<=1/8` for all `n`. Furthermore,
`|y_{n+1}|=|y_n| |1−y_n| >= (7/8)|y_n|`, so

`|y_n| >= (1/12) 2^(−n)` for every `n>=0`.

For `|x|>=2`, `|x²+x|>=|x|²/2`. Inductively,
`|x_n| >= 2^(n+6)` for all `n`: the initial condition gives the base case,
and if the bound holds then

`|x_{n+1}| = |y_n| |g(x_n)|`
`>= (1/24) 2^(−n) 2^(2n+12)`
`= (4096/24) 2^n >= 2^(n+7)`.

Thus the base coordinate tends to zero but the fibre magnitude diverges;
this open set is inside the scalar strip `R×(−1,2)` and outside the planar
basin of `(0,0)`. Since the full-plane small-noise density in the manuscript
is strictly positive, every fixed-noise law gives positive mass to bounded
open subrectangles of this set. This last statement is only for fixed
positive noise: it does **not** claim that this mass stays positive as noise
vanishes, nor does it challenge the spatial selection theorem.

## Boundary and finite capture need no global fibre bound

For any real-valued profile `g`, the base coordinate is independent of the
fibre. Starting from `y_0=2` gives `y_n=2` for every `n`; starting from
`y_0=−1` gives `y_1=2` and remains there. Starting outside `[-1,2]` also
cannot converge to zero: `y>2` increases strictly without a finite fixed
point above 2, and `y<−1` maps above 2. Hence no fibre behavior can place
these base points in the planar basin, whether `g` is bounded or not.

Conversely, if a base orbit first hits 0 at finite time `k`, then the planar
state at time `k` is `(x_k,0)` and the next state is `(0,0)`, for any
finite initial `x_0` and real-valued `g`. Its first planar hit is `k` if
`x_k=0`, otherwise `k+1`. The current manuscript's exact-basin and
finite-capture assertions retain the required boundedness where needed and
are consistent with these observations.
