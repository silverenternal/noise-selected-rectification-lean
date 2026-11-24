# QT02 branch criterion: adversarial review

This model-assisted check concerns `working-review-draft/branch-criterion-review.tex`
at SHA-256 `bea9c33f67893e4c4dca6df55d2691f311d39ab388c09e1d9517bf8675da31cf`
and `main.tex` at SHA-256
`2762563fead26a58dfc42de08fdf45c63578a7c9719733258ec97a6b963a581e`.
It is not a human independent review or an originality judgment.

## Finding requiring a main-text correction

In the introductory definition of `mu_{g,eps}` in Section `sec:theorem`,
the sentence “its global selection limit requires the map-side hypotheses”
can be read as making those conditions necessary. The new proposition
contradicts that reading: exclusive sheet selection requires only
`P(g(X)=0)=0` for a continuous profile. For example `g(x)=x^3` is
continuous and unbounded, has only the zero `0`, and hence has exclusive
sheet selection by QT02, but violates the common linear lower bound at the
root. In fact the `y=1` band decays as `Theta(eps^(1/3))`, not `O(eps)`.
Recommend replacing the sentence with a precise sufficient-conditions
statement: “Theorem [global selection] establishes the limit under the
map-side hypotheses.” No conclusion about necessity follows from that
theorem.

## Coefficients and domination

Write `phi` for the standard Gaussian density and fix `0<delta<1/2`.
For the `y=0` band, `y=eps*u` gives the pointwise scaled density
`phi(x) phi(eps*u) exp[-u^2(g(x)^2+(eps*u-1)^2)/2]`. The band restriction
gives the `g`-independent integrable bound
`phi(0) phi(x) exp[-(1-delta)^2*u^2/2]`. Integration over `u` gives
`phi(x)/sqrt(1+g(x)^2)` and total coefficient
`A=E[(1+g(X)^2)^(-1/2)]>0`.

For the `y=1` band, `y=1+eps*v` gives the integrable bound
`phi(0) phi(x) exp[-(1-delta)^2*v^2/2]`. For fixed `x`, the extra factor
`exp[-(1+eps*v)^2*g(x)^2/(2 eps^2)]` tends to the indicator of `g(x)=0`,
including when that zero set is a positive-measure interval or fat Cantor
set. The `v` integral gives exactly `e^(-1/2) 1_{g(x)=0} phi(x)` and
coefficient `B=e^(-1/2) P(g(X)=0)`. Outside the bands,
`|y(y-1)|>=delta(1-delta)`, so the complementary unnormalised mass is
at most `exp[-delta^2(1-delta)^2/(2 eps^2)]`. These estimates are uniform
in the tangential coordinate and do not require bounded `g`, separated
zeros, or finitely many zeros. Normalizing by `A+B` yields the stated
probability law and the exclusive-sheet iff condition.

Diagnostic cases: (i) `g=0` gives weights `1/(1+e^(-1/2))` and
`e^(-1/2)/(1+e^(-1/2))`, so the height-one branch remains visible;
(ii) `g(x)=x^3` gives a Gaussian-null zero set but no uniform linear
lower bound, so exclusive selection survives while the `O(eps)` rate fails;
(iii) `g(x)=e^(-x^2)` has no zeros, but
`P(g(X)<=t) ~ sqrt(2/pi)*t^(1/2)/sqrt(log(1/t))`, by the Gaussian Mills
ratio. Thus absence of roots does not imply the linear small-ball bound,
and its second-band probability is not `O(eps)` by the criterion. These
are consistency checks; no external source theorem is needed.

## Both directions of the entire-band rate

For `G=|g(X)|` and unnormalised `T_1` mass `I_eps`, with `eps<delta`,
restricting `|v|<=1` gives the concrete lower estimate

`I_eps/eps >= c_delta E exp[-(1+delta)^2 G^2/(2 eps^2)]`,

where `c_delta=2 phi(1+delta) exp[-(1+delta)^2/2]>0`. On the entire
band, `phi(1+eps*v)<=phi(0)` and `1+eps*v>=1-delta` give

`I_eps/eps <= (1-delta)^(-1) E exp[-(1-delta)^2 G^2/(2 eps^2)]`.

Since `Z_eps/eps -> A+B>0`, `mu_eps(T_1)=O(eps)` is equivalent to
`I_eps/eps=O(eps)`. The lower estimate and the event `{G<=eps}` imply
necessity. Conversely Tonelli yields the stated Gaussian-transform identity;
splitting at `s=t0/eps` converts `P(G<=t)<=K t` into an `O(eps)` upper
bound, with an exponentially small remainder. Hence the necessity and
sufficiency directions hold for the **whole fixed band**. A positive atom
at `G=0` correctly fails the `O(t)` condition. For `g=x^3`, the normal
change `x=eps^(1/3) s` in the Gaussian transform gives matching order
`eps^(1/3)`, which verifies the stated rate counterexample even though
the profile is unbounded.

The original uniform separated-root and exterior-gap assumptions imply the
linear small-ball bound: for `t<eta` the event lies in root intervals of
radius `t/c`; summing their Gaussian masses is `O(t)` by uniform root
separation and the Gaussian envelope. This does not turn the conditions
into necessary assumptions.

## Closed-support bump and dynamics comparison

The proof currently takes nonzero `chi>=0`, smooth, with support contained
in `[1/4,1/3]`; the figure's explicitly defined `chi` has exactly that
closed support. This fixes the former inconsistency between an open support
condition and the plotted bump. `g_1=sin(pi x)` and
`g_2=(1+chi)g_1` coincide near every integer, have the same root set, and
`|g_2|>=|g_1|` preserves the same admissible exterior gap. Smoothness and
nonzero `chi` imply strict inequality on a nonempty open set within
`(1/4,1/3)`, giving `0<A_2<A_1`. The normal density at zero is
`(sqrt(2*pi) A_i)^(-1)`, so the small-threshold zero-time entrance atoms
are strictly ordered; no all-threshold ordering follows. For each finite
`t>=0`, the scalar parabolic-flow map is injective with continuous inverse
on its image, so the normal marginals differ. The figure explicitly uses
`g_2=(1+10 chi)g_1`, a permitted particular nonnegative bump, and plots
the limiting entrance-time zero atom, not a finite-noise simulation.

Within the stated mathematical scope, no counterexample to QT02 or QT03 was
found. These checks do not certify the cited predecessor dynamical theorems,
substitute for human review, or rule out earlier sources.
