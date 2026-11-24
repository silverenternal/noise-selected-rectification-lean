# Independent audit: R7 fixed arbitrary-codimension critical Gaussian escape (2026-09-15)

Status: **passed for the displayed fixed-finite-dimensional Borel Gaussian
family.** This audit does not prove a general noncompact-fibre theorem,
literature priority or originality, Q2 suitability, or submission readiness.
It does not integrate the atom into a manuscript.

## Exact normal integral and critical scale

For fixed `x`, put `t=|x|` and
`q=b_s(t)^2 exp(-t^2/d)/epsilon^2`.  Direct integration against the standard
`d`-dimensional Gaussian density gives

```text
integral phi_d(y) exp(-q |y|^2/2) dy = (1+q)^(-d/2).
```

With `epsilon=exp(-L)`, its product with `phi_1(t)` is exactly

```text
epsilon^d / sqrt(2 pi) (b_s(t)^2 + exp(t^2/d-2L))^(-d/2).
```

Splitting the one-dimensional `x` integral into its two half-lines therefore
gives equation (1), with one copy of each branch and no missing factor two.
The convention at zero has null mass.  The cutoff equation
`t^2/d-2L=0` gives `T=sqrt(2dL)`.

For `S(t)=t^2/d-2L`, the below-cutoff substitution `t=T-u` gives
`S=-2Tu/d+u^2/d<=-Tu/d`; hence
`integral_0^T exp(S) dt<=d/T`.  Above the cutoff,
`S(T+u)>=2Tu/d`, so
`integral_T^infinity exp(-dS/2)dt<=1/T`.  These are the stated bounds.

## Power kernel, normalizer, and sign law

For `p>0`, differentiating `q -> (a^p+q)^(-1/p)` gives, for `a>=a0>0`,

```text
0 <= 1/a-(a^p+q)^(-1/p) <= q/(p a0^(p+1)),  0<=q<=1.
```

There is no `p>=1` requirement.  Taking `p=2/d` and `a=b_s(t)^d` yields
the leading density `b_s(t)^(-d)` and inner coefficient
`d/(2c0^(d+2))`.  The above-cutoff inequality gives the stated outer
integrable envelope.  Thus `I_s=A_s(T)+o(T)`.  Since
`T/c1^d<=A_s(T)<=T/c0^d`, this proves the normalizer asymptotic and the
sign-ratio replacement.  As `epsilon` ranges in `(0,1)`, the cutoff ranges
over all positive values, so this also proves the advertised iff rather than
only a subsequential implication.

## Joint total-variation calculation

Under `w=exp(-t^2/(2d))b_s(t)y/epsilon`, the Jacobian is

```text
dy=epsilon^d exp(t^2/2)b_s(t)^(-d) dw,
```

which gives (9) exactly.  Below the cutoff, direct normal integration and
`1-(1+z)^(-d/2)<=dz/2` give

```text
D <= 2 c0^(-d) (d/(2c0^2)) (d/T)
   = d^2/(c0^(d+2)T).
```

Above the cutoff, the transformed normal integral is bounded by
`b_s(t)^d exp(-dS(t)/2)`, cancelling the prefactor `b_s(t)^(-d)`.
Summing the two branches and using the outer cutoff bound gives `J<=2/T`.
Therefore `I=B-D+J`; because `B>=2T/c1^d`, for sufficiently large `T`,
`I>=T/c1^d`.

The positive Borel densities `b_s^(-d)` make each `A_s` absolutely
continuous and strictly increasing.  Its branchwise cumulative substitution
therefore pushes `b_s(t)^(-d)dt` to `B du`; tail clipping has mass `J/I`.
Comparing the finite interior measure, the target measure, and the clipped
tail gives `d_TV<=(D+J)/I`.  Substitution of the preceding bounds proves

```text
d_TV <= [d^2 c0^(-(d+2))+2] c1^d / T^2.
```

This also confirms that arbitrary Borel branch functions are sufficient at
the stated scope; no linear-coordinate assertion is implied.

## Noncritical falsifiers and scope

For a coefficient `exp(-gamma x^2)`, division by `epsilon^d` leaves the
pointwise kernel `(epsilon^2+exp(-2 gamma x^2))^(-d/2)`.  If
`gamma<1/(2d)`, it is dominated by the integrable function
`exp(d gamma x^2)`, giving the stated finite limit.  If `gamma>1/(2d)`, the
region `x>=sqrt(L/gamma)` has likelihood at least `2^(-d/2)` and Mills'
lower bound gives the stated
`C epsilon^(1/(2gamma))/sqrt(L)` lower bound.  Since `1/(2gamma)<d`, its
ratio to `epsilon^d sqrt(L)` diverges.  Hence the retained `exp(-x^2/4)`
coefficient is subcritical for `d=1`, critical for `d=2`, and supercritical
for `d>=3`.

The source record's comparisons are correctly limited to bounded
non-instantiation of the already checked compact/fixed-measure mechanisms.
They are neither an exhaustive literature search nor a priority conclusion.

Disposition: the exact fixed-`d` atom passes this independent mathematical
audit. It was subsequently integrated and replayed in
`R7_FIXED_ARBITRARY_CODIMENSION_POST_INTEGRATION_REPLAY_20260915.md`.
Its source comparison remains bounded and R7 stays `priority_unverified`.
