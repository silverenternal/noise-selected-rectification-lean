# Independent combined audit: R7 fixed-codimension polynomial phases (2026-09-15)

Status: **mathematical calculation passed, with one presentation correction
required before theorem integration.** This is an adversarial check of the
candidate in `R7_FIXED_CODIMENSION_POLYNOMIAL_PHASE_BLUEPRINT_20260915.md`,
using its local normalizer evidence, its separate joint-TV audit, and the
narrow Lean parameter atoms. It proves no priority, novelty, general
noncompact-fibre result, manuscript integration, or submission claim.

## Audit target and probability convention

For a fixed integer `d >= 1`, fixed `beta in R`, and `0 < epsilon < 1`, put

```text
a(x) = exp(-x^2/(2d)) (1+x^2)^beta,
F(x,y) = a(x)y,
L = log(1/epsilon),
q = d beta,
S_L(t) = t/d - 2L - 2 beta log(1+t).
```

The intended probability law is the normalized standard Gaussian product law
tilted by `exp(-|F(X,Y)|^2/(2 epsilon^2))`. All TV assertions below are under
that law, as `epsilon downarrow 0`. This convention is necessary for the
candidate's displayed arrows to have a literal measure-theoretic meaning.

## Exact reduction and constants

Conditional Gaussian integration in `Y in R^d` gives

```text
(1 + epsilon^(-2) exp(-x^2/d)(1+x^2)^(2 beta))^(-d/2).
```

The expression inside parentheses is `1+exp(-S_L(x^2))`. Factoring its
second summand gives

```text
exp(-x^2/2)(1+exp(-S_L(x^2)))^(-d/2)
 = epsilon^d (1+x^2)^(-q)(1+exp(S_L(x^2)))^(-d/2).
```

The two `x` half-lines contribute a factor two and the change `t=x^2` has
Jacobian `dt/(2 sqrt(t))`; they cancel. Thus the audited formula is exactly

```text
Z_(d,beta)(epsilon) = epsilon^d K_L/sqrt(2 pi),
K_L = integral_0^infinity t^(-1/2)(1+t)^(-q)
      (1+exp(S_L(t)))^(-d/2) dt.
```

There is no missing sign, Gaussian, determinant, or codimension factor. The
`-d/2` is precisely the determinant exponent from the `d` independent normal
coordinates, and `q=d beta` is precisely the power obtained after factoring.

## Root and phase checks

For `q <= 1/2`, equivalently `beta <= 1/(2d)`,

```text
S_L'(t) = 1/d - 2 beta/(1+t)
```

is positive for `t>0`; at `t=0` equality is possible only at `q=1/2`.
Since `S_L(0)=-2L<0` and `S_L(t)` tends to infinity, the required positive
root is unique. Its exact equation is

```text
T_L = 2dL + 2q log(1+T_L).
```

Hence `T_L/(2dL) -> 1`, and at criticality

```text
T_L = 2dL + log(2dL) + o(1).
```

The normalizer evidence correctly gives the three constants:

| Regime | Audited `K_L` limit | Resulting `Z_(d,beta)` limit |
| --- | --- | --- |
| `q>1/2` | `B(1/2,q-1/2)` | `Z/epsilon^d -> B(1/2,q-1/2)/sqrt(2 pi)` |
| `q=1/2` | `K_L/log(1+T_L) -> 1` | `Z/(epsilon^d log(1+T_L)) -> 1/sqrt(2 pi)` |
| `q<1/2`, `kappa=1/2-q` | `K_L/T_L^kappa -> 1/kappa` | `Z/(epsilon^d T_L^kappa) -> 1/(kappa sqrt(2 pi))` |

The `u=log(1+t)` calculation at `q=1/2` uses
`t^(-1/2)(1+t)^(-1/2)dt=(1-exp(-u))^(-1/2)du`; its coefficient is one, so
the critical normalizer has neither a factor `d` nor a factor two. For
`q<1/2`, `int_0^T t^(-1/2)(1+t)^(-q)dt/T^kappa -> 1/kappa`, including
negative `q`. These checks validate the stated constants.

## Transformed density and joint-TV checks

With `W=F(X,Y)/epsilon`, the fibre map has the exact Jacobian

```text
dy = epsilon^d a(x)^(-d) dw
   = epsilon^d exp(x^2/2)(1+x^2)^(-q) dw.
```

It cancels the base `X` Gaussian. Dividing by the preceding exact normalizer
leaves the probability density

```text
f_L(x,w) = K_L^(-1)(1+x^2)^(-q) phi_d(w)
           exp(-exp(S_L(x^2)) |w|^2/2).
```

This checks the candidate's residual multiplier and all codimension factors.
The following fixed-space density limits are valid after the respective
normalizer limits.

| Regime | Coordinate | Audited density limit |
| --- | --- | --- |
| `q>1/2` | `(x,w)` | `(1+x^2)^(-q) phi_d(w)/B(1/2,q-1/2)` |
| `q=1/2` | `(sgn x,u,w)`, `u=log(1+x^2)/log(1+T_L)` | `(1/2) 1_(0,1)(u) phi_d(w)` |
| `q<1/2` | `(z,w)`, `z=x/sqrt(T_L)` | `kappa |z|^(-2q) 1_(abs(z)<1) phi_d(w)` |

For the critical coordinate, the per-sign Jacobian is

```text
(1+x^2)^(-1/2) |dx/du|
 = log(1+T_L)/(2 sqrt(1-exp(-u log(1+T_L)))).
```

The sign is consequently fair and is required: omitting it would make the
coordinate map two-to-one. In the subcritical regime the position density
has mass one because

```text
integral_(-1)^1 kappa |z|^(-2q) dz = 2 kappa/(1-2q) = 1.
```

The exceptional sets `x=0`, `z=0`, `abs(z)=1`, `u in {0,1}`, and `w=0`
have reference measure zero. In every phase the prelimit and limiting
functions are probability densities on the same transformed space. Thus the
almost-everywhere limits and Scheffe's lemma establish the displayed
joint-TV conclusions, conditional only on the scalar normalizer estimates
already supplied in the local normalizer evidence.

## Required specializations

* At `d=1`, `q=beta`, the root and all three constants reduce exactly to
  `log_tail_section.tex`: the critical root is
  `T-log(1+T)=2L`.
* At `beta=0`, `q=0`, `kappa=1/2`, and `T_L=2dL`, giving
  `Z ~ 2 epsilon^d sqrt(2dL)/sqrt(2 pi)`. This is the constant-coefficient
  fixed-codimension normalizer after translating its absolute-`x` cutoff
  `sqrt(2dL)` to the present `t=x^2` cutoff.
* For `d>1`, `beta=1/2` gives `q=d/2>1/2`, hence is integrable rather than
  critical. The Lean threshold atoms independently check that the exact
  critical value is `beta=1/(2d)`.

## Defect and exact correction

The candidate's prose says to weight the joint law, but it does not name the
resulting **normalized** probability law or explicitly attach all its TV
arrows to that law and to `epsilon downarrow 0`. This is a presentation defect,
not a defect in the calculations. Before integration, insert immediately
after defining the weight:

```text
Let P_(d,beta,epsilon) be the normalized probability law obtained from the
standard Gaussian product law of (X,Y) by this weight, and let
Z_(d,beta)(epsilon) be its normalizer. Every convergence statement below is
under P_(d,beta,epsilon) as epsilon downarrow 0.
```

With that correction, the hypotheses and conclusions needed for this literal
fixed-`d`, fixed-`beta` Gaussian theorem are explicit. The result remains a
proof blueprint until the separately established local normalizer and joint-TV
nodes are assembled into a theorem source and independently audited there.
