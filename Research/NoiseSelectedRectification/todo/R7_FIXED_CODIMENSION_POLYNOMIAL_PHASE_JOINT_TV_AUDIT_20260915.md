# Independent audit: R7 fixed-codimension polynomial phase joint-TV step (2026-09-15)

Status: **passed conditionally on the three scalar normalizer asymptotics
stated in the blueprint.** This audit checks only the transformed joint
density and the proposed total-variation arguments in
`R7_FIXED_CODIMENSION_POLYNOMIAL_PHASE_BLUEPRINT_20260915.md`.  It does not
prove the scalar normalizer trichotomy, integrate a theorem, or establish
priority, novelty, journal suitability, or submission readiness.

## Exact transformed density

Write

```text
a(x) = exp(-x^2/(2d)) (1+x^2)^beta,
q = d beta,
S_L(t) = t/d - 2L - 2 beta log(1+t),
phi_d(w) = (2 pi)^(-d/2) exp(-|w|^2/2).
```

For the tilted product Gaussian law, make the fibrewise bijection
`w=a(x)y/epsilon`.  Since `a(x)>0`, its exact `d`-dimensional Jacobian is

```text
dy = epsilon^d a(x)^(-d) dw
   = epsilon^d exp(x^2/2) (1+x^2)^(-q) dw.
```

The `exp(x^2/2)` term cancels the `X`-Gaussian factor.  With the exact
normalizer from the blueprint,

```text
Z_(d,beta)(epsilon) = epsilon^d K_L / sqrt(2 pi),
```

the normalized `(X,W)` density, relative to `dx dw`, is exactly

```text
f_L(x,w) = K_L^(-1) (1+x^2)^(-q) phi_d(w)
  exp{-exp(S_L(x^2)) |w|^2/2}.                                      (1)
```

Thus there is no omitted sign factor and no extra codimension factor.  The
factor `epsilon^d` is precisely cancelled by the Jacobian and `Z`.  Integrating
(1) over `w` recovers the displayed `K_L` because
`integral phi_d(w) exp(-e^S |w|^2/2) dw=(1+e^S)^(-d/2)`.

## Integrable phase `q > 1/2`

For fixed `(x,w)`, `exp(S_L(x^2))` tends to zero.  Assuming

```text
K_L -> B(1/2,q-1/2),
```

equation (1) converges almost everywhere to

```text
[(1+x^2)^(-q)/B(1/2,q-1/2)] phi_d(w).
```

This is a probability density: the substitution `t=x^2` gives

```text
integral_R (1+x^2)^(-q) dx = B(1/2,q-1/2).
```

Each `f_L` is already a probability density.  Scheffe's lemma therefore
applies on the fixed `(x,w)` reference space and yields the stated joint-TV
limit.  No monotonicity of `S_L` is needed in this phase.

## Critical phase `q = 1/2`

Let `A_L=log(1+T_L)` and, away from the null point `x=0`, use

```text
s = sgn(x),  u = log(1+x^2)/A_L,  x=s sqrt(exp(A_L u)-1).
```

On each sign branch the absolute Jacobian combined with
`(1+x^2)^(-1/2)` is

```text
(1+x^2)^(-1/2) |dx/du|
 = A_L / [2 sqrt(1-exp(-A_L u))].                                    (2)
```

Consequently the per-sign density is

```text
g_L(s,u,w) = [A_L/(2K_L sqrt(1-exp(-A_L u)))] phi_d(w)
  exp{-exp(S_L(exp(A_L u)-1)) |w|^2/2},   u>0.                       (3)
```

At criticality `2 beta=1/d`, and the root identity is
`T_L-2dL-log(1+T_L)=0`.  Hence, for every fixed `u` in `(0,1)`, the exponent
in the residual factor tends to zero; for fixed `u>1`, it tends to infinity.
The exceptional sets `u in {0,1}` and `w=0` have product reference measure
zero.  Given `K_L/A_L -> 1`, (3) therefore converges almost everywhere to

```text
(1/2) 1_(0,1)(u) phi_d(w).
```

Summing the two sign branches gives unit mass, exactly the product of the
fair two-point sign law, `Unif(0,1)`, and `N_d(0,I_d)`.  Since (3) is the
pushforward probability density on the fixed reference space
`{-1,+1} x (0,infinity) x R^d`, Scheffe gives the claimed critical joint-TV
limit.  The sign coordinate is necessary: the `u` transform alone is
two-to-one.

## Escaping phase `q < 1/2`

Put `kappa=1/2-q` and `z=x/sqrt(T_L)`.  Equation (1) becomes

```text
h_L(z,w) = [sqrt(T_L)/K_L] (1+T_L z^2)^(-q) phi_d(w)
  exp{-exp(S_L(T_L z^2)) |w|^2/2}.                                  (4)
```

The cutoff identity `S_L(T_L)=0` gives, for fixed `z` with `z != 0` and
`|z| != 1`,

```text
S_L(T_L z^2)-S_L(T_L)
 = T_L(z^2-1)/d
   - 2 beta log((1+T_L z^2)/(1+T_L)).
```

It tends to minus infinity for `0<|z|<1` and plus infinity for `|z|>1`.
Together with `K_L/T_L^kappa -> 1/kappa`, (4) has the almost-everywhere
limit

```text
kappa |z|^(-2q) 1_{|z|<1} phi_d(w).                                (5)
```

For `|z|>1`, the residual tends to zero whenever `w != 0`; `w=0` is null in
dimension `d>=1`.  The apparent singularity at `z=0` is also null, and (5)
has unit mass because

```text
integral_{-1}^1 kappa |z|^(-2q) dz = 2 kappa/(1-2q) = 1.
```

Thus Scheffe applies to the probability densities (4) on the fixed
`(z,w)` reference space and proves the escaping joint-TV conclusion.

## Boundary of this audit

No false algebraic statement was found in the audited joint-density/TV
portion.  In particular, the threshold is `q=d beta=1/2`, not
`beta=1/2` when `d>1`, and the critical coordinate is
`log(1+X^2)/A_L` together with the sign.

The blueprint's instruction to apply Scheffe **only after** the stated
normalizer convergence and unit-mass checks is necessary.  The density
calculation above does not itself prove `K_L` convergence, root asymptotics,
or the cutoff estimates; without those scalar results it cannot establish
any of the three TV conclusions.
