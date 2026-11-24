# R7 fixed-codimension polynomial-phase normalizer evidence (2026-09-15)

Status: **passed local normalizer/root atom.** This record proves only the
exact Gaussian reduction, the root facts needed by the two nonintegrable
regimes, and the three normalizer asymptotics in
`R7_FIXED_CODIMENSION_POLYNOMIAL_PHASE_BLUEPRINT_20260915.md`. It is not an
integrated manuscript theorem, a joint-TV proof, a priority claim, or a
submission claim.

## Setup and exact reduction

Fix an integer `d >= 1`, a fixed real `beta`, and `0 < epsilon < 1`. Let
`X` and `Y` be independent standard Gaussians on `R` and `R^d`, respectively,
and put

```text
a(x) = exp(-x^2/(2d)) (1+x^2)^beta,
F(x,y) = a(x)y,
L = log(1/epsilon), q = d beta,
S_L(t) = t/d - 2L - 2 beta log(1+t),
w_q(t) = t^(-1/2)(1+t)^(-q),
D_L(t) = (1 + exp(S_L(t)))^(-d/2).
```

For fixed `x`, Gaussian integration in the `d` normal coordinates gives

```text
E exp(-a(x)^2 |Y|^2/(2 epsilon^2))
  = (1 + epsilon^(-2) exp(-x^2/d)(1+x^2)^(2 beta))^(-d/2).
```

The expression in parentheses is `1 + exp(-S_L(x^2))`. Factoring the second
term from this expression therefore gives

```text
exp(-x^2/2) (1 + exp(-S_L(x^2)))^(-d/2)
  = epsilon^d (1+x^2)^(-q) D_L(x^2).
```

The integrand is even. With `t=x^2`, the two half-lines and the Jacobian
cancel exactly as

```text
(1/sqrt(2 pi)) int_R epsilon^d (1+x^2)^(-q)D_L(x^2) dx
 = epsilon^d/sqrt(2 pi) int_0^infinity t^(-1/2)(1+t)^(-q)D_L(t) dt.
```

Consequently the normalizer has the exact identity

```text
Z_(d,beta)(epsilon) = epsilon^d K_L/sqrt(2 pi),
K_L = int_0^infinity w_q(t)D_L(t) dt.                         (1)
```

There is no extra factor of two and no missing determinant factor: the
Gaussian determinant is the power `-d/2`, and the two signs of `x` turn the
`1/(2 sqrt(t))` Jacobian into `t^(-1/2)`.

## Roots and scales for `q <= 1/2`

If `q <= 1/2`, then `beta <= 1/(2d)` and

```text
S_L'(t) = 1/d - 2 beta/(1+t) > 0       for t > 0.                (2)
```

At the endpoint it is nonnegative; equality can occur only when
`q=1/2` and `t=0`. Since `S_L(0)=-2L<0` and `S_L(t)` tends to infinity,
there is a unique positive root `T_L`.

Its equation is

```text
T_L = 2dL + 2q log(1+T_L).                                      (3)
```

For completeness, if `q >= 0`, (3) gives `T_L >= 2dL` and then
`T_L = O(L+log(1+T_L))`, so `T_L=O(L)`. If `q<0`, evaluating `S_L` at
`dL` gives `S_L(dL)=-L+O_(q)(log L)<0` for large `L`; thus `T_L>dL`, and
(3) again gives `T_L=O(L)`. In either case `log(1+T_L)=o(L)`, hence

```text
T_L/(2dL) -> 1.                                                  (4)
```

Substitution of (4) back into (3) yields the sharper formula, valid for all
fixed `q <= 1/2`,

```text
T_L = 2dL + 2q log(2dL) + o(1).                                 (5)
```

At criticality `q=1/2`, this is exactly

```text
T_L = 2dL + log(2dL) + o(1).                                    (6)
```

## Supercritical integrable phase: `q > 1/2`

For each fixed `t`, `S_L(t)` tends to minus infinity, hence `D_L(t)` tends
to one. Also `0 < D_L <= 1`, and `w_q` is integrable precisely when
`q > 1/2`. Dominated convergence in (1) gives

```text
K_L -> int_0^infinity t^(-1/2)(1+t)^(-q)dt
     = B(1/2, q-1/2).                                            (7)
```

Thus

```text
Z_(d,beta)(epsilon)/epsilon^d
  -> B(1/2,q-1/2)/sqrt(2 pi).                                    (8)
```

## Critical phase: `q = 1/2`

Set `T=T_L` and `A=log(1+T)`. The change `u=log(1+t)` gives exactly

```text
w_(1/2)(t)dt = h(u)du,  h(u)=(1-exp(-u))^(-1/2),
S_L(t) = [exp(u)-1-u]/d - [exp(A)-1-A]/d.                        (9)
```

Here `h-1` is integrable on `(0,infinity)`: it is `O(u^(-1/2))` at zero and
`O(exp(-u))` at infinity. Therefore

```text
int_0^T w_(1/2)(t)dt = A + O(1).                                (10)
```

For a fully quantitative cutoff estimate, write
`r(t)=t-log(1+t)`. Since `S_L(t)=[r(t)-r(T)]/d` and
`r'(t)=t/(1+t)`, on `[1,T]` and `[T,infinity)` respectively,

```text
r(T)-r(t) >= (T-t)/2,       r(t)-r(T) >= (t-T)/2.                (11)
```

Using `0 <= 1-(1+exp(s))^(-d/2) <= C_d exp(s)` for `s <= 0`, and
`D_L(t) <= exp(-d S_L(t)/2)` for `s >= 0`, (11), together with the
integrability at the fixed interval `[0,1]`, gives

```text
int_0^T w_(1/2)(t)(1-D_L(t))dt = O_d(1),
int_T^infinity w_(1/2)(t)D_L(t)dt = O_d(1).                      (12)
```

Equations (10)--(12) prove

```text
K_L = A_L + O_d(1),
K_L/A_L -> 1,
Z_(d,beta)(epsilon)/(epsilon^d A_L) -> 1/sqrt(2 pi).             (13)
```

## Subcritical nonintegrable phase: `q < 1/2`

Let `kappa=1/2-q>0`, `T=T_L`, and
`H(T)=int_0^T w_q(t)dt`. Regular variation, obtained directly by the change
`t=Tv` and an integrable origin split, gives

```text
H(T)/T^kappa -> 1/kappa.                                         (14)
```

Here is a cutoff proof which remains valid when `beta` is negative. Fix
`0 < delta < 1/2`. On `0 <= t <= (1-delta)T`, the root equation gives

```text
S_L(t) = (t-T)/d - 2 beta log((1+t)/(1+T))
        <= -delta T/d + O_(beta)(log T),                         (15)
```

uniformly. Hence the loss below this interval is `o(H(T))`. The remaining
inner transition strip has mass

```text
int_((1-delta)T)^T w_q(t)dt/T^kappa
 -> [1-(1-delta)^kappa]/kappa = O_q(delta).                       (16)
```

For sufficiently large `T`, (2) supplies `S_L'(t) >= 1/(2d)` on
`[T,infinity)`. Thus the outer soft-cutoff tail obeys

```text
int_T^infinity w_q(t)D_L(t)dt
 <= int_T^infinity w_q(t) exp(-(t-T)/4)dt
 = O_(d,beta)(T^(-q-1/2)) = o(T^kappa).                           (17)
```

(The last bound follows by splitting at `2T`; the exponential controls the
second piece even when `q<0`.) Combining (15)--(17), then sending
`delta` to zero, proves `K_L-H(T)=o(T^kappa)`. By (14),

```text
K_L/T_L^kappa -> 1/kappa,
Z_(d,beta)(epsilon)/(epsilon^d T_L^kappa)
  -> 1/(kappa sqrt(2 pi)).                                       (18)
```

## Required calibrations and threshold check

For `d=1`, `q=beta`, (1)--(18) are exactly the scalar logarithmic-tail
normalizer and root statements in `manuscript/r2_beta_phase/log_tail_section.tex`:
the critical root is `T-log(1+T)=2L`, and the subcritical root is
`T-2 beta log(1+T)=2L`.

For `beta=0`, `q=0`, `kappa=1/2`, and (3) gives the exact root
`T_L=2dL`. Formula (18) becomes

```text
Z_(d,0)(epsilon) ~ 2 epsilon^d sqrt(2dL)/sqrt(2 pi),             (19)
```

which agrees with the constant-coefficient fixed-codimension formula with
`b_+=b_-=1` in `log_tail_codimension_two_escape_extension.tex`.

Finally, at `d>1`, the scalar-looking choice `beta=1/2` has `q=d/2>1/2`.
It is therefore in the integrable phase (8), rather than the critical phase.
This falsifies a dimension-independent critical threshold and verifies that
the threshold is `beta=1/(2d)`.

## Scope boundary

All displayed results concern only the normalizer/root node of the blueprint.
The transformed joint-density and total-variation nodes remain unproved in
this record and must be checked separately before any candidate theorem is
assembled.
