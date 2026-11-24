# R4 coalescing-contact fused-boundary quantitative evidence

Status: **proved (scalar analytic atom); priority unverified.**

This record closes the `lambda -> 0` side of the R4 phase diagram with an
explicit total-variation estimate.  It is independent of the
separated-end proof T3 and makes no novelty, priority, multidimensional, or
submission claim.

## Statement

Let `m,n >= 1` be integers, `p=m+n`, and define

```text
h_t(y) = exp(-y^(2m)(y-t)^(2n)/2),
H(t)   = integral_R h_t(y) dy,
C_p    = integral_R exp(-abs(y)^(2p)/2) dy = H(0).
```

Let `Pi_t` have density `h_t/H(t)`.  Define the measurable integrable
function

```text
q_(m,n)(y) =
  n 2^(2m) 3^(2n-1) 1_{abs(y)<=2}
  + n abs(y)^(2m) (abs(y)+1)^(2n-1)
      exp(-2^(-2n-1) abs(y)^(2p)) 1_{abs(y)>2},
J_(m,n) = integral_R q_(m,n)(y) dy,
b_(m,n) = 2 exp(-2^(2n-1)).
```

Then `J_(m,n)<infinity`, `b_(m,n)>0`, and for every `abs(lambda)<=1`,

```text
abs(H(lambda)-C_p) <= J_(m,n) abs(lambda),                 (F1)
d_TV(Pi_lambda,Pi_0) <= J_(m,n) abs(lambda)/b_(m,n).       (F2)
```

Consequently `Pi_lambda -> Pi_0` in total variation as `lambda -> 0`.

## Proof of the common derivative envelope

For fixed `y`, differentiating in `t` gives

```text
partial_t h_t(y)
 = n y^(2m)(y-t)^(2n-1) h_t(y).                            (1)
```

If `abs(t)<=1` and `abs(y)<=2`, then `h_t<=1`,
`abs(y)^(2m)<=2^(2m)`, and `abs(y-t)^(2n-1)<=3^(2n-1)`.
This proves `abs(partial_t h_t(y))<=q_(m,n)(y)` on this interval.

If `abs(y)>2`, then `abs(y-t)>=abs(y)/2` and
`abs(y-t)<=abs(y)+1`.  Therefore

```text
h_t(y) <= exp(-2^(-2n-1) abs(y)^(2p)),
```

and (1) is again bounded by `q_(m,n)(y)`.  The compact part of `q` is
integrable.  Its tail is a polynomial times `exp(-c abs(y)^(2p))`, hence
integrable.  Thus `J_(m,n)` is finite.

For every `t` on the segment joining `0` and `lambda`, the ordinary
mean-value theorem gives

```text
abs(h_lambda(y)-h_0(y)) <= abs(lambda) q_(m,n)(y).
```

Integration proves

```text
norm_1(h_lambda-h_0) <= J_(m,n) abs(lambda).              (2)
```

Since `H(0)=C_p`, (F1) follows directly from (2).

## Uniform denominator and normalized law

For `abs(lambda)<=1` and `abs(y)<=1`, one has
`abs(y-lambda)<=2` and `abs(y)^(2m)<=1`, so

```text
y^(2m)(y-lambda)^(2n)/2 <= 2^(2n-1).
```

Integrating over `[-1,1]` shows

```text
H(lambda) >= b_(m,n).                                     (3)
```

For nonnegative integrable `f,g` with positive integrals `A,B`,

```text
norm_1(f/A-g/B) <= 2 norm_1(f-g)/A.
```

Apply this with `f=h_lambda`, `g=h_0`, and `A=H(lambda)`.  Under the
convention `d_TV=norm_1/2`, (2)--(3) give (F2).

## Actual-residual consequence

Let `rho` satisfy the hypotheses of R4 T1/T2 and let
`delta=epsilon^(1/p)`, `lambda=tau/delta`.  If
`epsilon -> 0` and `lambda -> 0`, then the compact-window T1 estimate and
(F1) give

```text
E_(epsilon,tau)(R)/delta -> rho(0) C_p.
```

The triangle inequality using R4 T2 and (F2) gives

```text
d_TV(Law(X/delta), Pi_0) -> 0.                            (F3)
```

For a globally Lipschitz `rho` with constant `L_rho`, take the compact
window `[-1,1]` and let `M_1=integral_R abs(y) g_1(y)dy`, where `g_1` is the
integrable R4 compact-window envelope.  The existing T1/T2 proof yields,
for sufficiently small `delta`,

```text
abs(E_(epsilon,tau)(R)/delta-rho(0)C_p)
 <= L_rho M_1 delta + rho(0)J_(m,n) abs(lambda),

d_TV(Law(X/delta),Pi_0)
 <= 2 L_rho M_1 delta/(rho(0)b_(m,n))
    + J_(m,n) abs(lambda)/b_(m,n).                        (F4)
```

This is the claimed quantitative subcritical bound.  It is not uniform over
unrestricted `lambda`, and it does not assign a rate to a merely continuous
prior.

## Scope audit

The proof uses only the literal positive scalar kernel and `abs(lambda)<=1`.
It does not establish the global `lambda` transition, the separated-end
asymptotics, any higher-dimensional statement, or any new-priority claim.
