# R2 beta-log-tail proof repair: relative strips and logarithmic pushforward

Status: **analysis proof completed for the exact logarithmic-tail family in
this note.**  This repairs only Review-2 in
`R2_BETA_PHASE_INDEPENDENT_PROOF_REVIEW_20260914.md`.  It proves the evidence
and marginal total-variation statements for the explicit model

```text
a_alpha(x) = exp(-x^2/2) (1+x^2)^alpha,
F_alpha(x,y) = a_alpha(x)y.
```

It is not a result for general tails, noncompact coarea, NSR-S, novelty, or
priority.  The source classification file must be updated separately by its
owner; this repair deliberately does not alter shared ledgers.

Put `L=log(1/epsilon)`, and, after integrating out `Y`, put

```text
f_alpha(t) = t^(-1/2)(1+t)^(-alpha),
S_L(t) = t-2L-2 alpha log(1+t),
D_L(t) = (1+exp(S_L(t)))^(-1/2),
K_L = integral_0^infinity f_alpha(t)D_L(t) dt.
```

Thus exactly `Z_alpha(epsilon)=epsilon*K_L/sqrt(2*pi)`.  Under the tilted
law, `T=X^2` has density `f_alpha(t)D_L(t)/K_L`, and its sign is an
independent fair sign.

## A soft-cutoff bound

For every real `s`,

```text
D(s)=(1+exp(s))^(-1/2) <= min(1, exp(-s/2)),
0 <= 1-D(s) <= exp(s)       when s<=0.                       (A)
```

The second inequality follows from
`1-(1+z)^(-1/2) <= z` for `0<=z<=1`.  We will use (A) only with
`s=S_L(t)`.

## The nonintegrable logarithmic tails: `alpha<1/2`

Let `kappa=1/2-alpha>0`, and let `T=T_L` be the unique solution

```text
S_L(T)=0,  equivalently  T-2 alpha log(1+T)=2L.              (B)
```

Uniqueness holds because

```text
S_L'(t)=1-2 alpha/(1+t) >= m_alpha > 0,
m_alpha = min(1, 1-2 alpha).                                (C)
```

Here and below all constants may depend on the fixed `alpha`, never on `L`.
Equation (B) also gives `T/(2L)->1`, hence `T->infinity`.

### Relative-strip estimate

Fix `0<delta<1/2`.  On `0<=t<=(1-delta)T`, (C) gives

```text
S_L(t) <= -m_alpha delta T.
```

Consequently, by (A),

```text
0 <= integral_0^((1-delta)T) f_alpha(t)(1-D_L(t)) dt
 <= exp(-m_alpha delta T) integral_0^((1-delta)T) f_alpha(t)dt
 = o(T^kappa).                                              (D)
```

The elementary regular-variation calculation, valid for every fixed `b>0`,
is

```text
T^(-kappa) integral_0^(bT) f_alpha(t)dt -> b^kappa/kappa.  (E)
```

For example, after `t=Tv`, the integrand is
`T^(1-kappa)f_alpha(Tv)`, which tends to `v^(kappa-1)`; split at a fixed
small `v` to handle its integrable origin singularity.  This is also the
standard integral form of regular variation.

The allegedly problematic relative strip is controlled without calling it
fixed width: since `D_L<=1`, (E) gives

```text
limsup_L T^(-kappa) integral_((1-delta)T)^((1+delta)T)
                      f_alpha(t)D_L(t)dt
 <= [(1+delta)^kappa-(1-delta)^kappa]/kappa.                (F)
```

The right side is `O_alpha(delta)` as `delta downarrow 0`.

For the outer tail, (A) and (C) yield, for `t>=(1+delta)T`,

```text
D_L(t) <= exp(-m_alpha(t-T)/2).
```

On this range `f_alpha(t)` is bounded by a fixed polynomial in `t` (use
`t^(-1/2)(1+t)^(-alpha) <= (1+t)^(|alpha|)`).  Therefore

```text
integral_((1+delta)T)^infinity f_alpha(t)D_L(t)dt
 <= C_alpha exp(-m_alpha delta T/4)(1+T)^(|alpha|+1)
 = o(T^kappa).                                              (G)
```

The harmless weakening of the exponential from `1/2` to `1/4` absorbs the
polynomial.  Equations (D)--(G), first with fixed `delta` and then with
`delta downarrow0`, prove the two-sided limit

```text
K_L/T_L^kappa -> 1/kappa.                                   (H)
```

This supplies the evidence formula

```text
Z_alpha(epsilon)/(epsilon*T_L^kappa) -> 1/(kappa*sqrt(2*pi)).
```

Together with `T_L=2L+2 alpha log(2L)+o(1)`, which follows directly from
(B), it gives the stated power-of-log equivalent.

### Normalized density and TV limit

Let `V_L=T/T_L`.  Its exact density is

```text
p_L(v) = T_L f_alpha(T_L v)D_L(T_L v)/K_L,  v>0.            (I)
```

For every fixed `v>0`, `v != 1`, subtraction of (B) gives

```text
S_L(T_L v)=T_L(v-1)-2 alpha log((1+T_Lv)/(1+T_L)).          (J)
```

The logarithm is bounded for fixed positive `v`, so `D_L(T_Lv)` tends to
`1` for `v<1` and to `0` for `v>1`.  From (H),

```text
p_L(v) -> kappa v^(kappa-1) 1_(0,1)(v)                     (K)
```

for almost every `v`.  Both sides of (K) are probability densities.
Scheffe's lemma therefore proves their `L1`, hence total-variation,
convergence.  Notice that (F)--(G) give the required independent mass check:
the normalized relative strip has limsup bounded by the right side of (F)
times `kappa`, and the outer piece tends to zero.

Finally, under `Y_L=X/sqrt(T_L)`, the fair-sign square-root pushforward of
(I) has the exact density

```text
q_L(y)=|y|p_L(y^2),  y in R.
```

It converges almost everywhere to

```text
kappa |y|^(2*kappa-1)1_(|y|<1)
= kappa |y|^(-2 alpha)1_(|y|<1).
```

A second application of Scheffe proves this total-variation assertion.

## The borderline tail: `alpha=1/2`

Let `T=T_L` satisfy

```text
T-log(1+T)=2L,
A=log(1+T).
```

Use `u=log(1+t)` and set

```text
h(u)=(1-exp(-u))^(-1/2),
g(u)=exp(u)-1-u.
```

The identities `dt=exp(u)du` and `t=exp(u)-1` give exactly

```text
f_(1/2)(t)dt=h(u)du,
S_L(t)=g(u)-g(A),
K_L=integral_0^infinity h(u)D(g(u)-g(A))du.                 (L)
```

The function `h-1` is integrable on `(0,infinity)`: it is `O(u^(-1/2))`
at zero and `O(exp(-u))` at infinity.  Hence

```text
integral_0^T f_(1/2)(t)dt = integral_0^A h(u)du = A+O(1).   (M)
```

We now locate the transition in the original `t` coordinate.  Write
`q(t)=t-log(1+t)`.  It has `q'(t)=t/(1+t)`.  For `T>=2`, on `1<=t<=T`,
`q'(t)>=1/2`, while on `t>=T`, `q'(t)>=T/(1+T)>=1/2`.  By (A),

```text
integral_0^T f_(1/2)(t)(1-D_L(t))dt = O(1),
integral_T^infinity f_(1/2)(t)D_L(t)dt = O(1).              (N)
```

For the first line split at `t=1`; on `[1,T]` use
`1-D_L(t)<=exp(-(T-t)/2)`, and on `[0,1]` the loss is exponentially small
in `T`.  For the second use `D_L(t)<=exp(-(t-T)/4)` and
`f_(1/2)(t)<=1/t` for `t>=T`.  Thus (M)--(N) prove

```text
K_L=A+O(1),  hence K_L/A -> 1.                              (O)
```

This also makes precise the transition statement.  A fixed `t` window
`[T-M,T+M]` has unnormalized mass `O(M/T)` for fixed `M`, so its normalized
mass is `O(M/(TA))`; it is harmless. A fixed-width `r` window
is not harmless and is treated next as a relative window.

Set `R_L=log(1+T_X)/A`, where `T_X=X^2` under the tilted law.  Its exact
density on `(0,infinity)` is

```text
q_L(r)= A h(Ar)D(g(Ar)-g(A))/K_L.                           (P)
```

For fixed `r` in `(0,1)`, `g(A)-g(Ar)->infinity`, so the cutoff in (P)
tends to one; for `r>1`, it tends to zero.  Also `h(Ar)->1` and (O) gives

```text
q_L(r) -> 1_(0,1)(r)                                        (Q)
```

almost everywhere.  Both are probability densities, so Scheffe proves TV
convergence.  For an explicit transition/tail check, any fixed
`0<eta<1` has limiting interior mass `1-eta` on `(0,1-eta)` by the same
calculation, while the fixed relative window `(1-eta,1+eta)` has limsup mass
at most `2*eta` (plus a term tending to zero) by `h(Ar)->1` away from zero
and `K_L/A->1`.  The whole region `r>1` is the original tail `t>T`, whose
normalized mass is `O(1/A)` directly from the second estimate in (N).
Sending `eta` to zero is the quantitative version of (Q).

The sign remains independently fair, so the joint sign--`R_L` law converges
in TV to a fair sign tensor `Unif(0,1)`.  Combining (O) with the exact
evidence identity proves

```text
Z_(1/2)(epsilon)/(epsilon*log(1+T_L)) -> 1/sqrt(2*pi).
```

Since `T_L=2L+log(2L)+o(1)`, this is equivalently
`Z_(1/2)(epsilon) ~ epsilon*log log(1/epsilon)/sqrt(2*pi)`.

## Resulting precise scope

The repaired conclusions are limited to a fixed real `alpha` and the exact
even Gaussian family above.  They establish evidence and the indicated
one-dimensional tilted `X` marginal laws.  They do not establish a joint
posterior law for `(X,Y)`, perturbation stability beyond this family, or a
general theorem about a noncompact zero fibre.
