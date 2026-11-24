# R7 branch-fixed-matrix polynomial phase evidence (2026-09-15)

Status: **complete conventional proof for the displayed explicit family;
pending independent audit.** This proof does not establish a general theorem,
priority, novelty, Q2 fit, or submission readiness. No manuscript or claim
ledger has been changed by this record.

## Statement

Fix `d >= 1`, `beta in R`, and `A_+, A_- in GL_d(R)`. Let `X in R` and
`Y in R^d` be independent standard Gaussians, set

```text
F(x,y) = exp(-x^2/(2d)) (1+x^2)^beta A_(s(x))y,
s(x)=+ for x>=0 and s(x)=- for x<0,
q=d beta,  a_s=|det A_s|^(-1),  a=a_++a_-.
```

Under the normalized Gaussian-product tilt by
`exp(-|F(X,Y)|^2/(2 epsilon^2))`, write `Z(epsilon)` for the normalizer,
`L=log(1/epsilon)`,

```text
S_L(t)=t/d-2L-2 beta log(1+t),
w_q(t)=t^(-1/2)(1+t)^(-q).
```

For `q<=1/2`, write `T_L` for the unique positive root of `S_L`. Then, as
`epsilon -> 0`, the following hold.

1. If `q>1/2`,
   ```text
   Z/epsilon^d -> a B(1/2,q-1/2)/(2 sqrt(2 pi)),
   (sgn X,|X|,F/epsilon) ->_TV p tensor rho_q tensor N_d,
   ```
   where `p{s}=a_s/a` and
   `rho_q(dr)=2(1+r^2)^(-q)dr/B(1/2,q-1/2)` for `r>0`.
2. If `q=1/2`,
   ```text
   Z/[epsilon^d log(1+T_L)] -> a/(2 sqrt(2 pi)),
   (sgn X, log(1+X^2)/log(1+T_L),F/epsilon)
      ->_TV p tensor Unif(0,1) tensor N_d.
   ```
3. If `q<1/2`, with `kappa=1/2-q`,
   ```text
   Z/[epsilon^d T_L^kappa] -> a/(2 kappa sqrt(2 pi)),
   (sgn X, |X|/sqrt(T_L),F/epsilon)
      ->_TV p tensor rho_kappa tensor N_d,
   ```
   where `rho_kappa(dr)=2 kappa r^(-2q)1_(0,1)(r)dr`.

## Exact branch reduction

Set `C_s=A_s^T A_s` and

```text
D_s(v)=det(I_d+exp(v)C_s^(-1))^(-1/2),
K_(s,L)=integral_0^infinity w_q(t)D_s(S_L(t))dt.
```

Integration in `Y` on sign branch `s` gives

```text
det(I_d+exp(-S_L(t))C_s)^(-1/2)
 = exp(d S_L(t)/2) a_s D_s(S_L(t)).                              (1)
```

Because `exp(d S_L(t)/2)=epsilon^d exp(t/2)(1+t)^(-q)`, this cancels the
one-dimensional Gaussian factor. The substitution `t=x^2` has factor
`dt/(2 sqrt(t))` on each sign branch. Hence exactly

```text
Z(epsilon)=epsilon^d/[2 sqrt(2 pi)]
            (a_+K_(+,L)+a_-K_(-,L)).                            (2)
```

The factors `1/2` in (2) are one per signed branch. This is the source of
the normalizer constant and prevents an erroneous extra factor two.

For `v<=0`, `1-det(I+Q)^(-1/2)<=tr(Q)/2` yields

```text
0 <= 1-D_s(v) <= exp(v) tr(C_s^(-1))/2.                          (3)
```

For `v>=0`, factoring `exp(v)C_s^(-1)` yields

```text
D_s(v)=exp(-dv/2)|det A_s|det(I+exp(-v)C_s)^(-1/2)
       <= |det A_s|exp(-dv/2).                                  (4)
```

## Phasewise normalizers

The derivative

```text
S_L'(t)=1/d-2 beta/(1+t)
```

is positive on `t>0` for `q<=1/2`, with possible equality only at the
endpoint in the critical case. Thus `T_L` is unique and obeys

```text
T_L=2dL+2q log(1+T_L),  T_L/(2dL)->1.                            (5)
```

For each `s`, (3)--(4) are exactly the two estimates needed by the scalar
cutoff proof. Applying that proof separately, with constants allowed to
depend on `A_s`, gives

```text
K_(s,L) -> B(1/2,q-1/2)                       if q>1/2,
K_(s,L) = log(1+T_L)+O_(d,beta,A_s)(1)        if q=1/2,
K_(s,L) ~ T_L^(1/2-q)/(1/2-q)                 if q<1/2.          (6)
```

For clarity, the critical proof uses
`S_L(t)=(t-log(1+t)-[T_L-log(1+T_L)])/d`; the loss below and tail above the
root are bounded by (3) and (4). In the subcritical phase, a fixed relative
strip below the root has `S_L` uniformly negative of order `T_L`, and (4)
controls the exterior. These are the same estimates as the already proved
fixed-matrix atom, now applied twice. Combining (2) and (6) proves every
displayed normalizer limit.

## Exact joint density and total variation

Put `W=F(X,Y)/epsilon`. On branch `s`, the inverse fibre map has Jacobian

```text
dy=epsilon^d exp(x^2/2)(1+x^2)^(-q)a_s dw.
```

After division by (2), the exact density with respect to `dx dw` is

```text
f_L(x,w)= 2 a_(s(x))(1+x^2)^(-q) phi_d(w)
 exp[-exp(S_L(x^2))|A_(s(x))^(-1)w|^2/2]
 / [a_+K_(+,L)+a_-K_(-,L)].                                     (7)
```

### Integrable phase

For fixed `(x,w)`, the residual exponential in (7) tends to one. Using the
first line of (6), the density of `(s(x),|x|,W)` tends to

```text
(a_s/a) [2(1+r^2)^(-q)/B(1/2,q-1/2)] phi_d(w),
```

whose integral is one. Since every prelimit is a probability density,
Scheffe's lemma gives the first TV conclusion.

### Critical phase

Let `H_L=log(1+T_L)` and use `u=log(1+x^2)/H_L` on a fixed sign branch.
Formula (7) becomes

```text
a_s H_L phi_d(w)
 exp[-exp(S_L(exp(H_L u)-1))|A_s^(-1)w|^2/2]
/[(a_+K_(+,L)+a_-K_(-,L)) sqrt(1-exp(-H_Lu))],  u>0.             (8)
```

For `0<u<1`, the exponent tends to zero; for `u>1`, it tends to infinity,
so the residual exponential tends to one or zero respectively outside the
null set `w=0`. By the critical line of (6), (8) tends to
`(a_s/a) 1_(0,1)(u) phi_d(w)`. This limit has total mass one across both
signs. Scheffe proves the critical TV assertion.

### Subcritical phase

Put `r=|x|/sqrt(T_L)`. On sign branch `s`, (7) becomes

```text
2 a_s sqrt(T_L)(1+T_L r^2)^(-q) phi_d(w)
 exp[-exp(S_L(T_Lr^2))|A_s^(-1)w|^2/2]
/[a_+K_(+,L)+a_-K_(-,L)].                                       (9)
```

Subtracting the root equation shows that the residual exponential tends to
one for `0<r<1` and zero for `r>1`, outside `w=0`. The last line of (6)
therefore makes (9) tend to

```text
(a_s/a) 2 kappa r^(-2q)1_(0,1)(r) phi_d(w).
```

Its total mass is one because `integral_0^1 2 kappa r^(-2q)dr=1`.
Scheffe again yields TV convergence.

## Boundary checks

At `A_+=A_-=A`, the sign is fair and summing branches recovers the static
matrix polynomial theorem. At `A_+=A_-=I_d`, it recovers the original
fixed-codimension polynomial phase theorem. With `A_-=I_d` and
`A_+=2I_d`, the limiting positive-sign mass is
`2^(-d)/(1+2^(-d))`, so a universal fair-sign assertion for unequal branch
matrices is false. Singular matrices and matrix fields remain outside this
proof because the invertible fibre Jacobian and fixed-branch cutoff bounds
would no longer be available.
