# R7 polynomial normal-coefficient phase atom

Status: **conventional proof complete for the displayed explicit Gaussian family.** This is an exact reparametrization and a joint-TV calculation. It is not a priority, originality, general noncompact-fibre, or submission-readiness claim.

## Model and exact reduction

Let `X,Y` be independent standard normal random variables, let `alpha,gamma in R`, and set

```text
c_gamma(x) = (1+x^2)^gamma,
a_(alpha,gamma)(x) = exp(-x^2/2) (1+x^2)^alpha c_gamma(x),
F_(alpha,gamma)(x,y) = a_(alpha,gamma)(x)y.
```

Let `P_(alpha,gamma,epsilon)` be the Gaussian-product measure tilted by `exp(-F_(alpha,gamma)^2/(2 epsilon^2))`, and let `Z_(alpha,gamma)` be its normalizer. Write `beta = alpha + gamma`. Then pointwise for every `(x,y)`,

```text
a_(alpha,gamma)(x) = exp(-x^2/2)(1+x^2)^beta = a_beta(x),
F_(alpha,gamma)(x,y) = F_beta(x,y).                         (1)
```

Thus the two tilted probability measures and their normalizers agree **exactly**, at every positive `epsilon`. The phase boundary in the `(alpha,gamma)` plane is consequently `alpha + gamma = 1/2`, rather than separate boundaries in `alpha` and `gamma`. The reduction applies only to this literal polynomial coefficient multiplying this literal exact model. It does not assert a stability result for a merely asymptotic polynomial coefficient.

## Complete phase statement

Put `L=log(1/epsilon)`. The following statements all concern `epsilon -> 0`.

### Supercritical half-plane: `beta > 1/2`

```text
Z_(alpha,gamma)(epsilon)/epsilon
  -> B(1/2,beta-1/2)/sqrt(2*pi).                             (2)
```

With `p_beta(x)=(1+x^2)^(-beta)/B(1/2,beta-1/2)` and `W_epsilon=F_(alpha,gamma)(X,Y)/epsilon`,

```text
(X,W_epsilon) ->_TV p_beta(x) dx tensor N(0,1).              (3)
```

### Critical line: `beta = 1/2`

Let `T_L>0` solve `T_L-log(1+T_L)=2L`, and put `A_L=log(1+T_L)`. Then

```text
T_L = 2L + log(2L) + o(1),
Z_(alpha,gamma)(epsilon)/(epsilon A_L) -> 1/sqrt(2*pi).      (4)
```

In particular, `Z` has the critical scale `epsilon log log(1/epsilon)/sqrt(2*pi)`, and

```text
(sign X, log(1+X^2)/A_L, W_epsilon)
  ->_TV Unif{-1,+1} tensor Unif(0,1) tensor N(0,1).           (5)
```

### Subcritical half-plane: `beta < 1/2`

Put `kappa=1/2-beta>0`, and let `T_L>0` solve `T_L-2 beta log(1+T_L)=2L`. Then

```text
T_L = 2L + 2 beta log(2L) + o(1),
Z_(alpha,gamma)(epsilon)/(epsilon T_L^kappa)
  -> 1/(kappa sqrt(2*pi)).                                   (6)
```

Equivalently, its evidence order is `epsilon (2 log(1/epsilon))^(1/2-beta)/(kappa sqrt(2*pi))`. With `rho_beta(z)=kappa |z|^(-2 beta) 1_{|z|<1}`,

```text
(X/sqrt(T_L), W_epsilon) ->_TV rho_beta(z) dz tensor N(0,1). (7)
```

The density `rho_beta` integrates to one, including when `beta` is negative: `2 kappa/(1-2 beta)=1`.

## Proof DAG

```text
literal identity (1)
  -> beta=alpha+gamma and the three exact one-dimensional K_L estimates
  -> evidence formulae and position laws
  -> fibre change w=F_beta(x,y)/epsilon
  -> exact transformed densities
  -> pointwise density limits in escape coordinates
  -> Scheffe's lemma
  -> the joint laws (3), (5), (7).
```

The scalar `K_L` estimates used below are proved in the exact-family theorem in `manuscript/r2_beta_phase/log_tail_section.tex`; its proof derives them directly from a one-dimensional integral. The rest of this record proves the joint-coordinate implications directly, including critical and subcritical cases.

## Proof of the joint laws

Write `phi(t)=(2*pi)^(-1/2) exp(-t^2/2)`. For fixed finite `x`, use `w=a_beta(x)y/epsilon`, so `dy=epsilon dw/a_beta(x)`. Since

```text
phi(x)/a_beta(x) = (2*pi)^(-1/2)(1+x^2)^(-beta),              (8)
```

the unnormalized density in `(x,w)` equals

```text
epsilon/sqrt(2*pi) (1+x^2)^(-beta) phi(w) r_epsilon(x,w),
r_epsilon(x,w) = exp[-epsilon^2 w^2/(2a_beta(x)^2)].          (9)
```

Integrating `w` in (9) gives precisely the scalar `K_L` representation used in the cited exact-family proof.

For `beta>1/2`, divide (9) by its explicit beta-integral normalizer. The remaining density is `p_beta(x) phi(w) r_epsilon(x,w)/m_epsilon`, where `m_epsilon` is its integral before division. For each finite `(x,w)`, `r_epsilon -> 1` and `0<r_epsilon<=1`; bounded convergence gives `m_epsilon -> 1`. The normalized densities converge almost everywhere to `p_beta(x)phi(w)`, itself a probability density. Scheffe's lemma proves (3).

For `beta<1/2`, put `T=T_L` and `z=x/sqrt(T)`. By (9), (6), the exact normalized density of `(z,w)` is

```text
H_L(z,w) = sqrt(T)(1+T z^2)^(-beta) phi(w)
           r_epsilon(sqrt(T)z,w)/K_L,
K_L/T^kappa -> 1/kappa.                                      (10)
```

For any fixed `0<|z|<1`, the defining equation for `T` gives

```text
a_beta(sqrt(T)z)^2/epsilon^2
 = exp[T(1-z^2)] ((1+Tz^2)/(1+T))^(2 beta) -> infinity,       (11)
```

so `r_epsilon(sqrt(T)z,w)->1`. In the same range, (10) tends to `kappa |z|^(-2 beta)phi(w)`. For fixed `|z|>1` and `w != 0`, (11) tends to zero, so the exponential multiplier in (9) tends to zero. The sets `z=0`, `|z|=1`, and `w=0` are Lebesgue-null, hence the almost-everywhere limit of (10) is exactly `rho_beta(z)phi(w)`. Both sides are probability densities, so Scheffe's lemma gives (7).

For `beta=1/2`, put `u=log(1+x^2)`, `r=u/A_L`, and retain the sign `s` of `x`. With

```text
h(u) = (1-exp(-u))^(-1/2),
d_epsilon(u) = exp[e^u-1-u-2L],
```

the transformed normalized density of `(s,r,w)` is exactly

```text
A_L h(A_L r) phi(w) exp[-d_epsilon(A_L r)w^2/2]/(2K_L),
K_L/A_L -> 1.                                                (12)
```

For fixed `0<r<1`, `h(A_Lr)->1` and `d_epsilon(A_Lr)->0`; for fixed `r>1` and `w != 0`, `d_epsilon(A_Lr)->infinity`. Thus (12) converges almost everywhere to `(1/2) 1_{0<r<1} phi(w)`. Again every displayed density is normalized, and its limit is a probability density, so Scheffe's lemma proves (5). This also shows why the normal coordinate must be scaled by the exact `F_(alpha,gamma)`: it is the fibre coordinate for which the limiting normal law is standard.

## Boundary and disposition

This atom resolves the literal two-parameter polynomial multiplier exactly. It does not cover `c(x)` that is only comparable to `(1+x^2)^gamma`, a slowly varying factor, epsilon-dependent coefficients, a non-Gaussian base measure, or an arbitrary noncompact zero fibre. The phase diagram is an algebraic consequence of (1), so it supplies no claim that the family or any conclusion is new.
