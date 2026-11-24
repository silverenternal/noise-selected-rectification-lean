# Independent audit: R7 fixed-matrix polynomial phase law (2026-09-15)

Status: **passed for the displayed fixed finite-dimensional, fixed-invertible-
matrix Gaussian family.** This is an independent adversarial audit of
`R7_FIXED_MATRIX_POLYNOMIAL_PHASE_EVIDENCE_20260915.md` against the admitted
blueprint in `R7_NEXT_ADMISSIBLE_PROOF_ATOM_20260915.md`, the integrated
isotropic polynomial-phase proof, and the existing fixed-matrix anisotropic
proof. It does not integrate a manuscript theorem, change a ledger, establish
novelty or priority, or establish a result for matrix fields, singular maps,
or general noncompact fibres.

## Exact reduction

Write `C=A^T A`, so `det C=|det A|^2`. Conditional integration in `Y` is

```text
det(I_d + exp(-S_L(t)) C)^(-1/2),       t=x^2.
```

Factoring `exp(-S_L(t))C` gives exactly

```text
det(I_d + exp(-S_L(t)) C)^(-1/2)
 = exp(d S_L(t)/2)|det A|^(-1)
   det(I_d + exp(S_L(t)) C^(-1))^(-1/2).
```

Since

```text
exp(d S_L(t)/2) = epsilon^d exp(t/2)(1+t)^(-d beta),
```

the `exp(t/2)` factor cancels the standard `X` Gaussian density. The two
half-lines contribute two copies while `dx=dt/(2 sqrt(t))` on either copy.
They cancel, leaving precisely

```text
Z(epsilon) = epsilon^d K_(A,L)/(sqrt(2 pi)|det A|),
K_(A,L) = integral_0^infinity
  t^(-1/2)(1+t)^(-q)D_A(S_L(t)) dt.
```

Thus there is no missing sign, Gaussian, determinant, or codimension factor.
This reduces term-for-term to the integrated isotropic proof when `A=I_d`.
For `A=cI_d`, it gives `c^(-d)`, agreeing with the determinant convention in
the existing anisotropic fixed-codimension theorem and rejecting the opposite
convention.

## Matrix cutoff bounds

For positive semidefinite `Q`, diagonalization and
`1-product_i a_i <= sum_i(1-a_i)` for `0<a_i<=1` yield

```text
1-det(I+Q)^(-1/2) <= tr(Q)/2.
```

Taking `Q=exp(s)C^(-1)` proves, for `s<=0`,

```text
0 <= 1-D_A(s) <= exp(s) tr(C^(-1))/2.
```

For `s>=0`, factoring `exp(s)C^(-1)` instead proves

```text
D_A(s)=exp(-ds/2)|det A|det(I+exp(-s)C)^(-1/2)
      <= |det A|exp(-ds/2).
```

Both inequality directions and both determinant factors are correct. These
are the fixed-matrix counterparts of the scalar soft cutoff and of the
uniform-singular-bound estimates in the anisotropic manuscript extension.

## Root and normalizer phases

For `q=d beta<=1/2`,

```text
S_L'(t)=1/d-2 beta/(1+t)>0  (t>0),
T_L=2dL+2q log(1+T_L).
```

The endpoint equality at `q=1/2` causes no loss of strict positivity for
`t>0`. Hence the positive root is unique and the evidence's root asymptotics
are valid:

```text
T_L/(2dL) -> 1,
T_L=2dL+log(2dL)+o(1)  when q=1/2.
```

The three normalizer arguments pass as follows.

| Regime | Audited conclusion for `K_(A,L)` | Consequence for `Z` |
| --- | --- | --- |
| `q>1/2` | Dominated convergence: `K -> B(1/2,q-1/2)` | `Z/epsilon^d -> B(1/2,q-1/2)/(sqrt(2 pi)|det A|)` |
| `q=1/2` | `K=log(1+T_L)+O_(A,d)(1)` | `Z/(epsilon^d log(1+T_L)) -> 1/(sqrt(2 pi)|det A|)` |
| `q<1/2`, `kappa=1/2-q` | `K ~ T_L^kappa/kappa` | `Z/(epsilon^d T_L^kappa) -> 1/(kappa sqrt(2 pi)|det A|)` |

At criticality, the identity
`S_L(t)=(r(t)-r(T_L))/d`, `r(t)=t-log(1+t)`, is exact. On the inner interval,
the first cutoff bound and `r'(t)>=1/2` for `t>=1` give an integrable
exponential deficit; the `[0,1]` remainder is exponentially small in `T_L`.
Above the root, the second cutoff bound gives an exponential tail. Thus the
claimed `O(1)` error is justified.

For `q<1/2`, subtracting the root equation gives on
`[0,(1-delta)T_L]`

```text
S_L(t) <= -delta T_L/d + 2|beta|log(1+T_L).
```

This controls the inner loss even for negative `q`. Above `T_L`, the
eventual derivative lower bound `S_L'>=1/(2d)` and the matrix outer bound
give an exponentially damped tail of order
`O(T_L^(-q-1/2))=o(T_L^kappa)`. The remaining strip has the stated regularly
varying relative mass. No sign condition on `beta` or unrecorded condition
number bound on the fixed matrix is needed.

## Fibre transformation and total variation

With `W=F(X,Y)/epsilon`, the inverse fibre map and absolute Jacobian are

```text
y=epsilon exp(x^2/(2d))(1+x^2)^(-beta)A^(-1)w,
dy=epsilon^d exp(x^2/2)(1+x^2)^(-q)|det A|^(-1)dw.
```

After cancellation against the exact normalizer, the density is exactly

```text
K_(A,L)^(-1)(1+x^2)^(-q) phi_d(w)
exp(-exp(S_L(x^2))|A^(-1)w|^2/2).
```

This verifies both that the residual limit is standard `N_d(0,I_d)` and that
the matrix determinant cancels from the normalized joint density.

For `q>1/2`, pointwise convergence gives the stated integrable product
density. At `q=1/2`, the per-sign change
`u=log(1+x^2)/H_L` has the exact base Jacobian

```text
(1+x^2)^(-1/2)|dx/du|
 = H_L/(2 sqrt(1-exp(-H_L u))).
```

The limiting density is therefore
`(1/2)1_(0,1)(u)phi_d(w)`, with unit mass on counting measure in the sign and
Lebesgue measure in `(u,w)`. At `q<1/2`, `z=x/sqrt(T_L)` has limiting density

```text
kappa |z|^(-2q)1_(|z|<1)phi_d(w),
```

whose position factor has mass
`2kappa/(1-2q)=1`. In both nonintegrable phases, subtraction of the root
equation makes the residual multiplier tend to one inside the cutoff and zero
outside it away from the recorded null sets. The prelimit and limit functions
are probability densities on their respective common transformed spaces, so
Scheffe's lemma proves every stated joint-TV limit.

## Regression checks

The following independent SciPy adaptive-quadrature replay used
`d=2`, `A=diag(1,2)`. It is an arithmetic regression only, not a proof.

| Regime and parameter | `L=8` | `L=20` | `L=50` | `L=100` | Required limit |
| --- | ---: | ---: | ---: | ---: | ---: |
| Critical, `beta=1/4`: `K/log(1+T_L)` | 1.388634 | 1.313191 | 1.260683 | 1.230969 | 1 |
| Subcritical, `beta=0`: `K/sqrt(T_L)` | 2.032329 | 2.013793 | 2.005658 | 2.002853 | 2 |
| Integrable, `beta=1`: `K` | 1.568860 | 1.570132 | 1.570597 | 1.570721 | `B(1/2,3/2)=pi/2` |

For the critical case at `L=20`, direct one-dimensional integration of the
original Gaussian determinant expression gives
`Z sqrt(2 pi)|det A|/epsilon^d = 5.8409501499`, equal to the reduced
`K_(A,L)=5.8409501499` to the displayed precision. The `beta=0` row also
matches the equal-branch anisotropic cutoff after translating its
absolute-`x` scale `sqrt(2dL)` to `T_L=2dL`.

## Scope disposition

All requested determinant, cutoff, phase-constant, Jacobian, Scheffe, and
specialization checks pass. The evidence can move only to the next local
integration decision; it must remain an unintegrated scoped analytic atom
until a manuscript source, build replay, post-integration audit, and the
separate source-comparison gate supply their respective evidence. In
particular, the successful `A=diag(1,2)` regression does not extend the
statement to `A(x)`, branch-dependent matrices, singular matrices, variable
dimension, or a general noncompact-fibre result.
