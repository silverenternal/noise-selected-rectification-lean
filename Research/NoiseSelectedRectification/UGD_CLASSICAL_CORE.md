# A Classical Core for Uniform Graph-Domain Control

Status: positive handwritten node, 2026-08-04. This note gives a concrete,
nonempty `C^k` map class from which the heat-generator graph-norm compactness
and quotient differentiability required in `ENDPOINT_UNIFORM_REMAINDER.md`
follow. The class is intentionally narrower than the eventual Flow Theory
domain. It proves no endpoint ODE/RLF differentiation theorem.

## 1. Concrete map class

Let `gamma_d` have Lebesgue density `phi`. Fix

```text
T(x) = A x + b + grad psi(x),                              (1.1)
```

where

- `A` is symmetric positive definite;
- `psi in C_c^6(R^d)`;
- for fixed `0<lambda<=Lambda`,

  ```text
  lambda I <= DT(x)=A+D^2 psi(x) <= Lambda I              (1.2)
  ```

  for every `x`.

This class is nonempty and nonlinear. Any sufficiently small `C_c^6`
perturbation of a positive-definite affine map belongs to it. It is also a
uniformly convex-gradient diffeomorphism class: (1.2) makes `T` strongly
monotone and proper, hence globally one-to-one and onto.

For `t in [0,1]`, put

```text
alpha_t = 1-t,
F_t     = alpha_t Id + tT,
B_t     = DF_t,
x_t(z)  = F_t^(-1)(z),
h_t(z)  = T(x_t(z)).                                      (1.3)
```

Then

```text
lambda_* I <= B_t <= Lambda_* I,
lambda_* = min(1,lambda),   Lambda_* = max(1,Lambda).      (1.4)
```

All inverse maps are uniformly Lipschitz. Outside the fixed support of
`grad psi`, `F_t` is affine; the image of that support stays in one compact
set as `t` varies. This last fact supplies the tail control that generic
bounded derivatives do not.

## 2. Exact density formulas

The pushforward `q_t=(F_t)_# gamma_d` and its density-weighted response are

```text
q_t(z)       = phi(x_t(z)) / det B_t(x_t(z)),              (2.1)
(q_t h_t)(z) = q_t(z) T(x_t(z)).                           (2.2)
```

Uniform ellipticity gives linear two-sided growth

```text
|x_t(z)| <= C(1+|z|),     |z| <= C(1+|x_t(z)|).            (2.3)
```

On the complement of a common compact set, (2.1) is exactly an affine
Gaussian density. On the compact set, the inverse-function formulas and the
`C^6` bounds are uniform in `t`. Consequently, for `0<=j<=5`, there are
constants `C_j`, integers `m_j`, and `a>0`, independent of `t`, such that

```text
|D^j q_t(z)| + |D^j(q_t h_t)(z)|
  <= C_j (1+|z|)^m_j exp(-a|z|^2).                        (2.4)
```

The extra factor from `h_t`, which has linear growth, is absorbed in `m_j`.
Formula (2.4) is not an assumed tail condition: it follows by splitting into
the common compact nonlinear region and the affine-Gaussian exterior.

The derivative count is deliberate:

- four derivatives of `q_t` involve up to five derivatives of `T`, because
  `q_t` contains `det DF_t`;
- `C^5` therefore suffices for the scalar/vector `L^1` heat graph node;
- `C^6` leaves one derivative for a `W^{1,1}` velocity node needed by a later
  classical ODE argument.

## 3. Graph-norm relative compactness is a consequence

For an integer `M>=0`, define

```text
||f||_(L1_M) = integral (1+|z|)^M |f(z)| dz.               (3.1)
```

Equation (2.4), the explicit formulas (2.1)--(2.2), and dominated convergence
show that

```text
t |-> q_t,        t |-> q_t h_t
```

are continuous from `[0,1]` into `W^{4,1}_M` for every fixed `M`. Since
`[0,1]` is compact, their images are compact in `W^{4,1}_M`, hence relatively
compact in the graph norm

```text
||f||_(L1_M) + ||Delta f||_(L1_M).                         (3.2)
```

For `M=0`, (3.2) is the graph norm of the Euclidean heat generator on
`L^1`. This proves the graph-domain part of UGD for the concrete class; it is
not UGD repeated as a hypothesis. The stronger `W^{4,1}_M` conclusion also
gives uniform bounds for `Delta^2 q_t` and `Delta^2(q_t h_t)`.

The heat-semigroup identity, obtained by applying Engel--Nagel Lemma II.1.3
twice, then yields

```text
H_s f = f+s Delta f+R_s f,
||R_s f||_1 <= s^2 ||Delta^2 f||_1/2,                     (3.3)
```

uniformly for both time-indexed families. Weighted versions follow from the
Gaussian convolution inequality

```text
(1+|z+y|)^M <= C_M (1+|z|)^M(1+|y|)^M                   (3.4)
```

and the finite moments of the heat kernel.

## 4. The missing denominator issue and its concrete resolution

Graph-norm compactness of numerator and denominator alone does not make the
quotient

```text
Q_(t,s) = H_s(q_t h_t)/H_s q_t                            (4.1)
```

uniformly differentiable. No probability density on `R^d` has a positive
global Lebesgue lower bound, so multiplication by `1/q_t` is not a bounded
operator on unweighted `L^p`. This is the precise gap in a naive Banach-
algebra argument.

The compact-perturbation core supplies a replacement. Differentiating

```text
log q_t(z) = const-|x_t(z)|^2/2-log det B_t(x_t(z))        (4.2)
```

shows that

```text
D^2 log q_t(z) >= -K I                                    (4.3)
```

for one `K` independent of `t,z`: outside the common compact region the
Hessian is a fixed uniformly bounded negative matrix, while on the compact
region continuity and the uniform inverse-Jacobian bounds apply.

Semiconvexity gives an exact heat-denominator lower bound. For
`Y~N(0,2sI)`, (4.3) implies

```text
q_t(z+Y) >= q_t(z)
  exp(grad log q_t(z) dot Y-K|Y|^2/2).
```

Taking expectations and evaluating the Gaussian integral yields

```text
H_s q_t(z)
 >= (1+2Ks)^(-d/2)
    exp(s|grad log q_t(z)|^2/(1+2Ks)) q_t(z)
 >= (1+2Ks)^(-d/2) q_t(z).                               (4.4)
```

Thus, for `0<=s<=s_0`,

```text
q_t/(H_s q_t) <= (1+2Ks_0)^(d/2)                          (4.5)
```

uniformly. This is the multiplier estimate needed for division; it is derived
from the map class rather than assumed.

## 5. Uniform quotient Taylor estimate

Write

```text
D_s = H_s q_t,
N_s = H_s(q_t h_t),
d_t = Delta q_t,
n_t = Delta(q_t h_t),
B_t = (n_t-h_t d_t)/q_t
    = Delta h_t+2 grad(log q_t) dot grad h_t.              (5.1)
```

Here the symbol `B_t` in (5.1) is a posterior coefficient, not the Jacobian
`DF_t` from (1.3); below call it `C_t` to avoid ambiguity:

```text
C_t := (n_t-h_t d_t)/q_t.                                 (5.2)
```

By (2.4), `h_t` has at most linear growth and `C_t` has polynomial growth,
uniformly in `t`. Expanding with (3.3),

```text
D_s = q_t+s d_t+R_s q_t,
N_s = q_t h_t+s n_t+R_s(q_t h_t).                         (5.3)
```

The order-`s` term in

```text
N_s-(h_t+sC_t)D_s
```

vanishes by (5.2). The remainder is

```text
R_s(q_t h_t)-h_t R_s q_t
  -s^2 C_t d_t-s C_t R_s q_t.                             (5.4)
```

The weighted `L^1` form of (3.3), polynomial growth of `h_t,C_t`, and (2.4)
give a uniform bound `C s^2` for (5.4). Multiplying by `q_t/D_s` and using
(4.5) proves the concrete quotient estimate

```text
sup_(0<=t<=1)
||H_s(q_t h_t)/H_s q_t-h_t-sC_t||_(L1(q_t dz))
  <= C s^2,       0<=s<=s_0.                              (5.5)
```

This is stronger than qualitative UGD. It is a direct consequence of
(1.1)--(1.2), compact support, and the stated derivative count.

## 6. Endpoint-uniform consequence

Insert the actual conditional heat time

```text
s_t = (1-t)^2 c/2 = alpha_t^2 c/2.
```

After the rectified velocity divides by `alpha_t`, (5.5) gives

```text
||quotient remainder/alpha_t||_(L1(q_t dz))
  <= C s_t^2/alpha_t
  = C alpha_t^3 c^2/4.                                   (6.1)
```

Therefore

```text
integral_0^1
  ||quotient remainder/alpha_t||_(L1(q_t dz)) dt
  <= C c^2/16 = o(c).                                     (6.2)
```

No boundary-layer choice is needed for the conditional heat quotient on this
core. If one retains the split for bookkeeping, any `eta(c)->0` works because
both the interior and boundary pieces are controlled by the same integrable
majorant in (6.1).

Equation (6.2) does **not** yet include:

1. the change from `F_t` to the OU-contracted `G_t^c` in the density and
   inverse map;
2. evaluation of the velocity on the moving characteristic rather than under
   `q_t dz`;
3. differentiation of the endpoint ODE;
4. extension from this classical compact-perturbation core to the RLF tangent
   closure.

The first item should be approachable with the spare `C^6` derivative and
Gaussian moments, but it requires a separate composition estimate and is not
silently included in (5.5).

## 7. How far the class can be enlarged

Compact support is sufficient, not conceptually necessary. The same proof
works for an asymptotically affine map if, for `2<=j<=6`, one has weighted
decay such as

```text
sup_x (1+|x|)^(j-1) |D^j T(x)| < infinity,                (7.1)
```

together with (1.2) and an affine linear-growth bound. These conditions keep
the term `x dot D^2(F_t^(-1))` in `D^2 log q_t` bounded and preserve (2.4).

Uniform boundedness of `D^jT` without decay is not sufficient for the present
proof. In one dimension, a uniformly increasing map such as

```text
T(x)=x+epsilon sin x,       0<epsilon<1,                   (7.2)
```

has all derivatives bounded. Nevertheless, differentiating the Gaussian term
`-|F_t^(-1)(z)|^2/2` in `log q_t` produces a contribution proportional to
`x_t(z) D^2x_t(z)`, which oscillates with linearly growing amplitude. Hence a
uniform lower bound (4.3) does not follow. This does not prove that quotient
differentiability fails for (7.2); it proves that bounded derivatives alone
do not supply the multiplier estimate (4.5). A different weighted posterior
argument would be required.

Likewise, graph compactness in unweighted `L^1` does not by itself control
division by `H_s q_t`. The missing alternative must be one of:

- a uniform log-semiconvexity/lower-density comparison such as (4.3)--(4.5);
- a direct posterior-weighted estimate avoiding pointwise division;
- localization plus a tail estimate strong enough to absorb the reciprocal.

## 8. Prior-theory boundary

- Engel--Nagel Lemma II.1.3, equations (1.5)--(1.7), supplies the semigroup
  integral identity used in (3.3); it does not address a density quotient.
- Pazy, Chapter 1, Lemma 2.8, uses the same second-order semigroup expansion.
- Elworthy--Li Theorem 2.1 and formula (14) provide Bismut derivative formulas
  and positive-time smoothing estimates. Their inverse-time derivative bounds
  do not replace the graph-domain Taylor estimate at `s=0`.
- The Robbins--Tweedie posterior identity, stated in Gaussian form as Efron
  equation (1.4), identifies a posterior mean with a smoothed-density score.
  It is compatible with (5.1), but gives no uniform variance derivative
  without score/denominator control.

No checked source directly states the time-uniform quotient theorem (5.5) for
the pushforward family (2.1). The contribution here is a restricted proof
route, not a novelty claim.

## 9. Decision

For the class (1.1)--(1.2):

- heat-generator graph-norm relative compactness of `q_t` and `q_t h_t`
  follows from explicit density formulas and Gaussian tails;
- uniform quotient differentiability follows after deriving the missing
  denominator multiplier from uniform log-semiconvexity;
- the conditional heat remainder is `O(c^2)` after time integration and hence
  `o(c)`;
- the endpoint ODE and OU-contracted inverse-map remainders remain open.

Thus a concrete `C^6` weighted classical core exists. The larger class
"uniformly convex with uniformly bounded derivatives" is not enough for this
proof unless it is supplemented by asymptotic decay, log-semiconvexity, or an
alternative posterior-weighted denominator theorem.

## Sources

1. K.-J. Engel and R. Nagel, [*One-Parameter Semigroups for Linear Evolution
   Equations*](https://www.math.uni-tuebingen.de/de/forschung/agfa/members/engel-nagel_one-parameter-semigroups.pdf/@@download/file/engel-nagel_one-parameter-semigroups.pdf),
   Springer GTM 194 (2000), Lemma II.1.3.
2. A. Pazy, *Semigroups of Linear Operators and Applications to Partial
   Differential Equations*, Springer Applied Mathematical Sciences 44 (1983),
   Chapter 1, Lemma 2.8.
3. K. D. Elworthy and X.-M. Li, [*Formulae for the Derivatives of Heat
   Semigroups*](https://doi.org/10.1006/jfan.1994.1124), Journal of Functional
   Analysis 125 (1994), 252--286, Theorem 2.1 and formula (14).
4. H. Robbins, [*An Empirical Bayes Approach to
   Statistics*](https://doi.org/10.1525/9780520313880-015), in *Proceedings of
   the Third Berkeley Symposium*, vol. 1 (1956), 157--163.
5. B. Efron, [*Tweedie's Formula and Selection
   Bias*](https://doi.org/10.1198/jasa.2011.tm11181), Journal of the American
   Statistical Association 106 (2011), 1602--1614, equation (1.4).

