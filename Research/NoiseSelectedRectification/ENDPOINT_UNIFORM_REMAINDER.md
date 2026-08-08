# Endpoint-Uniform Remainder: Minimal Provable Node

Status: analytic gate, 2026-08-04. The present assumptions do **not** imply an
`o(c)` endpoint remainder. This note identifies a sufficient graph-domain
condition, proves the sharp boundary-layer tradeoff conditional on explicit
exponents, and gives counterexamples showing why moment or conditional-
expectation contraction bounds are insufficient. It does not assume the
rectification generator or modify the Flow Theory plan.

## 1. Where the degenerating scale enters

Write

```text
alpha = 1-t,
F_t   = alpha Id + tT,
Z_t^c = G_t^c(X) + alpha sqrt(c) W,
G_t^c = F_t - alpha c Id/2 + O(alpha c^2).
```

Conditionally on the noiseless interpolation coordinate, the added Gaussian
variance is

```text
sigma_t^2 = alpha^2 c.
```

Use the Euclidean heat-semigroup convention

```text
H_s f(z) = E[f(z+sqrt(2s)W)],       s_t = alpha^2 c/2.
```

If `q_t` is the density of `F_t(X)` and `h_t=T o F_t^(-1)`, the heat part of
the posterior mean has the quotient form

```text
Q_(t,s) = H_s(q_t h_t) / H_s q_t.                         (1.1)
```

At a formal level,

```text
Q_(t,s) = h_t + s B_t + remainder,
B_t = [Delta(q_t h_t)-h_t Delta q_t]/q_t
    = Delta h_t + 2 grad(log q_t) dot grad h_t.            (1.2)
```

The rectified velocity divides the posterior displacement by `alpha`.
Consequently a heat remainder `R_(t,s)` becomes `R_(t,s_t)/alpha`. The useful
fact is that `s_t/alpha=alpha c/2`; the dangerous fact is that neither (1.2)
nor a uniform quotient bound follows from pointwise smoothness or moments.

The deterministic OU contraction in `G_t^c` is a separate term. To recover
the displayed candidate velocity derivative, it needs

```text
G_t^c-F_t+alpha c Id/2 = o(alpha c)                       (1.3)
```

in the same composition norm used for the flow. The exact expansion of
`sqrt(1-c)` gives (1.3) with `O(alpha c^2 |x|)`; passing it through
`(G_t^c)^(-1)`, its density, and `h_t` still requires uniform inverse-Jacobian
and derivative/moment control.

## 2. Two counterexamples to the current weak hypotheses

### 2.1 Finite moments do not give a `c` derivative

Let `X,W` be independent standard one-dimensional Gaussians, observe

```text
S_sigma = X + sigma W,
```

and take the response `b(X)=|X|`. At the observation `S_sigma=0`, Gaussian
regression gives exactly

```text
X | (S_sigma=0) ~ N(0, sigma^2/(1+sigma^2)),
E[|X| | S_sigma=0]
  = sqrt(2/pi) sigma/sqrt(1+sigma^2).                      (2.1)
```

Set `sigma=alpha sqrt(c)`. Dividing (2.1) by `alpha` produces

```text
sqrt(2/pi) sqrt(c)/sqrt(1+alpha^2 c),
```

which is order `sqrt(c)`, not `c`, uniformly as `alpha downarrow 0`. The
response has moments of every order. The obstruction is its missing second
generator derivative at the cusp, not a tail moment.

This example is not a diffeomorphic transport and therefore is not a
counterexample to the final Flow Theory theorem. It is a counterexample to
any intermediate lemma claiming that Gaussian conditional means have a
first-order variance expansion from moments or Lipschitz regularity alone.

### 2.2 `L^2` conditional expectation has no uniform rate

Let `(e_n)_(n>=1)` be normalized Gaussian Hermite modes and

```text
f = sum_(n>=1) n^(-1) e_n in L^2(gamma).
```

For the Ornstein--Uhlenbeck/Mehler conditional expectation,
`P_s e_n=exp(-ns)e_n`. Hence

```text
||P_s f-f||_2^2
  = sum_(n>=1) n^(-2) (1-exp(-ns))^2
  asymp s.                                                   (2.2)
```

The lower bound follows from `1/(2s)<=n<=1/s`; the upper bound follows by
splitting at `n=1/s`. Thus the conditional mean changes by order `sqrt(s)`.
Equivalently, `f` belongs to `L^2(gamma)` but not to the OU-generator domain,
since `sum n^2 n^(-2)=infinity`.

Equation (2.2) shows that conditional expectation being an orthogonal
projection/contraction supplies no differentiability rate. It also explains
why the Hermite calculations in this project are safe mode by mode but do not
automatically extend to the whole `L^2` closure.

Pointwise `C^infinity` does not repair this without weighted derivative
control. For example, `f(x)=sin(exp(x^2))` is bounded and smooth, hence has
all value moments under `gamma`, while its formal OU-generator image has
super-Gaussian derivative growth and is not in `L^2(gamma)`. Since the closed
OU generator agrees with the differential expression on its smooth core,
this `f` is not in the generator domain. Thus a bare `C^infinity` label and
moment bounds on `f`, as opposed to its derivatives, still do not imply a
first-order semigroup expansion in `L^2`.

## 3. The minimal heat-quotient theorem that would suffice

Let `X` be a Banach function space in which multiplication by `q_t`, division
by `q_t`, and the required compositions are continuous. The following is the
minimal noncircular input:

> **Uniform graph-domain condition (UGD).** For the two families
> `K_0={q_t:0<=t<=1}` and `K_1={q_t h_t:0<=t<=1}`, uniformly in each family,
>
> ```text
> H_s f = f+s Delta f+s rho_f(s),
> sup_(f in K_0 union K_1) ||rho_f(s)||_X -> 0.             (3.1)
> ```
>
> The quotient map in (1.1) is uniformly differentiable on these families.

A concrete sufficient condition for (3.1) is relative compactness of `K_0`
and `K_1` in the graph norm of the heat generator on `X`. This is stronger
than every element merely belonging to `D(Delta)`: compactness makes the
strong generator limit uniform over the time-indexed family. If the families
are uniformly in `D(Delta^2)`, the semigroup identity gives the quantitative
bound

```text
H_s f-f-s Delta f
  = integral_0^s (s-r) H_r Delta^2 f dr,
||H_s f-f-s Delta f||_X <= s^2 ||Delta^2 f||_X/2.          (3.2)
```

For a contraction heat semigroup, (3.2) follows by applying Engel--Nagel
Lemma II.1.3, equations (1.5)--(1.7), twice. The same identity is used in
Pazy, Chapter 1, Lemma 2.8.

Under UGD and uniform quotient stability, write the quotient remainder as
`s omega(s)` with `omega(s)->0`. Since `s_t=alpha^2 c/2`,

```text
||R_(t,s_t)/alpha||_X
  <= alpha c omega(c/2)/2.                                 (3.3)
```

Therefore

```text
integral_0^1 ||R_(t,s_t)/alpha||_X dt
  <= c omega(c/2)/4 = o(c).                                (3.4)
```

This is the smallest clean positive node found here: once UGD is proved in
the actual weighted/composition norm, the degenerating conditional variance
helps rather than hurts, and no boundary layer is analytically necessary.
What remains nontrivial is proving UGD for the density quotient generated by
`F_t`, including noncompact Gaussian tails.

### A classical sufficient map class

One defensible but deliberately strong classical core is:

- `T` is a uniformly convex-gradient diffeomorphism with
  `lambda I <= DT <= Lambda I`, so every `F_t` has a uniformly controlled
  inverse Jacobian;
- the derived families `q_t`, `q_t h_t` and their first spatial derivatives
  are relatively compact in the relevant heat-generator graph norms;
- for the quantitative route, `Delta^2 q_t`, `Delta^2(q_t h_t)` and the
  corresponding first derivatives have uniform weighted `L^p` bounds;
- the score and reciprocal-density factors appearing in the quotient are
  bounded multipliers in that weighted space, or the proof is localized and
  supplied with a separate uniform tail estimate;
- the polynomial growth of the inverse-map derivatives is dominated by
  Gaussian moments of sufficiently high order.

`C^k` at each point is not an adequate replacement for these uniform weighted
bounds. Conversely, stating the conditions on the derived graph norms avoids
guessing a derivative count: four heat derivatives of a density containing
`det DF_t` can require one more derivative of `T`, and a `W^{1,p}` flow norm
can require another.

## 4. Boundary-layer split and the sharp choice of `eta(c)`

Suppose UGD is not available up to `t=1`. Split with `alpha=1-t`:

```text
interior:      alpha in [eta,1],
boundary:      alpha in [0,eta].
```

The sharp choice of `eta` cannot be stated until both an interior blow-up
exponent and a boundary stability exponent have been proved. The exact
calculus is as follows. Assume the velocity remainder after subtracting its
first-order term satisfies

```text
interior: ||R_c(t)|| <= C c^(1+beta) alpha^(-m),
boundary: ||R_c(t)|| <= C c^theta,                          (4.1)
```

where `beta>0`, `m>=0`, and `0<=theta<=1`. For `m>1`, integration and division
by `c` give

```text
total_error/c
  <= C [c^beta eta^(1-m) + eta c^(theta-1)].               (4.2)
```

With `eta=c^kappa`, an `o(c)` remainder is possible exactly when

```text
1-theta < kappa < beta/(m-1),
equivalently beta > (m-1)(1-theta).                        (4.3)
```

When (4.3) holds, the balanced power

```text
kappa_* = (beta+1-theta)/m                                 (4.4)
```

maximizes the smaller decay exponent. The residual order after division by
`c` is

```text
c^((beta-(m-1)(1-theta))/m).
```

At equality in (4.3), no logarithmic modification can make both terms in
(4.2) vanish: the interior term demands the opposite logarithmic direction
from the boundary term. For `m=1`, replace the first term by
`c^beta log(1/eta)`; for `m<1`, it is `O(c^beta)`, and any
`kappa>1-theta` closes the split.

### What can honestly be chosen now

On its own interpolation law,

```text
v_t^c(Z_t^c) = E[Y-U_c | Z_t^c],
||v_t^c(Z_t^c)||_p <= ||Y-U_c||_p                          (4.5)
```

by conditional Jensen. Equation (4.5) is only an `O(1)` bound, corresponding
to `theta=0`. It does not compare `v^c` and `v^0`, because both the conditioning
sigma-field and the evaluation law change with `c`. With only (4.5), the
boundary contribution is `O(eta)`, so the worst-case sharp threshold implied
by this information is

```text
eta=o(c); for example eta(c)=c/|log c| or c^(1+delta).      (4.6)
```

But (4.6) pushes the interior estimate to within `o(c)` of the singular
endpoint. Since no exponent `m,beta` has yet been established, it does **not**
close the proof.

If a genuine same-space comparison
`||R_c(t)||<=C sqrt(c)` is later proved, then `theta=1/2` and the sharp
worst-case boundary threshold improves to

```text
eta=o(sqrt(c)); for example eta=sqrt(c)/|log c|,
or eta=c^kappa with kappa>1/2.                              (4.7)
```

If a uniform first-order `O(c)` boundary comparison is proved, any
`eta(c)->0` is sufficient. These three regimes must not be conflated.

**Current verdict:** there is no justified sharp numerical `eta(c)` for the
full rectification problem. The only proved generic bound gives (4.6), while
the unproved interior constants may make that choice impossible. The honest
route is either to prove UGD and use (3.4), or to first prove the exponents in
(4.1) and then use (4.3)--(4.4).

## 5. Why Bismut smoothing and posterior formulas do not fill the gap

For bounded measurable `f`, direct Gaussian integration by parts gives

```text
grad H_s f(x)
  = (1/sqrt(2s)) E[f(x+sqrt(2s)W) W],
D^2 H_s f(x)
  = (1/(2s)) E[f(x+sqrt(2s)W)(WW^T-I)].                   (5.1)
```

Thus smoothing-only bounds cost `s^(-1/2)` per first derivative and `s^(-1)`
per second derivative. With `s=alpha^2c/2`, these become inverse powers of
`alpha sqrt(c)`. Elworthy--Li Theorem 2.1 and formula (14) give the general
Bismut--Elworthy--Li derivative representation behind such estimates. These
formulas are excellent for positive-time smoothing; they do not establish
the generator Taylor expansion (3.1) as `s downarrow 0` without domain
regularity. Substituting their singular upper bounds into a boundary argument
can therefore create exactly the incompatible exponents in (4.3).

For a Gaussian observation `S=X+sigma W` with marginal density `p_sigma`,
the Robbins--Tweedie identity reads

```text
E[X|S=z] = z + sigma^2 grad log p_sigma(z).                (5.2)
```

Robbins introduced the empirical-Bayes identity in the exponential-family
setting; Efron states the Gaussian formula as equation (1.4). Formula (5.2)
is an identity, not a uniform estimate: controlling its variance derivative
requires score/Fisher-information or generator-domain bounds. The cusp in
(2.1) is an explicit failure when those bounds are absent.

Finally, conditional Jensen proves (4.5), but projection contraction compares
responses under one fixed conditioning sigma-field. There is no general
Lipschitz estimate for conditional expectations under perturbation of the
conditioning variable. Equations (2.1)--(2.2) quantify this missing step.

## 6. What is additionally needed for the endpoint ODE

Even (3.4) is a conditional-velocity statement, not yet an endpoint-map
derivative. A classical minimal ODE node should separately prove:

1. `v^c=v^0+cw+R_c` in a norm with
   `integral_0^1 ||R_c(t)|| dt=o(c)`;
2. a uniform integrable bound on `Dv^c` along the reached characteristics;
3. uniform continuity (or an integrable `D^2v^0` bound) for the linearization
   of `v^0` in the characteristic displacement;
4. `w` and its required derivative are integrable along the base flow;
5. the map-density/compression bounds needed to transport the chosen weighted
   norm through the flow.

Under classical `W^{1,infinity}` versions of these assumptions, variation of
constants and Gronwall turn the `L^1_t` velocity remainder into an `o(c)`
endpoint remainder. For a regular Lagrangian flow, analogous compression and
representative-independence statements are still required; Ambrosio--Figalli
flow existence does not itself differentiate the flow with respect to `c`.

## 7. Decision for F1/F2

- **Refuted:** moments, pointwise smoothness without uniform weighted
  derivative control, or conditional-expectation contraction alone imply the
  endpoint-uniform `o(c)` remainder.
- **Proved at the handwritten semigroup level:** UGD plus quotient stability
  gives the endpoint-uniform heat remainder (3.4); the factor
  `sigma_t^2=alpha^2c` cancels the apparent `1/alpha` singularity.
- **Still open:** UGD for the actual `q_t,h_t` family, uniform composition
  control for `G_t^c`, and parameter differentiation of the endpoint ODE/RLF.
- **Boundary-layer rule:** use (4.3)--(4.4) only after its exponents are proved.
  The currently proved generic tail estimate requires `eta=o(c)` to force its
  worst-case upper bound to `o(c)`, but that is not sufficient for the whole
  argument.

No claim that `V_c(T)=T+cA(T)+o(c)` is admitted by this note.

## Primary and authoritative sources

1. K.-J. Engel and R. Nagel, [*One-Parameter Semigroups for Linear Evolution
   Equations*](https://www.math.uni-tuebingen.de/de/forschung/agfa/members/engel-nagel_one-parameter-semigroups.pdf/@@download/file/engel-nagel_one-parameter-semigroups.pdf),
   Springer GTM 194 (2000), Lemma II.1.3, especially equations (1.5)--(1.7).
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
