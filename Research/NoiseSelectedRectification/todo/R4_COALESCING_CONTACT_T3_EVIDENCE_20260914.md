# R4 coalescing-contact T3: separated-coalescing two-parameter evidence

Status: **proved (scalar analytic theorem, under the stated hypotheses).**

This note supplies the missing proof of T3 from
`R4_COALESCING_CONTACT_TRANSITION_CANDIDATE_20260914.md`.  It is a
conventional asymptotic lemma for the explicit scalar polynomial family.  It
makes no priority, novelty, multidimensional, NSR-S, or publication claim.

## Precise statement and meaning of the remainder

Let `m,n >= 1` be integers, let `p=m+n`, and let
`rho : R -> [0,infty)` be bounded and continuous at `0`, with `rho(0)>0`.
(The candidate's stronger assumption that `rho` is bounded and continuous on
`R` therefore suffices.)  Put

```text
r_tau(x) = x^m (x-tau)^n,
E_{eps,tau} = integral_R rho(x) exp(-r_tau(x)^2/(2 eps^2)) dx,
C_k = integral_R exp(-abs(u)^(2k)/2) du.
```

For every path `eps -> 0`, `tau -> 0`, `tau>0`, satisfying

```text
lambda = tau / eps^(1/p) -> +infinity,
```

one has

```text
E_{eps,tau}
 = rho(0) C_m eps^(1/m) tau^(-n/m)
 + rho(tau) C_n eps^(1/n) tau^(-m/n)
 + o(eps^(1/m) tau^(-n/m) + eps^(1/n) tau^(-m/n)).       (T3)
```

The last little-o is a two-parameter/path statement.  Precisely, if
`R(eps,tau)` is the difference of the left side and the two displayed main
terms, then for every such path

```text
R(eps,tau) /
 (eps^(1/m) tau^(-n/m) + eps^(1/n) tau^(-m/n)) -> 0.
```

Since `rho(tau)->rho(0)>0`, this is equivalently little-o of the *positive
displayed weighted sum*.  The proof below gives the slightly stronger
decomposition `R=o(a)+o(b)+o(a+b)`, where `a` and `b` are the two local
widths.  It does not assert a rate uniformly over an unrestricted region of
the `(eps,tau)` plane; a modulus of continuity or higher regularity would be
needed for such a quantitative rate.

## Exact rescaling and domains

Set

```text
delta = eps^(1/p),       lambda = tau/delta,
a = delta lambda^(-n/m) = eps^(1/m) tau^(-n/m),
b = delta lambda^(-m/n) = eps^(1/n) tau^(-m/n).
```

The equalities for `a,b` follow by substituting `tau=delta lambda` and
`delta^p=eps`.  In particular, `a/tau=lambda^(-1-n/m)->0` and
`b/tau=lambda^(-1-m/n)->0`; hence `a,b->0` along the stipulated path.

The exact critical rescaling `x=delta y` gives

```text
E_{eps,tau}
 = delta integral_R rho(delta y)
     exp(-y^(2m)(y-lambda)^(2n)/2) dy.                  (1)
```

For `lambda>0`, partition the `y` line (up to endpoints of zero measure) as

```text
D_0=(-infinity,lambda/3],
D_mid=(lambda/3,2lambda/3),
D_1=[2lambda/3,infinity).
```

This uses moving, disjoint regions, so it does not presume a fixed physical
neighborhood around either coalescing root.

## The root at zero

On `D_0`, set `u=lambda^(n/m)y`.  The first contribution in (1) is exactly

```text
delta integral_D0 rho(delta y) exp(-y^(2m)(y-lambda)^(2n)/2) dy
 = a integral_{u <= lambda^(1+n/m)/3} rho(a u)
     exp(-u^(2m)(1-lambda^(-1-n/m)u)^(2n)/2) du.        (2)
```

For each fixed `u`, the integrand in (2) tends to
`rho(0) exp(-u^(2m)/2)`.  On its moving domain, the bracket is at least
`2/3` for `u>=0` and at least `1` for `u<0`.  If
`M=sup |rho|`, it is therefore bounded by the integrable function

```text
M exp(-(2/3)^(2n) abs(u)^(2m)/2).
```

The dominated convergence theorem, with the moving-domain indicator included
in the integrand, yields

```text
E_{eps,tau}(delta D_0) = a [rho(0) C_m + o(1)].         (3)
```

Notice that only `a u -> 0` for each fixed `u`, boundedness of `rho`, and
continuity of `rho` at zero are used here.

## The root at tau

On `D_1`, set `v=lambda^(m/n)(y-lambda)`.  Its contribution is exactly

```text
delta integral_D1 rho(delta y) exp(-y^(2m)(y-lambda)^(2n)/2) dy
 = b integral_{v >= -lambda^(1+m/n)/3} rho(tau+b v)
     exp(-v^(2n)(1+lambda^(-1-m/n)v)^(2m)/2) dv.        (4)
```

The same lower bound `1+lambda^(-1-m/n)v >= 2/3` on this domain gives the
integrable majorant

```text
M exp(-(2/3)^(2m) abs(v)^(2n)/2).
```

For every fixed `v`, both `tau+bv` and `tau` tend to zero.  Continuity at
zero thus gives `rho(tau+bv)-rho(tau)->0`.  Dominated convergence applied to
the difference between the integrand in (4) and `rho(tau)` times its kernel
gives

```text
E_{eps,tau}(delta D_1) = b [rho(tau) C_n + o(1)].       (5)
```

This form is stronger than first replacing both values by `rho(0)`: it
preserves the correct second-contact coefficient in T3.  It also shows why a
separate continuity hypothesis at each positive `tau` is unnecessary along
this coalescing path; continuity at the common limit zero is enough.

## Middle-region error

For `y in D_mid`, both `abs(y)` and `abs(y-lambda)` are at least
`lambda/3`.  Hence, using boundedness of `rho`,

```text
0 <= E_{eps,tau}(delta D_mid)
 <= M delta lambda exp(-lambda^(2p)/(2*3^(2p))).        (6)
```

Dividing (6) by `a+b=delta(lambda^(-n/m)+lambda^(-m/n))` leaves a positive
power of `lambda` times `exp(-c lambda^(2p))`, which tends to zero.  Thus

```text
E_{eps,tau}(delta D_mid) = o(a+b).                      (7)
```

Combining (3), (5), and (7) proves T3 exactly as stated.

## Hypothesis audit and failure boundaries

* **Sufficient assumptions.** Boundedness of `rho`, nonnegativity,
  `rho(0)>0`, and continuity at zero suffice.  The project hypothesis
  “bounded continuous density” is therefore more than enough.  Normalization
  `integral rho=1` is irrelevant to this unnormalised evidence calculation.
* **Why boundedness appears in this proof.** It gives a common global
  dominated-convergence majorant after the moving substitutions.  The theorem
  may admit variants with an integrable-tail condition instead, but that is
  not claimed here.
* **Why continuity is material.** For merely bounded measurable `rho`, the
  local coefficients can fail.  For example, set `rho(0)=1` and
  `rho(x)=2` for every `x != 0` near zero (and modify it away from zero to be
  bounded and nonnegative).  The zero-root local integral in (2) converges
  to `2 C_m`, rather than `rho(0)C_m=C_m`.  Thus pointwise information at the
  contacts cannot replace continuity/approximate continuity in this theorem.
* **Role of `rho(0)>0`.** The unweighted remainder formula still follows
  from (3), (5), and (7) if `rho(0)=0`, but the advertised equivalence with
  little-o of the positive leading sum can fail because the denominator may
  vanish.  A vanishing-prior theorem requires a separate leading-order
  analysis.
* **Scope.** The result is only for `tau>0` and the specified separated,
  coalescing paths.  Fixed `tau`, negative `tau`, extra roots, parameter-
  dependent priors, and uniform numerical error bounds are outside this
  evidence.

## Result status

T3 is now **proved as a conventional scalar analytic result** under the
candidate's stated bounded-continuous-prior assumptions.  This removes an
analytic gap in the candidate package but does not pass its primary-source
priority gate.  The candidate remains `priority unverified` and is not a
submission-ready originality claim.
