# Finite-contact Gaussian selection: conventional proof

Status: `proved_conventionally` for the theorem stated below.  This file is a
nonformal analytic proof artifact for the R4 paper route.  It does not make a
priority or novelty claim, and it does not assert an NSR-S result.

## Theorem

Let `I = [A,B]` be a nondegenerate compact interval and let `rho : I -> R` be
continuous and strictly positive.  Let `r : I -> R` be continuous, with a
finite, nonempty zero set

```text
Z = {z_1, ..., z_N} subset (A,B).
```

Suppose that, for every `i`, there are an integer `k_i >= 1` and a nonzero
real number `a_i` for which

```text
r(z_i + h) = a_i h^(k_i) + o(|h|^(k_i))       (h -> 0).
```

For Borel `D subset I` and `epsilon > 0`, write

```text
E_epsilon(D) = integral_D rho(x) exp(-r(x)^2 / (2 epsilon^2)) dx.
```

Set

```text
C_k = integral_R exp(-|u|^(2 k)/2) du
    = 2^(1/(2 k)) Gamma(1/(2 k)) / k,
K   = max_i k_i,
M   = {i : k_i = K},
c_i = rho(z_i) |a_i|^(-1/K) C_K       (i in M).
```

Then, for pairwise disjoint sufficiently small open intervals `U_i` centred
at `z_i`,

```text
E_epsilon(U_i) / epsilon^(1/k_i)
  -> rho(z_i) |a_i|^(-1/k_i) C_(k_i),

E_epsilon(I) / epsilon^(1/K) -> sum_(i in M) c_i.
```

Consequently, the probability measures

```text
mu_epsilon(dx) = rho(x) exp(-r(x)^2/(2 epsilon^2)) dx / E_epsilon(I)
```

converge weakly on `I` to

```text
mu_0 = sum_(i in M) w_i delta_(z_i),
w_i = rho(z_i)|a_i|^(-1/K)
      / sum_(j in M) rho(z_j)|a_j|^(-1/K).
```

In particular, `mu_epsilon(U_i) -> 0` whenever `k_i < K`, while
`mu_epsilon(U_i) -> w_i` for `i in M`.

The only endpoint restriction here is deliberate: every contact is assumed
interior.  A contact at an endpoint has the same proof with the corresponding
one-sided integral, and hence a one-sided fraction of `C_k`.

## Proof

Choose `delta_i > 0` so that the closed intervals
`[z_i-delta_i,z_i+delta_i]` lie in `(A,B)` and the open intervals

```text
U_i = (z_i-delta_i,z_i+delta_i)
```

are pairwise disjoint.  Shrinking each `delta_i` if necessary, the local
expansion gives the two-sided estimate

```text
|r(z_i+h)| >= (|a_i|/2)|h|^(k_i)       (|h| < delta_i).             (1)
```

Indeed, the quotient of the remainder by `|h|^(k_i)` tends to zero, so it is
at most `|a_i|/2` in absolute value sufficiently near zero.  Since `r` has no
zero on the compact set `I minus union_i U_i`, continuity also gives

```text
eta := min_(x in I minus union_i U_i) |r(x)| > 0.                   (2)
```

Thus the requested exterior gap is a consequence of the stated compact,
finite-contact hypotheses; it need not be imposed separately.

Fix `i`, abbreviate `k = k_i`, `a = a_i`, `z = z_i`, and put

```text
lambda_epsilon = (epsilon/|a|)^(1/k).
```

The change of variables `x = z + lambda_epsilon u` gives

```text
E_epsilon(U_i) / epsilon^(1/k)
 = |a|^(-1/k) integral_R f_epsilon(u) du,                            (3)

f_epsilon(u)
 = 1_{|u| < delta_i/lambda_epsilon}
   rho(z + lambda_epsilon u)
   exp(-r(z+lambda_epsilon u)^2/(2 epsilon^2)).
```

For each fixed `u`, the expansion at `z` implies

```text
r(z+lambda_epsilon u)/epsilon -> sgn(a) u^k,
rho(z+lambda_epsilon u) -> rho(z),
```

and the indicator in (3) tends to one.  Hence

```text
f_epsilon(u) -> rho(z) exp(-|u|^(2k)/2).                            (4)
```

Let `Rho = max_I rho`, which is finite by compactness.  Estimate (1) says,
on the support of the indicator in (3),

```text
|r(z+lambda_epsilon u)|/epsilon >= |u|^k/2.
```

Therefore

```text
0 <= f_epsilon(u) <= Rho exp(-|u|^(2k)/8).                          (5)
```

The right side is integrable on the real line.  Dominated convergence in
(3)--(5) proves the local formula

```text
E_epsilon(U_i)
 = epsilon^(1/k_i) rho(z_i)|a_i|^(-1/k_i) C_(k_i)
   + o(epsilon^(1/k_i)).                                             (6)
```

For completeness, substituting `v = u^(2k)/2` on the positive half-axis
shows

```text
C_k = 2 * (2^(1/(2k))/(2k)) Gamma(1/(2k))
    = 2^(1/(2k)) Gamma(1/(2k))/k.
```

The exterior gap (2) yields the explicit bound

```text
0 <= E_epsilon(I minus union_i U_i)
 <= Rho (B-A) exp(-eta^2/(2 epsilon^2)).                             (7)
```

After division by `epsilon^(1/K)`, the right side of (7) tends to zero.
For `k_i < K`, (6) similarly yields

```text
E_epsilon(U_i)/epsilon^(1/K)
 = epsilon^(1/k_i-1/K) [rho(z_i)|a_i|^(-1/k_i)C_(k_i)+o(1)] -> 0.   (8)
```

For `i in M`, (6) divided by `epsilon^(1/K)` tends to `c_i`.  There are only
finitely many contacts, so summing (7), (8), and the maximal-order limits
proves

```text
E_epsilon(I)/epsilon^(1/K) -> sum_(i in M)c_i.                      (9)
```

The denominator in (9) has a strictly positive limit.

Finally let `phi : I -> R` be continuous.  Repeating the local argument with
the continuous (not necessarily positive) multiplier `rho phi` gives

```text
integral_I phi(x) rho(x) exp(-r(x)^2/(2epsilon^2)) dx
/ epsilon^(1/K)
 -> C_K sum_(i in M) phi(z_i)rho(z_i)|a_i|^(-1/K).                  (10)
```

For this signed multiplier, (5) is replaced by the same integrable envelope
with `Rho` replaced by `max_I |rho phi|`; the exterior estimate is identical.
Dividing (10) by (9) proves

```text
integral_I phi dmu_epsilon -> sum_(i in M) w_i phi(z_i).
```

This is weak convergence on the compact metric space `I`.  Taking test
functions supported in a single disjoint `U_i`, equal to one near `z_i`, or
using the corresponding local and total asymptotics directly, gives the final
neighbourhood-mass assertions.

## Scope and verification boundary

This proof uses only ordinary one-dimensional change of variables, compactness,
and dominated convergence.  The project has Lean verification for the special
case `r(x) = x^2 (x-1)^4` with standard Gaussian prior in
`P2TwoContactGaussianSelection.lean`; it does not currently formalize this
general theorem.  The theorem is a finite compact one-dimensional result.  It
does not establish a global noncompact-fibre posterior result, a coarea or
disintegration theorem, or a claim of first discovery.
