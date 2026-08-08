# Matrix-Gaussian Smoothed Rectification: Prior-Identity Check

Status: theorem-level primary-source check, 2026-08-03. This note checks a
specific proposed theorem, not the broader claim that rectified flow converges
to optimal transport.

## Target being checked

Let both marginals be the standard Gaussian on `R^d`. Represent a centered
jointly Gaussian coupling by its cross-covariance `C`. At iteration `k`, smooth
the source coordinate by

```text
X0_k = sqrt(1-c_k) Z0_k + sqrt(c_k) W_k,
X1_k = Z1_k,
```

where `W_k` is an independent standard Gaussian, and then apply exact ordinary
rectification. The proposed result would have to prove all of the following:

1. an exact matrix recurrence for the resulting cross-covariance;
2. closure of deterministic orthogonal couplings under the recurrence and an
   orthogonal spectral-block formula;
3. strict contraction and equality classification for every nonzero principal
   rotation angle, including the `+1` and `-1` blocks;
4. full-sequence convergence to the identity/Brenier coupling for a sharp
   persistent vanishing, nonsummable schedule;
5. a matching summable-schedule family retaining a nonidentity limit.

The conjunction matters. A formula for one Gaussian velocity field, a
best-iterate loss bound, or a generic Tikhonov theorem is not an equal theorem.

## Hertrich--Chambolle--Delon, Theorem 3

Primary source: [*On the Relation between Rectified Flows and Optimal
Transport*, accepted NeurIPS 2025 version](https://openreview.net/pdf/7e8cfd0bbf72d3da5b2138a0f50982c6bca7b946.pdf),
Theorem 3, pp. 3--4. The current arXiv record is
[arXiv:2505.19712](https://arxiv.org/abs/2505.19712).

### Exact assumptions and conclusion

The theorem assumes a centered jointly Gaussian pair

```text
(X0,X1) ~ N(0, [[Sigma0, Sigma10], [Sigma01, Sigma1]])
```

with positive-definite endpoint covariances `Sigma0` and `Sigma1`. With
`Xt=(1-t)X0+tX1`, it identifies the unconstrained flow-matching minimizer as

```text
v_t(x) = (1/(1-t))
         ((((1-t) Sigma01 + t Sigma1) Sigma_t^{-1}) - I) x,

Sigma_t = (1-t)^2 Sigma0
          + t(1-t)(Sigma01+Sigma10) + t^2 Sigma1.
```

Part (ii) additionally assumes the independent coupling
`Sigma01=Sigma10=0` and jointly diagonalizable endpoint covariances. Under
those extra assumptions, one rectification is the unique quadratic-optimal
coupling.

### Relation to the target

This is an exact prior and the correct starting point for the one-step ODE. In
the equal-standard-marginal case, smoothing preserves both endpoint marginals
and multiplies the old cross-covariance by `sqrt(1-c_k)`. Substitution into
Theorem 3 gives the linear time-dependent velocity to be integrated.

Theorem 3 does **not** integrate that velocity for an arbitrary non-symmetric
cross-covariance, state the new cross-covariance map, prove preservation of
orthogonal spectral blocks, compare principal angles, or analyze repeated
noise schedules. Part (ii) does not apply to a nonzero rotation coupling,
because it assumes independence. Relationship: `prior_stronger` for the
single-step velocity formula, `strictly_weaker` for the proposed recurrence and
selection theorem.

## Hertrich--Chambolle--Delon, Theorem 18

Primary source: the same [accepted paper](https://openreview.net/pdf/7e8cfd0bbf72d3da5b2138a0f50982c6bca7b946.pdf),
Section 5, Theorem 18, pp. 8--9.

### Exact assumptions and operator

The source marginal is fixed to `mu0=N(0,I)`. Starting from a coupling
`(Z0^(0),Z1^(0))` of `mu0` and `mu1`, the paper defines, for `c_i in (0,1)`,

```text
X0^(i) = sqrt(1-c_i) Z0^(i) + sqrt(c_i) W^(i),
X1^(i) = Z1^(i),
(Z0^(i+1),Z1^(i+1)) = R(X0^(i),X1^(i)),
```

with `W^(i)~N(0,I)` independent of the current pair. The theorem uses the
finite second moment `V1` of `mu1` and the exact flow-matching infima `L^(i)`.

### Exact conclusion

- Every smoothed input coupling is rectifiable.
- Every smoothed and rectified pair retains marginals `mu0,mu1`.
- With `cbar_K=(1/K) sum_{i<K} c_i`,
  `min_{i<K} L^(i) = O(1/K+cbar_K)`.

The paragraph following the theorem notes that summable noise gives the same
`O(1/K)` best-iterate loss rate as the unsmoothed loss analysis. It also says
explicitly that convergence of smoothed rectification to optimal transport is
still unclear. The same proof applies to their potential-constrained
rectification `R_p`.

### Relation to the target

The smoothing operator is **identical** to the target operator, including the
variance convention `c_i` and the factor `sqrt(1-c_i)`. Therefore marginal
preservation, rectifiability, full interpolation support, and the stated
best-loss estimate are not novel.

Theorem 18 provides no Gaussian covariance recurrence, no last-iterate or
full-sequence convergence, no spectral or principal-angle quantity, and no
distinction between nonsummable selection and summable nonselection. Indeed,
its loss conclusion cannot make that distinction: summable schedules still
obtain its `O(1/K)` best-loss rate. Relationship: `identical/prior_stronger`
for operator well-posedness and loss control, `strictly_weaker` for every
spectral-selection item.

The paper's Corollary 17 is also a load-bearing warning: after smoothing, an
arbitrarily small flow-matching loss can coexist with transport energy and
endpoint cost close to four for the antipodal standard-Gaussian coupling.
Thus flow-matching loss cannot be used as the strict Lyapunov quantity for the
proposed angle theorem.

## Closest Gaussian and rotation results

| Primary result | Exact boundary | Relation |
|---|---|---|
| [Liu (2022), Example 3.5](https://arxiv.org/pdf/2209.14577), pp. 9 and 22--23 | For `X0~N(0,I)` and a nonidentity, nonreflecting rotation `A`, `(X0,AX0)` is a straight, nonoptimal equal-marginal coupling. The exclusion of eigenvalue `-1` ensures invertibility of the straight interpolation. | Exact unsmoothed obstruction and motivation for smoothing. It has no smoothed recurrence or contraction theorem. |
| [Bansal--Roy--Rinaldo--Sarkar, Theorem 3](https://arxiv.org/pdf/2410.14949), pp. 4--5 | From an **independent** coupling between `N(0,I)` and `N(mu,Sigma)`, one rectification gives `Z1=Sigma^(1/2)Z0+mu`, hence a straight optimal coupling. | Covers independent Gaussian endpoints, not arbitrary equal-marginal cross-covariance or repeated smoothing. |
| [Mena--Kuchibhotla--Wasserman, Proposition 1](https://arxiv.org/pdf/2511.03193), pp. 11--12 | Again starts from an **independent** Gaussian coupling, gives an explicit rectified map, and proves that rectifying the resulting deterministic coupling does not change that map. It notes equality with Gaussian OT only under commuting endpoint covariances. | A one-step/idempotence result for the independent-start map; it does not act on a general coupling `C`, inject schedule-dependent noise, or prove spectral selection. |

These results jointly establish that Gaussian closed forms and orthogonal
nonoptimal fixed points are prior art. None states the proposed map on all real
orthogonal blocks after smoothing.

## Schedule theory that must not be relabeled as new

[Cominetti--Peypouquet--Sorin (2008)](https://repositorio.uchile.cl/bitstream/handle/2250/125118/Cominetti_R.pdf?isAllowed=y&sequence=1)
studies the continuous inclusion

```text
-u_dot(t) in A(u(t)) + epsilon(t) u(t)
```

for a maximal monotone operator on a Hilbert space. Vanishing but
nonsummable Tikhonov regularization selects the least-norm solution for
subdifferentials; the general maximal-monotone result additionally uses
bounded variation, and the paper gives a counterexample when that regularity
is removed. [Boț--Nguyen (2025)](https://arxiv.org/pdf/2406.00852) develops
continuous and discrete Tikhonov/Halpern selection and rates for monotone or
nonexpansive operators under explicit schedule regimes.

These are stronger than any generic slogan that “persistent vanishing noise
selects a canonical fixed point.” They are not an equal theorem: ordinary
rectification on Gaussian couplings has not been identified as the resolvent,
nonexpansive map, or flow of a monotone operator used there, and the proposed
negative side asks for a concrete nonidentity limit of the Gaussian recurrence,
not merely failure of a general convergence hypothesis.

## Conjunct-by-conjunct identity verdict

| Proposed component | Existing theorem? | Verdict |
|---|---:|---|
| Gaussian smoothing operator and marginal preservation | Yes, HCD Theorem 18 | Retire as prior art. |
| Exact jointly Gaussian conditional-expectation velocity | Yes, HCD Theorem 3(i) | Retire as prior art; cite and specialize. |
| One-step OT for independent jointly diagonalizable Gaussians | Yes, HCD Theorem 3(ii) and later independent-coupling results | Not the target initial coupling. |
| Nonoptimal orthogonal rotation fixed point without smoothing | Yes, Liu Example 3.5 | Retire as prior obstruction. |
| Exact `C -> F_c(C)` cross-covariance recurrence | No matching theorem found | Surviving derivation obligation. |
| Orthogonal `+1/-1/rotation` block recurrence and equality cases | No matching theorem found | Surviving matrix-rigidity obligation. |
| Strict principal-angle contraction after every `c in (0,1)` | No matching theorem found | Surviving positive theorem; must handle the `-1` block honestly. |
| Full-sequence Brenier selection for a nonsummable vanishing schedule | No matching rectification theorem found | HCD explicitly leaves OT convergence open. Generic Tikhonov results do not transfer automatically. |
| Matching summable schedule with nonidentity Gaussian limit | No matching theorem found | HCD's best-loss bound is compatible with either outcome. |
| Sharp nonsummable/summable dichotomy for this recurrence | No matching theorem found | Survives only after the exact ODE-to-matrix recurrence is proved. |

## Final novelty decision

No equal-or-stronger primary theorem was found for the **combined**
standard-Gaussian equal-marginal, smoothing-plus-ordinary-rectification,
orthogonal-block recurrence and sharp schedule dichotomy. The closest paper
defines exactly the same smoothing iteration but explicitly leaves convergence
to optimal transport open.

This is a bounded negative search result, not proof that no paper exists. The
search covered the cited rectified-flow foundations, the accepted 2025
counterexample/smoothing paper, 2024--2026 Gaussian straightness and statistical
analyses, and the relevant Tikhonov-selection predecessors. A novelty claim
should remain conditional until the production ODE is integrated and the
resulting matrix theorem is checked by title, citations, and forward citations
again at submission time.
