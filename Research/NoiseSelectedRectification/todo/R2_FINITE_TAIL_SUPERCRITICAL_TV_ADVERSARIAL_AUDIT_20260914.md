# R2 finite-tail supercritical TV adversarial audit

Status: **passed as an independently checked finite-tail proof atom.** This
audit checks the candidate proof in
`R2_FINITE_TAIL_SUPERCRITICAL_TV_REPAIR_20260914.md` from its original
Gaussian integral. It clears only the stated scalar finite-tail
supercritical total-variation result. It does not establish a general
noncompact theorem, a joint `(X,Y)` law, priority, novelty, or submission
readiness.

## Claim audited

Let `beta > 1/2`, `epsilon = exp(-L)`, and let the Borel, locally bounded
function `q` have finite one-sided limits `q_s` as `x -> s infinity`. With
`a=L/beta`, the tilted Gaussian-product model has a pushed-forward law

```text
(sgn X, X^2-a) -> TV w_s(u) du / I,
w_s(u) = exp(-u/2) / sqrt(1+exp(-2 beta u+2q_s)),
I = sum_s integral_R w_s(u) du.
```

The evidence constant recorded in the repair is also audited.

## Adversarial checks

1. **Global boundedness.** Finite tail limits bound `q` outside a compact
   set. Pointwise local boundedness supplies a finite cover of that compact
   set, so one global `M` with `abs q <= M` exists. No continuity is used.
2. **Change of variables and prefactor.** On each sign branch,
   `x=s sqrt(a+u)` and

   ```text
   phi(x) dx = exp(-a/2)/(2 sqrt(2 pi a))
               exp(-u/2)(1+u/a)^(-1/2) du.
   ```

   Substitution in the exact post-`Y` likelihood gives the displayed `g_L`
   without a lost sign or factor of two. Since `exp(-a/2)` equals
   `epsilon^(1/(2 beta))`, the evidence coefficient is
   `sqrt(beta)/(2 sqrt(2 pi)) I`.
3. **Limit and compact convergence.** For fixed bounded `u`,
   `s sqrt(a+u)` tends to the appropriate infinity uniformly in `u`; the
   definition of one-sided limit therefore gives uniform convergence of the
   `q` factor on a compact `u` interval. The geometric factor also converges
   uniformly to one.
4. **Positive and ordinary negative tails.** The denominator bounds give
   `g_L <= exp(-u/2)` for `u >= 0` and, away from the endpoint,
   `g_L <= sqrt(2) exp(M) exp((beta-1/2)u)` for `u in [-a/2,-B]`.
   These are integrable uniformly in the sign and in sufficiently large `L`.
5. **Moving endpoint.** With `v=a+u` on `(-a,-a/2)`, the negative-tail bound
   is exactly bounded by a constant times

   ```text
   sqrt(a) exp(-c a) integral_0^(a/2) v^(-1/2) exp(c v) dv,
   c = beta-1/2.
   ```

   Bounding `exp(c v)` by `exp(c a/2)` yields `O(a exp(-c a/2))`, which tends
   to zero. This handles the square-root singularity and is the point at
   which `beta > 1/2` is essential.
6. **Normalizer and topology.** Compact convergence plus the three tail
   bounds proves `J_L -> I`, with `0<I<infinity`. The normalized two-sign
   densities converge almost everywhere and both have total mass one;
   Scheffe's lemma on counting measure times Lebesgue measure yields the
   claimed TV convergence.

## Scope and disposition

No defect was found in the transformed density, evidence constant, endpoint
estimate, normalizer argument, or use of Scheffe's lemma. The assumptions are
used exactly where stated: finite two-sided limits and local boundedness are
needed for the global bound and compact/tail estimates. The atom is therefore
`passed` after independent adversarial review. Do not extend this disposition
to perturbations without finite tail limits, to the critical regime, or to
R7's unresolved theorem-level priority comparison.
