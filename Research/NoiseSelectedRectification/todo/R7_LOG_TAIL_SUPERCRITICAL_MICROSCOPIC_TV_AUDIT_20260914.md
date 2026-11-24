# R7 supercritical microscopic normal law: independent proof audit

Status: **passed for the displayed exact family; source priority remains
unverified.** This audit checks the additional joint total-variation statement
in `R7_LOG_TAIL_SUPERCRITICAL_MICROSCOPIC_TV_20260914.md`. It does not
establish novelty, a general noncompact-fibre result, or submission readiness.

## Statement checked

For independent standard Gaussian `X,Y`, fixed `alpha > 1/2`,

```text
a_alpha(x) = exp(-x^2/2) (1+x^2)^alpha,
F_alpha(x,y) = a_alpha(x)y,
```

the audit checks

```text
(X, F_alpha(X,Y)/epsilon)
  ->_TV p_alpha(x) dx tensor N(0,1),
p_alpha(x) = (1+x^2)^(-alpha)/B(1/2, alpha-1/2).
```

## Change of variables and constants

For every finite `x`, `a_alpha(x)>0`, so the fibre map
`w=a_alpha(x)y/epsilon` is a measurable bijection with
`dy=epsilon dw/a_alpha(x)`. With
`phi(z)=(2*pi)^(-1/2) exp(-z^2/2)`, direct multiplication gives

```text
phi(x) phi(epsilon*w/a_alpha(x)) exp(-w^2/2) epsilon/a_alpha(x)
 = epsilon B(1/2,alpha-1/2)/sqrt(2*pi)
   p_alpha(x) phi(w)
   exp(-epsilon^2*w^2/(2a_alpha(x)^2)).
```

The equality uses exactly
`phi(x)/a_alpha(x)=(2*pi)^(-1/2)(1+x^2)^(-alpha)`. Both Gaussian factors
and the beta normalization are therefore present; no factor of two is
introduced because this is a one-to-one change in `y` for fixed `x`.

## Normalization and topology

The base density `p_alpha(x)phi(w)` is a probability density precisely
because `alpha>1/2`. Its multiplier

```text
r_epsilon(x,w)=exp(-epsilon^2*w^2/(2a_alpha(x)^2))
```

lies in `(0,1]` and tends to one for every finite `(x,w)`. Bounded
convergence under that fixed probability measure gives its normalizer
`m_epsilon -> 1`. The normalized transformed density is consequently
`p_alpha(x)phi(w)r_epsilon/m_epsilon`; it converges almost everywhere to the
base probability density. Scheffe's lemma applies on the full two-dimensional
Lebesgue space and proves the stated total-variation convergence.

The argument does not claim a limit for the unscaled pair `(X,Y)`: the
inverse normal scale depends on `x` and degenerates at infinity. It also does
not extend to `alpha <= 1/2`, where the proposed base `p_alpha` is not
integrable.

## Disposition

The conventional proof is correct at its exact scope and may be included as a
supplementary proposition in the R7 draft. A theorem-level comparison for
this rescaled joint-TV conclusion has not been completed, so its priority is
`unverified` and it cannot carry a novelty or firstness statement.
