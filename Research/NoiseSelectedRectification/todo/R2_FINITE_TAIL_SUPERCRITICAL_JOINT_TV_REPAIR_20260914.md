# R2 finite-tail supercritical joint microscopic TV repair

Status: **passed independently audited finite-tail scalar proof atom.** This
strengthens the finite-tail supercritical marginal theorem to
a joint escaping-tangent/normal law in the exactly integrated Gaussian
product model. It does not prove a general noncompact coarea theorem, an
NSR-S limit, priority, novelty, or submission readiness.

## Setting and statement

Let `beta>1/2`, `epsilon=exp(-L)`, `A=L/beta`, and let Borel locally bounded
`q` have finite limits `q_s` as `x -> s infinity`. Put

```text
a(x)=exp(-beta x^2+q(x)),
U=X^2-A,
V=a(X)Y/epsilon.
```

Under the likelihood-tilted joint Gaussian law, `(sgn X,U,V)` converges in TV
on `{-,+} x R x R` to the density

```text
p_s(u,v) = G_s(u,v)/(sqrt(2 pi) I),

G_s(u,v) = exp((beta-1/2)u-q_s)
             exp(-(1+exp(2 beta u-2q_s))*v^2/2),

I = sum_s integral_R exp(-u/2) /
    sqrt(1+exp(-2 beta u+2q_s)) du.
```

Integrating `v` recovers the previously proved limiting marginal density of
`(sgn X,U)`.

## Exact transformed density

On a sign branch, set `x=s sqrt(A+u)` and

```text
y = epsilon v/a(s sqrt(A+u)) = exp(beta u-q(s sqrt(A+u))) v.
```

The exact Jacobians are

```text
dx = du/(2 sqrt(A)) (1+u/A)^(-1/2),
dy = exp(beta u-q(s sqrt(A+u))) dv.
```

Because `q` is only Borel, this is used branchwise by first conditioning on
`X=x`, then applying the one-dimensional positive scaling in `Y` for that
fixed `x`. Tonelli's theorem applies to the resulting nonnegative density.
No two-dimensional differentiability or global change-of-variables theorem
is being assumed.

After removing the common factor `exp(-A/2)/(4 pi sqrt(A))`, the unnormalised
density is

```text
G_L(s,u,v) = 1_{u>-A}(1+u/A)^(-1/2)
  exp((beta-1/2)u-q(s sqrt(A+u)))
  exp(-(1+exp(2 beta u-2q(s sqrt(A+u)))*v^2/2).                 (1)
```

For every fixed `(s,u,v)`, `G_L(s,u,v)->G_s(u,v)`.

## Normalization and TV

The Gaussian `v` integral in (1) is exactly

```text
integral_R G_L(s,u,v) dv = sqrt(2 pi) g_L(s,u),
```

where `g_L` is the pushed-forward density in
`R2_FINITE_TAIL_SUPERCRITICAL_TV_REPAIR_20260914.md`. Hence

```text
sum_s integral_R integral_R G_L(s,u,v) dv du = sqrt(2 pi) J_L,
```

and the exact normalized joint density is `G_L/(sqrt(2 pi)J_L)`. The
already proved normalizer convergence `J_L -> I` gives pointwise almost
everywhere convergence of these probability densities to `p_s(u,v)`. The
same `v` integral shows that `p` has mass one. Scheffe's lemma on counting
measure times two-dimensional Lebesgue measure proves the claimed joint TV
convergence.

## Boundary

The result uses the finite-tail supercritical normalizer theorem as an input.
It does not imply a joint limit for unscaled `Y`, which collapses differently,
or cover critical/subcritical regimes or perturbations without finite tail
limits. Its independent check is recorded in
`R2_FINITE_TAIL_SUPERCRITICAL_REFINEMENTS_ADVERSARIAL_AUDIT_20260914.md`.
