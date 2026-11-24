# R2 finite-tail supercritical refinements adversarial audit

Status: **passed as independently checked finite-tail scalar proof atoms.**
This audit independently checks the explicit one-sign constant and the joint
microscopic TV law in the exact Gaussian-product model. It does not establish
a general noncompact/coarea result, NSR-S statement, priority, novelty, or
submission readiness.

## Explicit-constant check

With `r = exp(2 beta u - 2 c)`, direct substitution gives

```text
exp(-u/2) du / sqrt(1 + exp(-2 beta u + 2 c))
 = exp(-c/(2 beta))/(2 beta)
   r^(-1/(4 beta)-1/2) (1+r)^(-1/2) dr.
```

For `a=(2 beta-1)/(4 beta)` and `b=1/(4 beta)`, the exponent is `a-1`
and `a+b=1/2`. Both parameters are positive precisely when `beta>1/2`.
The Euler Beta integral therefore gives the claimed constant, including the
factor `1/(2 beta)`. Applying this to both finite tail values cancels the
same positive Beta factor and gives the stated limiting sign weights.

## Joint-law check

At `x=s*sqrt(A+u)`, write `r_x=a(x)/epsilon=exp(-beta*u+q(x))`. The
conditional posterior of `Y` has precision `1+r_x^2`; under `v=r_x*y` its
density is

```text
sqrt(1+r_x^(-2))/sqrt(2*pi)
  exp(-(1+r_x^(-2))*v^2/2).
```

Multiplication by the exact post-`Y` branch density cancels its square-root
factor and leaves the claimed `G_L` exponent `(beta-1/2)*u-q(x)`. Each sign
branch has one preimage, and `dx=du/(2*sqrt(A+u))`; the common
`1/(2*sqrt(A))` factor is correctly absent from the normalized `G_L`.

Because `a(x)>0`, fixed-fibre scaling is valid. Borel regularity suffices:
the conditional density is Borel, all terms are nonnegative, and Tonelli
justifies the branchwise calculation without a two-dimensional smooth
change-of-variables assertion. The elementary Gaussian integral yields

```text
integral_R G_L(s,u,v) dv = sqrt(2*pi) g_L(s,u).
```

Thus the passed `J_L -> I` normalizer result gives the exact joint normalizer
`sqrt(2*pi)*J_L` and a limiting density of mass one. Pointwise a.e.
convergence of probability densities and Scheffe on `{-,+} x R^2` with
counting-times-Lebesgue measure give the claimed TV conclusion.

## Disposition and boundary

No defect was found in the substitution, Beta parameters, branch factors,
conditional Borel scaling, Tonelli step, normalizer, or Scheffe topology.
Both refinements are `passed` only for the finite-tail `beta>1/2` exact
Gaussian-product model. They do not promote a general noncompact theorem,
priority, novelty, or submission readiness.
