# R7 rescaled normal Gaussian integral — audit

The left side is exactly the real integrand appearing inside the unwindowed
`r7TargetSquareDensity`: its factor `eps/a` is the Jacobian of
`u = a*y/eps`, and `literalFibreWeight a eps (eps/a*u)` is the transported
Gaussian--likelihood fibre. Therefore it is the correct fixed-fibre producer
for the full-
`D` route.

It is not itself the full normal marginal. That object is an `ENNReal`
lintegral of the *joint* square density, then multiplied by
`r7PhysicalNormalizerInv`; the scalar source coefficient and square Gaussian
factor remain outside the displayed fibre integral. An explicit bridge must
prove finiteness and commute the real result with `ENNReal.ofReal` before
using it in `taggedNormalMarginal (D ...)`. Consequently this atom makes no
claim about (q_L), uniformity, Scheffé, or TV.
