# R7 full critical normal marginal — source/type audit

The project and active manuscript use the same critical joint model at the
coefficient level. The manuscript has

\[
a_{1/2}(x)=e^{-x^2/2}\sqrt{1+x^2},
\]

while Lean defines
`scalarPolynomialPhaseCoefficientSq beta t = exp(-t/2) * (1+t)^beta`.
The checked coefficient theorem identifies these at `beta=1/2` with
`t=x^2`; no alternate model or candidate density enters.

The remaining type boundary is genuine. `taggedNormalMarginal (D L beta)` is
an `ENNReal` `lintegral` over the rescaled normal coordinate `u` of
`r7PhysicalNormalizerInv • r7TargetJointSquareDensity`. The manuscript's
equation (17), by contrast, is a real one-dimensional density after that
integral and after its physical normalizer has been expressed as `K_L`.
Thus the next theorem needs an explicit nonnegative-integral calculation and
an ENNReal-to-real finiteness/normalizer bridge. Merely unfolding `D`, or
using `D`--`Q` convergence, cannot establish that calculation.
