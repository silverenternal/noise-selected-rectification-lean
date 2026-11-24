# R7 full posterior `D` versus manuscript `q_L` audit

The active manuscript statement uses, at criticality,

\[
R_L=\log(1+X^2)/A,\quad A=\log(1+T_L),\qquad
q_L(r)=A h(Ar)D_{\rm soft}(g(Ar)-g(A))/K_L.
\]

The Lean object is not `q_L`: it is

```text
escapeSquareLogDensity A (s,r)
  * escapeInverseDensity A (taggedNormalMarginal (D L (1/2))) (s,r).
```

Its first factor is the square/log Jacobian.  Its second factor is a literal
Lebesgue integral over the rescaled normal coordinate of the normalized tagged
joint density `D = r7PhysicalNormalizerInv • r7TaggedTargetDensity`.

The references agree only after the positive-carrier restriction is made:
`escapePositiveReference` is counting measure on `Bool` times Lebesgue,
restricted to `r > 0`.  The manuscript target further restricts to `0 < r <
1` and uses a density normalized to probability.  Present Lean results prove
neither the closed form of the normal integral, nor its equality with the
manuscript soft-cutoff factor, nor the correspondence of `K_L` with the
physical normalizer.  Therefore there is no pointwise or AE `D`--`q_L`
theorem to invoke, and no Scheffé step.

The new atom exposes the exact missing equality on the correct full `D`
object; it does not substitute `Q` or infer the equality from candidate
convergence.
