# R7 literal scalar iterated-Gaussian natural-cutoff asymptotic

Status: **kernel-checked atom; narrow literal scalar scope**.

`R7ScalarIteratedGaussianNatAsymptoticAtom.lean` proves that for every
nonnegative selected root `T n` of the literal critical scalar phase at cutoff
`L = n`, the iterated Gaussian fibre integral `I_n` satisfies

\[
 \frac{\sqrt{2\pi}\,e^n I_n}{\log n}\longrightarrow1.
\]

Here `I_n` is exactly

\[
\int_{\mathbb R}\phi(x)\int_{\mathbb R}\phi(y)
\operatorname{Likelihood}_{n,1/2}(x,y)\,dy\,dx.
\]

The normalization is not a convention: the prior atom supplies the exact
identity

\[
K(n,1/2)=\sqrt{2\pi}\,e^n I_n,
\]

and the proof rewrites the previously kernel-checked limit
`K(n,1/2)/log n -> 1` by that identity. Equivalently in ordinary asymptotic
notation, this literal integral is asymptotic to
`exp(-n) * log n / sqrt(2*pi)` along those roots.

Validation performed from the repository root:

```sh
lake env lean Research/NoiseSelectedRectification/R7ScalarIteratedGaussianNatAsymptoticAtom.lean
```

The output's axiom audit contains only Lean's standard logical axioms
`propext`, `Classical.choice`, and `Quot.sound`; the source contains no
`axiom`, `sorry`, or `admit`.

This atom does not prove a probability law, total-variation limit, a nonlinear
or matrix extension, a second-order constant, novelty, or publication
readiness. It is intentionally not added to the build manifest or trusted
boundary by this task.
