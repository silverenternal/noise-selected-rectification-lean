# R7 weighted normal-fibre COV atom — 2026-09-23

Status: **passed at fixed \(x\); no completed two-dimensional pushforward.**

`R7ScalarPhysicalPosteriorObjects20260923` now proves the arbitrary-fibre
weight substitution

\[
\int h(a y/\epsilon)k(y)\,dy
=\frac{\epsilon}{a}\int h(u)k((\epsilon/a)u)\,du
\qquad(a,\epsilon>0).
\]

The proof applies the already checked scalar rescaling theorem to the product
observable `u ↦ h u * k ((eps/a)*u)` and verifies the inverse algebra
pointwise. `integral_comp_scalarPhysicalNormalCoordinate_mul` instantiates
`k` to the literal R7 fibre

```text
scalarStandardGaussianDensity y *
scalarLogTailFibreLikelihood (scalarPolynomialPhaseCoefficient beta x) (exp(-L)) y.
```

This removes the previous fixed-fibre gap: the full `y`-dependent R7 kernel,
not merely a constant or an `x²` weight, is transported under the positive
normal coordinate for each fixed `x`.

The registered `scalarPhysicalNormalCoordinateKernel_eq_exp` also rewrites
the transported density into its explicit Gaussian form, with precision
`(exp(-L)/a_beta(x))² + 1` and the exact reciprocal-Jacobian prefactor.

It still does not prove an `ENNReal`/`Measure.map` equality over `(x,y)`,
combine this substitution measurably in `x`, attach the square/sign branch
transport on an unbounded target, or identify the normalized posterior. It
is therefore an exact joint-fibre integral COV atom only.

Focused replay passed with only `propext`, `Classical.choice`, and
`Quot.sound` in the printed axiom reports.
