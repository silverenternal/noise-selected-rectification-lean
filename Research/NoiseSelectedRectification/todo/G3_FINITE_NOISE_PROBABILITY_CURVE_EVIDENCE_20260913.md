# Actual fixed-noise probability curve — evidence

`P3FiniteNoiseProbabilityCurve.lean` derives actual probability-valued laws,
not a wrapper assuming normalization or observable convergence.

For a probability prior, spatially measurable nonnegative real energy and
pointwise time-continuous energy, it proves mass one of the normalized
withDensity law and continuity into Mathlib's weak ProbabilityMeasure
topology. The proof identifies test integrals, dominates the likelihood by
one and a bounded continuous observable numerator by its supremum norm,
and divides by the strictly positive evidence. No joint spatial/time
continuity assumption is required. The residual specialization uses
`E t x = ‖F t x - y t‖²`, measurable spatial sections of F, pointwise temporal
continuity of F and continuity of y.

Representative declarations:
- `energyProbabilityLaw`
- `integral_energyProbabilityLaw`
- `continuous_energyProbabilityLaw`
- `continuous_residualProbabilityCurve`

Repository-root verification:
```text
lake build Research.NoiseSelectedRectification.P2NSRSCanonicalSliceCharge Research.NoiseSelectedRectification.P2NSRSInverseCellProjectedGaussian Research.NoiseSelectedRectification.P3FiniteNoiseProbabilityCurve
```
Exit 0, 8774 jobs; full output is
`todo/N6_PARALLEL_PROOF_BUILD_20260913.log`. The final curve module has no
warnings and all four printed transitive axiom lists contain only propext,
Classical.choice and Quot.sound. The source also passed a separate focused
Lean check before registration. Independent semantic review found no
circular probability or convergence assumptions.

This is a fixed-prior, fixed-noise weak continuity theorem. At epsilon=0,
Lean's division-by-zero extension makes the law the prior; this is not the
selected small-noise limit. Negative noise has the same squared-noise
expression. The integral identity for arbitrary tests uses Lean's total
Bochner integral, while the topology proof uses integrable bounded continuous
tests. There is no compact-time noise-uniform estimate, Wasserstein theorem,
selected limiting curve or limiting PDE. G3 remains blocked on these
separate conditions.
