# Root-box uniform bounded-Lipschitz first correction

The companion Lean module compiles and proves two test-independent limits for
one common geometric radius `ρ`:

1. `∑ᵢ |isolatedScaledCellMass profile ρ ε i − isolatedCellCoefficient profile i| → 0`.
2. `∑ᵢ isolatedWeightedScaledCellMass profile (rootDisplacementTest profile i) ρ ε i → 0`, where `rootDisplacementTest profile i z = min 1 (dist z (aᵢ, 1))`.

Both are countable dominated-convergence arguments against the existing
summable `isolatedCellMajorant`, and both concern the literal physical root
boxes through the existing change of variables. The focused Lean check exits
zero; `#print axioms` reports only `propext`, `Classical.choice`, and
`Quot.sound`.

The precise missing producer for the full uniform numerator limit is the
following **finite-ε comparison** for every unit bounded-Lipschitz physical
test `f` and positive `ε` at a common radius:

```text
|∑ᵢ isolatedWeightedScaledCellMass profile f ρ ε i
    − rootWeightedCoefficient profile f|
  ≤ ∑ᵢ |isolatedScaledCellMass profile ρ ε i
            − isolatedCellCoefficient profile i|
    + 2 ∑ᵢ isolatedWeightedScaledCellMass profile
             (rootDisplacementTest profile i) ρ ε i.
```

At cell level this follows from the integral identity for the weighted scaled
density and
`|f(z)−f(aᵢ,1)| ≤ min (dist z (aᵢ,1)) 2 ≤ 2 min 1 (dist z (aᵢ,1))`.
It needs Lean lemmas for integral subtraction and domination of that
test-dependent cell difference, followed by absolute convergence and the
triangle inequality for the two countable series. Once formalized, the two
limits above and `physicalRootUnion_weighted_eq_scaledSeries` give the desired
uniform first-correction limit for the actual root-box numerator divided by
`ε²`. The existing pointwise `exists_weightedRootUnion_secondOrder_limit`
does not itself supply the common eventual bound over all tests.

Uniformity over all bounded continuous tests is false in this setting: for
each positive ε the physical root-box law is diffuse, while its atomic limit
is supported on countably many root points. The bounded-Lipschitz condition
controls the displacement term used above.
