# Uniform bounded-Lipschitz comparison on the full root-box union

Module: `Research/NoiseSelectedRectification/N3ProfileRootUniformBLComparison20260927.lean`.

`root_series_uniformBL_comparison` proves the finite-ε estimate from the preceding evidence file. For every positive ε, every unit bounded-Lipschitz physical test, and a radius with the existing local coercivity assumptions,

```text
|∑ᵢ isolatedWeightedScaledCellMass(f,ρ,ε,i) − rootWeightedCoefficient(f)|
  ≤ ∑ᵢ |isolatedScaledCellMass(ρ,ε,i) − isolatedCellCoefficient(i)|
    + 2 ∑ᵢ isolatedWeightedScaledCellMass(rootDisplacementTest(i),ρ,ε,i).
```

The proof first bounds `|f(z)−f(aᵢ,1)|` by `2 min 1 (dist z (aᵢ,1))`. It applies this to the actual physical density on each root box, uses the exact physical change-of-variables identities to cancel ε², and then sums the absolutely convergent cell inequalities. All series are dominated by the existing summable `isolatedCellMajorant` or `isolatedCellCoefficient`.

`exists_root_series_uniformBL_limit` combines this comparison with the two test-independent limits in `N3ProfileRootUniformBLFirstCorrection20260927.lean`. It gives one geometric radius and, for each tolerance, one positive-noise threshold valid for **all** unit bounded-Lipschitz tests. `exists_root_union_uniformBL_secondOrder_limit` transfers that bound to the actual normalized physical root-union numerator divided by ε². `exists_literal_root_union_uniformBL_secondOrder_limit` states the result for the literal class-density numerator integrated over `⋃ r, ⋃ n, profileClassRootBox profile ρ r n`, with its Gaussian normalization factor.

Focused verification:

```text
lake env lean -o .lake/build/lib/lean/Research/NoiseSelectedRectification/N3ProfileRootUniformBLComparison20260927.olean Research/NoiseSelectedRectification/N3ProfileRootUniformBLComparison20260927.lean
```

This exits zero. The four public theorem axiom prints list only `propext`, `Classical.choice`, and `Quot.sound`. The theorem is a uniform limit for the root-box numerator; any full-plane posterior first-variation claim still needs the sheet and cemetery estimates and a common-radius composition.
