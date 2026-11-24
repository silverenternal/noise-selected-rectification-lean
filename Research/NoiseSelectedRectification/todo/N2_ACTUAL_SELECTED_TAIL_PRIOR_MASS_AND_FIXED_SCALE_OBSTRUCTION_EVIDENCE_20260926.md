# Actual selected-tail prior mass and fixed-scale obstruction

`N2ActualSelectedTailPriorMass20260926.lean` proves on the literal NSR-S
canonical selected cells (conditional on the already explicit `hnonescape`)
that the initial-index physical tail has prior mass tending to zero under
**any probability prior**. Every fixed measurable or arbitrary residual
sublevel set may be intersected with that tail and its mass still tends to
zero. The proof uses the actual pairwise-disjoint measurable allocation and
finite-measure continuity from above. No auxiliary atlas or tail is chosen.

`N2FixedScaleTailSublevelCountermodel20260926.lean` proves that this result
cannot supply the N2 restricted-sublevel producer by itself. Under a
geometric probability measure on `ℕ`, take singleton cells `{n}` and
residual `rho(n)=2^{-n}`. The prior mass of the initial-index tail tends to
zero, but any rank-one bound

```text
mu.real (tail_N ∩ {rho ≤ t}) ≤ C_N · t,    0 < t ≤ 1
```

forces `C_N ≥ 1/2` for every `N` by testing `t=2^{-N}`. Thus `C_N → 0` is
impossible for this model. The obstruction applies to inference from finite
prior mass plus disjointness alone; it is **not** a counterexample to an
additional F-side coarea, normal-transversality, or owner-charge hypothesis.

Focused replay from the repository root:

```sh
lake env lean Research/NoiseSelectedRectification/N2ActualSelectedTailPriorMass20260926.lean
lake env lean Research/NoiseSelectedRectification/N2FixedScaleTailSublevelCountermodel20260926.lean
```

Both pass. Printed axioms contain only `propext`, `Classical.choice`, and
`Quot.sound`. The remaining N2 producer must bound the **shrinking-scale**
sublevel occupancy of the same actual physical tail by a common F-derived
charge; fixed-threshold or unweighted prior tightness is insufficient.
