# N1 bounded two-observable finite-head bridge (2026-09-27)

Lean module: `N1PureDimensionalBoundedObservableBridge20260927.lean`

The declaration `exists_finset_uniform_two_observable_tail_lt` applies the
existing pure-dimensional finite-head theorem to the combined nonnegative
weight `weight₁ + weight₂`.  Under one finite bound `C`, one positive tail
tolerance `η`, and `C * η < δ`, it returns a single certified allocation and
finite index head which, uniformly for every positive noise parameter, bounds
the omitted sum of the two observable-weighted certified finite-noise masses by
`δ`.  It is a genuine same-allocation numerator-reassembly middleware atom.

The result remains at the certified-cell/ENNReal level.  It does not assert
physical image transport, coarea/Hausdorff identification, compact physical
cell limits, or a posterior limit.  Those remain separate N1 gates.

Validation:

```text
lake env lean Research/NoiseSelectedRectification/N1PureDimensionalBoundedObservableBridge20260927.lean
lake build
python3 scripts/NSRSecondStageAudit.py
python3 scripts/NSRAuditCoverage.py
```

Focused compilation passed.  The declaration's printed trusted axioms are
`propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` or custom axiom
is used.  The module is registered in `lakefile.lean`.
