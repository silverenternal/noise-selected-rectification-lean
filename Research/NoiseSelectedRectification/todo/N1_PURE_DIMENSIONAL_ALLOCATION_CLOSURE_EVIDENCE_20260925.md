# N1 pure-dimensional allocation closure evidence

The checked module
`N1PureDimensionalAllocationClosure20260925.lean` proves the literal
cell-level handoff

```text
finiteNoiseCellMass ≤
  (5^ambientDim · exp 2 · 3^normalRank · prior.normalizingConstant
   · (2π)^(normalRank/2)) · exactZeroSlicePrincipalCharge.
```

The proof composes the M-free relative Gram caller, the canonical
forward/frozen Gram comparison, exact finite-dimensional Gaussian integration,
and the restricted tangent-cell lintegral middleware.  Its hypotheses retain
the measurable tangent cell, finite pivot, energy-safe strengthened rectangle,
owner-stratum membership, and `HasZeroFibreStratumDimensions` explicitly.

Validation on 2026-09-25:

```text
lake build Research.NoiseSelectedRectification.N1PureDimensionalAllocationClosure20260925
lake env lean scripts/NSRTrustedBoundary.lean
```

Both commands pass.  The trusted-boundary replay reports 18,082 VPSP
declarations and only `propext`, `Classical.choice`, and `Quot.sound` for the
new declarations.  The same module also proves the certified-allocation
instance `certifiedFiniteNoiseMass_le_pureDimensionalRankFactor` and the
conditional rank-reassembled budget theorem
`tsum_certifiedFiniteNoiseMass_le_pureDimensionalGlobalBudget`.  These consume
the existing exact-owned-cell and energy-safe allocation structures literally;
they do not construct such an allocation or discharge its hypotheses.  The
same file now proves `exists_jointAllocation_pureDimensionalGlobalBudget` by
calling the existing joint energy-safe allocation constructor.  Its only
remaining explicit inputs are `HasLocalStratumOwnership`, nonempty zero fibre,
and the zero-fibre stratum-dimension compatibility.

With the existing finite closed-grid budget assumption, the same file also
proves `exists_jointAllocation_pureDimensionalFiniteNoise_ne_top`, giving a
genuine `tsum ... ≠ ∞` finite-noise integrability endpoint.
