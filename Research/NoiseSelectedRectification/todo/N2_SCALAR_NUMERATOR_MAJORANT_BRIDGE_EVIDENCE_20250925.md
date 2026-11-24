# N2 scalar numerator majorant bridge (2026-09-25)

Status: **passed as an adapter theorem; generic geometric instantiation remains open**.

The new module `P2NSRSScalarNumeratorMajorantBridge20250925.lean` proves
`actualCountableNumerator_tendsto_of_spec_restricted_cells`.

Given a `P2NSRSPhysicalMajorant.Spec`, a noise-dependent family of subcells
`E ε i ⊆ P.cell i`, literal per-cell scalar limits, vanishing literal
complement, and exact `ActualCountableReassembly`, it defines

```
M i = (∫⁻ x, P.majorant i x ∂μ.restrict (P.cell i)).toReal
```

and proves `Summable M` from the single ENNReal budget, bounds every normalized
subcell integral by `M i` using the same-cell `P.dominates` hypothesis and
restriction monotonicity, then applies
`P1ActualPosteriorAssembly.actualCountableNumerator_tendsto`.

This does not construct physical cells, local small-noise limits, a
Hausdorff/coarea bridge, or an NSR-S `Spec`; those remain caller obligations.
It is therefore N2 middleware, not completion of common physical `G_q`
domination.

Validation:

```text
lake build Research.NoiseSelectedRectification.P2NSRSScalarNumeratorMajorantBridge20250925
# Build completed successfully (8713 jobs)
# no sorryAx; only propext, Classical.choice, Quot.sound
```

## Exact allocation audit

The scalar `ActualCountableReassembly` premise is already produced for the
literal promoted allocation by
`P2NSRSPromotedComplementTail.integral_test_mul_residualGaussianLikelihood_eq_tsum_promotedAllocatedCells_add_complement`.
Its full term, chart terms, and complement are the same physical integrals, so
no separate numerator-only partition is needed.  The ENNReal summability field
of `Spec` likewise automatically supplies the `toReal` majorant summability
used by the adapter.

The remaining `Spec.dominates` field cannot be inferred for the unrescaled
physical Gaussian likelihood.  The kernel-checked obstruction
`P2GaussianPhysicalEnvelopeObstruction.no_physical_spec_cell_near_quadratic_peak`
proves that a fixed physical cell containing a one-sided neighbourhood of a
regular quadratic maximum admits no finite common pointwise majorant over
small rational noise levels.  Therefore the adapter must be instantiated only
with a genuinely rescaled/normal-coordinate density (or with a separately
proved cell-integral majorant); the exact allocation identity does not remove
this obstruction.
