# N2 inverse-chart image ratio assembly evidence (2026-09-25)

## Lean artifact

`N2InverseChartImageRatioAssembly20260925.lean` proves
`VPSP.N2InverseChartImageRatioAssembly20260925.tendsto_inverseChartImage_ratio_of_source_remainder`.

## What is proved

Let `chart : OpenPartialHomeomorph X Y`, `Xi : Y → X`, and a measurable
source cell `cell ⊆ chart.source`.  If `Xi q = chart.symm q` for every
`q ∈ chart '' cell`, then the physical inverse-chart image is exactly the
source cell:

```text
Xi '' (chart '' cell) = cell.
```

The theorem then consumes explicit source-side numerator/denominator
remainder decompositions, full-set rescaled limits, remainder limits, an
eventually nonzero scale, and a nonzero limiting denominator, and concludes
the normalized ratio limit over the physical inverse-chart image.  The proof
is a literal rewrite through the exact inverse-image equality followed by the
kernel-checked N3 ratio middleware.

## Scope boundary

This is a conditional chart-image/source-subcell assembly theorem.  It does
not prove that the current disjointified global allocation has the required
inverse-agreement field, nor does it supply the source-side remainder estimates,
normal transport, or the common physical `G_q` budget.  Consequently N2 and
N3 remain `in_progress`; the existing disjointification-to-COV-image blocker
is not silently discharged.

## Validation

```text
lake env lean Research/NoiseSelectedRectification/N2InverseChartImageRatioAssembly20260925.lean
```

passed.  The declaration reports only `propext`, `Classical.choice`, and
`Quot.sound`.

The aggregate replay also passed after registration:

```text
lake build                  # 10,139 jobs
lake env lean scripts/NSRTrustedBoundary.lean
                            # 18,248 VPSP declarations
```

Coverage audit after registration:

```text
python3 scripts/NSRAuditCoverage.py --output todo/coverage_snapshot_20260925_after_inverse_chart_ratio.json
# 612 cited Lean sources, 1489 import-closure sources, 0 missing, 0 uncovered
```
