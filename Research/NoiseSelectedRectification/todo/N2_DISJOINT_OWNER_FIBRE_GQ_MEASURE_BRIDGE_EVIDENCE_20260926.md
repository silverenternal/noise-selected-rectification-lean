# N2 disjoint owner-fibre weighted G_q bridge (2026-09-26)

## Status

Implemented and kernel-checked as a caller-facing adapter. This is a
conditional physical allocation theorem; it does not manufacture any missing
NSR geometric certificate.

## Lean artifact

`Research/NoiseSelectedRectification/N2DisjointOwnerFiberGqMeasureBridge20260926.lean`

The theorems
`VPSP.N2DisjointOwnerFiberGqMeasureBridge20260926.tsum_lintegral_fiber_le_owner_gq_mass`,
`...tsum_nearLevelCanonicalAllocatedStratumSlice_gq_lintegral_le_owner_mass`, and
`...tsum_nearLevelCanonicalAllocatedStratumSlice_gq_lintegral_le_owner_tsum`
instantiates the repeated-label measure budget from
`N2DisjointOwnerFiberMeasureBudget20260926` with the genuine weighted measure

```text
μ = (Measure.euclideanHausdorffMeasure k).withDensity
      (fun x => ENNReal.ofReal
        (closedGridDerivedIntrinsicGqIntegrand q data hC2 x)).
```

The NSR caller theorem supplies the actual promoted labelled zero slices, using their existing Borelness, pairwise disjointness, and slice ⊆ owner-stratum facts. Under an explicit common Hausdorff-dimension certificate
`hdim : ∀ alpha, stratumDim alpha = k`, and caller-supplied certificates

- `hmeas : ∀ n, MeasurableSet (cell n)`,
- pairwise disjoint cells `hdisj`,
- `hsub : ∀ n, cell n ⊆ data.stratum (label n)`,

it proves, for every owner `alpha`,

```text
∑' b : label ⁻¹' {alpha},
  ∫⁻ x in cell b, ENNReal.ofReal (G_q x) ∂H^k
≤ closedGridIntrinsicGqStratumMass ... stratumDim alpha.
```

The proof uses `Measure.withDensity` and `withDensity_apply`; it is not a
claim that `G_q` itself is a measure. Repeated labels are allowed and neither
label injectivity nor finite fibre cardinality appears.

## Boundary / remaining obligation

This closes the type-level common weighted-measure adapter that the earlier
measure-budget evidence identified as missing. It does **not** prove that the
current `nearLevelCanonicalAllocatedStratumSlice` family supplies all three
caller certificates (`hmeas`, `hdisj`, `hsub`) for an arbitrary physical
allocation, nor does it supply off-fibre likelihood transport or the global
physical `Spec`. The NSR owner-region containment and common-dimension
certificate remain explicit inputs to any concrete use. The caller theorem now discharges owner containment, measurability, and disjointness for the canonical NSR zero slices; it still does not derive a global sum over owners, off-fibre likelihood transport, or the physical `Spec`.

## Verification

- `lake env lean Research/NoiseSelectedRectification/N2DisjointOwnerFiberGqMeasureBridge20260926.lean`
  passes with no `sorryAx` in the theorem's printed dependency list.
- The file is registered in `lakefile.lean` and
  `scripts/NSRTrustedBoundary.lean`.
