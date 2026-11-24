# N2 certified `G_q` coefficient conservation (2026-09-27)

**State:** passed for the F-side coefficient identity; global evidence mass conservation remains open.

## Lean-facing atom

For an `NSRSFibreSkeleton data`, clean-stratum compatibility `hclean`, a
certified radius anchored allocation `A`, a stratum dimension map and an
integer `q`, define the cell coefficient as the existing
`allocatedGqCharge q data hclean stratumDim A i`. The theorem in
`N2CertifiedGqCoefficientConservation20260927.lean` proves

```text
∑' i, allocatedGqCharge q data hclean stratumDim A i
  = ∑' alpha, closedGridIntrinsicGqStratumMass q data hclean.1 stratumDim alpha.
```

Under the literal `HasClosedGridIntrinsicGqBudget` condition, the real
coefficients `((allocatedGqCharge ... i).toReal)` have `HasSum` equal to the
real value of that same global mass. This is the coefficient premise needed
by `N2MassConservationFiniteHeadTail20260927`, with no new atlas budget. The
file also has a typed conditional finite-head theorem that applies those
two analytic limits once supplied.

## Predecessors and proof skeleton

1. `N1CertifiedRadiusAnchoredAllocation20260925` supplies the exact
   certified allocation, including pairwise disjoint ambient cells covering
   the zero fibre.
2. `N2CertifiedAllocationImageOwnedAssembly20260925` proves that the
   certified slice images assemble the zero fibre as a disjoint measurable
   union. Each image is exactly `A.anchored.ambientCell i ∩ data.zeroFibre`.
3. Apply the measure reassembly theorem to the *existing* intrinsic `G_q`
   measure. This identifies the sum of exact cell charges with its mass on
   the zero fibre.
4. Every constituent closed-grid measure is restricted to its literal
   stratum. Each stratum lies in `data.zeroFibre`, so the zero-fibre mass is
   the full sum of the literal stratum masses.
5. Finite global mass converts the `ℝ≥0∞` identity to a real `HasSum` using
   `ENNReal.summable_toReal` and `ENNReal.tsum_toReal_eq`.

## Failure gate and remaining predecessor

Removing zero-fibre coverage or pairwise disjointness invalidates exact
conservation: an omitted positive-charge slice loses mass, while overlapping
positive-charge cells count it twice. If the intrinsic budget is infinite,
the real `toReal` coefficient identity is not licensed.

The theorem concerns the F-side `G_q` measure only. To use the finite-head
mass-conservation theorem for the **actual full evidence**, one still needs
two independent analytic identifications on this exact allocation:

```text
Tendsto fullEvidence (𝓝[>] 0) (𝓝 GqTotal.toReal)
∀ i, Tendsto actualCellEvidence_i (𝓝[>] 0)
  (𝓝 (allocatedGqCharge ... i).toReal).
```

Neither follows from coefficient bookkeeping. In particular, the current
`G_q` is a budget integrand and no existing generic theorem identifies it
with the Gaussian normal-integral coefficient of the actual evidence.

## Verification

`lake env lean Research/NoiseSelectedRectification/N2CertifiedGqCoefficientConservation20260927.lean`
passed. All five `#print axioms` outputs contain only `propext`,
`Classical.choice`, and `Quot.sound`.
