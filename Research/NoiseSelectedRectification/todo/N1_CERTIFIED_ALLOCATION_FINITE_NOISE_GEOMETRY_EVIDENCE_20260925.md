# N1 certified-allocation finite-noise geometry evidence (second stage)

Scope: second-stage N1/G2 only. QTDS, the rejected/transferred JMAA work,
R4, and R7 are not inputs and do not count toward this result.

## Lean artifact

`N1CertifiedAllocationFiniteNoiseGeometry20260925.lean`

The module adds the minimal retained allocation interface:

- `HasStrengthenedFiniteNoiseCells` stores centre ownership, a valid finite
  pivot, and strengthened inverse-rectangle geometry at the allocation's
  literal retained radius.
- `actualZeroSlice_mem_owner_of_exactCells` recovers owner-stratum membership
  directly from the exact slice-image equality, with no new cover.
- `hasSameAllocationFiniteNoiseCellBound_of_strengthened` instantiates the
  existing `HasSameAllocationFiniteNoiseCellBound` consumer once one finite
  uniform factor is available.

The tangent-dependent factor is reduced to an explicit centre-only bound:

- `integratedFiniteNoiseFactor_le_centreBound` uses derivative oscillation on
  the strengthened ball, the operator norm of the canonical restriction,
  and `finrank(canonicalNormalSpace) ≤ d`.
- `uniformIntegratedFiniteNoiseFactor_of_centreBound` shows that a uniform
  bound for the countable centre sequence is sufficient.
- `no_finite_uniform_bound_for_natCast` formally records the exact logical
  obstruction: pointwise finiteness of countably many constants alone does
  not produce a finite uniform constant.

The module therefore also supplies the minimal promoted-density alternative:

- `allocatedPromotedFiniteNoiseCharge` multiplies each literal principal
  cell by its explicit centre factor.
- `certifiedFiniteNoiseMass_le_promotedCharge` bounds the same cell's
  finite-noise mass without a global supremum.
- `allocatedPromotedFiniteNoiseCharge_le_weightedGqCharge` charges it to the
  correspondingly weighted same-cell `G_q` mass.
- `tsum_certifiedFiniteNoiseMass_ne_top_of_weightedGq` proves global
  finiteness from the explicitly stronger weighted-`G_q` sum.

This does **not** claim that the original unweighted intrinsic `G_q` budget
implies the weighted budget. The exact remaining constructor task is to
select the allocation radii simultaneously with the strengthened rectangle
geometry. The exact remaining analytic alternative is either a finite
uniform bound for the centre sequence or a proof that the weighted promoted
`G_q` sum follows from a strengthened intrinsic hypothesis.

## Focused verification

```bash
lake env lean Research/NoiseSelectedRectification/N1CertifiedAllocationFiniteNoiseGeometry20260925.lean
```

Result: exit code `0`. Printed theorem boundaries use only
`[propext, Classical.choice, Quot.sound]`; there is no `sorryAx`.
