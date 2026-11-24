# N1 certified-allocation finite-noise reassembly evidence (2026-09-25)

## Scope

This is second-stage `N1/G2` work only.  It does not use QTDS, the former
JMAA submission, R4, or R7 as current progress.

## Kernel-checked artifact

`N1CertifiedAllocationFiniteNoiseReassembly20260925.lean` introduces the
global countable consumer on the literal cells of
`CertifiedRadiusAnchoredSliceAllocation`.

The following results compile:

- `tsum_allocatedGqCharge_le_globalBudget`: restrictions of the single
  intrinsic `G_q` measure to the allocation's pairwise-disjoint ambient
  zero-fibre cells sum to at most the one promoted global budget;
- `tsum_allocatedPrincipalCharge_le_globalBudget`: exact tangent-cell
  principal charges inherit that global bound once the local weighted-area
  producer bounds each charge by the intrinsic measure of the same literal
  ambient cell;
- `tsum_finiteNoiseMass_le_globalBudget`: a uniform same-cell finite-noise
  comparison reassembles to a global majorant;
- `tsum_finiteNoiseMass_ne_top`: a finite comparison factor and the existing
  `HasClosedGridIntrinsicGqBudget` make the global countable majorant finite.
- `summable_finiteNoiseMass_toNNReal`: the resulting literal cell-mass
  sequence is summable as an ordinary nonnegative real sequence, which is the
  form needed by the later countable dominated-convergence step.

Verification command:

```bash
lake env lean \
  Research/NoiseSelectedRectification/N1CertifiedAllocationFiniteNoiseReassembly20260925.lean
```

The command exits successfully.  All five printed declarations depend only
on `propext`, `Classical.choice`, and `Quot.sound`; none depends on `sorryAx`.

## Exact remaining local producer

The consumer deliberately requires a localized bound

```text
allocatedPrincipalCharge i <= allocatedGqCharge i
```

on the exact tangent and ambient cells of the same certified allocation.
The older theorem bounding every cell by the full owner-stratum mass is not
enough for reassembly, because multiple cells can have the same owner and
would count that stratum repeatedly.

The current complete pointwise finite-noise estimate in
`N1GenericRelativeNormalMultiplierClosure20260925.lean` also has a factor
`Crel * D`, where `Crel` depends on the centre and `D` includes live
zero-slice derivative data.  A valid local integration producer must either
absorb those literal factors into the promoted `G_q` density on the same
cell, or prove a single finite uniform factor.  Neither consequence is
claimed by this module.

Thus the global sum/integral bookkeeping is closed conditionally and the
remaining obstruction is now entirely local and typed; there is no extra
chart envelope or repeated stratum budget in the global step.
