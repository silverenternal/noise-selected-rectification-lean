# Evidence: affine live-selected tail majorant

Implementation:

`Research/NoiseSelectedRectification/N1AffineLiveSelectedTailMajorant20260924.lean`

Endpoints:

1. `exists_liveSelectedCellUpperMajorant` packages the literal one-cell
   compact sandwich;
2. `affineLiveSelectedTotalMass_le_chosenUpper_mul_raw` exposes its exact
   weighted raw-mass majorant;
3. `tsum_affineGaussianPriorCellBudget_ne_top` proves the direct disjoint-cell
   majorant summable from global Gaussian integrability;
4. `affineLiveSelectedTotalMass_le_gaussianPriorCellBudget` bounds the live
   mass on the unchanged cell without using the correction;
5. `affineLiveSelectedGaussianMajorantSpec` and
   `tsum_affineLiveSelectedTotalMass_ne_top` give the explicit finite live
   tsum, while `exists_finset_affineLiveSelectedTotalMass_gaussian_tail_lt`
   gives uniform live-tail decay for a fixed disjoint aligned-cell family;
6. `affineLiveSelectedIntrinsicMajorantSpec` composes the two missing literal
   comparisons with the proved affine intrinsic pair budget;
7. `exists_finset_affineLiveSelectedTotalMass_tail_lt` gives uniform
   finite-head live-tail decay on `0 < epsilon < 1`.

Focused verification entry:

```text
Research.NoiseSelectedRectification.N1AffineLiveSelectedTailMajorant20260924
```

Root serialized verification:

```text
lake env lean Research/NoiseSelectedRectification/N1AffineLiveSelectedTailMajorant20260924.lean
```

The command completed with exit code zero.  All nine printed endpoints use
only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx`, project
axiom, `sorry`, or `admit` is present.  Status: `passed_scoped; registered`.

The registered `FlowAArchitectureProofs` build completed with 10,019 jobs.
The trusted source check passed, and the transitive trusted boundary checked
16,634 VPSP declarations with only the same three standard foundations.
