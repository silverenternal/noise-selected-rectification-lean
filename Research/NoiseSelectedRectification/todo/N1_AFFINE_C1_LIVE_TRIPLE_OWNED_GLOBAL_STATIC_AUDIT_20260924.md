# N1 affine C1/live triple owned global bridge — static audit (2026-09-24)

## Scope and literal-family rule

This is second-stage affine/noncompact work. All candidates, active COV views,
owned cells and restricted measures come from the refine-before-Lindelof
family in `N1AffineCountableC1LiveCoreTubeCover20260924.lean`.

The older pre-refinement `affineCoreTubeTripleCandidate` and
`activeAffineCoreTubeCOVData` do not occur in the new declarations.

## Closed chain

1. `affineC1LiveCoreTubePairCandidate` losslessly encodes the refined triple.
2. `affineC1LiveCoreTubeOwnedCell` applies least-index ownership to exactly
   those candidates.
3. `activeAffineC1LiveCoreTubeCOVData_cell_eq_candidate` proves literal cell
   equality at every active triple.
4. `affineC1LiveCoreTubeTotal_termwise_ownedRestriction_COV` uses the exact
   active COV already produced before Lindelof and the generic measurable
   restriction theorem.
5. Gaussian domination of the same pairwise-disjoint owned cells gives
   `tsum_affineC1LiveCoreTubeOwnedCorrected_ne_top`.
6. `affineC1LiveCoreTube_ownedRestriction_global_COV` gives both normalized
   source and live-target probability measures. The only retained external
   nondegeneracy premise is existence of a positive owned component.

## Evidence status

Focused replay passed on 2026-09-24:

```text
lake env lean Research/NoiseSelectedRectification/N1AffineC1LiveTripleOwnedGlobalInstantiation20260924.lean
```

The three printed declarations depend only on:

```text
propext
Classical.choice
Quot.sound
```

There are no `sorry`, `admit`, or new axioms in the source. Aggregate build,
trusted-boundary registration and coverage replay remain root tasks.
