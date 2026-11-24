# N2 fixed-slice COV/Hausdorff transport boundary (2026-09-26)

## Scope

This audit isolates the strongest fixed-slice facts that are available for the
literal promoted allocation and checks whether they can discharge
`N2_DISJOINTIFICATION_TO_COV_IMAGE` or `N2_EPSILON_PHYSICAL_TRANSPORT`.
It concerns the second-stage promoted allocation only.  Affine calibration
files are not used as a generic replacement.

## Facts that are kernel-checked

For every promoted index `n`, the following are available.

* `measurableSet_nearLevelCanonicalAllocatedStratumSlice` and
  `pairwiseDisjoint_nearLevelCanonicalAllocatedStratumSlice` give a Borel,
  pairwise-disjoint family after restricting the ambient cell to the literal
  zero fibre.
* `canonicalOwnedPhysicalBase_nearLevelCanonicalAllocatedStratumSlice_eq_self`
  identifies this restriction with the labelled slice itself.
* `measurableSet_nearLevelCanonicalAllocatedCell_chart_image` and
  `integralOn_nearLevelCanonicalAllocatedStratumSlice_chart_image_eq_integralOn_actualDerivative`
  give an ambient square-COV identity on the selected subcell.  The measure on
  this identity is ambient Lebesgue/volume and the determinant is the ambient
  chart determinant.
* `tsum_nearLevelCanonicalAllocatedStratumSlice_gq_lintegral_le_owner_tsum`
  gives the intrinsic `G_q` budget for the *labelled zero-fibre slices* using
  Euclidean Hausdorff measure, without label injectivity or a fibre-cardinality
  bound.

These facts are compatible but are statements about two different measures:
the square-COV identity integrates on an ambient set, whereas the `G_q`
budget integrates on the zero-fibre slice with a fixed Hausdorff dimension.

## Exact missing transport

To feed the epsilon-dependent physical `Spec`, one still needs, for each
`n` and `epsilon`, a measurable density `g epsilon` on the Hausdorff slice and
an equality or inequality of the form

```text
∫⁻ x in (allocatedCell n ∩ zeroFibre), g epsilon x ∂H^k
  ≤ profileScale epsilon * ownerMass n.
```

The existing ambient square-COV theorem cannot supply this: it only provides
an ambient determinant integral over the allocated cell and gives no coarea
disintegration, zero-fibre Jacobian, or identification of the ambient cell
with an inverse-chart image in the `H^k` space.  The physical-base incidence
theorem gives set membership and measurability, but deliberately supplies no
Hausdorff area identity.  The existing `G_q` inequality is an intrinsic
slice budget and has no theorem comparing its density with the
epsilon-dependent `physicalWeight/profileScale` density.

Later scope refinement: the repository also proves a generic nonlinear
Hausdorff area/weighted pushforward theorem on the **actual selected
zero-normal section** (`N2SelectedCellGlobalZeroNormalArea20260926` and
`N2SelectedZeroSectionWeightedGqBudget20260926`). That theorem closes the
intrinsic fixed-slice area step, and an explicit F-side derivative bound now
gives its finite weighted zero-section tail. It does not change this audit's
off-fibre, epsilon-dependent physical transport gap.

Further progress: `N2GaussianTangentTranslationEnvelope20260926` proves the
per-cell **whole-image** epsilon-uniform separable Gaussian inverse-COV
bound and integrates it to a rank-power physical cell estimate. The residual
gap identified by this audit is the **countable budget**: its explicit
centre/determinant coefficient is not proved summable or comparable to the
same allocation's intrinsic owner `G_q` charge. Earlier statements in this
file saying there is no per-cell epsilon-dependent comparison should be read
as superseded by this refinement.

Consequently no theorem in the current API eliminates the transport premise.
In particular, replacing the ambient determinant by `normalGramFactor`, or
replacing the source Gaussian measure by `H^k`, would introduce an unproved
coarea/Jacobian assertion.

## Independent obstruction check

`N2DisjointificationImageObstruction20260926.lean` proves an axiom-free
finite countermodel: for a non-injective chart, image and
`disjointifyCover` do not commute.  `P2NSRSAllocatedPieceActualZeroSliceObstruction.lean`
proves that a least-index ambient cell containing a nonzero-normal point cannot
equal an image of any map whose range lies in the zero fibre.  Thus source
disjointification plus square-COV cannot imply the required physical image
certificate.

## Reproduction

```sh
lake env lean Research/NoiseSelectedRectification/N2NearLevelCanonicalSubcellCOVAssembly20260926.lean
lake env lean Research/NoiseSelectedRectification/N2NearLevelCanonicalStratumSlicePhysicalBase20260926.lean
lake env lean Research/NoiseSelectedRectification/N2DisjointificationImageObstruction20260926.lean
lake env lean Research/NoiseSelectedRectification/P2NSRSAllocatedPieceActualZeroSliceObstruction.lean
lake env lean Research/NoiseSelectedRectification/N2DisjointOwnerFiberGqMeasureBridge20260926.lean
```

All commands pass in the current environment.  The result is an exact
transport obstruction, rather than a failed proof search; the two N2 items
remain `blocked` until a fixed-slice coarea/Jacobian theorem and a literal
allocated-cell image certificate are supplied.
