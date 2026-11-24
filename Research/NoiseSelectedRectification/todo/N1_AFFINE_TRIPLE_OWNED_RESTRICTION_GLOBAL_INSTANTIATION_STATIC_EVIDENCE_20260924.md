# N1 triple owned-restriction global instantiation: static evidence

## Scope and status

Second-stage N1/G2 only.  Lean draft:

`Research/NoiseSelectedRectification/N1AffineTripleOwnedRestrictionGlobalInstantiation20260924.lean`

Status: **focused replay passed and registered**.  Root repaired dependent-if
transport with an explicit proposition-level equality cast and replayed the
module with `lake env lean`.  It passes with only `propext`,
`Classical.choice`, and `Quot.sound`.

## Total view family

`affineCoreTubeTotalCOVData` is defined on every encoded pair index.

- Active indices use the literal `activeAffineCoreTubeCOVData` obtained from
  the countable triple tube.
- Inactive indices use one fixed child-zero COV view chosen from
  `exists_affineAlignedFirstNormalTubeCell`.

The inactive choice is harmless: its owned cell is proved empty.  The draft
proves every owned cell is contained in its total view cell, using the
literal active containment in the active branch and `∅ ⊆ default.cell` in the
inactive branch.

## Termwise COV

`HasAffineCoreTubeActiveCOV` requests all-child measurable COV only for the
literal active views.  It requests nothing from the default view.

`affineCoreTubeTotal_termwise_ownedRestriction_COV` proves the exact tagged
termwise pushforward.  Active terms use the registered restriction-stable
COV.  Inactive terms reduce definitionally to `map _ 0 = 0` on both sides.
Thus the former full-cell `hcell` premise is completely absent.

## Finiteness and positivity boundary

The owned cells are already measurable and pairwise disjoint.  Their ambient
Gaussian budgets therefore have finite `tsum` by the registered direct
Gaussian majorant theorem.

`correctedExplicitRestriction_le_gaussianPriorCellBudget` proves directly
that each owned corrected mass is bounded by the Gaussian-prior budget of
that same owned cell whenever `epsilon > 0`.  Hence the pointwise
`HasAffineCoreTubeOwnedGaussianBudget` is discharged automatically and the
draft proves `tsum_affineCoreTubeOwnedCorrected_ne_top` by
`ENNReal.tsum_le_tsum`.

Positivity remains an explicit existential premise.  This is necessary at
the current interface: the ownership construction alone permits every
candidate to be empty, and normalization of the zero measure is not a
probability law.  A later producer may discharge positivity by identifying
the least active encoded triple and proving positive corrected mass on its
unchanged open cell.

## Global result

`affineCoreTube_ownedRestriction_global_COV` applies the countable piecewise
package to the concrete triple family.  Under positive noise, active-view
COV, a measurable fallback, and one positive owned component, it
proves probability normalization for both the summed owned corrected source
and the summed tagged restricted-live target.  The underlying package also
supplies mutual singularity and the normalized piecewise pushforward; the
draft's public conclusion currently exports the two probability laws.
