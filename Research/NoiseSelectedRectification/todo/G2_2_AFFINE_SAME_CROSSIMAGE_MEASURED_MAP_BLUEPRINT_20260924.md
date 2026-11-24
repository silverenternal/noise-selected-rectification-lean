# G2-2 affine same-cross-image measured-map blueprint (2026-09-24)

## Human statement

Fix the literal affine allocation `A` and indices `(i,k)`.  Put

* `x := A.allocation.anchored.center i`;
* `F := canonicalOwnedBaseFootprint ... x cell`, a set in the derivative-kernel subtype at `x`;
* `J := affineJointCell A (affineCanonicalChild hnonescape hne) i k`, a set in that same subtype;
* `I := affineJointImage A hnonescape hne (i,k)`, a set in the ambient plane.

The current API does not relate the independently supplied ambient `cell` to
`J`.  The smallest honest interface is therefore the same-object incidence
premise `F ⊆ J`.  If `F` is Borel (as supplied by the existing owned-cell
certificate API), the literal map `actualZeroSlice ... x` is a.e. measurable
for `volume.restrict F`, and its image of `F` is contained in the literal
ambient cross-image `I`.

## Exact Lean-facing types and hypotheses

The source and target maps, measures, and indices are kept literal:

* source type:
  `(fderiv ℝ (derivativeRangeResidual ... x) x).toLinearMap.ker`;
* map: `actualZeroSlice affineSheetNSRSSkeleton ... (x : Plane)`;
* source set: `canonicalOwnedBaseFootprint ... (x : Plane) cell`;
* target set: `affineJointImage A hnonescape hne (i,k)`;
* incidence premise: the source set is contained in the exact
  `affineJointCell A ... i k` used to define that target set.

No whole-fibre set, different child, chosen child, or changed centre is used.

## Atomic proof skeleton

1. `affineJointCell ... i k ⊆ A.allocation.anchored.tangentCell i` by its
   definition as an intersection.
2. Restrict `A.continuousOn_actualZeroSlice i` along
   `F ⊆ J ⊆ tangentCell i`; Borelness of `F` gives `AEMeasurable` for
   the exact source measure `volume.restrict F`.
3. Apply image monotonicity to `F ⊆ J`.
4. Unfold only `affineJointImage`; its right side is exactly the image of the
   same `J` by the same `actualZeroSlice` map.
5. If the exact pushed-forward restricted volume is dominated by ambient
   `H¹.restrict I`, evaluate both measures on `univ` to obtain the downstream
   area premise `volume F ≤ H¹ I`.

## Dependency and status

Predecessors:

* `G1_2AffineContinuousJointRefinementInterface20260924`;
* `G1_2AffineJointCanonicalChildBridge20260924`;
* `G1_2AffineCrossIndexedOneTimeImageReassembly20260924`;
* `G2_2AffineBaseFootprintAreaChargeMiddleware20260924` (consumer exposing
  the missing area premise).

This atom proves measurable-map/incidence middleware and reduces the area
comparison to an exact measure-map domination.  It does not prove

`volume F ≤ euclideanHausdorffMeasure 1 I`.

without that domination.  The remaining geometry needs (a) construction of
the incidence `F ⊆ J` from retained local-cell data and (b) the exact
one-dimensional area/Jacobian comparison for `actualZeroSlice` on `F`, which
would establish the measure-map domination.

## Falsification / retirement gate

An unconditional statement omitting `F ⊆ J` must be retired: `cell` and
`x` in the existing area middleware are caller supplied and do not occur in
the definition of `affineJointImage A ... (i,k)`.  Continuity of the slice and
whole-zero-fibre reassembly cannot manufacture same-child membership.  The
atom is promoted only if a focused kernel build and axiom audit pass.
