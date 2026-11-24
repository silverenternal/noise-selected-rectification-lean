# G2-2 affine retained-radius area certificate blueprint (2026-09-24)

## Goal

Reconnect the unconditional affine local area theorem to the exact selected
base footprint used by `AffineSameCrossImageAreaCertificate`.

For an existing continuous anchored allocation `A` and index `i`:

1. retain a positive radius at the literal centre `A...center i` together
   with the local `volume = H¹(image)` theorem;
2. reduce footprint containment to containment of the same physical cell's
   image under the exact Euclidean selected chart;
3. combine footprint measurability, same `(i,k)` cross-cell incidence, and
   this containment into an actual `AffineSameCrossImageAreaCertificate`.

## Atomic proof chain

* Reinterpret the anchored centre as `affineSheetPlaneStratum ()` without
  changing its ambient value.
* Apply `exists_local_affineActualZeroSlice_volume_eq_H1` and store the
  returned radius and subcell theorem in
  `AffineAnchoredCertifiedAreaWindow A i`.
* If

  ```text
  euclideanRankSelectedProductChart ... '' cell ⊆ closedBall p0 W.radius,
  ```

  then a footprint point `t` gives the exact raw coordinate `(p0.fst,t)` in
  `canonicalOwnedCoordinateSubcell ... cell`.
* Transport this coordinate by `WithLp.toLp`; exact coordinate-subcell
  identification places it in the selected chart image.
* `WithLp.dist_snd_le` then proves
  `t ∈ closedBall p0.snd W.radius`.
* Restrict the retained area formula to every measurable subcell of the
  footprint and fill all fields of `AffineSameCrossImageAreaCertificate`.

## Failure gate

The current allocation stores no radius and no relation between an arbitrary
later `cell` and a local coordinate ball.  Continuity of `actualZeroSlice`,
tangent-cell membership, or same-child incidence cannot manufacture the
missing selected-chart image containment.  The theorem must keep that exact
containment visible unless the selected-cell producer is redesigned to retain
it.

