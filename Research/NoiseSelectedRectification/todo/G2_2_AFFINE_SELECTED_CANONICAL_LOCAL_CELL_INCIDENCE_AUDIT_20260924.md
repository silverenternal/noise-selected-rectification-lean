# G2-2 affine selected-square/canonical-local-cell incidence audit (2026-09-24)

## Checked theorem

`G2_2AffineSelectedCanonicalLocalCellIncidence20260924.
exists_affineSelected_coordinateSquare_in_canonicalLocalCOVSource` proves a
fixed-centre incidence statement. The returned `r`, `c`, and certificate have
the exact type

```lean
IsCanonicalOwnedCOVCell affineSheetNSRSSkeleton
  affineSheetNSRSSkeleton_hasCleanStratumCompatibility () q r c
```

and the same literal global-coordinate square pulls back into both
`localCOVCellSource (q : Plane) r` and the selected source of
`rankSelectedOrthogonalProductChart ... q`.

## Exact improvement

The earlier selected-square module had only selected-source containment; the
fixed-local-COV module had only a source ball. This theorem joins those facts
at one fixed centre and one common radius. Thus the prior statement that this
local raw square lacked *any* selected-source/canonical-local-source
incidence is superseded by this scoped theorem.

## Still-missing typed interfaces

The raw square remains a `Set (ℝ × ℝ)` transported by the explicit global
coordinate. The downstream canonical consumer requires a
`canonicalOwnedCoordinateSubcell` in centre-dependent derivative normal and
tangent spaces, a cylindrical identity/containment, an appropriate
normal×tangent product-measure transport, pointwise live-density equality,
and a literal allocated `sliceCharge` bound. None occurs in the conclusion.

The cell here is a local `IsCanonicalOwnedCOVCell`, not a least-index
allocated physical child. In particular, this theorem does not choose an
allocation index or establish disjointification, footprint equality,
physical charge transport, tail, coarea, NSR-S, posterior, PDE, or OU result.

## Disposition

**Passed locally:** selected square → same-centre canonical local COV source
incidence.

**Blocked globally:** raw square → derivative-kernel footprint / measure /
live-density / allocated-`sliceCharge` bridge.
