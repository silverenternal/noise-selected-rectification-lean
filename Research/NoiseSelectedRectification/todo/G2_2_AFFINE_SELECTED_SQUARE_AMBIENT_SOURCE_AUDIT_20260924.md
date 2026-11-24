# G2-2 selected-square ambient-source semantic audit (2026-09-24)

## Checked conclusion

`G2_2AffineSelectedSquareAmbientSource20260924.exists_affineSelected_ambientSquare_source_rawMass` proves, separately for each fixed affine-sheet centre, existence of a positive literal global-coordinate square whose **ambient pullback** is contained in that centre's actual selected strict-IFT source. It also proves equality between frozen product mass and ambient raw-density mass for that exact square.

## Typed boundary

The containment target is

```lean
(rankSelectedOrthogonalProductChart affineSheetPlaneForward ... (q : Plane)).source
```

whereas canonical downstream charge consumers require a supplied `IsCanonicalOwnedCOVCell`, containment in `localCOVCellSource`, a `canonicalOwnedCoordinateSubcell` in centre-dependent derivative-kernel/tangent spaces, and a bound involving literal `sliceCharge`. The theorem has no terms of those types. Its measure equality uses `(volume : Measure ℝ).prod volume` and ambient `volume`; it does not construct an RN/Jacobian transport to a caller-provided normal×tangent product measure.

## Minimal re-entry input

A canonical-tail application must provide for the *same* selected square: (1) an incidence/map into one actual canonical derivative-kernel footprint, (2) source/cylinder containment, (3) product-measure transport with its Jacobian, (4) live-density equality if frozen density is used, and (5) domination by that same canonical label's `sliceCharge`. None follows from the local selected-source containment or the raw mass equality.

## Disposition

**Passed:** local selected-source/raw-square middleware.

**Blocked:** raw/selected square → canonical footprint/charge transport. The existing raw/canonical typed audit remains applicable, now with the stronger fact that the raw square is locally in the actual selected source.
