# G2-2 affine selected-square canonical RN/product semantic audit (2026-09-24)

`G2_2AffineSelectedSquareCanonicalRNProduct20260924` proves the exact
measure statement

```lean
Measure.map T ((volume.restrict C).withDensity J) =
  ((volume : Measure (SourceNormal data q)).prod volume).restrict footprint
```

where `C = e ⁻¹' (chart '' cell)`, `T w = WithLp.ofLp (e w)`, `footprint` is
`canonicalOwnedCoordinateSubcell data hclean q cell`, and `J` is the inverse
linear-product Haar factor of the actual frozen rank-selected derivative.
The cell is the same selected/canonical local square, rather than a raw
rectangle substituted for it.  The final target replacement is valid because
this `T` is surjective and the preimage identity is already registered.

This closes the **reference-measure** part of the earlier `hcoordinate_product`
interface for the selected square.  It does not prove that the left density in
`G2_2RefinedC1GaussianNormalTubeComposition20260921` equals `J` times any
normal×tangent density.  In particular, `affineExplicitRawDensity` and the
synthetic `affineRawFrozenSeed` use the global explicit affine equivalence,
whereas this theorem uses the actual selected derivative equivalence and the
project's physical prior/likelihood COV integrand.  No registered theorem
identifies those maps or densities.

The remaining typed premises before the normal-tube consumer can be applied
are: nonlinear inverse-agreement/window/C1 and integrability for the physical
COV formula; a pointwise live-density/factor equation; a cylindrical footprint;
an allocated canonical child; and a base-footprint-to-`sliceCharge` bound.
No raw rectangle, canonical charge, tail, coarea, NSR-S, posterior, PDE, or
OU conclusion follows from this RN/product transport.
