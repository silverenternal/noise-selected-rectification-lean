# N1 actual zero-slice external area certificate audit (2026-09-26)

## Established caller

`P2NSRSActualZeroSlicePhysicalBaseArea.exists_owned_actualZeroSlice_physicalBase_area_formula`
already proves, on one owned source and a sufficiently small tangent ball, that

* the canonical physical base of `actualZeroSlice` equals its literal image;
* that image has the exact Hausdorff measure integral with density
  `normalGramFactor (actualTangentMap ...)`.

`P2NSRSSingleActualZeroSliceRectangle.exists_singleActualZeroSliceRectangle_physicalBase_area`
also transports this identity to the one-term promoted rectangle family.

## Why the `ExternalInjectiveAreaCertificate` is not yet instantiated

`P2N1ExternalInjectiveAreaInterface20260926.ExternalInjectiveAreaCertificate`
requires, on one common domain `S`, compactness, a Lipschitz-on certificate,
`InjOn`, measurable image, a pointwise identity
`(fderiv f u).normDet = c u`, and an explicit external area equality.
The fixed-level area theorem supplies the last equality (with
`inverseTangentSliceMetricJacobian`), while the actual zero-slice theorem
supplies the physical image identity and the `normalGramFactor` integral.
However, the current API provides the Lipschitz/injectivity statements for
`inverseTangentSlice` on a certified cell, and only gives equality of
`actualZeroSlice` with that map on a local ball.  It does not package the
intersection of the area radius, the C1/equality radius, and the
bi-Lipschitz radius into one certificate.  The coefficient rewrite from the
actual derivative to `normalGramFactor` is likewise not a single caller
theorem on that common cell.

Consequently this is a genuine conditional interface boundary, not a failed
proof hidden behind an axiom.  A future closure must first construct a common
compact cell and transport Lipschitz/injectivity through the local equality;
only then can it fill the external-area field and coefficient identity.  The
existing physical-base area theorem remains valid and is the strongest
verified local result.

