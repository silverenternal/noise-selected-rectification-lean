# G2-2 canonical and Euclidean coordinate identification

`G2_2CanonicalEuclideanCoordinateIdentification20260921.lean` proves three
exact set equalities for every physical subcell `cell` of a fixed chart:

1. `canonicalOwnedCoordinateSubcell` is the image of `cell` under the raw
   rank-selected product chart;
2. the Euclidean chart image is `WithLp.toLp` of that canonical subcell;
3. if `cell` is in the Euclidean chart source and the strict local inverse
   agrees with chart inverse on its Euclidean image, then the strict inverse
   maps this transported canonical subcell exactly back to `cell`.

Thus the two coordinate representations are not an obstruction.  The
canonical ambientized COV coordinate is explicitly undone by
`canonicalTargetToAmbient.symm`, while Euclideanization only applies the
`WithLp` norm transport.

The result does not identify measures.  Existing Euclidean inverse COV uses
full-dimensional Lebesgue measure after pulling through the base derivative
equivalence, whereas the normal-tube bridge asks for an `ENNReal` integral
against a caller-selected `mu.prod nu`.  The additional restricted
pushforward and density/Jacobian equality remains the exact G2-2 transport
interface (`G2_2ENNRealPullbackInterface20260921.lean`).

Validation:

```sh
lake env lean Research/NoiseSelectedRectification/G2_2CanonicalEuclideanCoordinateIdentification20260921.lean
```
