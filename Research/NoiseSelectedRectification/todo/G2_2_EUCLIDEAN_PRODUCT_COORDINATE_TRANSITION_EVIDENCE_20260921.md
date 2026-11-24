# G2-2 Euclidean product-coordinate transition: focused evidence

Two focused atoms make the remaining measure premise explicit.

`G2_2EuclideanCanonicalCoordinateTransition20260921.lean` proves that the
image of the Euclidean inverse-COV ambient preimage under
`WithLp.ofLp ∘ euclideanRankSelectedProductDerivativeEquiv` is exactly the
canonical normal×tangent coordinate subcell.  This is a set equality.  It
contains no claim about Lebesgue, Hausdorff, or product measures.

`G2_2EuclideanCoordinateProductPullback20260921.lean` proves equality between
the Euclidean-cell ENNReal integral and a normal×tangent product-cell integral
only when the caller supplies measurable transport, equality of the restricted
pushforward measure, and equality of the weights along that transport.  It
does not derive the pushforward or density/Jacobian equality from C¹ COV.

Focused validation on 2026-09-23:

```sh
lake env lean Research/NoiseSelectedRectification/G2_2EuclideanCoordinateProductPullback20260921.lean
lake env lean Research/NoiseSelectedRectification/G2_2EuclideanCanonicalCoordinateTransition20260921.lean
```

Both printed axiom reports contain only `propext`, `Classical.choice`, and
`Quot.sound`.
