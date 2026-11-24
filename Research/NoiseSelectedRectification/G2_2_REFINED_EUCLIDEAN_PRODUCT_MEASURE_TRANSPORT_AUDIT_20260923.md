# G2-2 refined Euclidean-to-product measure transport audit

`G2_2RefinedEuclideanProductMeasureTransport20260923.lean` composes two
already distinct facts:

1. the C¹-window inverse-COV calculation gives the physical Gaussian
   `ENNReal` mass as an integral over the Euclidean inverse-coordinate cell;
2. an explicitly supplied `transport` maps the **restricted Euclidean volume**
   onto the **restricted normal×tangent product measure**, and its supplied
   coordinate density agrees pointwise on that cell.

The resulting theorem
`lintegral_refinedSubcell_gaussianPhysical_eq_canonicalProduct_of_restricted_pushforward`
is a direct G2-2 `hcoordinate_product` certificate.  It has no claim that the
restricted-pushforward hypothesis follows from local inverse agreement, C¹
regularity, or coordinate-set equality.

`G2_2EuclideanCanonicalCoordinateTransition20260921.lean` separately proves
that `WithLp.ofLp ∘ e` maps the Euclidean inverse-coordinate **set** to
`canonicalOwnedCoordinateSubcell`.  A set image equality alone supplies
neither the stated restricted pushforward identity nor the Jacobian/
Radon--Nikodym factor in `coordinateWeight`; those remain the open geometric
measure task.

Validation run from the repository root:

```sh
lake env lean -o .lake/build/lib/lean/Research/NoiseSelectedRectification/G2_2EuclideanCoordinateProductPullback20260921.olean \
  Research/NoiseSelectedRectification/G2_2EuclideanCoordinateProductPullback20260921.lean
lake env lean -o .lake/build/lib/lean/Research/NoiseSelectedRectification/G2_2EuclideanCanonicalCoordinateTransition20260921.olean \
  Research/NoiseSelectedRectification/G2_2EuclideanCanonicalCoordinateTransition20260921.lean
lake env lean Research/NoiseSelectedRectification/G2_2RefinedEuclideanProductMeasureTransport20260923.lean
```

The theorem's printed axiom audit contains only `propext`, `Classical.choice`,
and `Quot.sound`.
