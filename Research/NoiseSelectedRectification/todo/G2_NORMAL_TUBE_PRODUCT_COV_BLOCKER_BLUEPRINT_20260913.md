# G2-1 normal-tube/product COV blocker

## Scope

G2-1 asks for a physical normal-tube estimate connecting the clean fibre to
the tangent × normal product measure.  The repository already contains the
analytic product/Fubini atoms and a finite-dimensional local image COV, but
these atoms do not imply the geometric theorem.

## Existing reusable atoms

* `P1FiniteNormalTube.integralOn_finiteNormalChartImage_le` and
  `P1GeneralFiniteNormalTube.integralOn_generalFiniteNormalChartImage_le`
  prove a local square-chart estimate, assuming an explicitly supplied
  injective chart, derivative, and residual-energy bound.
* `P1FiniteDimensionalTubeJacobian.integralOn_image_eq_integralOn_abs_det_fderiv_mul`
  is the ambient square change-of-variables identity.
* `P2ProductRectangleLintegral.lintegral_prod_rectangle_mul` and the
  `P2NormalTubeFubiniDiscovery` API checks provide product-measure/Fubini
  factorisation.
* `P2NSRSEuclideanProductCoordinate` supplies the volume-preserving `WithLp`
  transport and exact normal/tangent block decomposition.
* `P2PositiveProductNormalChart.integralOn_positiveProductDirectCoordinate_image_eq_iterated_normalGram`
  and its inverse-coordinate reciprocal variant close the explicit
  two-dimensional positive-product witness.

## Missing obligations

No theorem currently constructs a physical map `(s,n) ↦ x` from the NSR-S
clean fibre and proves, on a measurable owned domain, all of:

1. measurable embedding/injectivity of the normal-tube map;
2. the derivative block formula and its determinant/Gram identification;
3. allocation of the image to the intended physical tube (and disjointness
   across cells);
4. a Jacobian identity that converts tangent × normal volume to ambient
   volume while retaining the live reciprocal normal-Gram factor.

The existing square COV cannot manufacture a coarea/rectangular Gram factor,
and the product integral theorem cannot manufacture the missing geometric map.
Thus the fixed positive-product witness is complete, but promoting it to the
requested general NSR-S normal-tube measure theorem would be unsound.

## Exit status

`blocked`: requires a new geometric normal-bundle chart/COV theorem with the
four obligations above.  Existing product/Fubini files must not be wrapped as
another G2-1 theorem.
