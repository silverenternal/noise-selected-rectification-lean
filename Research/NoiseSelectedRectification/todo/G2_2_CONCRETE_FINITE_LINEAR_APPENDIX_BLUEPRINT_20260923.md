# G2-2 concrete finite-linear appendix blueprint (2026-09-23)

**Status:** completed conditional-theorem blueprint; applicability to an actual
`NSRSFibreSkeleton` remains open. This records the strongest composition
already justified by registered atoms and the exact assumptions a concrete
finite-dimensional example must discharge.

## Candidate theorem

For one fixed finite-dimensional, rank-selected C1 coordinate cell `C`, let
`e` be its frozen derivative equivalence and `rho` the actual inverse-COV
Gaussian density. Suppose the physical cell has the refined C1/Borel/source
containment and integrability assumptions of
`lintegral_refinedSubcell_gaussianPhysical_eq_frozenHaarProduct`, and suppose
its canonical coordinate image is exactly a cylinder `N × B`. If

```text
frozenHaarPulledProductDensity e rho (a,t) <= Nenv(a) * Bweight(t),
∫ Nenv dvolume <= CN,
∫ Bweight dvolume <= sliceCharge(q, child),
```

then its physical Gaussian mass is at most

```text
CN * sliceCharge(q, child).
```

This is a conditional finite-linear local mass theorem. It does not claim
that the cell comes from the least-index allocation, that its child has
interior, or that any constants are uniform across cells.

## Checked composition

| Link | Registered theorem | What it supplies |
| --- | --- | --- |
| physical to frozen product integral | `G2_2FrozenHaarGaussianDensityMatch20260923.lintegral_refinedSubcell_gaussianPhysical_eq_frozenHaarProduct` | exact physical mass identity with the Haar-calibrated density |
| frozen coordinate calibration | `G2_2FiniteLinearSubclassWeightedProductCOV20260923.nsrs_frozenDerivative_weighted_productCOV_restrict` | the determinant/RN-weighted finite-linear transport; unweighted volume is excluded |
| product-envelope mass bound | `G2_2FrozenHaarCoupledNormalTube20260923.lintegral_cell_le_normalConstant_mul_canonicalSliceCharge_of_frozenHaar_envelope` | the displayed conclusion from cylinder, envelope, normal integral, and base-charge premises |
| positive charge, if needed | `G2_2AlignedCanonicalChildTangentBallCharge20260923.exists_alignedCanonicalChild_tangentBall_positive_sliceCharge` | positive child charge only when tangent ball, exact alignment, fixed-rank floor, and area formula are caller premises |

The first and third links compose directly by using the first as the `hCOV`
premise of the third. The second is a calibration ingredient used in the first,
not a license to delete the Haar factor. The fourth link is optional: it can
certify a nonzero denominator for a selected child, but it does not create the
cylinder or base-charge inequality.

## Concrete subclass admission checklist

A proposed affine or finite-linear example is admitted only after it supplies:

1. an actual Euclidean `NSRSFibreSkeleton` realization, clean/ownership and
   nonescape certificates;
2. one explicitly named canonical child `C`, its Borel set, and exact
   normal-times-tangent cylinder equality;
3. a derivation of the coupled envelope for the *live* Haar-calibrated density,
   rather than the toy affine envelope alone;
4. a base-footprint integral bounded by that same child’s `sliceCharge`;
5. if a positive charge is needed, exact allocated-child alignment for the
   tangent ball and the relative rank/density/area premises; and
6. a finite or countable reassembly theorem with stated uniform constants
   before any tail or BL conclusion.

## Falsification tests

* Replace `e` by `w ↦ c w`: the theorem must retain the determinant/Haar
  factor, so an unweighted product-volume conclusion fails when `c != 1`.
* Use the least-index allocation countermodel with a raw open source but a
  non-interior child: item 5 cannot be inferred.
* Use the coupled density `exp(-((a+t)^2+t^2))`: a product equality is false,
  but the separately proved envelope is enough only when the listed integral
  and base-charge hypotheses hold.

## Next Lean artifact

The next code task is a thin wrapper theorem importing the first and third
modules and accepting precisely the listed hypotheses. It should be registered
only after a concrete caller provides them; otherwise the blueprint itself is
the correct completed P0 artifact. It makes no general NSR-S, tail, posterior,
BL, novelty, or manuscript claim.
