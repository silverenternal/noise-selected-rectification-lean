# Fixed reciprocal Gram versus local area interface audit

The fixed-normal reciprocal field is continuous on its positive ball
(`P2FixedNormalReciprocalComposition`). `P2NSRSFrozenGramProjection` also
proves live normal Gram bounds between this fixed factor and the live factor
on owned balls (`exists_owned_liveNormalGramFactor_between_fixedNormalGramFactor_ball`).

However the local area comparison interface (`P2ContinuousJacobianComparison`)
compares the **tangential** slice image measure with the integral of
`inverseTangentSliceMetricJacobian`. Its source and target measures are both
intrinsic tangent/Hausdorff measures. The reciprocal Gram field is a separate
normal-coordinate multiplier. No existing theorem constructs a measurable
normal-tube product map, proves its Jacobian is the product of these two
fields, or applies Fubini to the resulting physical image.

Thus a direct type-correct composition is unavailable: substituting reciprocal
normalGram for tangential metric Jacobian is mathematically invalid. The
remaining bridge is an actual normal-tube product COV/Fubini theorem with
measurable embedding and product-Jacobian identity. This is a precise G2-1
blocker, while the two component atoms remain valid supporting results.
