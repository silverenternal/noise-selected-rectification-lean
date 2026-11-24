# N1: geometric area assembly on a fixed Borel domain

Let f map finite-dimensional real inner-product E into F, S be Borel,
f continuous and injective on S. At each x in S require its actual strict
derivative to be injective and its actual rectangular Jacobian field to be
continuous at x. Prove

`H_Edim(f '' S) = ∫_S ofReal(normDet(fderiv f)) dH_Edim`.

The hypotheses contain neither the target equality nor local area bounds.
Derive those bounds with `exists_closedBall_image_integral_comparison`.
Construct the ambient-source image measure using the proved
`ambientImageMeasure_apply`, and the comparison measure using `withDensity`.
Both are genuine measures on E. For each tolerance use open balls inside
the closed comparison balls and restrict subcells to S. The existing
topological gluing and coefficient-to-one theorem then yields equality.
The positive finite-dimensional distortion factors tend to one by
continuity of ofReal, power, and inversion at one.

After the generic proof, the actual inverse-slice specialization must supply
the continuity, injectivity, strict derivatives and Jacobian continuity
already derived on one unchanged owned domain. Generic success alone does
not close the N1 global coarea/normal-tube assembly.
