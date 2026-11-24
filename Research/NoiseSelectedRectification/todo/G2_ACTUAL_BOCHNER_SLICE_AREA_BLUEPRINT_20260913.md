# Actual weighted slice: signed Bochner integral and canonical volume

Review the rectangle coefficient: cancellation radius is passed as a cap
to the weighted DCT; signed full-product integrability feeds Fubini; scalar
and test rearrangements are exact ring identities. Integration with area
must choose the area radius before the rectangle radius.

Reuse the proved actual density pushforward. Derive a common smaller radius
with actual slice continuity and actual metric-density continuity. Convert
the tangent Euclidean Hausdorff measure in its intrinsic finrank dimension
to canonical volume using InnerProductSpace.euclideanHausdorffMeasure_eq_volume.
Then integral_map and the finite withDensity Bochner formula give signed
area transport for measurable real weights, with integrability equivalence
where possible. Instantiate the ambient weight to the actual Gaussian
prior density times a measurable test divided by live data.normalGram, using
the existing measurable rank-selected normal-Gram theorem.

No area equality or independently chosen atlas is an endpoint hypothesis.
One positive radius must work for every measurable subcell and weight.
New module only; focused std3 check, evidence, normal olean.
