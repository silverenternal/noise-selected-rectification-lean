# Live normal Gram continuity on the submersion locus

For a continuous linear map `A : E →L[R] F` between finite-dimensional real
inner-product spaces, with `range A = top`, prove
`normalGramFactor (canonicalNormalRestriction A) = sqrt(det(A ∘ A.adjoint))`.
This formula uses a fixed codomain and tolerates a moving kernel.

Proof: equal-dimensional maps have the same normDet as their adjoints, by
orthonormal-basis matrices and determinant invariance under transpose. The
normal restriction B has domain dimension dim F by surjectivity. Its
codomain Gram B B* equals A A*: the adjoint image lies in ker(A)-orthogonal,
so its normal orthogonal projection is itself. Apply the normDet square
identity to B*, and select the nonnegative square root.

For a C1 map f, continuity of DF, adjoint, composition, determinant and sqrt
then yields ContinuousOn of the live normal Gram on any set of surjective
DF points. The hypothesis concerns DF's range; it does not postulate Gram
continuity or kernel equality. This covers submersions, not general
rank-deficient strata, variable-rank limits, or nonlinear coarea.

Validation: focused Lean compilation and #print axioms; preserve exact source
and log. Do not alter parent gates solely on this supporting bridge.
