# Actual normal/tangent cancellation blueprint

Select the minimum of the F-derived actual normal Gaussian tangent radius
and half the F-derived owned C1 Euclidean radius. For every t in that closed
tangent ball, `(p0.fst,t)` lies strictly inside the owned C1 ball. The open
ball agreement supplies an inverse/chart germ at each such point.

Use `exists_owned_tangentBall_actualNormalGaussian_mass` at exactly this
point to obtain literal stratum membership, Gaussian integrability and
`integral Gaussian = c_rank * J_B / J_F`. Use the actual multiplier theorem
at the same point to obtain `Haar * actualRawMultiplier = J_t / J_B * rho`.
Both J_B and J_F are positive because their normal restrictions are
injective. Algebra then cancels J_B, giving
`Haar * actualRawMultiplier * integral Gaussian = c_rank * J_t / J_F * rho`.

All coefficients and rho are evaluated at `Xi(toLp(p0.fst,t))`, and the
Gaussian uses the actual raw residual derivative on `(u,0)`. No caller may
supply a cancellation identity or an independent mass formula. This node
does not prove the nonlinear tangent Hausdorff area formula or a global tail
bound; those remain separate. Focused compile and standard-three axiom
verification are required, with integration files owned by root.
