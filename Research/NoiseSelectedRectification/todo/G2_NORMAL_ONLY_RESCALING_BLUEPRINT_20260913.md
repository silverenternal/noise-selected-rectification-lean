# Exact normal-only affine rescaling blueprint

For finite-dimensional real normal space A and measurable tangent space T,
let P_epsilon(v,t)=(a0+epsilon*v,t) with epsilon>0. Prove the push-forward
of volume_A × mu_T is epsilon^(-dim A) times the same product measure.
Use actual scalar Haar scaling on A, translation invariance, and product
measure transport; the tangent variable must not acquire a noise power.

Obtain the exact integral identity for a measurable region C:

 (integral_C f)/(epsilon^dim A)
   = integral_(P_epsilon^-1 C) f(P_epsilon p)
   = integral indicator_(P_epsilon^-1 C)(f∘P_epsilon).

The invertible measurable map permits Lean's total Bochner integral identity
without integrability premises. In the analytic application, actual compact
COV and DCT integrability are checked separately; the identity alone is not
an existence or limit theorem. Specialize C to a normal ball times a compact
tangent region, as needed by the actual inverse-cell asymptotic argument.
Verify that rank zero and arbitrary finite tangent measure are handled, and
that the scalar power depends only on normal rank. Build, axiom audit and
register the successful source before using it in the posterior argument.
