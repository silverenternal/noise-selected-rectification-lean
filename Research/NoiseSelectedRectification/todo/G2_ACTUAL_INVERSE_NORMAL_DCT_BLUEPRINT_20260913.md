# Actual inverse-chart normal-slice dominated convergence

Existing CompactNormalDCT and MovingAmbientWeight evaluate x+epsilon*u,
whereas this node evaluates the literal inverse chart
Xi(q0+epsilon*DΦ_x(u)) for u in the actual normal space N_x. The Euclidean
product derivative sends such u into the normal block with zero tangent
component, so the tangent coordinate stays at its base value.

Keep the live COV determinant of phi=Xi∘DΦ_x, the moving actual Gaussian
prior density, and the original residual likelihood inside the integrand.
Prove convergence of their integral over each fixed compact normal ball.

Inputs are clean compatibility, local ownership, Gaussian-prior compatibility,
a literal stratum point, and a nonnegative fixed normal truncation radius.
Derive the owned C1 cell and uniform small-noise validity threshold using
the existing F-side theorem and the derivative operator norm. Derive the
integrable dominating constant from compact continuity of the live
Jacobian/prior multiplier and likelihood≤1. Use InverseRescaling's proved
pointwise limit, not a hypothesized cell limit.

The result is an actual inverse normal-slice compact-head limit. It does
not exchange a tangent integral, remove the fixed normal truncation, or
prove an intrinsic summable G_q bound or global posterior law.
