# O2 radial literal \(\pi/J\) identification

Status: **Lean-certified radial calculation; not a general coarea theorem.**

For the midpoint map restricted to the horizontal caustic representative
`(r,0)`, `RadialTwistMidpointCausticRadialRemainder` identifies the actual
derivative on the unit radial vector with the caustic linearization.
`P1RadialLiteralCoareaCoefficient.lean` then proves, using the explicit
Euclidean energy `radiusSquared`,

\[
 \left|D M_\kappa(r,0)[(1,0)]\right|_{\mathrm{Euc}}^2
   =(\kappa r^2)^2.
\]

For \(\kappa,r>0\), the rank-one normal factor is consequently
\(J=\kappa r^2\).  The source standard-Gaussian density is
\((2\pi)^{-1}e^{-r^2/2}\), and a Euclidean circle has
\(\mathcal H^1=2\pi r\).  Thus the exact per-circle fibre coefficient is

\[
 \frac{(2\pi)^{-1}e^{-r^2/2}\,(2\pi r)}{\kappa r^2}
 =\frac{e^{-r^2/2}}{\kappa r}.
\]

The module proves that, at
\(r_n=\sqrt{\texttt{positiveCausticRadiusSq}\;\pi\;n}\), this equals the
existing `positiveCausticGaussianCoefficient π n`.  The calculation keeps
the Euclidean metric explicit because Lean's default `ℝ × ℝ` norm is the
max norm; it does not silently equate those metrics.

This closes the *radial coefficient identification* only.  It does not
derive a nonlinear Hausdorff/coarea formula for general \(F:\mathbb R^d\to
\mathbb R^m\), construct a smooth countable normal atlas, or establish
cross-stratum trace/incidence control.  Those are still the O2 blockers.
