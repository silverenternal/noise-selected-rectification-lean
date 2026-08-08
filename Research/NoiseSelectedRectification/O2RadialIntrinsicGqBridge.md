# O2 radial intrinsic `G_q` bridge

Status: **trusted Lean radial verification; not a general nonlinear coarea
theorem.**

`P1RadialFixedAtlasIntrinsicGq.lean` closes a specific fixed-atlas tail gap
in the radial witness: the previously certified source--chart budget is
compared to the fibre coefficient appearing in the P1 target.  For the
positive circle with radius `r_n`, the existing
`positiveCausticGaussianCoefficient` is

\[
  c_n=\frac{\exp(-r_n^2/2)}{\pi r_n}.
\]

`P1RadialLiteralCoareaCoefficient.lean` now identifies this coefficient
literally in the radial axis chart.  The certified caustic derivative sends
the Euclidean unit radial normal to a vector with squared Euclidean length
`(κ r²)²`; for `κ,r>0` its rank-one normal Jacobian is therefore
`J=κ r²`.  Multiplying the standard planar Gaussian density
`(2π)⁻¹ exp(-r²/2)` by the circle length `2πr`, then dividing by this `J`,
gives exactly `c_n`.  The Lean result proves the algebraic equality with
`positiveCausticGaussianCoefficient` after substituting
`r_n²=positiveCausticRadiusSq π n`.

The pre-existing module additionally proves that the already-integrated
one-circle posterior profile `oneCircleFullTubeCoefficient` is exactly
\(\sqrt{2\pi}/\pi\) times this coefficient. Hence the same summability
argument controls the actual radial limiting tube-profile coefficients, up to
their fixed Gaussian normalization; it does not rely on a separately assumed
coefficient series.

The new theorem proves directly that

\[
 c_n\le r_n\exp(-r_n^2/2),
\]

using `r_n^2 >= 4` and the positive exact radius.  It then multiplies this
inequality only by the already-derived, nonnegative physical quantities:
the literal source/chart distortion, fixed normal radius cost, and the two
separate quadratic-remainder costs `(L+1)/a` and `(L+1)/a²`. Consequently the
conservative radial intrinsic term

\[
 c_nD_n\left[1+\rho_n^{-q}
 +((L_n+1)/a_n)^q+((L_n+1)/a_n^2)^q\right]
\]

is summable. The `a_n` used in the two window costs is the certified lower
normal scale from the true midpoint derivative. This is sufficient (it makes
the reciprocal costs no smaller than one based on any larger exact singular
scale), but equality with the exact smallest singular value is not asserted.
No posterior coefficient series, `Summable` field, or hidden envelope is
supplied as a hypothesis: the majorant is source--chart geometry independently
derived from the radial chart, Gaussian prior, radius, derivative scale, and
remainder.

This verifies a conservative scalar intrinsic-complexity condition for the
positive radial family relative to its displayed literal coefficient.  It
does not prove a general nonlinear Hausdorff/coarea disintegration, a global
smooth normal-bundle atlas, or that an arbitrary clean fibre admits the
normal-bundle/coarea identification which turns local `pi/J dH` geometry into
the required physical countable-atlas certificate.  Those remain O2 work.
