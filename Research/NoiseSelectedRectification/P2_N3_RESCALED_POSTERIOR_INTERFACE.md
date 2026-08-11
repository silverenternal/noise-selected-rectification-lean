# N3 rescaled actual-posterior interface

## Purpose

The NSR-S local calculation is naturally stated after division by
\(\varepsilon^q\), where \(q\) is the proposed minimum normal codimension.
That rescaling must not turn the finite-noise law into a quotient surrogate.

`P2NSRSRescaledPosteriorKernel.lean` supplies the exact interface:

\[
  \widetilde \ell_{\varepsilon,q}(x)
  =\varepsilon^{-q}\ell_\varepsilon(x),\qquad
  \widetilde Z_{\varepsilon,q}=\varepsilon^{-q}Z_\varepsilon
  \quad(\varepsilon>0).
\]

It proves, directly at the `withDensity` definition, that the normalized
posterior of this rescaled kernel equals the genuine NSR-S posterior for every
positive \(\varepsilon\).  The total `1` branch away from positive noise is
only an interface device required by the reusable kernel; it has no
asymptotic meaning.

## Consequence for the remaining theorem

N1/N2 must now prove finite limits for the **same** physical allocation:

\[
  \varepsilon^{-q}N_\varepsilon(\varphi)\to N_0(\varphi),
  \qquad
  \varepsilon^{-q}Z_\varepsilon\to Z_0>0.
\]

The already-verified actual-posterior assembly then applies to the rescaled
kernel, while its finite-noise measures are definitionally the true posterior.
No second normalization argument, selected-core posterior, or changed
allocation is permitted.  The unresolved work remains geometric: the
fixed-slice area formula, uniform compact normal rescaling, and the one
intrinsic \(G_q\) tail bound that supplies the above limits.

For the ambient NSR-S posterior itself, the stronger direct closure is also
kernel-checked:
`residualPosteriorMeasure_boundedLipschitzConverges_of_rescaled_limits` turns
these numerator/evidence limits and the proposed limiting-law identity into
bounded-Lipschitz convergence of `residualPosteriorMeasure`.  Thus the final
quotient is no longer a future proof obligation; only the geometric inputs to
its two limits remain.
