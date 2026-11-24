# R4: fixed-Gaussian high-order contact atom

This atom treats one one-dimensional residual germ `u |-> u^k`, with integer
`k > 0`, at a fixed physical location `a`.  The prior is the normalized
standard Gaussian in the ambient coordinate `x = a + u`; it does not vary
with the noise.  The finite-noise evidence is

`integral gaussianPDFReal(0, 1, a + u) * exp(-u^(2*k)/(2*epsilon^2)) du`.

The target is the local exact asymptotic

`epsilon^(-1/k) evidence -> gaussianPDFReal(0, 1, a) * C_k`,

where `C_k` is the positive, finite integral of
`exp(-u^(2*k)/2)`.  The proof should use the exact homogeneous change of
variables and dominated convergence under the bounded continuous Gaussian
density.  It must separately prove integrability and positivity of `C_k`.

This is a local model calculation.  It neither treats the single global
residual `x^2 * (x - 1)^4` nor proves competition between its two zeroes.
Such a theorem additionally needs a partition into neighborhoods, uniform
exterior control, and a comparison of the two local normalizations.  The
calculation is classical Laplace scaling and is recorded as a calibrated
formal atom, not as a claim of mathematical novelty or an NSR-S result.
