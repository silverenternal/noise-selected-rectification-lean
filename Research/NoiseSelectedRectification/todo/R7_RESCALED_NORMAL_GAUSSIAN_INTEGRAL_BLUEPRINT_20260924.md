# R7 rescaled normal Gaussian integral — blueprint

**Stage:** 03 analytic producer, fixed fibre.  
**Status:** passed for the real raw fibre; no `ENNReal` `D`-marginal conclusion.

For `a > 0` and `eps > 0`, prove

\[
\frac{\epsilon}{a}\int_{\mathbb R}
  w_{a,\epsilon}\!\left(\frac{\epsilon}{a}u\right)du
=\left(1+(a/\epsilon)^2\right)^{-1/2},
\]

where `w` is the literal standard-Gaussian times fibre-likelihood weight.
The proof is the existing Gaussian integral composed with the checked positive
normal rescaling. The next bridge must transfer this real equality through
`ENNReal.ofReal`, the unbounded `withDensity` target, and the full physical
normalizer. It may not replace those steps with a `Q` candidate statement.
