# R7 scalar manuscript normalizer scale bridge

**Status:** kernel-checked exact identity for the stated scalar iterated
Gaussian-tilt family.

`R7ScalarManuscriptNormalizerScaleBridgeAtom.lean` proves

\[
 K_{L,\beta}=\sqrt{2\pi}\,e^L
 \int_{\mathbb R}\phi(x)
 \int_{\mathbb R}\phi(y)\,
 \operatorname{Likelihood}_{L,\beta}(x,y)\,dy\,dx,
\]

where the likelihood is the repository's literal
`scalarLogTailFibreLikelihood` with polynomial phase coefficient
`scalarPolynomialPhaseCoefficient beta x` and noise parameter `exp (-L)`.
The Lean declaration is
`scalarEquation49K_eq_rescaled_iteratedGaussianTiltNormalizer` in namespace
`VPSP.R7ScalarManuscriptNormalizerScaleBridgeAtom`.

The proof invokes the already checked forward equality
`scalar_iteratedGaussianTiltNormalizer_eq_equation49`, proves
`exp L * exp (-L) = 1`, and cancels the positive factors
`exp L` and `sqrt (2*pi)` algebraically.  Thus the theorem is an exact
normalization interface: it identifies the equation-(49) scalar normalizer
with the physical iterated Gaussian integral in both directions.

## Reproducibility

From repository root `/home/hugo/codes/noise-selected-rectification-lean`:

```text
lake env lean Research/NoiseSelectedRectification/R7ScalarManuscriptNormalizerScaleBridgeAtom.lean
# exit 0
```

Its `#print axioms` output is exactly

```text
[propext, Classical.choice, Quot.sound]
```

and contains no `sorryAx`.

## Scope boundary

This result is an identity for the literal scalar model only.  It supplies no
matrix-valued normalizer identity, no nonlinear-fibre reduction, no
probability-limit theorem, no second-order normalizer constant, and no
priority or publication claim.  In particular, it must be combined with the
separate critical-root and Mellin estimates before it can support a scalar
asymptotic statement.
