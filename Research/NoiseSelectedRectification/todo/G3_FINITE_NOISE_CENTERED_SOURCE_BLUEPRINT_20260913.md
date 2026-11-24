# G3 finite-noise centered source blueprint

Status: implemented and kernel-checked; supporting atom for Phase 3, not a G3 gate.
Evidence: `todo/G3_FINITE_NOISE_CENTERED_SOURCE_EVIDENCE_20260913.md`.

## Target

For a time-dependent unnormalized kernel `W(t,x)` against a fixed measure,
prove the derivative of its normalized bounded observable directly from
pointwise differentiability and a locally uniform integrable derivative bound.
The target is

`d/dt [∫ φ W / ∫ W] = [∫ (φ - ∫ φ W / ∫ W) ∂t W] / ∫ W`.

Derive numerator domination from boundedness of `φ`; do not assume the
numerator integral derivative or the normalized derivative as hypotheses.
Also differentiate the physical scalar likelihood
`exp (-E(t)/(2 ε²))` at fixed positive noise.

## Proof graph

1. Locally dominated kernel derivative -> derivative and integrability of the
   evidence by Mathlib parametric-integral differentiation.
2. Bounded measurable observable -> dominated numerator derivative with
   majorant `C * B`.
3. Nonzero evidence -> quotient derivative; integral linearity identifies the
   centered source. All integrals in the source are finite by Steps 1-2.
4. Scalar chain rule -> actual energy-based Gaussian likelihood derivative.

## Boundary and acceptance

This proves a finite-noise local-in-time scalar weak derivative under explicit
local domination. It does not construct an NSR-S evolving fibre, establish
positivity/evidence floors for a whole time interval, prove uniformity in
noise, or identify the limiting tangential/normal source. G3-1/G3-2 remain
blocked until those independent obligations close.

Accept only after focused Lean checking and `#print axioms` with no `sorryAx`
or added axioms. Intended source: `P3FiniteNoiseCenteredSource.lean`.
