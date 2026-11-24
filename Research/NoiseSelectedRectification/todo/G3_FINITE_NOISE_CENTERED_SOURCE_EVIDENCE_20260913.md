# G3 finite-noise centered source evidence

Status: supporting atom passed; G3-1/G3-2 remain blocked.

Blueprint: `todo/G3_FINITE_NOISE_CENTERED_SOURCE_BLUEPRINT_20260913.md`.
Source: `P3FiniteNoiseCenteredSource.lean`.

## Actual result

`hasDerivAt_normalizedIntegral_centered` proves both integrability of the
centered source and the derivative of a normalized bounded observable:

`d/dt [∫ φ W / ∫ W] = [∫ (φ - ∫ φ W / ∫ W) D] / ∫ W`.

The input consists of a fixed measure, local pointwise derivatives `∂t W=D`,
a locally uniform integrable derivative bound, the necessary measurability,
integrability of `W` at the base time, a bounded measurable observable, and
nonzero evidence. Numerator domination is derived from the one kernel bound.
Both integral derivatives are obtained with Mathlib's dominated parametric
integral theorem. No numerator derivative or normalized derivative is assumed.

`hasDerivAt_energyLikelihood` proves the exact scalar derivative

`∂t exp(-E/(2 ε²)) = exp(-E/(2 ε²)) * (-∂t E/(2 ε²))`.

`hasDerivAt_normalizedEnergyLikelihood_centered` instantiates the first theorem
at that actual likelihood. Its derivative hypothesis concerns `E`; the
likelihood derivative is proved by the chain rule. The majorant must bound the
displayed derivative containing the inverse noise-square factor.

## Verification

Run from the Lake root:

```text
lake env lean Research/NoiseSelectedRectification/P3FiniteNoiseCenteredSource.lean
```

Final exit status: 0, no warnings. The three `#print axioms` commands report
only `propext`, `Classical.choice`, and `Quot.sound`. Replay output is saved in
`todo/G3_FINITE_NOISE_CENTERED_SOURCE_CHECK_20260913.log`.

During development, Lean rejected function-expression and scalar-instance
conversions. The final file resolves them with explicit conversion proofs;
no `sorry`, added axiom, or unverified intermediate result remains.

## Precise boundary

This is a local-in-time finite-noise derivative with a finite centered source.
It is directly reusable by Phase 3's differentiate-before-limit work package.
It is not the distributional limiting PDE acceptance gate. In particular:

- no evolving NSR-S fibre or geometric tangential velocity is constructed;
- the positive-time/interval evidence floor and tightness are not proved;
- the derivative bound may depend on the fixed noise scale;
- no uniform-in-noise source integrability, compactness, limit interchange,
  normal-Gram source identification, or uniqueness follows here.

Existing fixed-refresh preterminal AC/separable weak equations concern another
proved observation-law family and do not discharge these general NSR-S
small-noise obligations. G3 remains blocked on the original global tasks.
