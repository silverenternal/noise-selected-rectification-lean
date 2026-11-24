# Variable-correct Minea comparison and Gaussian obstruction evidence

## New mathematical result

A fixed integrable physical pointwise majorant for the normalized quadratic
likelihood is impossible even in one ordinary regular cell. This identifies
a false generic bridge requirement, rather than a new G_q separation witness.
The exact source translation, noise convention, positive cell-integral bound,
rescaled-normal envelope and retirement scope are in
`G1_2_MINEA_MAJORANT_TRANSLATION_BLUEPRINT_20260913.md`.

`P2GaussianPhysicalEnvelopeObstruction.lean` now proves:

- `no_integrable_rational_noise_majorant`: for arbitrary `b>0` and
  `epsilonMax>0`, no real integrable `M` on `(0,b)` can dominate
  `exp(-t²/r²)/r` almost everywhere for every rational `0<r<epsilonMax`.
- `no_finite_ennreal_rational_noise_majorant`: the same obstruction for
  a.e.-measurable ENNReal `M` of finite lintegral, with the exact normalized
  ratio `ofReal(exp(-t²/r²))/ofReal(r)`.
- `no_physical_spec_cell_near_quadratic_peak`: for any countable cell index
  type, any `S` and any owner budgets, a `P2NSRSPhysicalMajorant.Spec` on
  volume with quadratic likelihood and scale `ofReal epsilon` is inconsistent
  if one of its cells contains `(0,b)` for any `b>0`.

The proof handles the parameter-dependent exceptional sets correctly: it
intersects only the COUNTABLE rational-noise conull sets. At a point t in
that intersection, a rational `t<r<2t` provides the nonintegrable lower bound
`exp(-1)/(2t)`. It does not substitute epsilon=t into separate a.e. assertions.

## Verification

Run from the Lake root:

```sh
lake env lean Research/NoiseSelectedRectification/P2GaussianPhysicalEnvelopeObstruction.lean
```

Completed with exit code 0 on 2026-09-13. Each of the three declarations has
an explicit `#print axioms` output containing exactly
`[propext, Classical.choice, Quot.sound]`; no `sorryAx` or user axiom.
Module SHA-256:
`0ce46f5664ba1807cdb4f478c927b6192188eb20e31f195608b5f26c1485fbe3`.
This evidence is a focused elaboration and explicit declaration axiom audit;
Lake target registration and the aggregate trusted-boundary audit are handled
by the parent agent and require their own recorded outputs.

## Scope and consequences

Retire the requirement to derive this fixed physical POINTWISE envelope as
a general route for normalized Gaussian likelihoods. Preserve the existing
conditional lemmas: their hypotheses imply their conclusions, but those
hypotheses are too strong for the intended general instantiation.

Minea's actual rescaled-normal envelope and physical CELL-INTEGRAL bound
remain valid. The project must derive such a bound, or an appropriate
rescaled-coordinate envelope, from its literal G_q field and its own physical
allocation. The counterexample does not supply that derivation, instantiate
an NSRS skeleton, show that G_q equals a prescribed chart budget, or retire
the entire NSR-S target. No G1/G2 parent gate is passed by this result.

The source's weighted continuous-test asymptotics also yield a normalized
posterior weak/BL limit on its own compact interval after applying numerator
and denominator limits. Thus a dimension-only mismatch or the phrase
“scalar integrals are not posterior BL” cannot justify a general
non-subsumption verdict. The blueprint records the exact quotient deduction.
