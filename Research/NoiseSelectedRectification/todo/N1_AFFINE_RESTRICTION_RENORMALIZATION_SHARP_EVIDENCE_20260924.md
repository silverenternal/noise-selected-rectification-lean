# N1 affine restriction-renormalization sharpness evidence (2026-09-24)

## Scope

This atom proves the sharp constant-one measurable-event error for restriction
and renormalization.  It then instantiates the result for the genuine affine
residual posterior and the epsilon-independent
`affineUniformCandidateUnion`.

Lean source:

- `Research/NoiseSelectedRectification/N1AffineRestrictionRenormalizationSharp20260924.lean`

No registry, ledger, backlog, lakefile, or trusted-boundary file was changed.

## Results

- `abs_measureReal_compl_sub_affineNormalize_restrict_eq_compl` proves the
  exact identity
  `|μ.real Uᶜ - normalize(μ.restrict U).real Uᶜ| = μ.real Uᶜ`.
- `restriction_renormalization_event_error_sharp` packages the existing
  upper bound for every measurable event together with the measurable
  attaining event `Uᶜ`.  Thus it is an exact-supremum certificate without
  adding order-theoretic `sSup` side conditions.
- `actualResidualPosterior_fixedCandidate_eventError_sharp` applies that
  certificate to the genuine posterior whenever its fixed-union complement
  has mass below one.  The existing probability identity then supplies
  positive retained mass.
- `eventually_actualResidualPosterior_fixedCandidate_eventError_sharp` uses
  the established complement-mass convergence to show that the sharp
  certificate holds eventually as positive noise tends to zero.

## Focused replay

Command:

```text
lake env lean Research/NoiseSelectedRectification/N1AffineRestrictionRenormalizationSharp20260924.lean
```

Result: exit code `0`.

All four exported theorems were checked with `#print axioms`.  Their only
reported axioms are `propext`, `Classical.choice`, and `Quot.sound`; no
`sorryAx` is present.
