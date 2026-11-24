# R4 Exterior-to-Quartic Ratio Blueprint

## Claim

For the fixed Gaussian prior and the two-contact residual
`x^2 (x - 1)^4`, the evidence outside the two displayed contact cutoffs is
negligible relative to the Gaussian-weighted quartic cutoff evidence as
positive noise tends to zero.

## Atomic dependencies

1. `gaussian_prior_exterior_evidence_le` bounds the literal exterior by
   `exp(-(1/531441)/(2 epsilon^2))`.
2. `gaussian_one_contact_cutoff_mass_lower` supplies a strictly positive
   constant times `epsilon^(1/4)` lower bound for the quartic cutoff.
3. The existing integer-power energy-gap tail lemma controls the exponential
   tail divided by `epsilon`.
4. On `0 < epsilon <= 1`, `epsilon <= epsilon^(1/4)`, so that control implies
   the needed fractional-power control.
5. The abstract `tendsto_exterior_over_quartic_zero` comparison transfers the
   two actual inequalities to the evidence ratio.

## Scope

This is a local three-region atom.  It does not prove that the zero cutoff,
one cutoff, and exterior partition all posterior evidence, nor does it claim
a normalized posterior selection theorem by itself.
