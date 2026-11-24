# R7 normalized tagged-annulus mass evidence — 2026-09-23

## Scope

For fixed `L`, `beta`, and a Borel normal window `J`, this evidence proves an
`ENNReal` **mass convergence** statement only.  It does not identify an
unbounded tagged-coordinate posterior measure, prove a square/sign coordinate
law, or assert a total-variation result.

## Formal atom

`R7NormalizedTaggedAnnulusMass20260923.lean` proves:

1. `normalizedThreePiece_taggedBranch_mass_eq_normalizerInv_mul`: the mass of
the finite three-piece physical posterior transport through normal skew and
sign-tagged square coordinates equals `r7PhysicalNormalizerInv` times the sum
of the two raw tagged branch masses.
2. `tendsto_normalizedThreePiece_taggedAnnulus_mass`: on canonical positive
square annuli `[1/(n+1), n+1]`, those normalized transported masses converge
to `r7PhysicalNormalizerInv * (r7TargetJointMeasure L beta J) univ`.

The proof composes the raw tagged-annulus mass exhaustion with continuity of
multiplication by the verified finite normalizer reciprocal.  The finite
transport equality used in the pointwise congruence comes from the previously
proved normalizer-scaled three-piece COV.

## Focused verification

```text
lake env lean Research/NoiseSelectedRectification/R7NormalizedTaggedAnnulusMass20260923.lean
```

completed successfully on 2026-09-23.  The two printed declarations use only
`propext`, `Classical.choice`, and `Quot.sound`; neither uses `sorryAx`.

## Boundary

This closes the normalized **mass** exhaustion atom.  A complete unbounded
measure-level tagged-square law still requires a separately audited limiting
measure argument; it is not supplied by this result.
