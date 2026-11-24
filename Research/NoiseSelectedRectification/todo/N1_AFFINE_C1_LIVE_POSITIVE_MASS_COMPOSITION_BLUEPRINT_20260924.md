# N1 affine C1 live positive-mass composition blueprint (2026-09-24)

## Target

Upgrade the existing same-witness half-radius live normalized measure-COV
theorem with

```text
0 < correctedMeasure univ
0 < liveSelectedMeasure univ.
```

Finiteness is deliberately outside this atom.

## Physical positivity

1. Rewrite the literal aligned ENNReal physical weight as `ofReal` of
   `affineAlignedPhysicalRealWeight`.
2. Use its registered continuity for measurability and its registered
   pointwise strict positivity to show that its support is `univ`.
3. The exact cell is the preimage of an open coordinate square under the
   continuous global affine coordinate, so it is open.
4. `center_mem_cell` makes this open cell nonempty; hence ambient volume of
   the cell is strictly positive.
5. `setLIntegral_pos_iff` yields positivity of the aligned physical
   numerator integral.  The exact corrected-measure equality then yields
   positivity of its total mass.

## Live transfer

Apply `HasAffineAlignedMeasurableSubsetCOV.total_mass` on the identical cell,
prior, noise parameter, corrected measure, and live selected measure.  Rewrite
the live mass by this equality and reuse corrected-mass positivity.

## Same-witness composition

Destruct `exists_halfRadius_liveNormalizedMeasureCOV` once and append the two
positive-mass conclusions for its returned `Q'`.  No second refinement or
witness identification is allowed.
