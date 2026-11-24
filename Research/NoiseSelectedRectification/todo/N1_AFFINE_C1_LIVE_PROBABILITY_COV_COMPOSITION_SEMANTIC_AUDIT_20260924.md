# N1 affine C1 live probability-COV composition semantic audit (2026-09-24)

## Witness identity

The proof obtains `Q'` exactly once from the already verified positive-mass
same-witness composition.  Physical integrability, corrected finiteness,
selected-map measurability, raw COV, live mass transfer, and probability
packaging are all instantiated at `Q'.P`.

## Measure identity

The source is exactly
`affineCorrectedExplicitCellMeasure Q'.P prior epsilon`; the target is exactly
`affineLiveSelectedCellMeasure Q'.P prior epsilon`; and the map is exactly
`affineAlignedPhysicalToSelectedProduct Q'.P`.  The raw map equality is
recovered from `HasAffineAlignedMeasurableSubsetCOV` through its proved iff,
without substituting a scalar total-mass equality for measure equality.

## Probability boundary

Both positivity and non-top finiteness are explicitly present before applying
the generic normalization middleware.  Thus `IsProbabilityMeasure` is proved
for the two existing algebraic normalizations, rather than inferred from their
names.  The conclusion is local to the returned refined cell.  It supplies no
parent-cell, countable-assembly, limiting-posterior, or global N1 theorem.

Verification status: root focused replay passed; the endpoint reports only
`propext`, `Classical.choice`, and `Quot.sound`.  Registration/full replay
remains pending.
