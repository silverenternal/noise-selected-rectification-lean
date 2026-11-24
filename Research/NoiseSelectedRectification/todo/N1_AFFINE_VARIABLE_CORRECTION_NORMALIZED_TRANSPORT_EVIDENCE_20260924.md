# N1 variable-correction normalized transport evidence (2026-09-24)

## Artifact

`Research/NoiseSelectedRectification/N1AffineVariableCorrectionNormalizedTransport20260924.lean`

## Verified declarations

- `affineCorrectedExplicitCellMeasure` retains the nonconstant correction
  inside the literal explicit density on `P.cell`.
- `affineLiveSelectedCellMeasure` uses the literal selected product cell,
  product reference measure, and live product density.
- `affineCorrectedExplicitCellMeasure_eq_alignedPhysical` upgrades the
  pointwise factorization to equality of physical numerator measures.
- `map_affineNormalize_correctedExplicit_eq_normalized_liveSelected` proves
  exact normalized transport under the missing typed measure-COV premise.
- `equal_total_mass_does_not_imply_equal_measure` gives the Dirac
  counterexample separating whole-cell mass equality from measure equality.

## Verification

The root agent ran the focused Lean replay successfully.  All printed axiom
dependencies were exactly:

```text
propext
Classical.choice
Quot.sound
```

The replay reported one `unnecessarySimpa` linter warning in the Dirac
counterexample.  That line was then changed, following Lean's diagnostic, to
direct `simp at hsingleton`; no proposition or mathematical proof step was
changed.  Per the root agent's instruction, this linter-only edit was not
replayed by this agent.

`git diff --check` passed for the module, blueprint, audit, and this evidence
file.

## Status

`passed_scoped; registered`.  The post-cleanup focused replay and registered
9,997-job aggregate replay passed.  The transitive trusted boundary checked
16,382 VPSP declarations using only the three standard foundations.
