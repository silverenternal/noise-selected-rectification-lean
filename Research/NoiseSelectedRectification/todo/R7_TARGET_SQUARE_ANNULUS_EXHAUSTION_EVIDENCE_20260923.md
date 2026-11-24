# R7 target square-annulus exhaustion evidence (2026-09-23)

## Scope

`R7TargetSquareAnnulusExhaustion20260923.lean` proves an **unnormalised**
finite-window statement.  For every Borel normal window `J`, the exact target
joint density obtained from the physical raw normal-skew map has finite mass,
and its restrictions to the increasing square annuli

```
{ (x,u) : 1 / (n+1) ≤ x^2 ≤ n+1 }
```

converge in mass to the total target raw mass.  The union is the complement of
the `x = 0` fibre; that fibre is shown null against the product-Lebesgue
reference before density tilting.

## Certified Lean atoms

* `r7TargetJointMeasure_isFinite`: finiteness follows by rewriting the target
  density as the measurable skew image of a restriction of the finite physical
  raw measure.
* `iUnion_r7TargetSquareAnnulusNat`: the strictly positive finite annuli cover
  exactly `zeroXFibreᶜ`.
* `tendsto_r7TargetJointMeasure_squareAnnulus_mass`: applies monotone measure
  continuity and the proven zero-fibre nullity.
* `tendsto_map_r7PhysicalRaw_normalWindow_squareAnnulus_mass`: restates the
  same exhaustion directly in the physical raw normal-skew image coordinates.
* `tendsto_r7TargetJointMeasure_squareWindow_mass`: a supplementary exhaustion
  by square balls `[0,n]`, which includes the zero fibre.

## Boundary

This does not identify a normalised posterior, establish a total-variation
limit, remove the finite normal window `J`, or state a tail rate.  It supplies
the finite-annulus exhaustion needed to assemble the already certified
positive and negative tagged-square branches.

## Focused verification

```sh
lake env lean Research/NoiseSelectedRectification/R7TargetSquareAnnulusExhaustion20260923.lean
```

The focused check passed.  Printed dependency reports for the main theorems
contain only the standard Lean axioms `propext`, `Classical.choice`, and
`Quot.sound`; no `sorryAx` is present.

The module is registered in the same replay: 9,690 jobs, 13,524 trusted
declarations, and coverage 531 cited / 1,040 local / 0 missing / 0 uncovered.
Snapshot `NSR_AUDIT_COVERAGE_SNAPSHOT_20260923_normalized_annulus.json`
SHA-256: `67febcc8eab9a7b38734e002e1edc764432be5147c02b86adb6522cc9a3ee08b`.
