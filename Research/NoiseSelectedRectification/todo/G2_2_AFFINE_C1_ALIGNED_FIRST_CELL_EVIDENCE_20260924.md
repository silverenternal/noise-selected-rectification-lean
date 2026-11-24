# Affine C1-aligned first-cell evidence (2026-09-24)

## Artifact

`Research/NoiseSelectedRectification/G2_2AffineC1AlignedFirstNormalTubeCell20260924.lean`

## Claims checked

* base-footprint monotonicity and same-cross-image certificate restriction;
* positive-radius refinement of every aligned first cell;
* literal retention of `R`, centre, COV data, and child `(0,0)`;
* selected-chart image containment in one owned inverse-agreement/C1 ball;
* direct projection of `hwindow`, `htarget`, `hagree`, and `hc1`;
* physical inverse-COV consumer with those four geometric inputs discharged;
* existential C1-aligned first-cell producer.

## Focused replay

Command:

```text
lake env lean Research/NoiseSelectedRectification/G2_2AffineC1AlignedFirstNormalTubeCell20260924.lean
```

Result: passed on 2026-09-24.

Printed axiom boundary for every exported theorem:

```text
propext
Classical.choice
Quot.sound
```

No `sorry`, `admit`, or `sorryAx` occurs in the module.  This focused result
does not claim that the original unshrunk cell satisfies the C1-ball
containment and does not discharge the remaining integrability or
measurability hypotheses of physical inverse-COV.
