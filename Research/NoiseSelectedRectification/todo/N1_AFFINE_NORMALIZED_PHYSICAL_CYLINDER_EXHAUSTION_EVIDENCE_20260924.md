# N1 affine normalized physical-cylinder exhaustion evidence (2026-09-24)

## Artifact

Lean module:

```text
Research/NoiseSelectedRectification/N1AffineNormalizedPhysicalCylinderExhaustion20260924.lean
```

Blueprint and audit:

```text
Research/NoiseSelectedRectification/todo/N1_AFFINE_NORMALIZED_PHYSICAL_CYLINDER_EXHAUSTION_BLUEPRINT_20260924.md
Research/NoiseSelectedRectification/todo/N1_AFFINE_NORMALIZED_PHYSICAL_CYLINDER_EXHAUSTION_SEMANTIC_AUDIT_20260924.md
```

## Kernel-checked declarations

1. `affineExplicitNormalizedPhysicalMeasure_apply_eq_raw_div_pi`: on every
   measurable physical event, the literal normalized measure equals the same
   translated-raw restricted mass divided by `ENNReal.ofReal Real.pi`.
2. `tendsto_affineExplicitNormalizedPhysicalMeasure_fullCylinder_one`: the
   normalized probability of the real-radius fixed-centre cylinder tends to
   `1` at `+∞`.
3. `tendsto_affineExplicitNormalizedPhysicalMeasure_fullCylinder_compl_zero`:
   the normalized probability of its complement tends to `0`.

## Focused verification

The two unregistered predecessors were first compiled serially to local
`.olean` files, after confirming that no real Lean/lake process was active.
Then:

```text
lake env lean Research/NoiseSelectedRectification/N1AffineNormalizedPhysicalCylinderExhaustion20260924.lean
```

completed with exit code `0`.

The three `#print axioms` checks each reported exactly:

```text
[propext, Classical.choice, Quot.sound]
```

No `sorryAx`, extra axiom, selected-posterior identification, quantitative
rate, or uniform-in-centre statement occurs in this node.

The module is registered in the main target and transitive trust import.  The
registered build completed 9,987 jobs; the trusted-boundary source scan
passed, and the transitive audit checked 16,239 VPSP declarations.
