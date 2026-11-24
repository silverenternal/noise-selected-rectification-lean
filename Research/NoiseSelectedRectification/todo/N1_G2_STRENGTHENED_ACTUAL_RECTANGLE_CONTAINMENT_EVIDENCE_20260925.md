# N1/G2 strengthened actual-rectangle containment evidence (2026-09-25)

Scope: second-stage N1/G2 only.

## Kernel-checked module

`N1GenericStrengthenedActualRectangleContainment20260925.lean`

Focused check:

```text
lake env lean Research/NoiseSelectedRectification/N1GenericStrengthenedActualRectangleContainment20260925.lean
```

completed successfully.  Both printed theorem boundaries use only:

```text
[propext, Classical.choice, Quot.sound]
```

There is no `sorryAx` in the checked boundary.

## Closed geometric middleware

`exists_actualRectangle_weighted_limit_inside_strengthenedRadius` refines the
existing literal actual inverse rectangle by passing a positive cap to the
existing capped rectangle constructor.  The cap comes from continuity of the
same strict Euclidean local inverse at the same base coordinate and from the
positive radius

```text
closedGridDerivativeStrengthenedUsableRadius data hclean.1 x.
```

The returned radius retains all existing target membership, agreement with
the selected IFT chart, pointwise `C¹`, integrability, and weighted finite-noise
limit conclusions.  In addition, every point of the full normal-by-tangent
coordinate rectangle satisfies

```text
Xi (WithLp.toLp 2 p) ∈
  ball x (closedGridDerivativeStrengthenedUsableRadius data hclean.1 x).
```

The proof uses the existing `WithLp 2` Euclidean chart, the literal centre
`x`, and the existing owned rectangle constructor.  It changes no chart,
coordinate map, centre, source, or measure.  The only new operation is a
positive radius refinement.  Coordinate radii at most `delta / 4` put the
whole product rectangle in the Euclidean closed ball of radius `delta / 2`,
which lies in the continuity ball of radius `delta`.

`actualZeroSlice_mem_strengthenedRadius_of_mem_refinedRectangle` specializes
the full-rectangle containment to `(p0.fst, t)`.  Thus every same-tangent
zero slice in the returned tangent window supplies exactly the
`hzball` premise of
`haarFactor_mul_zeroSliceMultiplier_le_principalCharge_of_strengthenedRadius`.

This closes the geometric containment gate recorded in
`N1_GENERIC_NORMAL_GRAM_QUANTITATIVE_COMPARISON_EVIDENCE_20260925.md`.
It does not by itself discharge the other target/germ/stratum hypotheses of
the finite-noise caller, and it makes no claim beyond second-stage N1/G2.
