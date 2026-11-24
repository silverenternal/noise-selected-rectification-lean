# N2 variable local constant tail (2026-09-26)

`N2VariableLocalConstantTail20260926.lean` proves two trusted atoms:

1. `exists_indexed_actualZeroSlice_local_finite_constants` applies the actual
   F-derived weighted zero-slice area theorem pointwise to any countable
   family of owned base points. It obtains a radius `r i > 0` and a finite
   Hausdorff image domination constant `C i` for each index. No global upper
   bound on the `C i` is assumed.
2. `exists_finset_uniform_physical_tail_of_variable_local_constants` proves
   that `∑' i, C i * sourceBudget i ≠ ∞`, together with the per-parameter
   physical bound `physicalMass a i ≤ C i * sourceBudget i`, yields one
   finite head whose omitted physical mass is below every `δ > 0` uniformly
   in the parameter `a`.

This is the precise weighted-budget alternative to a uniform physical
transport constant. The local geometry produces finite `C i`, but does not
by itself prove the weighted summability or that the actual allocation cells
fit inside the corresponding radii. Those remain explicit N2 interfaces;
generic physical Hausdorff/coarea transport and N6 are not closed.

Focused check:

```text
lake env lean Research/NoiseSelectedRectification/N2VariableLocalConstantTail20260926.lean
```

Both printed axiom sets contain only `propext`, `Classical.choice`, and
`Quot.sound`.
