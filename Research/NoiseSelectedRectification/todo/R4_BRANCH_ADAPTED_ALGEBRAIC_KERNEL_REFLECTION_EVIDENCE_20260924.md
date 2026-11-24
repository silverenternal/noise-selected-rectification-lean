# R4 moving algebraic-kernel reflection evidence

Focused checks:

```sh
lake env lean Research/NoiseSelectedRectification/R4BranchAdaptedAlgebraicKernelReflection20260924.lean
lake build Research.NoiseSelectedRectification.R4BranchAdaptedAlgebraicKernelReflection20260924
```

The printed closure of all three declarations contains only `propext`,
`Classical.choice`, and `Quot.sound`.
