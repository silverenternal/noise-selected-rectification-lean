# Evidence — R4 uniform-constant nonnegativity

Artifact: `R4UniformConstantNonneg20260924.lean`.

Focused check:

```sh
lake env lean Research/NoiseSelectedRectification/R4UniformConstantNonneg20260924.lean
```

passed on 2026-09-24. The three printed axiom reports contain only `propext`,
`Classical.choice`, and `Quot.sound`; no `sorryAx` occurs. The module is
intentionally not registered by this atom, so no registered-tree or full
trusted-boundary replay is claimed here. Registration and replay belong to a
future consumer that elects to import it.
