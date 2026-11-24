# R4 branch-adapted Hölder selected-contact error evidence

Date: 2026-09-24

Focused replay:

```sh
lake env lean Research/NoiseSelectedRectification/R4BranchAdaptedHolderSelectedContactError20260924.lean
```

passed on 2026-09-24.  Its printed closure for the exported theorem contains
only Lean's standard `propext`, `Classical.choice`, and `Quot.sound`; it does
not contain `sorryAx`, a custom axiom, or an opaque declaration.

This module is registered and consumed by the exact selected-contact
normalization interface.  The consolidated full trusted replay checked
15,048 `VPSP` declarations.
