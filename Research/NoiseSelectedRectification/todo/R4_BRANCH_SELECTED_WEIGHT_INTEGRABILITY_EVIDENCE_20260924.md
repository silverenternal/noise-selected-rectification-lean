# R4 branch-selected weight integrability evidence

Date: 2026-09-24

Focused verification:

```sh
lake env lean Research/NoiseSelectedRectification/R4BranchSelectedWeightIntegrability20260924.lean
```

Passed on 2026-09-24. The module prints axiom closures for all public
theorems; they contain only Lean's standard `propext`, `Classical.choice`,
and `Quot.sound` foundations. There is no `sorry`, custom axiom, or opaque
proof declaration in this module.

Per its scoped task, the module has deliberately not been added to the global
Lake build list or trusted-boundary import tree. Therefore this evidence is a
focused direct Lean replay only; it is not evidence of a registered global
claim or of display (14)/TV.
