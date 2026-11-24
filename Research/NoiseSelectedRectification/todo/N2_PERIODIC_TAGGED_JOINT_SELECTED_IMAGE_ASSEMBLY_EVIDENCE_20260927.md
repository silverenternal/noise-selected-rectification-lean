# Tagged joint selected-image assembly (2026-09-27)

`N2PeriodicTaggedJointSelectedImageAssembly20260927.lean` constructs the
literal original selected sheet and isolated physical subunions on a tagged
`Sum` image space. It proves measurability, branch disjointness in the tagged
space, exact branchwise image-evidence identities, and a finite-noise bound by
the selected-sheet sharp budget plus the isolated (O(\varepsilon^2)) budget.

The tagging is essential: this artifact does not identify the untagged sheet
and isolated coordinate images, and it does not add unselected physical mass.
All statements retain the original canonical `hnonescape` and nonempty-zero-
fibre premises.

Focused check: `lake env lean Research/NoiseSelectedRectification/N2PeriodicTaggedJointSelectedImageAssembly20260927.lean` passed; the aggregate trusted-boundary replay reaches only `propext`, `Classical.choice`, and `Quot.sound`.
