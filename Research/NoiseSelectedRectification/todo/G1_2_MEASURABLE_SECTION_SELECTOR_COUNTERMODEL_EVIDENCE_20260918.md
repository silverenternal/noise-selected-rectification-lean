# G1-2 measurable section selector countermodel (2026-09-18)

## Claim audited

Measurability of allocation cells and of a canonical owner index does not by
itself provide the measurable physical-base selector required by a coarea or
image-realization argument.

## Kernel-checked evidence

`G1_2MeasurableSectionSelectorCountermodel20260918.lean` defines a two-point
base with the trivial sigma-algebra. The ambient allocated cell is `Set.univ`,
which is measurable, and the owner index `Bool → Nat` is constant and
measurable. The identity section `Bool → Bool` is not measurable: the
preimage of the measurable singleton `{true}` is `{true}`, which is neither
empty nor the whole base under the trivial sigma-algebra.

The combined theorem
`measurable_cell_and_owner_do_not_imply_section` is checked by Lean and uses
only `propext`, `Classical.choice`, and `Quot.sound`.

## Scope and disposition

This is a logical interface countermodel, not an NSR-S instance. It blocks the
inference from the currently available cell/owner incidence facts to a
measurable physical-base selector. G1-2 therefore remains `in_progress`; a
separate NSR-S selector/coarea certificate is still required.
