# G2-3 restricted-sequence observable error bound (2026-09-19)

## Status

`passed` for the stated measure-level atom; G2-3 as an NSR-S result remains
`in_progress`.

## Kernel-checked statement

`G2_3RestrictedSequenceBLUniformError20260919.lean` proves
`restricted_sequence_observable_error_le_complement_mass`. For every finite
law, measurable sequence `A n`, and unit bounded-Lipschitz test `test`, Lean
checks for every `n`:

```text
|∫ test ∂law - ∫ test ∂(law.restrict (A n))|
  ≤ (law.restrict (A n)ᶜ).real Set.univ
```

The proof uses exact restriction/complement measure decomposition and the unit
sup-norm bound, followed by `‖∫ f‖ ≤ ∫ ‖f‖`. The theorem is pointwise in the
test and index. It is deliberately not a supremum over the BL test class and
does not assert a uniform BL metric estimate.

## Verification

```text
lake env lean Research/NoiseSelectedRectification/G2_3RestrictedSequenceBLUniformError20260919.lean
```

The declaration has no `sorryAx` dependency. The hypotheses remain abstract
measurable restrictions; no NSR-S allocation, ownership, or precision-index
identification is inferred.

The same file also registers
`parametric_restricted_observable_error_le_complement_mass`: for any map
`index : ℝ → ℕ`, the identical pointwise estimate holds after reindexing by
`index epsilon`. This is an error-transfer adapter, not a claim that the
chosen index tends to infinity or that the bound is uniform over tests.
