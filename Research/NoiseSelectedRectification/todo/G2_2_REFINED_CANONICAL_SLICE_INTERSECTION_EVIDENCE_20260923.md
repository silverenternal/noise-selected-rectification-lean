# G2-2 refined canonical-slice intersection evidence (2026-09-23)

`G2_2RefinedCanonicalSliceIntersection20260923.lean` is registered in both
`FlowAArchitectureProofs` root lists and in `scripts/NSRTrustedBoundary.lean`.
Focused compilation from the repository root passed:

```sh
lake env lean Research/NoiseSelectedRectification/G2_2RefinedCanonicalSliceIntersection20260923.lean
```

The four printed axiom reports contain only `propext`, `Classical.choice`, and
`Quot.sound`; a focused `sorry`/`sorryAx` search found no match.  This is not a
whole-project or trusted-boundary replay.

## Checked scope

The module proves only literal zero-fibre intersection statements.

- A local cell inside the refined source-window neighbourhood has
  `cell ∩ zeroFibre` in its anchor stratum.
- A nonempty
  `cell ∩ canonicalAllocatedCell(k) ∩ zeroFibre` forces equality of the two
  literal stratum labels.
- The exact identity is
  `cell ∩ canonicalAllocatedCell(k) ∩ zeroFibre =
  cell ∩ canonicalAllocatedStratumSlice(k)`.
- Consequently, `cell ∩ zeroFibre` is the countable union of these intersected
  canonical stratum slices.

The Lean terms explicitly retain `∩ zeroFibre` on the left of every equality
where a canonical allocation cell appears.  They do **not** prove
`cell ⊆ canonicalAllocatedCell(k)`, `cell ⊆ canonicalAllocatedStratumSlice(k)`,
or any whole-slice/whole-cell containment.  They introduce no Borel claim,
measure transport, product-cylinder, density, area, charge, or posterior-tail
bound.  G2-2 therefore remains `in_progress`.
