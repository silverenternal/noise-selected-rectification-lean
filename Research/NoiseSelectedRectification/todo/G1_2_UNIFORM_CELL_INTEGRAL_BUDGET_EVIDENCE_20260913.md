# Uniform cell-integral budget API evidence

`P2UniformCellIntegralBudget.lean` defines a minimal `Spec` with countable
cell labels, one finite ENNReal budget `budget : ι → ℝ≥0∞`, noise-indexed
normalized cell masses, and the direct cell-integral inequality
`mass ε i ≤ budget i` on one common positive noise window.

Proved declarations:

- `exists_finset_uniform_tail_lt`: every positive tolerance has one finite
  head whose normalized mass tail is below the tolerance simultaneously for
  every admissible noise.
- `normalized_cell_tail_le_budget_tail`: each such tail is bounded by the
  corresponding budget tail.

Verification (Lake root):

```sh
lake env lean Research/NoiseSelectedRectification/P2UniformCellIntegralBudget.lean
```

Exit code 0 on 2026-09-13. `#print axioms` for all three declarations gives
only `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx`.

This API assumes a physical **cell-integral** estimate already proved from
geometry. It contains no pointwise majorant, chart envelope, owner mass, G_q
field, coverage, or posterior statement. Therefore it closes only tail
algebra after the missing G_q-to-cell-budget bridge; it does not advance G1/G2
parent gates by itself.

## Canonical integration

The earlier agent-reported hash referred to an obsolete draft at the wrong
repository root. That draft was removed; the compiled project-local module
is authoritative. Its SHA-256 is
`5c6c5082a5378aa50fff4939059df747e45d1a4f71121c359f4fad67c2a90da4`.
It was included in the successful 9145-job build and the explicitly importing
9895-declaration trusted-boundary audit.

`mass` remains an abstract ENNReal sequence; using the API for actual
physical cells requires explicitly instantiating it with normalized cell
integrals and proving the indicated bound from geometry.
