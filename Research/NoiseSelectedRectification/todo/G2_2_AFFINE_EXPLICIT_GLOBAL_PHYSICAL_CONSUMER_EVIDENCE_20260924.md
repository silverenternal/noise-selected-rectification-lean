# G2-2 affine explicit global physical consumer evidence (2026-09-24)

Status: **focused Lean replay passed.**

## Checked artifact

`G2_2AffineExplicitGlobalPhysicalConsumer20260924.lean` proves:

- the registered explicit physical region is all of `NSRSAmbient 2`;
- an explicit typed producer with the literal global product coordinate,
  literal inverse, exact residual first coordinate, volume-preserving inverse,
  Borel pairwise-disjoint cells, and exact coverage;
- an affine explicit near-level nonescape predicate at every positive level;
- exact evaluation of the one-cell zero-fibre charge series;
- finiteness of that series from the registered affine closed-grid budget;
- summability of the corresponding `NNReal` series;
- exact arbitrary-integrand and true residual-evidence reassembly over the
  same explicit cells;
- exact zero scalar and bounded-test residual-Gaussian complement integrals.

## Replay

```sh
lake env lean \
  Research/NoiseSelectedRectification/G2_2AffineExplicitGlobalPhysicalConsumer20260924.lean
```

Passed on 2026-09-24.  The printed declarations depend only on the project's
permitted axioms:

```text
propext
Classical.choice
Quot.sound
```

The semantic audit is
`G2_2_AFFINE_EXPLICIT_GLOBAL_PHYSICAL_CONSUMER_SEMANTIC_AUDIT_20260924.md`.
Registration in `lakefile.lean`, the trusted-boundary import list, and the
global ledger is intentionally left to the integration owner for one atomic
shared-tree update.
