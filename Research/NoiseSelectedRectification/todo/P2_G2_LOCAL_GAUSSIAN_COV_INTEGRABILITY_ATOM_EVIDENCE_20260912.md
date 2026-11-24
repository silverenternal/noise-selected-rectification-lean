# Evidence: local inverse-chart Gaussian COV integrability (2026-09-12)

Focused command from the repository root:

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSEuclideanLocalGaussianCOV.lean
```

Exit code: **0** (6.9s).  Its `#print axioms` output lists only
`propext`, `Classical.choice`, and `Quot.sound` for all eight declarations,
including `exists_compact_owned_euclideanLocalInverseCOVIntegrableCell` and
the two weighted integral identities.  No `sorryAx` occurs.

This closes a local integrability/COV interface only.  The required uniform
cell-to-`G_q` estimate and global tail transfer remain absent, so G2-2 stays
`in_progress`.
