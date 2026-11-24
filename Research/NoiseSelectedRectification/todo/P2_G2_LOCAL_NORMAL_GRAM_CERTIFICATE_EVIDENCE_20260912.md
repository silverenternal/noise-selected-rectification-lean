# G2 local normal-Gram certificate evidence — 2026-09-12

`P2G2LocalNormalGramCertificate.lean` was checked with:

```text
lake env lean Research/NoiseSelectedRectification/P2G2LocalNormalGramCertificate.lean \
  -o /tmp/P2G2LocalNormalGramCertificate.olean
```

The command exited 0.  Its two declarations have the kernel axiom list
`[propext, Classical.choice, Quot.sound]` and no `sorryAx`:

- `fixedNormalGramFactor_nonneg`;
- `fixedNormalGramFactor_sq_eq_fixedNormalGramDet`.

This passes only the fixed-domain algebraic atom.  It does not prove the
nonlinear area/coarea bridge, physical allocation, global tail, or posterior
theorem; those remain G2 obligations.
