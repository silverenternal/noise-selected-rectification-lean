# G2 local normal-Gram certificate

## Scope

This node is one fixed-domain linear atom in the G2 fixed-slice route.  For
the base normal space at `x` and live derivative at `z`,
`fixedNormalGramFactor f x z` is defined as the nonnegative square root of
the Gram determinant of the restricted live derivative.  The node proves
only the sign and square identities for this field.

## Lean deliverable

`P2G2LocalNormalGramCertificate.lean` proves:

* `fixedNormalGramFactor_nonneg` by `Real.sqrt_nonneg`;
* `fixedNormalGramFactor_sq_eq_fixedNormalGramDet` by the finite-dimensional
  `normDet_sq` identity and `Real.sq_sqrt`.

These statements are useful prerequisites for a later continuity/window
argument, but they do not identify a Hausdorff density and do not imply the
nonlinear fixed-level area/coarea theorem.  The generic G2 bridge remains
open as recorded in `P2_G2_GENERIC_BRIDGE_BLOCKER.md`.

## Verification

Run from the Lake project root:

```text
lake env lean Research/NoiseSelectedRectification/P2G2LocalNormalGramCertificate.lean
```

If the dependency chain has not produced an `.olean` for
`P2NSRSFrozenSliceKernel`, this command reports that missing object rather
than silently treating the theorem as checked.
