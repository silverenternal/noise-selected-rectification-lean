# G1-2 product-saturated subcell charge

Date: 2026-09-15

Status: **kernel-checked sufficient local bridge; parent gate remains open.**

`P2NSRSProductSaturatedSubcellCharge.lean` proves a direct physical-base
charge estimate for one Borel subcell of a canonical owned COV source.  Its
explicit geometric premise is

```text
actual coordinate subcell
  subset normalWindow x its literal physical-base footprint.
```

Together with a local product envelope, the theorem
`lintegral_canonicalOwnedCoordinateSubcell_le_normalWindow_baseFootprint`
controls the actual `mu.prod nu` integral of that coordinate subcell by the
normal-window integral times the weighted literal charge of its own physical
base footprint.  The companion theorem proves that every selected tangent
section lies in this same footprint.

This is a genuine sufficient interface for a refined cell: its left side is
the actual coordinate subcell rather than a substituted product rectangle.
It does not derive product saturation from canonical allocation.  The
least-index allocation counterexamples show that such a derivation is not
automatic.  Consequently it does not close G1-2/G2-2, but supplies an exact
per-cell target for a model-specific owner/refinement construction.

Reproduction from the Lake root:

```sh
lake build Research.NoiseSelectedRectification.P2NSRSProductSaturatedSubcellCharge
lake env lean scripts/NSRTrustedBoundary.lean
```

Both declarations have only `propext`, `Classical.choice`, and `Quot.sound`
in their focused transitive axiom reports.
