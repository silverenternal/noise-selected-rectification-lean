# G1-2 allocated physical-base / fixed-window image bridge (2026-09-18)

`G1_2AllocatedPhysicalBaseWindowImage20260918.lean` packages the strongest
direct NSR-S bridge currently available for allocated-to-slice realization.
For a measurable rectangle family, the existing allocation theorem gives

```text
canonicalOwnedPhysicalBase data (allocatedPiece n)
  = allocatedPiece n ∩ data.zeroFibre.
```

The new theorem uses this identity and the common-window pullback theorem to
prove that, whenever the physical base is certified by the explicit premise

```text
physicalBase ⊆ actual '' (coordinate ⁻¹' C),
```

it is exactly recovered as

```text
actual '' (coordinate ⁻¹' C ∩ actual ⁻¹' physicalBase).
```

The result is kernel-checked and has no `sorryAx`; its printed axioms are only
`propext`, `Classical.choice`, and `Quot.sound` inherited from existing
noncomputable definitions.  The image-subset premise remains an unresolved
G1-2 geometric obligation: current promoted allocation definitions prove
measurability and fibre restriction, but do not prove containment in a fixed
actual-slice window.  Therefore G1-2/G2-1 remain `in_progress`.

Validation:

```text
lake env lean Research/NoiseSelectedRectification/G1_2AllocatedPhysicalBaseWindowImage20260918.lean
```

The same module also proves the converse logical obstruction
`exact_window_pullback_implies_window_image_subset`: any exact restricted
pullback image is automatically contained in the unrestricted fixed-window
image. Hence the image-subset certificate is necessary for this form of
realization and cannot be silently recovered from the pullback notation.

After the shared FlowA rebuild, `lake env lean scripts/NSRTrustedBoundary.lean`
completed with 12,541 VPSP declarations; the focused theorem remains
`sorryAx`-free.
