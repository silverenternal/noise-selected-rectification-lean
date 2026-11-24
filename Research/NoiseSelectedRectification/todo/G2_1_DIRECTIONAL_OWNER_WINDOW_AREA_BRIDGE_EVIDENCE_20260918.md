# G2-1 directional owner/window area bridge (2026-09-18)

`G2_1DirectionalOwnerWindowAreaBridge20260918.lean` proves
`exists_allocatedZeroFibreRestriction_eq_actualZeroSlice_image_of_directional_witnesses`.
For a fixed stratum point and allocated rectangle piece, the theorem obtains a
positive tangent radius from the checked local actual-zero-slice area formula.
For every measurable tangent cell in that ball, it derives
`actualZeroSlice '' cell ⊆ zeroFibre` from local stratum recognition. The
existing owner-cell and normal-window inclusions then give the exact equality

```
allocatedPiece ∩ zeroFibre = actualZeroSlice '' cell.
```

The result is kernel-checked and introduces no `sorryAx`; only Lean's standard
`propext`, choice, and quotient soundness axioms remain. It is a conditional
G2-1 interface: current allocation definitions do not derive the two
directional witnesses, and the ambient allocated piece is not promoted to an
image. The equality is only for the physical zero-fibre base.

Focused check:

```text
lake env lean Research/NoiseSelectedRectification/G2_1DirectionalOwnerWindowAreaBridge20260918.lean
```

