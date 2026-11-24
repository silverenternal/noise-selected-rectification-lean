# G1-2 normal-window / owner-cell bridge evidence (2026-09-18)

`G1_2NormalWindowOwnerCellBridge20260918.lean` is kernel-checked with no
`sorryAx`.  Its generic theorem
`restriction_eq_image_of_ownerCell_and_normalWindow` proves

```text
A ∩ fibre = g '' cell
```

from exactly three explicit premises: (i) every fibre point of `A` is
represented by `g` on `cell` (owner-cell realization), (ii) every `g`-image
point belongs to `A` (normal-window ownership), and (iii) the image lies in the
fibre.  A second theorem shows that adding `A ⊆ fibre` is precisely sufficient
to upgrade the restriction identity to `A = g '' cell`.

The NSR-S specialization applies this to one promoted allocated rectangle
piece and one tangent cell, with the three premises left explicit.  The
specialization therefore closes the set-theoretic bridge conditionally; it does
not derive owner-cell realization, normal-window ownership, or fibre purity
from the current allocation definitions.  G1-2 and G2-1 remain `in_progress`.

Verification:

```text
lake env lean Research/NoiseSelectedRectification/G1_2NormalWindowOwnerCellBridge20260918.lean
```

The printed axiom lists contain only `propext`, `Quot.sound`, and
`Classical.choice` from existing noncomputable definitions; no `sorryAx`.
