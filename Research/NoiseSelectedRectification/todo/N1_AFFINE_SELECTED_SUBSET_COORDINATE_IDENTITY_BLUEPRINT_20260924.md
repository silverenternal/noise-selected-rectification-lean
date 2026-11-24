# N1 selected-subset coordinate identity blueprint (2026-09-24)

## Atom

For an aligned cell `P` and a selected-product set `S`, define the literal
physical subcell

`B_S = P.cell ∩ affineAlignedPhysicalToSelectedProduct P ⁻¹' S`.

Prove:

1. `B_S ⊆ P.cell`;
2. `B_S` is measurable when `S` and the selected map are measurable;
3. every source/window containment valid on `P.cell` restricts to `B_S`;
4. the canonical coordinate representative of `B_S` is exactly
   `affineAlignedSelectedProductCell P ∩ S`.

## Key identity

The registered theorem
`canonicalOwnedCoordinateSubcell_eq_rankSelectedChart_image` identifies the
canonical representative with the image under the raw rank-selected chart.
The map `affineAlignedPhysicalToSelectedProduct P` is literally that chart at
the same anchored centre.  Therefore the target equality reduces to

`f '' (P.cell ∩ f ⁻¹' S) = f '' P.cell ∩ S`,

which holds without an injectivity hypothesis.

## Boundary

This atom closes the exact set identity needed to rerun inverse COV on every
measurable selected subset.  It does not yet prove inheritance of the
derivative-coordinate integrability premise or the resulting mass identity.
