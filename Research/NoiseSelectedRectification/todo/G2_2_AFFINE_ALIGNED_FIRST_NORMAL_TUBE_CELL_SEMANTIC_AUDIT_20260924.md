# G2.2 affine aligned first normal-tube cell semantic audit (2026-09-24)

## Literal-object audit

The module uses one stored allocation `P.R` throughout.

- Centre: `P.R.A.allocation.anchored.center 0`.
- Physical cell: the preimage under `affineSheetGlobalProductCoordinate` of
  the selected square with radius `P.squareRadius`.
- Anchored index: `0` in the selected window, footprint, floor coefficient,
  and area certificate.
- Canonical index: `0` in the area certificate and `sliceCharge` conclusion.
- Local-COV parameters: `P.covRadius` and `P.covShift`, projected from the
  same stored selected-window criterion.
- Coefficient: `P.R.c`; its lower bound is exactly `P.R.floor_lower`.

No equality transports between independently selected allocations, centres,
cells, measures, or canonical children occur.

## Boundary

The theorem closes only the tangential base-charge premise. It does not prove
the physical inverse-COV formula, cylinder identity, density envelope, or
finite normal bound. It therefore does not establish a global G2 tail result
or a general nonlinear theorem.

