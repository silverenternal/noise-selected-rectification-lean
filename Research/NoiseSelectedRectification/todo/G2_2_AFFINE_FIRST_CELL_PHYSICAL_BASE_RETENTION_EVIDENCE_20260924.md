# G2-2 affine first-cell physical-base retention evidence (2026-09-24)

## Artifacts

`G2_2AffineFirstCellPhysicalBaseRetention20260924.lean` proves:

* `disjointifyCover_zero_eq`;
* the actual refined-cover constructor with a first cell that is open and
  contains its selected centre;
* `AffineFirstAmbientCellNeighborhood`, the exact payload to retain during
  allocation packaging;
* a repeated-open-cover counterexample showing the payload cannot be asserted
  for every disjointified label.

`G2_2AffineSelectedSquareAnchoredWindowCriterion20260924.lean` additionally
proves:

* an open centred anchored cell plus a neighbourhood inverse window produces
  a selected-square criterion and hence same-label physical-base containment;
* intersecting with `AffineAnchoredCertifiedAreaWindow.radius` produces the
  same square, Borel base footprint, and certified area-ball containment;
* with an explicit canonical slice bridge, these facts construct the exact
  same-cross-image area certificate.

## Focused verification

```text
lake env lean \
  Research/NoiseSelectedRectification/G2_2AffineFirstCellPhysicalBaseRetention20260924.lean

lake env lean \
  Research/NoiseSelectedRectification/G2_2AffineSelectedSquareAnchoredWindowCriterion20260924.lean
```

Both commands completed with exit code `0`.  Every printed theorem audit
reports only:

```text
[propext, Classical.choice, Quot.sound]
```

There is no `sorry`, custom axiom, or opaque proof source.  The root
integrator owns registry insertion and the global replay.

## Exact next bridge

Strengthen/replay
`exists_parameterized_actualSlice_zeroFibre_area_assembly_of_common_normalRank`
and `exists_affineSheet_continuousFloorRefinedAnchoredSliceAllocation` so the
returned allocation retains:

1. `IsOpen (ambientCell 0)` and `center 0 ∈ ambientCell 0`, already proved
   before packaging;
2. the positive closed-ball inverse-agreement window for `center 0` and
   containment of `tangentCell 0` in its frozen tangent section.

The new consumers then close the label-zero physical-base, measurability, and
area-ball atoms.  A fixed canonical-child bridge is still a separate required
producer.

