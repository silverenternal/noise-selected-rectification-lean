# G2-2 affine label-zero canonical-child localization evidence

Artifact:
`G2_2AffineLabelZeroCanonicalChildLocalization20260924.lean`.

## Checked declarations

- `footprint_image_subset_squarePhysicalBase`
  identifies the actual image of the exact selected footprint with points in
  the zero-fibre part of the same physical square.
- `exists_first_disjointified_child_mem_but_not_relativeNeighborhood`
  is a checked counterexample showing that membership in a first
  disjointified child does not imply a relative-neighbourhood property.
- `exists_shrunk_commonCertifiedWindow_image_subset_canonicalChild`
  changes only `δ` and proves same-child incidence under the exact local
  hypothesis.
- `exists_labelZero_selectedSquare_sameCrossImageAreaCertificate`
  combines concrete label-zero retention, inverse-window alignment, retained
  area control, and the local child hypothesis into the downstream
  `AffineSameCrossImageAreaCertificate`.

## Replay

```sh
lake env lean \
  Research/NoiseSelectedRectification/G2_2AffineLabelZeroCanonicalChildLocalization20260924.lean
```

Result on 2026-09-24: exit code `0`.

All four printed declarations use only:

```text
propext
Classical.choice
Quot.sound
```

There is no `sorry`, new axiom, registry edit, or global-ledger status change
in this atom.

