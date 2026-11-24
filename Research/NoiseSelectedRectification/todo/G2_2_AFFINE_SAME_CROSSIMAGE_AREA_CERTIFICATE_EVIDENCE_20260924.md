# G2-2 affine same-cross-image area-certificate evidence (2026-09-24)

## Artifacts

* Blueprint: `G2_2_AFFINE_SAME_CROSSIMAGE_AREA_CERTIFICATE_BLUEPRINT_20260924.md`
* Lean: `G2_2AffineSameCrossImageAreaCertificate20260924.lean`
* Audit: `G2_2_AFFINE_SAME_CROSSIMAGE_AREA_CERTIFICATE_AUDIT_20260924.md`

## Focused replay

```sh
lake env lean \
  Research/NoiseSelectedRectification/G2_2AffineSameCrossImageAreaCertificate20260924.lean
```

Result: `passed` on 2026-09-24.

The embedded axiom audit reports only

```text
[propext, Classical.choice, Quot.sound]
```

for both proved declarations.

## Proved declarations

* `map_restrict_affineBaseFootprint_le_same_crossImage`
* `volume_affineBaseFootprint_le_same_crossImage`
* `lintegral_affineBaseFootprint_le_sameCanonical_sliceCharge_of_certificate`

The second declaration composes the first with
`volume_baseFootprint_le_same_affineJointImage_of_map_le` from the preceding
measured-map atom.  The third composes that area bound with the existing
pointwise coefficient and same-child `sliceCharge` consumer.

## Registration boundary

This task does not edit `lakefile.lean`, the trusted-boundary registry, or the
global ledger.  Root integration must perform registration and global replay.
