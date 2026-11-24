# G2-2 affine cross-indexed base-footprint transport evidence (2026-09-24)

Artifact: `G2_2AffineCrossIndexedBaseFootprintTransport20260924.lean`.

The registered theorem
`affineSelected_baseFootprint_le_sameCanonical_sliceCharge` composes only two
same-index facts: an explicit weighted base-footprint-to-`affineJointImage`
inequality for `(i,k)`, and
`N1AffineCrossIndexedSliceCharge20260924.affineJointCell_area_le_sameCanonical_sliceCharge`
for that identical `(i,k)`.  Its conclusion therefore has the literal
canonical target `sliceCharge(..., k)` without collapsing the cross-index.

The theorem does not prove its new premise.  The selected-square canonical
footprint and RN/product modules supply neither an allocation to `k` nor a
weighted map from `canonicalOwnedBaseFootprint` to the actual zero-slice
cross-image.  The raw rectangle remains a distinct allocation and measure.
No physical COV, frozen/live density identification, reassembly, tail,
coarea, or posterior conclusion follows.

Focused replay passed:

```sh
cd /home/hugo/codes/noise-selected-rectification-lean
lake build Research.NoiseSelectedRectification.G2_2AffineCrossIndexedBaseFootprintTransport20260924
lake env lean Research/NoiseSelectedRectification/G2_2AffineCrossIndexedBaseFootprintTransport20260924.lean
```

The terminal axiom report contains only `propext`, `Classical.choice`, and
`Quot.sound`.

The module is registered in both `lakefile.lean` and
`scripts/NSRTrustedBoundary.lean`. The complete registered replay passed:

```sh
lake build
lake env lean scripts/NSRTrustedBoundary.lean
python3 scripts/NSRAuditCoverage.py --output \
  Research/NoiseSelectedRectification/todo/NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_g2_cross_indexed_base_footprint_transport.json
git diff --check
```

The full build completed 9,850 jobs. The trusted-boundary audit checked
14,699 `VPSP` declarations; coverage was 550 cited sources / 1,200 import
closure sources / 0 missing / 0 uncovered.
