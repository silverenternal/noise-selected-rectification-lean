# G2-2 affine cross-indexed base-footprint transport semantic audit (2026-09-24)

`G2_2AffineCrossIndexedBaseFootprintTransport20260924` proves precisely the
following implication, with the same retained pair `(i,k)` on both sides:

```lean
(∫⁻ t in canonicalOwnedBaseFootprint affineSheetNSRSSkeleton hclean x cell,
    baseWeight t ∂volume ≤
  c i * H¹(affineJointImage A hnonescape hne (i,k))) →
∫⁻ t in canonicalOwnedBaseFootprint affineSheetNSRSSkeleton hclean x cell,
    baseWeight t ∂volume ≤
  sliceCharge q affineSheetNSRSSkeleton hclean howner hnonescape hne
    affineSheetStratumDim k
```

The proof is transitivity with N1's
`affineJointCell_area_le_sameCanonical_sliceCharge`.  Thus it preserves the
cross-index and charges the base footprint only to the literal canonical
child already named by `k`.

The first inequality is a new caller premise, not a result of this module.
It entails a weighted measure comparison between a derivative-kernel set in
`SourceTangent` and an actual zero-fibre subset of `Plane`.  The selected
square's canonical-footprint theorem has only a coordinate preimage identity;
its RN/product theorem calibrates a frozen coordinate restriction.  Neither
selects the allocated child `k`, identifies the two sets, nor proves the
weighted inequality.  The raw physical rectangle and global affine chart also
remain distinct objects and cannot discharge it.

Accordingly this is reusable consumer middleware, not a same-cell
realization. It proves no selected-source containment, cylinder, ambient COV,
live/frozen density equality, allocated-cell reassembly, tail, coarea,
posterior, or global charge claim.
