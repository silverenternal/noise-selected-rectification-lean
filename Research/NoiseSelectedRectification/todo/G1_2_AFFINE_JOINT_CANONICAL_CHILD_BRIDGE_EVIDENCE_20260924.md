# G1-2 affine joint canonical-child bridge — evidence (2026-09-24)

## Checked artifact

`G1_2AffineJointCanonicalChildBridge20260924.lean` derives a child-level bridge for an arbitrary actual affine continuous floor allocation `A`, conditional only on the existing canonical near-level allocation input (`hnonescape`, `hne`).

It kernel-proves:

- every `A` tangent cell is covered by preimages of the actual labelled canonical children;
- cross-cells `affineJointCell A canonical i k` are pairwise disjoint for fixed `i` and reassemble exactly to the original tangent cell;
- each actual cross-image equals the old anchored actual-slice image intersected with its literal child `k`;
- those cross-images are pairwise disjoint and exactly reassemble the old anchored actual-slice image;
- `HasAffineSingleCanonicalChildSelector` is equivalent to existence of the prior `AnchoredCanonicalSliceBridge` for `A.allocation.anchored`.

## Semantic audit

The result retains the cross-index. It does **not** infer one canonical child from a union cover: that collapse needs the explicitly named selector, equivalently the old bridge datum. It does not establish the required affine `hnonescape` witness, choose a selector, or transport any area to `sliceCharge`. It also has no frozen-Haar, strict-IFT selected-source, posterior, or NSR-S consequence.

## Focused validation

```sh
lake env lean Research/NoiseSelectedRectification/G1_2AffineJointCanonicalChildBridge20260924.lean
```

passed. The exported declarations print only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` appears. Registered replay evidence is recorded separately in the execution ledger.
