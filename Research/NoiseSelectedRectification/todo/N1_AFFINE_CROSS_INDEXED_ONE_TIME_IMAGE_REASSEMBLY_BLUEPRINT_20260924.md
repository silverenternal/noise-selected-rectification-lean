# N1 affine cross-indexed one-time image reassembly blueprint (2026-09-24)

## Target

For the already constructed affine continuous anchored allocation `A` and
the already constructed labelled canonical children, prove that the **actual
ambient slice images** indexed by `(i,k)` are Borel, pairwise disjoint over
the full product index, and reassemble the literal zero fibre exactly.  The
result may consequently reassemble any one fixed ambient measure across those
image pieces.

## Inputs

1. `A.allocation.anchored.ambient_pairwise_disjoint` and
   `slice_image_eq` make the unrefined actual slice images disjoint ambient
   zero-fibre pieces.
2. `G1_2AffineJointCanonicalChildBridge20260924` gives fixed-`i` image
   disjointness and exact fixed-`i` image reassembly by the retained child
   index `k`.
3. The canonical children are Borel and cover the zero fibre, so each
   cross-image is Borel.

## Proof skeleton

* Split distinct pairs `(i,k) ≠ (j,l)` on `i = j`.  In the equal-left case
  use the existing canonical-child disjointness.  Otherwise map both pieces
  into the disjoint anchored ambient cells using `slice_image_eq`.
* Flatten the fixed-`i` image unions and apply the pre-existing anchored
  image reassembly to obtain the literal zero fibre.
* Apply `measure_iUnion` only to this one ambient image family and one caller
  supplied measure.

## Falsification boundary

This does not make the source-charge inequalities
`c i * area(i,k) <= sliceCharge k` summable: their right side still repeats
the canonical child budget once per anchored index.  The independently proved
`N1CrossIndexedMultiplicityObstruction20260924` remains applicable until a
separate weighted incidence estimate or charge-additivity producer is proved.
No ambient normal-tube mass, coarea, tail, or posterior statement is in scope.
