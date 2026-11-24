# N1 affine cross-indexed source slice-charge blueprint (2026-09-24)

## Target

Prove the smallest source-side comparison that the current affine/canonical
interfaces can express without selecting one canonical child for an entire
anchored cell: every `(i,k)` actual-zero-slice cross-image has its Hausdorff
area charged to literal canonical child `k`.

## Inputs

1. `G1_2AffineJointCanonicalChildBridge20260924` supplies exact cross-image
   equality and hence inclusion in child `k`.
2. A supplied `G_q` floor on the whole anchored image also holds on its
   cross-image.
3. The affine canonical label has dimension one.
4. `ennreal_mul_actualSliceArea_le_sliceCharge` converts those three facts
   into the literal `sliceCharge` inequality.

## Boundary

This has a retained pair `(i,k)` and concerns only a zero slice.  It does not
bound the ambient canonical allocation cell, create a normal-tube COV,
identify a frozen Haar density, or supply the local `contribution ≤ C *
sliceCharge` premise consumed by the tail transfer theorem.  The latter still
needs an ambient-to-source transport and a summable allocation accounting.
