# N1 affine cross-indexed one-time image reassembly — evidence

**Artifact:** `G1_2AffineCrossIndexedOneTimeImageReassembly20260924.lean`  
**Status:** `passed` as image-side allocation middleware.

The module proves that the concrete affine actual cross-images indexed by
`(anchored i, canonical k)` are measurable, globally pairwise disjoint in the
common ambient plane, and have union exactly equal to the literal zero fibre.
It consequently proves one-time reassembly of any fixed ambient measure as a
product-indexed `tsum`.

The proof uses existing anchored ambient disjointness for unequal `i`, fixed-
`i` canonical-child disjointness for equal `i`, and the two existing reassembly
identities.  This removes no charge multiplicity: the inequality into
`sliceCharge k` still repeats its right-hand side over `i`, precisely as shown
by `N1CrossIndexedMultiplicityObstruction20260924`.  No coarea, normal-tube
mass, tail, or posterior conclusion is asserted.

Registration and replay passed: focused registered build completed 8,872 targets;
trusted-boundary replay checked 14,491 VPSP declarations with only standard Lean
foundations; the shell boundary check and `git diff --check` passed. Coverage
is 537 cited / 1,152 closure / 0 missing / 0 uncovered. Snapshot
`NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_n1_cross_indexed_one_time_images.json`,
SHA-256 `594d98d8c5f312142c5d7c039b0bad374903c81c0140ee6a50be5bddbd11e2ed`.
