# Evidence: anchored/canonical joint-refinement algebra (2026-09-24)

## Artifact

`Research/NoiseSelectedRectification/G1_2AnchoredCanonicalJointRefinementAlgebra20260924.lean` proves generic product-indexed joint-refinement algebra.

Checked declarations:

* `measurableSet_jointCell`
* `pairwiseDisjoint_jointCell`
* `iUnion_jointCell_eq` and `iUnion_jointCell_fixed_left_eq`
* covered reassembly for both the global and fixed-left forms
* `measure_iUnion_jointCell`, `measure_iUnion_jointCell_fixed_left`, and the covered global measure reassembly.

## Reproduction

From repository root:

```sh
lake build Research.NoiseSelectedRectification.G1_2AnchoredCanonicalJointRefinementAlgebra20260924
```

The focused build passed on 2026-09-24. The module's `#print axioms` reports only Lean's ordinary `propext`, `Classical.choice`, and `Quot.sound`, with no `sorry`, custom axiom, or opaque project source.

The full `scripts/NSRTrustedBoundary.lean` replay remains a repository-level
follow-up. Its first attempt exposed an absent pre-existing object file for
`P2NSRSCountableTangentBallAreaReassembly20260921`; building that target
succeeded, then the replay exposed the next absent pre-existing object file,
`P2NSRSRefinedCommonNormalRankAreaAssembly20260921`. Neither failure
elaborated this module, so they are not recorded as a trusted-boundary pass.

## Scope

For `A i`, `f`, and `C k`, the checked identity is

```text
⋃(i,k), A(i) ∩ f⁻¹(C(k)) = (⋃i A(i)) ∩ f⁻¹(⋃k C(k)).
```

It becomes `⋃i A(i)` only with explicit image coverage. For countable pairwise-disjoint Borel input, any one measure of the set equals the sum of the cross-cell measures.

No concrete affine allocation is instantiated. This does not prove canonical nonescape, source transport, anchored-to-canonical coverage, a canonical physical cell, frozen-Haar identification, or any area-to-`sliceCharge` inequality.
