# N2 certified allocation image owned assembly evidence (2026-09-25)

## Closed atom

`N2CertifiedAllocationImageOwnedAssembly20260925.lean` adds the literal
physical-image assembly layer for the existing
`CertifiedRadiusAnchoredSliceAllocation`.

For every allocation index `i`, the stored equality

```text
actualZeroSlice ... '' A.anchored.tangentCell i
  = A.anchored.ambientCell i ∩ data.zeroFibre
```

transports ambient ownership disjointness to the physical images. The module
proves:

* measurable physical image for every index;
* pairwise disjointness of all physical images;
* exact union of the physical images equals the literal zero fibre;
* for every ambient measure `μ`,
  `μ data.zeroFibre = ∑' i, μ (certifiedSliceImage A i)`;
* the restricted-measure form
  `μ.restrict data.zeroFibre = Measure.sum
    (fun i => μ.restrict (certifiedSliceImage A i))`;
* the corresponding finite-head `Finset` measure sum identity.

This closes an actual N2 owned-cover/image assembly atom. It does not use or
claim compactness of allocated cells, canonical-source identification, a
common physical `Spec`, or global small-noise posterior convergence.

## Literal audit

The image family is exactly the allocation's stored slice image, with the
same natural-number index. No reindexing or auxiliary disjointification is
introduced. The finite-head identity uses the same image family as the
countable identity.

## Remaining boundary

The physical-image partition alone does not identify an image with an N2
canonical source or provide the normal/off-fibre likelihood majorant. Those
remain explicit producer hypotheses in the existing N2 modules.

## Verification

Static implementation only in this agent turn. Root should replay the focused
file serially, then register it in the aggregate build and trusted boundary.
