# N2 affine weighted physical tail (2026-09-26)

`N2AffineWeightedPhysicalTail20260926.lean` combines the proved affine
same-cell mass estimate with a caller-supplied weighted encoded-H¹ summability
certificate.  For every positive ENNReal tolerance it produces one finite head
whose complement has weighted affine physical mass below that tolerance.  The
head is independent of any additional parameter because the physical cells and
weight are fixed in the affine instance.

The premise
`∑' n, weight n * μHE[1] (affineEncodedJointImage ... n) ≠ ∞` is explicit and
necessary: the complete tangent-axis H¹ reassembly can be infinite.  The result
therefore does not infer generic physical Spec transport, coarea/Jacobian
identification, compactness, or epsilon-dependent likelihood domination.

Verification:

```sh
lake env lean Research/NoiseSelectedRectification/N2AffineWeightedPhysicalTail20260926.lean
```

passes without `sorryAx`; only `propext`, `Classical.choice`, and `Quot.sound`
are reported.
