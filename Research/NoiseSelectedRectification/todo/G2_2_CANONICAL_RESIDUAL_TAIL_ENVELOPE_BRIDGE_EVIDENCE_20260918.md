# G2-2 canonical residual-tail envelope bridge evidence (2026-09-18)

Artifact: `G2_2CanonicalResidualTailEnvelopeBridge20260918.lean`

The theorem
`VPSP.G2_2CanonicalResidualTailEnvelopeBridge20260918.tendsto_normalized_canonicalAllocatedResidualTail_mass_zero_of_smallRadius_envelope`
instantiates the normalized posterior subset-tail transport theorem at the
canonical NSR-S finite-head residual tail.  Its physical-tail containment is
supplied by the kernel-checked theorem
`canonicalAllocatedResidualTail_subset_shiftedAllocatedUnion`; cell
measurability and pairwise disjointness are supplied by the canonical
allocation specification.  Thus, under the explicit local small-radius
Gaussian envelope, nonnegativity, integrability, and normalization hypotheses,
the canonical residual-tail posterior mass tends to zero.

This closes the combinatorial tail-definition bridge for the canonical
allocation.  It does not prove the local envelope, allocated-to-actual-slice
image realization, or any general independently named physical-tail
containment.  Those remain explicit G2-2/G1-2 obligations.

Validation:

```text
lake env lean Research/NoiseSelectedRectification/G2_2CanonicalResidualTailEnvelopeBridge20260918.lean
  passed; #print axioms has no sorryAx
```

The module is registered in `lakefile.lean` and imported by
`scripts/NSRTrustedBoundary.lean`.
