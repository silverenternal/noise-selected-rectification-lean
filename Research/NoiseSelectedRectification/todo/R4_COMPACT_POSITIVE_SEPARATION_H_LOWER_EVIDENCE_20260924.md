# R4 compact positive-separation normalizer floor evidence

Date: 2026-09-24

Focused verification:

```sh
lake build Research.NoiseSelectedRectification.R4CompactPositiveSeparationHLowerBound20260924
```

This passed on 2026-09-24, replaying 8,664 Lake jobs.  The source prints the
axiom closures of the phase bound, fixed-interval kernel floor, and
`compactHFloor_le_H`; each contains only `propext`, `Classical.choice`, and
`Quot.sound`.  The registered `scripts/NSRTrustedBoundary.lean` import tree
also compiled and checked 14,959 VPSP declarations.

The full `scripts/check_nsr_trusted_boundary.sh` source scan was blocked by
an unrelated pre-existing unregistered draft,
`R4CompactWeightedKernelEnvelope20260924.lean:121`, containing `sorry`.
That scan failure is not attributed to this registered atom; it must be
cleared before a whole-tree trust-script pass can be recorded.
