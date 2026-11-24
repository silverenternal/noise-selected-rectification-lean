# G2-2 affine raw/frozen-Haar seed bridge evidence

**Status:** passed as a conditional calibration; live affine identification
remains open.

`G2_2AffineRawFrozenSeedBridge20260924.lean` constructs the unique obvious
Haar-calibrated seed from the literal raw ambient density and proves that the
frozen-Haar product density returns it pointwise at `WithLp.ofLp (e w)`.  The
result also restricts to any supplied set and exports the exact conditional
live-density interface.

Verification:

```sh
lake env lean Research/NoiseSelectedRectification/G2_2AffineRawFrozenSeedBridge20260924.lean
lake build Research.NoiseSelectedRectification.G2_2AffineRawFrozenSeedBridge20260924
```

The audited declarations use only `propext`, `Classical.choice`, and
`Quot.sound`.  The evidence does not establish the required live `rho` or
selected-coordinate equality.

Full registered replay: `lake build` passed (9,809 jobs); trusted boundary
checked 14,514 VPSP declarations and the boundary script passed. Coverage
snapshot `NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_affine_raw_frozen_seed.json`:
541 cited / 1,160 closure / 0 missing / 0 uncovered; SHA-256
`475aa4b0dbc39e474626d41edc11be9e5e18cd65e112b912c2fadba4ab96e157`.
