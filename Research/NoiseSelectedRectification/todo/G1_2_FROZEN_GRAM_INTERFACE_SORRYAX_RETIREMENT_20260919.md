# G1-2 frozen-Gram interface candidate disposition

Date: 2026-09-19

Status: **retired as an untrusted registration candidate.**

The only currently unregistered G1-2-related Lean file is
`P2NSRSNearLevelFrozenGramInterface.lean`.  Focused elaboration succeeds, but
its key ownership declarations
`forward_eq_target_iff_mem_stratum_of_mem_nearLevelCanonicalAllocatedCell`,
`nearLevelCanonicalAllocatedCell_inter_zeroFibre_eq_inter_stratum`,
`zeroFibre_eq_iUnion_nearLevelCanonicalAllocatedStratumSlice`, and
`nearLevelCanonicalAllocatedStratumHead_subset_zeroFibre` depend on
`sorryAx`.  The file is therefore intentionally not added to `lakefile.lean`
or `scripts/NSRTrustedBoundary.lean`.

Verification:

```sh
lake env lean Research/NoiseSelectedRectification/P2NSRSNearLevelFrozenGramInterface.lean
```

All other G1-2/G2-1 candidate modules discovered by the filename scan are
already registered.  This disposition does not alter parent gate status.

Some earlier 2026-09-14/15 notes describe this file as a passed finite
identity atom.  Those notes predate the current transitive axiom replay and
are historical; the present disposition supersedes their registration claim.
