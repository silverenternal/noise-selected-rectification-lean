# G2-3 finite weighted posterior reassembly evidence (2026-09-18)

`P2PosteriorFiniteWeightedReassembly.lean` adds the kernel-checked theorem
`VPSP.P2PosteriorFiniteWeightedReassembly.boundedLipschitzConverges_of_finset_weighted_reassembly`.

For a finite index type, if each component law converges against every unit
bounded-Lipschitz observable, and the aggregate observable integral is
(eventually) the same finite weighted sum while the candidate limit integral is
the matching weighted sum, then the aggregate law has the unit-BL limit.  The
proof uses `tendsto_finset_sum`; it has no `sorryAx`.

This is a conditional analytic reassembly atom.  Its hypotheses are explicit
observable identities and do not establish the missing NSR-S allocated-image
witness, physical-base measurability, or charge/tail estimates.  Therefore it
advances G2-3 only as a reusable finite-head interface; G2-3 remains
`in_progress`.

Verification from repository root:

```text
lake env lean Research/NoiseSelectedRectification/P2PosteriorFiniteWeightedReassembly.lean
```

The declaration reports only the standard kernel axioms (`propext`,
`Classical.choice`, `Quot.sound`) and no `sorryAx`.  The module is registered in
`lakefile.lean` and imported by `scripts/NSRTrustedBoundary.lean`.
