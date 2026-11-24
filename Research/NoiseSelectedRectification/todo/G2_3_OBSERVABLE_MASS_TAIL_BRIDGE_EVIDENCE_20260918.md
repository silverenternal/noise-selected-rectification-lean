# G2-3 observable mass-tail bridge evidence (2026-09-18)

## Artifact

`P2G2_3ObservableMassTailBridge20260918.lean`

The theorem
`VPSP.P2G2_3ObservableMassTailBridge.boundedLipschitzConverges_of_finset_head_and_vanishing_mass_tail`
composes finite weighted head reassembly with a tail mass estimate.  Given a
nonnegative tail-mass function tending to zero and an explicit eventual bound
of every unit bounded-Lipschitz observable discrepancy by that mass, it proves
bounded-Lipschitz convergence of the full law to the finite-head candidate.

## Scope and boundary

This is a conditional interface.  It does not prove that a canonical residual
physical tail has the stated mass, nor that an allocated physical tail is an
actual image in the posterior state space.  Those remain G1-2/G2-1/G2-2
geometric premises.  The `htailMass_nonneg` input documents the intended mass
meaning but is not needed by the composition because the observable bound is
already supplied.

## Verification

From repository root:

```text
lake env lean Research/NoiseSelectedRectification/P2G2_3ObservableMassTailBridge20260918.lean
```

passes with no `sorryAx`; only standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) occur.  The module is registered in
`lakefile.lean` and imported by `scripts/NSRTrustedBoundary.lean`.
