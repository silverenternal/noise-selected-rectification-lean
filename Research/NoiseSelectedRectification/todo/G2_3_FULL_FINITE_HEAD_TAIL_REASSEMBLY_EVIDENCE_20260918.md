# G2-3 conditional full finite-head/tail reassembly evidence (2026-09-18)

`P2PosteriorFullFiniteHeadTailReassembly20260918.lean` adds the kernel-checked
theorem
`VPSP.P2PosteriorFullFiniteHeadTailReassembly.boundedLipschitzConverges_of_finset_head_and_vanishing_tail`.

It composes the finite weighted head theorem with the observable-tail transfer
theorem.  Given component bounded-Lipschitz limits, an eventual finite weighted
identity for a head witness, the matching weighted identity for the candidate
limit, and a tail function tending to zero that bounds the aggregate/head
observable discrepancy, the literal aggregate law has the candidate BL limit.
The hypotheses remain explicit contracts; no NSR-S allocation, image witness,
measurability, or tail estimate is derived here.  This therefore strengthens
the reusable G2-3 conditional interface while leaving the parent gate
`in_progress`.

Verification from repository root:

```text
lake env lean Research/NoiseSelectedRectification/P2PosteriorFullFiniteHeadTailReassembly20260918.lean
lake env lean scripts/NSRTrustedBoundary.lean
```

The declaration reports only standard kernel axioms (`propext`,
`Classical.choice`, `Quot.sound`) and no `sorryAx`.  The source is registered
in `lakefile.lean` and imported by `scripts/NSRTrustedBoundary.lean`.
