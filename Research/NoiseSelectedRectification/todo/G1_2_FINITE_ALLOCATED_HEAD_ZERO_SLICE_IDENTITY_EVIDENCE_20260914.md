# G1-2 finite allocated-head zero-slice identity (2026-09-14)

Status: **historical archival note; superseded as a trusted result.**

The underlying file now reaches `sorryAx` under transitive replay and remains
unregistered.  This document records the earlier finite set-identification
attempt only; see `G1_2_FROZEN_GRAM_SUPERSESSION_RECONCILIATION_20260919.md`.

## Exact checked statement

`P2NSRSNearLevelFrozenGramInterface.lean` now proves
`nearLevelCanonicalAllocatedStratumHead_eq_zeroFibre_inter_allocatedHead`.
For every finite set `head` of the existing canonical allocation indices, it
states exactly

```text
union_{n in head} allocatedStratumSlice(n)
= zeroFibre inter union_{n in head} allocatedCell(n).
```

Each `allocatedStratumSlice(n)` is the literal intersection of the already
allocated ambient cell with its already-exported canonical stratum label.
Thus the theorem identifies the finite literal slice head with the zero-fibre
restriction of the same finite ambient allocation head. It neither chooses a
new atlas nor alters the countable allocation.

## Why this is the admissible local predecessor

The G1-2 redistribution blueprint requires local charge estimates to be
attached to actual literal zero slices, without silently replacing the
ambient allocation by a separately selected cover. This identity supplies
the finite set equality needed to state that restriction unambiguously. It
combines the prior cellwise identity

```text
allocatedCell(n) inter zeroFibre = allocatedStratumSlice(n)
```

with finite-union reassembly only. It is therefore compatible with the
existing finite-head charge identity, but it does not turn that identity into
an ambient mass bound.

## Verification

The source was added to the Lake module inventory and its declaration to the
trusted-boundary required-name inventory. The following replays passed on
2026-09-14:

```sh
cd /home/hugo/codes/noise-selected-rectification-lean
lake build
lake env lean scripts/NSRTrustedBoundary.lean
```

The full build completed `9268` jobs. The trusted-boundary replay checked
`11173` VPSP declarations. The module's printed axiom report for the new
theorem is exactly

```text
propext, Classical.choice, Quot.sound
```

Relevant SHA-256 values are:

```text
a12fe5e3b74df3b41df917c162d318d178ca3097ed84db34f1543e742a91c754  P2NSRSNearLevelFrozenGramInterface.lean
3e47fa8272a3698255f8b6cb95abd7415f7ef1741e78f041a7eee870d0c2501d  scripts/NSRTrustedBoundary.lean
b5536f5b03af2618aa99cc658b19aa161cee216da8822aa1a14e7345ebbf9784  lakefile.lean
```

## Boundary

This theorem has no measure, integral, normal-coordinate, Jacobian, or
asymptotic conclusion. In particular, it does **not** prove that an ambient
cell has a nonempty own slice, that ambient likelihood mass is bounded by
the displayed slice charge, a relative normal-fibre coarea formula, a
countable rectangle redistribution, or a global `G_q` tail. The empty-slice
obstruction and the missing measurable single-charge redistribution therefore
remain active; G1-2 and G2-2 are not promoted.
