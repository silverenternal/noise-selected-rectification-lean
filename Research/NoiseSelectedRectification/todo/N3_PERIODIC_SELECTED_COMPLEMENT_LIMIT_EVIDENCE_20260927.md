# N3 periodic selected complement limit — 2026-09-27

## Exact claim

`N3PeriodicSelectedComplementLimit20260927.lean` uses the literal original
periodic canonical selected cells and the standard Euclidean Gaussian prior.
Under explicit `hnonescape` and nonempty zero fibre, it proves:

1. For every positive noise, the complement likelihood divided by `epsilon`
   equals full evidence divided by `epsilon` minus the normalized selected-cell
   `tsum`.
2. The complement likelihood divided by `epsilon` tends to zero. This follows
   because the two independently established terms in that exact difference
   have the same full-evidence leading coefficient.
3. The complement's literal `energyGapPosteriorRegionWeight` tends to zero,
   using strict positivity of the full-evidence leading coefficient.

The exact partition is supplied by
`P2NSRSPromotedComplementTail.residualEvidence_eq_tsum_promotedAllocatedCells_add_complement`.
The finite-noise selected `tsum` limit is proved in
`N3PeriodicSelectedCountableExchange20260927`; the full-evidence limit is
proved by exact prior/physical-pair transport in
`N2PeriodicSelectedPhysicalTailNSRSTransport20260927`.

Focused `lake env lean` passes. The three printed declarations use only
`propext`, `Classical.choice`, and `Quot.sound`.
Post-registration repository-root `lake build` passes (10,357 jobs).
Trusted boundary passes with no project `sorry`, custom axiom, or opaque
source; coverage is 795 cited / 1,707 import-closure Lean sources, zero
missing and zero uncovered. Second-stage audit checks 236 recursive /
108 evidence paths with zero errors. JSON parsing and `git diff --check` pass.

## Scope and accounting

This theorem verifies compatibility of the selected-cell countable exchange
with the full evidence on the **same allocation**. A promoted-complement
posterior decay result was already available from the generic exponential
gap and evidence floor in `P2NSRSPromotedComplementTail`; the numerical
posterior-decay conclusion is not claimed as a new independent discovery.
The new dependency route retains `hnonescape` and does not prove it, does
not produce generic nonlinear owner-`G_q` domination, and does not replace
the previously proved full periodic posterior BL theorem.
