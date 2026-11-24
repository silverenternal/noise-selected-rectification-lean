# G1-2 literal `G_q` / Minea majorant translation status (2026-09-13)

## Checked implication

Minea's common-window hypothesis is a countable sequence `A_k > 0` with
`Σ_k A_k < ∞` and `τ'_k(s) ≤ A_k` for every `s ∈ [-m,m]`.  After the
change of variables `s = √2 ε v` for the project's profile
`exp(-E/(2 ε²))`, a bounded observable `|f| ≤ B` satisfies, on each inverse
chart,

```
∫ exp(-E(t)/(2ε²)) |f(t)| dt ≤ ε · B · √(2π) · A_k.
```

Consequently `ownerMass(k) = B √(2π) A_k` is summable, and finite-head /
tail estimates follow by positivity and `summable_nat_add_iff`.  This is a
valid sufficient implication from Minea's *derived chart certificate* to a
cell-integral budget.  It uses a rescaled normal coordinate and does not
produce a fixed physical pointwise majorant.

## Literal `G_q` comparison remains unproved

The live `G_q` field is defined from the forward map's intrinsic quantities
(`u`, `K`, `sigma`, live `normalGram`, and Hausdorff stratum measure).  Minea's
`A_k` instead bounds an inverse derivative on a whole common interval.  None
of the current declarations supplies (i) a measurable inverse-chart atlas
covering every `G_q` stratum, (ii) an a.e. identity between `A_k` and the
live reciprocal normal Gram/Jacobian, or (iii) an ownership map whose sum is
bounded by the literal `G_q` integral.  Thus the checked implication cannot
be reversed or instantiated from `G_q` alone.

## Classification

The unrestricted bare-envelope equivalence is already proved and therefore
cannot serve as a separation witness.  The fixed-physical pointwise route is
retired by `P2GaussianPhysicalEnvelopeObstruction.lean`.  The remaining
G1-2 edge is specifically the geometric implication
`G_q ⇒ (rescaled atlas certificate or uniform cell-integral budget)`; it is
`in_progress`, with no claim of equivalence.

## Current local-to-global boundary (2026-09-14)

Three focused modules now replay from the Lake root without user axioms or
`sorryAx`:

```sh
lake env lean Research/NoiseSelectedRectification/P2RescaledGaussianCellBudget.lean
lake env lean Research/NoiseSelectedRectification/P2UniformCellIntegralBudget.lean
lake env lean Research/NoiseSelectedRectification/P2ActualPhysicalChargePrelude.lean
```

They establish, respectively, the conditional rescaled integral inequality,
the uniform-tail consequence of a supplied cell budget, and an eventual
physical-mass-to-Hausdorff-charge inequality on one F-derived local rectangle.
The last theorem is not a global allocation theorem: a disjointified ambient
canonical cell can lose its own zero-slice trace. The remaining bridge has two
non-interchangeable obligations:

1. a measurable redistribution/refinement of every relevant allocated mass
   to local rectangles carrying literal zero-slice charge; and
2. a countable charge accounting whose sum is bounded by the one literal
   `G_q` budget.

`P2NSRSEmptySliceDomination` excludes replacing this by a same-cell bound when
an allocated positive-volume cell has empty trace. Thus direct composition of
the allocation and square-COV interfaces is retired, while the G1-2 parent
remains `in_progress` on the stated redistribution/coarea theorem.

## Reproducible evidence

- `todo/G1_2_MINEA_MAJORANT_TRANSLATION_BLUEPRINT_20260913.md`
- `todo/G1_2_MINEA_MAJORANT_TRANSLATION_EVIDENCE_20260913.md`
- `todo/N2_INDEXED_BUDGET_INTERFACE_AUDIT_20260913.md`
- `P2GaussianPhysicalEnvelopeObstruction.lean`

The displayed implication is scalar algebra plus nonnegative integration; no
new Lean theorem is asserted here because the project lacks a literal chart
structure connecting `A_k` to `G_q`.
