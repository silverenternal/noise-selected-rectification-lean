# G1-2: bare versus prescribed atlas envelopes

Fix one measure `mu`, a nonnegative a.e.-measurable integrand `g`, a
countable measurable disjoint family `C_i`, and a named domain `S` with
`union_i C_i = S`. Cells and integrals must be measured in this same domain.

## Bare cell envelope: equivalence proved

A bare envelope consists of functions `e_i` that are a.e.-measurable on
`C_i`, dominate `g` there, and satisfy

    sum_i integral_(C_i) e_i dmu < infinity.

Monotonicity and countable additivity imply finite integral of `g` on `S`.
Conversely, `e_i = g` gives a summable envelope whenever that integral is
finite. `P2BareCellEnvelope.lean` now proves both directions; see
`G1_BARE_CELL_ENVELOPE_EVIDENCE_20260912.md`. Strict separation for this
predicate is false.

## Grouping under chart owners

If `C_i` is assigned to a measurable chart domain `U_(o(i))`, a chart envelope
`E_a` dominating `g` on its assigned cells yields

    sum_i integral_(C_i) g <= sum_a integral_(U_a) E_a.

The cells are disjoint, so the grouping has constant one; overlap among the
chart domains does not require a factor in this inequality. Without coverage
of `S`, the inequality controls only the union of the cells.

## Prescribed physical majorants: still unresolved

A geometric comparator must additionally fix the real chart family, common
physical cells, Jacobian/prior/likelihood formula, noise scaling, and common
constants. These constrain the envelopes; freely setting `e_i = g` need not
satisfy them. Conversely, uniform Jacobian bounds are possible sufficient
conditions, not logical necessities until that predicate is specified.

This document does not add an atlas assumption to NSR-S or prove its generic
posterior theorem. It rules out a vague bare-envelope separation claim while
keeping the actual physical-majorant comparison open.
